{-# LANGUAGE BangPatterns        #-}
{-# LANGUAGE FlexibleContexts    #-}
{-# LANGUAGE LambdaCase          #-}
{-# LANGUAGE PatternSynonyms     #-}
{-# LANGUAGE RankNTypes          #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TupleSections       #-}

-- | Elementary Affine Logic annotation inference for 'Term3'.
--
-- This decorates a Term3 program with EAL box levels, in the style of
-- Coppola-Martini decoration inference: every AST edge gets a natural-number
-- variable counting the box doors on that edge, types carry bang-count
-- variables, and typing plus the EAL variable conditions become linear
-- constraints over the naturals. A successful inference is an
-- elementary-time certificate for the term; the maximum box nesting depth is
-- the height of the elementary bound's tower.
--
-- Appliable values are code tags with an interface. A defer reference is
-- typed as a code constant carrying its content hash ('CodeT' over 'Tag'
-- sets), gates are built-in tags, and unification at code
-- positions takes the UNION of tags rather than equating anything — so a
-- gate join of structurally different functions is a set union, not a
-- unification failure. Every DeferRef OCCURRENCE instantiates the
-- referenced body once (a fresh copy of its constraints, served from a
-- per-body template), and the tag minted for the occurrence carries that
-- instance's 'Iface': the env it consumes and the value it yields. This is
-- let-polymorphism over the DeferMap: bodies are closed, the map is a DAG,
-- so instances are finite by construction. Application is a deferred
-- constraint: every SetEnv registers an apply site, and a post-walk
-- fixpoint ('resolveApplies') unifies the site's operand and result with
-- the interface of every tag that flows into its function position.
-- Dispatch never derives anything — it only unifies — so the fixpoint is
-- bounded by sites times tags and terminates without a budget.
--
-- Two consequences of this skeleton:
--
--   * A type cycle through pair structure alone is unboundedly nested pair
--     data of unknown shape — exactly what 'DataT' already means — and
--     collapses to data; a function value hiding on such a cycle then
--     surfaces as a code-vs-data mismatch instead of escaping tracking.
--   * A cycle through an INTERFACE — a code class reachable from its own
--     env or result — is self-application: the function's argument would
--     have to contain the function. It has no finite derivation and is
--     rejected outright ('selfReferential'), the role the occurs check
--     plays for arrow types. Cycles through captures are not cycles of
--     this kind: a package capturing a package of its own shape is a
--     regular tree (sized recursion chains build exactly these).
--
-- A function position nothing ever flows into is tolerated without
-- constraints. Data in function position is rejected ('EALAppliedData')
-- wherever it is written, even in a branch no run takes: certification is
-- strict, so a certified program never gets stuck applying data.
--
-- Adaptations to Telomare:
--
--   * Each Defer body has exactly one free variable (Env), so promotion
--     constraints reduce to bookkeeping along Env occurrence paths.
--   * Contraction is detected at projection-path granularity: using
--     @Left Env@ and @Right Env@ once each is linear destructuring, not
--     duplication. Only overlapping uses of the same Env path force the
--     domain bang to be at least one.
--   * Gate branches are counted multiplicatively (evaluation is strict, so
--     both branches consume their Env occurrences).
--   * Term3Unsized is treated exactly like an Env occurrence, mirroring the
--     type checker.
--   * The check function of Term3CheckingWrapper is ignored, mirroring the
--     type checker.
--
-- The constraint solver is a propagate-then-repair heuristic with caps
-- rather than a complete ILP procedure; its limitations surface as errors
-- rather than wrong certificates.
--
-- The analyzer runs only over defer-lifted programs (see
-- 'Telomare.Resolver.deferLift'): every Defer body is hash-keyed in the
-- DeferMap and referenced via DeferRef, so raw DeferSF never reaches the
-- analyzer and the tags dispatched at apply sites are exactly the DeferMap
-- namespace that 'CodeGuidance' and the IC runtime's templates share.
module Telomare.EAL where

import Codec.Binary.UTF8.String (encode)
import Control.Applicative ((<|>))
import Control.Comonad.Cofree (Cofree ((:<)))
import Control.Monad (filterM, foldM, forM, forM_, unless, void, when,
                      zipWithM_)
import Control.Monad.Except
import Control.Monad.ST (ST, runST)
import Control.Monad.State.Strict (State)
import qualified Control.Monad.State.Strict as State
import Crypto.Hash (Digest, SHA256, hash)
import Data.Array.ST (STUArray, freeze, newArray, readArray, writeArray)
import Data.Array.Unboxed (UArray, listArray, (!))
import Data.Bifunctor (first, second)
import qualified Data.ByteString as BS
import Data.Fix (Fix)
import qualified Data.Graph as Graph
import Data.IntMap.Strict (IntMap)
import qualified Data.IntMap.Strict as IntMap
import Data.IntSet (IntSet)
import qualified Data.IntSet as IntSet
import Data.List (isPrefixOf, minimumBy, partition, sortOn)
import Data.Map (Map)
import qualified Data.Map as Map
import Data.Maybe (fromMaybe, mapMaybe)
import Data.Ord (comparing)
import Data.Ratio (denominator, numerator)
import Data.Set (Set)
import qualified Data.Set as Set
import Data.STRef (modifySTRef', newSTRef, readSTRef)
import qualified Data.Tree as Tree
import Telomare.Error (Blame (..), EALError (..), pattern Blame, renderEALError)
import Telomare.IR.Base (AbortOrigin, AbortableF (..), BasicExprF (..),
                         FunctionIndex, StuckF (..), UnsizedRecursionToken,
                         forget, pattern AbortFW, pattern BasicFW,
                         pattern StuckFW, pattern ZeroB)
import Telomare.IR.Core (CompiledExpr, Term3, compiled2Term3)
import Telomare.IR.Loc (LocTag (..))
import Telomare.Machine (refinementCheckB, sizedRecursionChain, unsizedStepMrfb)
import Telomare.Resolve (DeferMap (..), Term3Lifting, Term3LiftingF (..),
                         deferLift, liftedBodyHash)

-- | A bang-count variable (also used for per-edge box counts).
newtype BVar = BVar { unBVar :: Int } deriving (Eq, Ord, Show)

-- | Bang-annotated type: a bang count in front of a type skeleton.
data Sigma = Sigma BVar Tau deriving Show

-- | An appliable value's identity: a defer body by content hash, or one of
-- the built-in appliable values and their intermediate stages.
data Tag
  = TCode (Digest SHA256) -- ^ a lifted defer body
  | TGate                 -- ^ the gate value
  | TGateFn               -- ^ a gate applied to its scrutinee
  deriving (Eq, Ord, Show)

-- | The interface of one instance of a lifted body: the env it consumes
-- and the value it yields. Minted at the DeferRef occurrence that
-- instantiates the body, carried with the body's tag through every join,
-- and unified with every apply site the tag reaches. This is the arrow
-- structure of a code value.
data Iface = Iface
  { ifEnv   :: Sigma
  , ifRes   :: Sigma
  , ifDoors :: [BVar] -- ^ one per capture path the body duplicates: the
                      --   bang consumed by contracting that capture
                      --   outside the closure's box (see 'envOccurrence')
  } deriving Show

-- | What a code class knows about one of its tags: the capture that rides
-- with the tag's code (Just for closure packages, Nothing for bare code
-- and built-ins) and the interface of the instance the tag came from
-- (Nothing for built-ins, which dispatch by rule).
data TagInfo = TagInfo
  { tiCapture :: Maybe Sigma
  , tiIface   :: Maybe Iface
  } deriving Show

data Tau
  = DataT              -- ^ Zero-typed data trees (pairs collapse into this)
  | VarT Int
  | PairT Sigma Sigma
  | CodeT Int          -- ^ appliable constants: a tag-set class ('esTagSets')
                       --   that unions at joins instead of unifying
  | CapT Int           -- ^ the capture of whichever tag a closure package
                       --   turns out to be: joins union the package, and
                       --   dispatch resolves it per tag, so captures of
                       --   different tags never unify structurally
  | AbortedT           -- ^ a value that never exists: the result of an
                       --   abort, or of applying such a result. Bottom of the type
                       --   lattice — it absorbs every unification without
                       --   binding anything, so the dead bottom of a sized
                       --   recursion chain joins with the live links
  deriving Show

-- | One step into the env pair structure.
data Step = SL | SR deriving (Eq, Ord, Show)

showSteps :: [Step] -> String
showSteps [] = "<whole env>"
showSteps xs = concatMap (\case SL -> "L"; SR -> "R") xs

-- | Constraint state of a bang-variable class: unconstrained, forced to
-- zero (unboxed), or bounded below (boxed). Zero-forcing and a lower bound
-- are mutually exclusive; asserting both is an 'EALBoxConflict'.
--
-- Invariant: 'ForcedLevel' carries a level of at least one. Both
-- 'getLowerBound' and the unconditional 'ForcedLevel'/'ForcedZero' conflict
-- in 'mergeClasses' rely on this.
data ClassInfo
  = Unrestricted
  | ForcedZero Blame
  | ForcedLevel Int Blame
  deriving (Eq, Show)

-- | Sum equation over bang variables: sum of lhs = rhs.
data SumEq = SumEq
  { seLhs   :: [BVar]
  , seRhs   :: BVar
  , seBlame :: Blame
  } deriving Show

-- | One registered application, dispatched by 'resolveApplies' once its
-- function position resolves to code.
data ApplySite = ApplySite
  { apFn         :: Tau     -- ^ function position (usually still a variable)
  , apEnv        :: Sigma   -- ^ operand env
  , apRes        :: Sigma   -- ^ site result
  , apLoc        :: LocTag
  , apDispatched :: Set Tag -- ^ tags already dispatched at this site
  }

data EALState = EALState
  { esNextVar       :: Int
  , esTVarBinds     :: Map Int Tau
  , esParents       :: Map Int Int       -- ^ union-find parent pointers (bangs)
  , esClasses       :: Map Int ClassInfo -- ^ info stored at roots
  , esTagParents    :: Map Int Int       -- ^ union-find parent pointers (tags)
  , esTagSets       :: Map Int (Map Tag TagInfo)
    -- ^ per class root: its tags, each with the capture that rides with
    -- that tag's code and the interface of the instance it came from
  , esSumEqs        :: [SumEq]
  , esSumEqCount    :: !Int              -- ^ length of 'esSumEqs', so template
                                      -- capture can take a delta in O(delta)
  , esApplies       :: Map Int ApplySite
  , esNextApply     :: Int
  , esDefers        :: [(FunctionIndex, BVar)]
    -- ^ per body instance: its env domain bang (reported per Defer as
    -- their max); append-only, so template capture can take a delta
  , esDeferCount    :: !Int              -- ^ length of 'esDefers'
  , esLeafPaths     :: [(Maybe FunctionIndex, [BVar])]
                                      -- ^ leaf depths as [base, depth],
                                      -- tagged with the body they sit in
                                      -- depth
  , esLeafCount     :: !Int              -- ^ length of 'esLeafPaths'
  , esBodies        :: Map (Digest SHA256) (FunctionIndex, Term3Lifting)
    -- ^ the DeferMap: a DeferRef occurrence instantiates its body from here
  , esTemplates     :: Map (Digest SHA256) BodyTemplate
    -- ^ per body: the reusable constraint delta of its walk
  , esFrame         :: Maybe FunctionIndex
    -- ^ the lifted body being walked, if any: the blames made meanwhile
    --   name it
  , esUniformChains :: Bool
    -- ^ type every link of a sized recursion chain like the link it holds
    --   ('chainLink'), so one derivation covers chains of every length
  , esBudget        :: !VariableBudget
    -- ^ the most variables this analysis may make ('withinBudget')
  }

initEALState :: EALState
initEALState = EALState
  { esNextVar = 0
  , esTVarBinds = mempty
  , esParents = mempty
  , esClasses = mempty
  , esTagParents = mempty
  , esTagSets = mempty
  , esSumEqs = mempty
  , esSumEqCount = 0
  , esApplies = mempty
  , esNextApply = 0
  , esDefers = mempty
  , esDeferCount = 0
  , esLeafPaths = mempty
  , esLeafCount = 0
  , esBodies = mempty
  , esTemplates = mempty
  , esFrame = Nothing
  , esUniformChains = False
  , esBudget = defaultVariableBudget
  }

-- | One body's walk, captured as a reusable constraint template. The walk
-- of a lifted body is operand-independent — operands meet the instance
-- only through interface unification at apply sites — and every variable
-- it mints is drawn from one contiguous block starting at 'btBase', so a
-- later occurrence of the same body is served by an offset copy of this
-- delta instead of a monadic re-walk. The walk of a body instantiates the
-- bodies it references, so the block holds those nested instances too and
-- an offset copy carries its own copies of them. The occurrence's
-- contribution is factored out as a parameter: its global box path
-- (stored stripped from leaf paths and nested sites, re-appended at
-- instantiation).
data BodyTemplate = BodyTemplate
  { btIndex        :: FunctionIndex     -- ^ for error reporting
  , btBase         :: Int               -- ^ first variable of the block
  , btSize         :: Int               -- ^ variables the walk minted
  , btParents      :: [(Int, Int)]      -- ^ union-find edges inside the block
  , btClasses      :: [(Int, ClassInfo)]
  , btTVarBinds    :: [(Int, Tau)]
  , btTagParents   :: [(Int, Int)]
  , btTagSets      :: [(Int, Map Tag TagInfo)]
  , btSumEqs       :: [SumEq]
  , btLeafPrefixes :: [(Maybe FunctionIndex, [BVar])] -- ^ block-local leaf depths; the
                                      -- instance base is prepended at
                                      -- instantiation
  , btApplies      :: [ApplySite]       -- ^ nested sites
  , btDefers       :: [(FunctionIndex, BVar)] -- ^ env bangs of the instances
                                              -- inside the block
  , btEnvBang      :: BVar              -- ^ interface: frame env domain bang
  , btEnvTau       :: Tau               -- ^ interface: frame env type
  , btResult       :: Sigma             -- ^ interface: body result
  , btDoors        :: [BVar]            -- ^ interface: the body's doors
  }

type EALM = ExceptT EALError (State EALState)

data EALResult = EALResult
  { ealTopLevelBang :: Int                  -- ^ bang on the program input
  , ealDeferBangs   :: Map FunctionIndex Int -- ^ env domain bang per Defer
  , ealMaxLevel     :: Int                  -- ^ max box nesting depth
  , ealMainShape    :: CapShape
    -- ^ the resolved shape of the whole program's value. Certification
    -- tolerates applied data (it sticks at runtime), so a driver that
    -- needs main to be an appliable function must ask this shape:
    -- 'allDataShape' here means the program is hereditarily data and can
    -- never consume input.
  } deriving (Eq, Show)

-- | Per-hash guidance about one lifted Defer body: what a consumer — the
-- IC runtime foremost — can use about this code, keyed by the same
-- content hash that keys the DeferMap, so analysis and runtime share one
-- namespace. Under a certified main every body's guidance is certified
-- (main instantiated every body, and a body's own constraints are a
-- subset of its instance's); under a failed main the guidance that
-- survives is the standalone verdicts that localize the failure, not a
-- certificate, and no consumer reads it as one. Presence is itself a
-- whitelist (a consumer that would speculate or restructure sharing must
-- treat absence as "keep to the semantics-preserving default"); the
-- fields grade and localize that promise.
data CodeGuidance = CodeGuidance
  { cgIndex         :: FunctionIndex -- ^ first-seen index, for reporting
  , cgUsage         :: Map [Step] Int
    -- ^ env occurrences per projection path: disjoint single-use paths
    -- are linear destructuring (routable as wiring, no sharing needed);
    -- a path counted twice, or overlapping a used sub-path, is where
    -- duplication actually happens
  , cgEnvBang       :: Int       -- ^ solved bang on the body's env domain
                                --   (the max over its instances in the
                                --   global pass)
  , cgMaxLevel      :: Int       -- ^ max box depth inside the body (including
                                --   depths of bodies it applies)
  , cgSpeculatable  :: Bool
    -- ^ False when the body, or a body it references, still carries an
    -- unsized recursion oracle: its work is unbounded until sizing, so a
    -- speculating consumer must not evaluate it ahead of demand
  , cgCaptureLayout :: Maybe CapShape
    -- ^ the shape of the capture this code is constructed with, merged
    -- over every certified construction site the global pass saw;
    -- Nothing when the hash is never built into a closure there (or the
    -- global pass failed)
  } deriving (Eq, Show)

-- | The shape of what rides with a hash's code — its capture, as the
-- solved package classes know it. A static schema of the closure value:
-- consumers may use it to choose strategies (where to attempt eager
-- copying, what to clone, what a frame looks like), never to skip the
-- checks that make those strategies safe, so a stale or merged-away
-- shape can cost performance but not correctness.
data CapShape
  = CapData                  -- ^ hereditarily data (any tree of pairs/zeros)
  | CapCode                  -- ^ a bare code constant (a pointer at runtime)
  | CapPair CapShape CapShape -- ^ known pair structure
  | CapOther                 -- ^ anything else: unknown, package, variable
  deriving (Eq, Show)

allDataShape :: CapShape -> Bool
allDataShape = \case
  CapData -> True
  CapPair a b -> allDataShape a && allDataShape b
  _notData -> False

-- | Conservative merge of the layouts a hash is constructed with at
-- different sites: keep what every site agrees on, weaken the rest.
meetShape :: CapShape -> CapShape -> CapShape
meetShape a b
  | a == b = a
meetShape (CapPair a b) (CapPair c d) = CapPair (meetShape a c) (meetShape b d)
meetShape a b
  | allDataShape a && allDataShape b = CapData
  | otherwise = CapOther

-- | Result of 'inferEALLifted': guidance (or a failure verdict) for every
-- lifted body plus the main term's result. Per-body results survive even
-- when main fails, which is the point: they localize exactly which Defer
-- bodies EAL-tag and which don't.
data EALLiftedResult = EALLiftedResult
  { ealGuidance   :: Map (Digest SHA256) (Either EALError CodeGuidance)
  , ealLiftedMain :: Either EALError EALResult
  } deriving (Eq, Show)

-- | The certified capture layouts of a result, keyed by hash: the map a
-- runtime consumer hands to its guided strategies.
ealCaptureLayouts :: EALLiftedResult -> Map (Digest SHA256) CapShape
ealCaptureLayouts lr = Map.fromList
  [ (h, s) | (h, Right g) <- Map.toList (ealGuidance lr)
  , Just s <- [cgCaptureLayout g] ]

-- * Variable supply

freshInt :: EALM Int
freshInt = do
  st <- State.get
  withinBudget (esNextVar st + 1)
  State.put st { esNextVar = esNextVar st + 1 }
  pure (esNextVar st)

-- | The most variables one analysis makes before giving up. Copying
-- definitions into their uses ('specializeLets') multiplies the system,
-- deep copying most: on @fact@ under @--ic@ (dFactorial 5) the deep
-- reading of the sized program made 27 million variables and ran out of
-- memory past 16 GB, where the readings before it had refused. A refusal
-- within bounds is the better answer.
--
-- A verdict depends on the budget: a program refused because a reading
-- gave up may certify under a larger one. So whatever keeps a verdict
-- keeps the budget it was reached under
-- ('Telomare.Driver.cpBudget', and the artifact written from it).
newtype VariableBudget = VariableBudget { budgetVariables :: Int }
  deriving (Eq, Ord, Show)

-- | 2^23 (about 8.4 million): about 4 times the largest analysis in the
-- test suites and tictactoe, which makes 2.2 million; about 5 GB at its
-- peak. @telomare --eal-budget@ raises it, for machines with more memory.
defaultVariableBudget :: VariableBudget
defaultVariableBudget = VariableBudget (2 ^ (23 :: Int))

withinBudget :: Int -> EALM ()
withinBudget vars = do
  VariableBudget limit <- State.gets esBudget
  when (vars > limit) . throwError $
    EALSolverGaveUp ("the constraint system grew past " <> show limit
                     <> " variables (--eal-budget raises the limit)")

freshB :: EALM BVar
freshB = BVar <$> freshInt

freshTau :: EALM Tau
freshTau = VarT <$> freshInt

freshSigma :: EALM Sigma
freshSigma = Sigma <$> freshB <*> freshTau

-- | A fresh code class holding exactly these tags.
freshCode :: Map Tag TagInfo -> EALM Tau
freshCode tags = do
  i <- freshInt
  State.modify $ \st -> st { esTagSets = Map.insert i tags (esTagSets st) }
  pure (CodeT i)

-- | A fresh code class holding one built-in tag (no capture, no interface:
-- built-ins dispatch by rule).
builtinCode :: Tag -> EALM Tau
builtinCode tag = freshCode (Map.singleton tag (TagInfo Nothing Nothing))

-- | Allocate a closure package: the tags of the code class @i@ (with their
-- interfaces), each now carrying this pair's capture. A fresh class per
-- construction, so the head class and the package evolve in lockstep only
-- through joins of the pair itself.
packageClass :: Int -> Sigma -> EALM Int
packageClass i cap = do
  infos <- capturesOf i
  p <- freshInt
  State.modify $ \st -> st
    { esTagSets = Map.insert p (fmap (\ti -> ti { tiCapture = Just cap }) infos)
        (esTagSets st) }
  pure p

-- | A bang variable forced to zero, with blame for the forcing.
forcedZeroB :: Blame -> EALM BVar
forcedZeroB blame = do
  b <- freshB
  _ <- constrainB b (ForcedZero blame)
  pure b

-- | Intrinsic sigma of a value constructor: locally unboxed.
plainSigma :: LocTag -> String -> Tau -> EALM Sigma
plainSigma loc what tau = flip Sigma tau <$> forcedZeroB (Blame loc what)

-- * Union-find over bang variables

findB :: BVar -> EALM Int
findB (BVar i) = go i where
  go j = State.gets (Map.lookup j . esParents) >>= \case
    Nothing -> pure j
    Just p -> do
      r <- go p
      unless (r == p) . State.modify $ \st ->
        st { esParents = Map.insert j r (esParents st) }
      pure r

classInfo :: Int -> EALM ClassInfo
classInfo r = State.gets (fromMaybe Unrestricted . Map.lookup r . esClasses)

-- | Assert a constraint on a bang variable's class, merging it with
-- whatever is already known. Returns True if the class changed (the signal
-- 'propagate' uses to detect its fixpoint). Throws on a level over the cap
-- or a boxed/unboxed conflict.
constrainB :: BVar -> ClassInfo -> EALM Bool
constrainB b nc0 = do
    frame <- State.gets esFrame
    let nc = case nc0 of
          ForcedZero blame    -> ForcedZero (inFrame frame blame)
          ForcedLevel n blame -> ForcedLevel n (inFrame frame blame)
          other               -> other
    r <- findB b
    ci <- classInfo r
    rc <- mergeClasses ci nc
    if not (sameClass rc ci)
      then do
        State.modify $ \st ->
          st { esClasses = Map.insert r rc (esClasses st) }
        pure True
      else pure False

-- | Whether two classes constrain boxing alike, whatever their blames say.
-- A blame is only read when an error is rendered: comparing two would
-- force their texts, and a text can be costly to build (a cycle's names
-- the equations touching it, see 'cycleStep').
sameClass :: ClassInfo -> ClassInfo -> Bool
sameClass a b = case (a, b) of
  (Unrestricted, Unrestricted)       -> True
  (ForcedZero _, ForcedZero _)       -> True
  (ForcedLevel m _, ForcedLevel n _) -> m == n
  _different                         -> False

-- | Combine two constraints on the same class; throws 'EALBoxConflict' if
-- one forces boxing and the other forbids it. On ties this prefers its
-- FIRST argument: 'constrainB' and 'unionB' pass the existing class first
-- and detect change by (in)equality, so re-asserting a constraint that
-- differs only in blame must merge to the existing class exactly, or
-- 'propagate' would see phantom changes and never converge.
mergeClasses :: ClassInfo -> ClassInfo -> EALM ClassInfo
mergeClasses a b = case (a,b) of
  (Unrestricted, _)                    -> pure b
  (_, Unrestricted)                    -> pure a
  (ForcedLevel _ l, ForcedZero z)      -> throwError $ EALBoxConflict l z
  (ForcedZero z, ForcedLevel _ l)      -> throwError $ EALBoxConflict l z
  (ForcedLevel la _, ForcedLevel lb _) -> pure $ if la >= lb then a else b
  _forcedZero                          -> pure a

-- | Merge two bang classes (used during type unification).
unionB :: BVar -> BVar -> EALM ()
unionB a b = do
  ra <- findB a
  rb <- findB b
  unless (ra == rb) $ do
    ia <- classInfo ra
    ib <- classInfo rb
    mergeClasses ia ib >>= \merged ->
      State.modify $ \st -> st
        { esParents = Map.insert ra rb (esParents st)
        , esClasses = Map.insert rb merged (Map.delete ra (esClasses st))
        }

-- | Is this class forbidden from being boxed?
isForcedZero :: ClassInfo -> Bool
isForcedZero = \case
  ForcedZero _ -> True
  _notForcedZero -> False

-- | The class's known lower bound (zero unless a level has been forced).
getLowerBound :: ClassInfo -> Int
getLowerBound = \case
  ForcedLevel n _ -> n
  _notForcedLevel -> 0

addSumEq :: Blame -> [BVar] -> BVar -> EALM ()
addSumEq blame lhs rhs = State.modify $ \st ->
  st { esSumEqs = SumEq lhs rhs (inFrame (esFrame st) blame) : esSumEqs st
     , esSumEqCount = esSumEqCount st + 1 }

-- * Union-find over tag-set classes

findTag :: Int -> EALM Int
findTag i = State.gets (Map.lookup i . esTagParents) >>= \case
  Nothing -> pure i
  Just p -> do
    r <- findTag p
    unless (r == p) . State.modify $ \st ->
      st { esTagParents = Map.insert i r (esTagParents st) }
    pure r

capturesOf :: Int -> EALM (Map Tag TagInfo)
capturesOf i = do
  r <- findTag i
  State.gets (fromMaybe mempty . Map.lookup r . esTagSets)

tagSetOf :: Int -> EALM (Set Tag)
tagSetOf = fmap Map.keysSet . capturesOf

-- | Two records of the same tag meeting: captures unify (same code, same
-- layout) and so do interfaces (two instances of one body flowing to one
-- position are used as one, the let-polymorphic reading of a join).
unifyTagInfo :: LocTag -> TagInfo -> TagInfo -> EALM ()
unifyTagInfo loc (TagInfo ca ia) (TagInfo cb ib) = do
  case (ca, cb) of
    (Just x, Just y) -> unifySigma loc x y
    _oneSided        -> pure ()
  case (ia, ib) of
    (Just (Iface ea ra da), Just (Iface eb rb db)) -> do
      unifySigma loc ea eb
      unifySigma loc ra rb
      zipWithM_ unionB da db
    _oneSided -> pure ()

-- | Fill the gaps of one record from another.
mergeTagInfo :: TagInfo -> TagInfo -> TagInfo
mergeTagInfo (TagInfo ca ia) (TagInfo cb ib) =
  TagInfo (ca <|> cb) (ia <|> ib)

-- | Join two code classes: their tag sets UNION, and captures and
-- interfaces meet only where the SAME tag appears on both sides —
-- different tags' records never unify. This is the one place the type
-- system is flow-like rather than equational. The classes are merged
-- BEFORE the same-tag records are unified, so self-referential packages
-- (a capture containing its own package, as sized recursion chains build)
-- unify as regular trees: revisiting the merged class no-ops. A join that
-- closes a cycle through an interface is self-application and is
-- rejected ('selfReferential').
unionTags :: LocTag -> Int -> Int -> EALM ()
unionTags loc a b = do
  ra <- findTag a
  rb <- findTag b
  unless (ra == rb) $ do
    ma <- capturesOf ra
    mb <- capturesOf rb
    let pending = [ (ia, ib) | (t, ia) <- Map.toList ma
                  , Just ib <- [Map.lookup t mb] ]
    State.modify $ \st -> st
      { esTagParents = Map.insert ra rb (esTagParents st)
      , esTagSets = Map.insert rb (Map.unionWith mergeTagInfo ma mb)
          (Map.delete ra (esTagSets st))
      }
    mapM_ (uncurry (unifyTagInfo loc)) pending
    rejectSelfReference loc rb

-- | Is this code class reachable from its own interfaces, through pair
-- structure and other classes' interfaces? Only the ARGUMENT half of an
-- env (its Left, by the compiled convention a body's argument is @Left
-- Env@ and its captures @Right Env@) and the result are followed. The
-- capture half is deliberately not: a closure whose captures hold a
-- closure of its own code is a regular shape — @\\x -> g (g x)@ with @g@
-- another such partial, or a sized recursion chain — just as captures
-- never appear in a simple type. A function whose argument contains the
-- function is the one thing with no finite derivation.
-- Returns the cycle as the tags whose interfaces it threads, in order.
selfReferential :: Int -> EALM (Maybe [Tag])
selfReferential r0 = classIfaces mempty r0 where
  classIfaces vis r = do
    infos <- capturesOf r
    let vis' = Set.insert r vis
    starts <- fmap concat . forM
      [ (t, i) | (t, TagInfo _ (Just i)) <- Map.toList infos ] $
        \(t, Iface e res _) -> do
          arg <- argumentOf e
          pure [(t, arg), (t, res)]
    firstJustM (\(t, Sigma _ ty) -> fmap (t :) <$> tau vis' ty) starts
  -- an env's argument half only; an unresolved or data env has nothing
  -- to follow
  argumentOf (Sigma b t) = walkTau t >>= \case
    PairT arg _caps -> pure arg
    _notPair -> pure (Sigma b DataT)
  tau vis t = walkTau t >>= \case
    VarT _ -> pure Nothing
    DataT -> pure Nothing
    CapT _ -> pure Nothing
    -- a value that never exists holds nothing
    AbortedT -> pure Nothing
    PairT (Sigma _ x) (Sigma _ y) ->
      tau vis x >>= maybe (tau vis y) (pure . Just)
    CodeT c -> do
      r <- findTag c
      if r == r0 then pure (Just [])
        else if Set.member r vis then pure Nothing
        else classIfaces vis r

-- | Reject a code class that has just become self-referential: the
-- function it names is applied to (or yields) a value containing itself,
-- which has no finite derivation — this is the occurs check of arrow
-- types, stated on interfaces.
rejectSelfReference :: LocTag -> Int -> EALM ()
rejectSelfReference loc c = selfReferential c >>= \case
  Nothing -> pure ()
  Just cycleTags -> do
    bodies <- State.gets esBodies
    let name = \case
          TCode h -> maybe (take 8 (show h)) (show . fst) (Map.lookup h bodies)
          builtin -> show builtin
    throwError . EALTypeMismatch loc $
      "self-application: a function is applied to a value that contains the"
        <> " function itself, so its argument would have to contain its own"
        <> " interface (cycle through " <> unwords (fmap name cycleTags) <> ")"

firstJustM :: Monad m => (a -> m (Maybe b)) -> [a] -> m (Maybe b)
firstJustM _ []     = pure Nothing
firstJustM f (x:xs) = f x >>= maybe (firstJustM f xs) (pure . Just)

-- * Type unification

walkTau :: Tau -> EALM Tau
walkTau = \case
  t@(VarT i) -> State.gets (Map.lookup i . esTVarBinds) >>=
    maybe (pure t) walkTau
  t -> pure t

occurs :: Int -> Tau -> EALM Bool
occurs i t = walkTau t >>= \case
  VarT j -> pure $ i == j
  DataT -> pure False
  CodeT _ -> pure False
  CapT _ -> pure False
  AbortedT -> pure False
  PairT (Sigma _ a) (Sigma _ b) -> (||) <$> occurs i a <*> occurs i b

-- | Bind a type variable. A cyclic binding through pair structure is not
-- an error: an unboundedly nested pair type is data of unknown shape —
-- exactly what 'DataT' already means. The cycle collapses to data
-- (forcing its bangs unboxed); a function value hiding on the cycle then
-- surfaces as a code-vs-data mismatch instead of silently escaping level
-- tracking. A binding that closes a cycle through a code class's
-- interface is self-application and is rejected: the classes the bound
-- structure exposes are checked, since any such cycle passes through
-- the first class reached.
bindTVar :: LocTag -> Int -> Tau -> EALM ()
bindTVar loc i t = do
  cyclic <- occurs i t
  if cyclic
    then do
      State.modify $ \st ->
        st { esTVarBinds = Map.insert i DataT (esTVarBinds st) }
      unifyTau loc t DataT
    else do
      State.modify $ \st ->
        st { esTVarBinds = Map.insert i t (esTVarBinds st) }
      exposedClasses t >>= mapM_ (rejectSelfReference loc)

-- | The code classes a type exposes through pair structure alone.
exposedClasses :: Tau -> EALM [Int]
exposedClasses t = walkTau t >>= \case
  CodeT c -> pure [c]
  PairT (Sigma _ a) (Sigma _ b) -> (<>) <$> exposedClasses a <*> exposedClasses b
  _leaf -> pure []

describeTau :: Tau -> String
describeTau = \case
  DataT -> "data"
  VarT i -> "t" <> show i
  PairT _ _ -> "pair"
  CodeT _ -> "code"
  CapT _ -> "capture"
  AbortedT -> "aborted"

-- | The dispatching tag, when unification runs on behalf of one tag's
-- dispatch: a 'CapT' met under a mode resolves to exactly that tag's
-- capture. Outside a dispatch (Nothing) it falls back to unifying with
-- every capture the package holds — sound over-approximation.
type CapMode = Maybe Tag

unifySigma :: LocTag -> Sigma -> Sigma -> EALM ()
unifySigma = unifySigmaAt mempty Nothing

unifyTau :: LocTag -> Tau -> Tau -> EALM ()
unifyTau = unifyTauAt mempty Nothing

unifySigmaAt :: Set Int -> CapMode -> LocTag -> Sigma -> Sigma -> EALM ()
unifySigmaAt vis mode loc (Sigma b1 t1) (Sigma b2 t2) =
  unionB b1 b2 >> unifyTauAt vis mode loc t1 t2

-- | Unification with a visited set of capture-class roots: descending
-- into a class's captures marks it, and meeting it again succeeds
-- coinductively — the regular-tree reading self-referential packages
-- need.
unifyTauAt :: Set Int -> CapMode -> LocTag -> Tau -> Tau -> EALM ()
unifyTauAt vis mode loc a b = do
  a' <- walkTau a
  b' <- walkTau b
  -- data is level-free: a component of a data tree is data, and its bang
  -- stays free (copying data is bounded work, so a box on it is never
  -- needed and never forbidden)
  let collapse (Sigma _ t) = unifyTauAt vis mode loc t DataT
  case (a', b') of
    -- bottom absorbs: a value that never exists fits every position, and
    -- binds no variable (the position stays open for the values that do
    -- exist)
    (AbortedT, _) -> pure ()
    (_, AbortedT) -> pure ()
    (VarT i, VarT j) | i == j -> pure ()
    (VarT i, t) -> bindTVar loc i t
    (t, VarT i) -> bindTVar loc i t
    (DataT, DataT) -> pure ()
    (CodeT i, CodeT j) -> unionTags loc i j
    (CapT i, CapT j) -> unionTags loc i j
    (CapT i, t) -> resolveCapT vis mode loc i t
    (t, CapT i) -> resolveCapT vis mode loc i t
    (PairT a1 a2, PairT b1 b2) ->
      unifySigmaAt vis mode loc a1 b1 >> unifySigmaAt vis mode loc a2 b2
    (PairT p1 p2, DataT) -> collapse p1 >> collapse p2
    (DataT, PairT p1 p2) -> collapse p1 >> collapse p2
    _ -> do
      da <- deepShowTau 5 a'
      db <- deepShowTau 5 b'
      throwError . EALTypeMismatch loc $
        describeTau a' <> " vs " <> describeTau b'
          <> " [mode " <> show mode <> "; " <> da <> " ||| " <> db <> "]"

-- | Resolved rendering of a type to bounded depth, for mismatch reports.
deepShowTau :: Int -> Tau -> EALM String
deepShowTau n t
  | n <= 0 = pure "..."
  | otherwise = walkTau t >>= \case
      DataT -> pure "D"
      VarT i -> pure ("t" <> show i)
      CodeT i -> do
        r <- findTag i
        tags <- tagSetOf i
        pure ("Code#" <> show r <> show (Set.toList tags))
      CapT i -> do
        r <- findTag i
        pure ("Cap#" <> show r)
      AbortedT -> pure "_|_"
      PairT (Sigma _ a) (Sigma _ b) -> do
        sa <- deepShowTau (n - 1) a
        sb <- deepShowTau (n - 1) b
        pure ("(" <> sa <> ", " <> sb <> ")")

-- | A capture selection meeting a concrete type: under a dispatch mode
-- whose tag the package holds, exactly that tag's capture is meant;
-- otherwise every capture the package holds must fit (the sound
-- fallback for captures consumed outside their own code's dispatch).
resolveCapT :: Set Int -> CapMode -> LocTag -> Int -> Tau -> EALM ()
resolveCapT vis mode loc i t = do
  r <- findTag i
  unless (Set.member r vis) $ do
    let vis' = Set.insert r vis
    caps <- capturesOf r
    case mode of
      Just h | Just (TagInfo (Just (Sigma _ ct)) _) <- Map.lookup h caps ->
        unifyTauAt vis' mode loc ct t
      _fallback -> forM_ (Map.elems caps) $ \case
        TagInfo (Just (Sigma _ ct)) _ -> unifyTauAt vis' mode loc ct t
        TagInfo Nothing _ -> pure ()

-- * Env usage analysis (contraction detection)

-- | Collect Env (and Unsized) occurrences of one Defer body, keyed by the
-- projection path directly applied to the occurrence. DeferRefs are closed
-- values (their bodies use their own Env, not this frame's).
envUsageL :: Term3Lifting -> Map [Step] (Int, LocTag)
envUsageL = go [] where
  merge = Map.unionWith (\(c1, l1) (c2, _) -> (c1 + c2, l1))
  go proj (anno :< t) = case t of
    StuckFW (LeftSF x)          -> go (SL : proj) x
    StuckFW (RightSF x)         -> go (SR : proj) x
    -- the accumulated list is innermost projection first, which is the order
    -- the projections apply to the env value, so it is used unreversed
    StuckFW EnvSF               -> Map.singleton proj (1, anno)
    Term3LUnsized _             -> Map.singleton proj (1, anno)
    Term3LDeferRef _            -> mempty
    -- unreachable in a lifted term; 'intrinsic' rejects it
    StuckFW (DeferSF _ _)       -> mempty
    Term3LCheckingWrapper _ _ c -> go proj c
    BasicFW (PairSF a b)        -> merge (go [] a) (go [] b)
    StuckFW (SetEnvSF x)        -> go [] x
    -- gate is a value; branch and scrutinee usage flows through the
    -- SetEnv/Pair nodes of the GateSwitch encoding
    StuckFW GateSF              -> mempty
    BasicFW ZeroSF              -> mempty
    AbortFW _                   -> mempty
    _                           -> mempty

-- | Is some env path consumed more than once? A path is duplicated if it has
-- two direct uses, or a direct use plus a use of one of its sub-paths.
-- Disjoint sub-path uses (Left once, Right once) are linear destructuring.
contractionSites :: Map [Step] (Int, LocTag) -> [([Step], LocTag)]
contractionSites m =
  let ks = Map.keys m
      subPathUsed p = any (\q -> p /= q && p `isPrefixOf` q) ks
      bad (p, (c, _)) = c >= 2 || (c >= 1 && subPathUsed p)
  in [ (p, l) | (p, (_, l)) <- Map.toList m, bad (p, (fst (m Map.! p), l)) ]

-- | The projection path of an env occurrence:  (Right Env)@ is
-- @[SR, SL]@, innermost projection first (the order they apply to the
-- env value, matching 'envUsageL'). Nothing for any other term.
envPath :: Term3Lifting -> Maybe [Step]
envPath (_ :< t) = case t of
  StuckFW EnvSF               -> Just []
  Term3LUnsized _             -> Just []
  StuckFW (LeftSF x)          -> (<> [SL]) <$> envPath x
  StuckFW (RightSF x)         -> (<> [SR]) <$> envPath x
  Term3LCheckingWrapper _ _ c -> envPath c
  _notAnOccurrence            -> Nothing

-- * Constraint generation

data DeferCtx = DeferCtx
  { dcBang     :: BVar -- ^ bang count on this frame's env domain
  , dcTau      :: Tau  -- ^ this frame's env type
  , dcUnit     :: BVar -- ^ the analysis-wide unit (a bang of exactly one, up
                    --   to the homogeneous scaling of the whole system)
  , dcDoorList :: [BVar] -- ^ the door variables themselves
  , dcIndex    :: Maybe FunctionIndex -- ^ the body this frame instantiates
                                   --   (Nothing for the program itself)
  , dcDoors    :: Map [Step] BVar
    -- ^ per capture path this body duplicates: the part of the
    -- component's bang the body still has to open (the rest, one unit,
    -- is consumed by the contraction outside the closure's box)
  }

-- | Set up a frame: charge every duplicated env path to its component's
-- bang, and for a duplicated CAPTURE path split that bang into the one
-- door consumed outside the closure's box and the part the body opens
-- (see 'envOccurrence').
frameContext :: BVar -> Maybe FunctionIndex -> String -> BVar -> Tau
             -> Term3Lifting -> EALM DeferCtx
frameContext unit idx what bEnv tEnv body = do
  let ctx0 = DeferCtx bEnv tEnv unit [] idx mempty
  doors <- forM (contractionSites (envUsageL body)) $ \(path, uloc) -> do
    (_, Sigma bq _) <- envComponent uloc ctx0 path
    void . constrainB bq . ForcedLevel 1 $
      Blame uloc (what <> " path " <> showSteps path <> " duplicated")
    case path of
      (SR : _) -> do
        door <- freshB
        inner <- freshB
        rest <- freshB
        addSumEq (Blame uloc "a duplicated capture's bang = door + what the body opens")
          [door, inner] bq
        addSumEq (Blame uloc "at most one door per duplicated capture")
          [door, rest] unit
        pure [(path, door, inner)]
      _argumentOrWhole -> pure []
  pure ctx0 { dcDoorList = [ d | (_, d, _) <- concat doors ]
            , dcDoors = Map.fromList [ (p, i) | (p, _, i) <- concat doors ] }

-- | Box paths: per-frame (for occurrence depth equations) and global (for
-- computing overall nesting depth). Innermost variable first.
-- | Where a node sits. Depths are cumulative: one variable per node holds
-- the boxes on the edges from the frame root down to it, defined by the
-- three-term equation  = parent's depth + this edge@, so every
-- occurrence equation mentions one depth variable instead of the whole
-- path. The base is the global depth of the occurrence that instantiated
-- the frame; a leaf's global depth is base + its own depth.
data Paths = Paths
  { pParent :: Maybe BVar -- ^ the parent's cumulative depth (Nothing at
                          --   the frame root); inside 'intrinsic' this is
                          --   the node's own depth
  , pBase   :: BVar       -- ^ the frame's global depth
  }

-- | The depth of the node being analyzed ('intrinsic' always runs under
-- 'viewNode', which sets it).
nodeDepth :: Paths -> EALM BVar
nodeDepth paths = case pParent paths of
  Just d  -> pure d
  Nothing -> throwError (EALInternal "a node outside viewNode")

recordLeaf :: DeferCtx -> Paths -> EALM ()
recordLeaf ctx paths = do
  d <- nodeDepth paths
  State.modify $ \st ->
    st { esLeafPaths = (dcIndex ctx, [pBase paths, d]) : esLeafPaths st
       , esLeafCount = esLeafCount st + 1 }

-- | Allocate this node's edge box variable, define its cumulative depth,
-- and wrap its intrinsic type into the type seen by the parent (view
-- bang = edge boxes + intrinsic bang).
viewNode :: DeferCtx -> Paths -> Term3Lifting -> EALM Sigma
viewNode ctx paths term = fst <$> viewNodeD ctx paths term

-- | 'viewNode', also giving the node's depth.
viewNodeD :: DeferCtx -> Paths -> Term3Lifting -> EALM (Sigma, BVar)
viewNodeD ctx paths term@(anno :< _) = do
  (s, d, ()) <- viewNodeWith paths anno $ \inner ->
    (, ()) <$> intrinsic ctx inner term
  pure (s, d)

-- | The edge and view bookkeeping of 'viewNode' around any intrinsic
-- typing of the node, which may report something besides its sigma.
viewNodeWith :: Paths -> LocTag -> (Paths -> EALM (Sigma, a))
             -> EALM (Sigma, BVar, a)
viewNodeWith paths anno inner = do
  w <- freshB
  d <- case pParent paths of
    Nothing -> pure w
    Just p -> do
      d <- freshB
      addSumEq (Blame anno "box depth = the parent's depth + this edge's boxes")
        [p, w] d
      pure d
  (Sigma bi ti, x) <- inner paths { pParent = Just d }
  v <- freshB
  addSumEq (Blame anno "view bangs = edge boxes + intrinsic bangs") [w, bi] v
  pure (Sigma v ti, d, x)

intrinsic :: DeferCtx -> Paths -> Term3Lifting -> EALM Sigma
intrinsic ctx paths (anno :< t) = case t of
  BasicFW ZeroSF -> do
    recordLeaf ctx paths
    plainSigma anno "Zero is an unboxed value" DataT
  BasicFW (PairSF a b) -> do
    uniform <- State.gets esUniformChains
    link <- if uniform then chainLinkParts a b else pure Nothing
    case link of
      Just (bAnno, prev, trb) -> chainLink ctx paths anno a bAnno prev trb
      Nothing -> do
        sa <- pairChild ctx paths a
        sb <- pairChild ctx paths b
        pairOf anno sa sb
  StuckFW EnvSF -> envOccurrence ctx paths anno []
  Term3LUnsized _ -> envOccurrence ctx paths anno []
  StuckFW (DeferSF _ _) -> throwError $
    EALInternal "raw DeferSF in a lifted term"
  -- a reference instantiates its body: a fresh copy of the body's
  -- constraints, whose interface rides with the tag to every apply site
  -- the reference reaches
  Term3LDeferRef h -> do
    recordLeaf ctx paths
    iface <- instantiateBody (dcUnit ctx) paths h
    ct <- freshCode (Map.singleton (TCode h) (TagInfo Nothing (Just iface)))
    plainSigma anno "code constant is an unboxed value" ct
  StuckFW (SetEnvSF x) -> do
    sx <- viewNode ctx paths x
    si@(Sigma siB siT) <- freshSigma
    fnT <- freshTau
    -- boxes pass through an application, they never vanish: a function
    -- carrying k boxes (on the pair and on the function itself) is
    -- applied INSIDE those k boxes, the implicit  !g = f in !^k(g a)@
    -- the compiler never writes. So the operand must carry at least k
    -- (it enters the box too; the callee sees the rest), and the result
    -- comes out with k more.
    fnB <- freshB
    pairB <- freshB
    k <- freshB
    addSumEq (Blame anno "boxes entered = boxes on the applied pair + on the function")
      [pairB, fnB] k
    unifySigma anno sx . Sigma pairB $ PairT (Sigma fnB fnT) si
    -- the operand is a component of the applied pair, so it sits under
    -- the pair's boxes as well as its own
    operandB <- freshB
    addSumEq (Blame anno "operand boxes = applied pair boxes + its own")
      [pairB, siB] operandB
    calleeEnvB <- freshB
    addSumEq (Blame anno "operand boxes = boxes entered + boxes the callee sees")
      [k, calleeEnvB] operandB
    so@(Sigma soB _) <- freshSigma
    outB <- freshB
    addSumEq (Blame anno "result boxes = boxes entered + the callee's result boxes")
      [k, soB] outB
    State.modify $ \st -> st
      { esApplies = Map.insert (esNextApply st)
          (ApplySite fnT (Sigma calleeEnvB siT) so anno mempty)
          (esApplies st)
      , esNextApply = esNextApply st + 1 }
    pure (Sigma outB (let Sigma _ t' = so in t'))
  StuckFW GateSF -> do
    recordLeaf ctx paths
    ct <- builtinCode TGate
    plainSigma anno "gate is an unboxed value" ct
  -- projections of the env are one occurrence at a path (no box can sit
  -- between them); projections of anything else open an unboxed pair
  StuckFW (LeftSF x) -> case envPath x of
    Just steps -> envOccurrence ctx paths anno (steps <> [SL])
    Nothing    -> projection ctx paths anno x fst
  StuckFW (RightSF x) -> case envPath x of
    Just steps -> envOccurrence ctx paths anno (steps <> [SR])
    Nothing    -> projection ctx paths anno x snd
  -- an abort evaluates its message (whose env uses count like any other
  -- code's) and yields a value that never exists
  AbortFW (AbortF _ m) -> viewNode ctx paths m >> bottomSigma
  Term3LCheckingWrapper _ _ c -> intrinsic ctx paths c

-- | The view of a pair's component. A closed data tree under a pair is
-- not walked node by node: its internal edges would carry no constraint,
-- and its type would carry a view bang per component that every instance
-- copies. It becomes one leaf: data with a free bang (data is
-- level-free), keeping one level of pair structure so that a capture
-- layout still says pair-of-data.
pairChild :: DeferCtx -> Paths -> Term3Lifting -> EALM Sigma
pairChild ctx paths c
  | dataLiteral c = do
      recordLeaf ctx paths
      case c of
        _ :< BasicFW (PairSF _ _) -> do
          l <- dataLeaf
          r <- dataLeaf
          (`Sigma` PairT l r) <$> freshB
        _zero -> dataLeaf
  | otherwise = viewNode ctx paths c
  where dataLeaf = (`Sigma` DataT) <$> freshB

-- | A sized recursion chain link, @(link code, (previous, trb))@, as its
-- code, the inner pair's annotation, and the inner pair's components.
chainLinkParts :: Term3Lifting -> Term3Lifting
               -> EALM (Maybe (LocTag, Term3Lifting, Term3Lifting))
chainLinkParts a b = case b of
  bAnno :< BasicFW (PairSF prev trb) -> do
    isLink <- linkCode a
    pure $ if isLink then Just (bAnno, prev, trb) else Nothing
  _notLink -> pure Nothing

-- | Is this the code of a sized recursion chain link? Asked of the body's
-- index rather than its hash, since specialization rehashes copies.
linkCode :: Term3Lifting -> EALM Bool
linkCode = \case
  _ :< Term3LDeferRef h -> State.gets $
    maybe False ((== toEnum unsizedStepMrfb) . fst) . Map.lookup h . esBodies
  _notCode -> pure False

-- | A chain link typed like the link it holds ('esUniformChains'): when
-- the previous approximant is itself a link, the two share their value's
-- sigma and their depth. Every chain of n >= 1 links then unrolls from
-- this derivation of a two-link chain: give the outermost link the outer
-- link's variables, every other link the inner one's, and the base
-- the base's — every parent and child pair of the long chain then meets
-- exactly the constraints of a pair the short chain has, since the joins
-- make a link's view, depth and code class those of its predecessor.
chainLink :: DeferCtx -> Paths -> LocTag -> Term3Lifting -> LocTag
          -> Term3Lifting -> Term3Lifting -> EALM Sigma
chainLink ctx paths anno a bAnno prev trb = do
  dLink <- nodeDepth paths
  prevIsLink <- case prev of
    _ :< BasicFW (PairSF pa (_ :< BasicFW (PairSF _ _))) -> linkCode pa
    _notLink                                             -> pure False
  sa <- pairChild ctx paths a
  (sb, _, sPrev) <- viewNodeWith paths bAnno $ \inner -> do
    (sPrev, dPrev) <- viewNodeD ctx inner prev
    when prevIsLink $ unionB dPrev dLink
    sTrb <- pairChild ctx inner trb
    s <- pairOf bAnno sPrev sTrb
    pure (s, sPrev)
  s <- pairOf anno sa sb
  when prevIsLink $ unifySigma anno s sPrev
  pure s

-- | A pair's intrinsic sigma from its components' views.
pairOf :: LocTag -> Sigma -> Sigma -> EALM Sigma
pairOf anno sa@(Sigma _ ta) sb@(Sigma bCap _) =
    walkTau ta >>= \case
      -- a code-headed pair is a closure package: whatever rides in its
      -- Right belongs to its Left's tags, so record the capture per tag
      -- and expose the position symbolically — joins of different
      -- packages then union instead of unifying captures structurally
      CodeT i -> do
        p <- packageClass i sb
        -- a closure whose body contracts a capture outside its own box
        -- (a door) is born inside that box: the package's own bang
        -- bounds every door of its code
        infos <- capturesOf i
        bpkg <- freshB
        forM_ [ d | TagInfo _ (Just (Iface _ _ ds)) <- Map.elems infos, d <- ds ] $
          \d -> do
            slack <- freshB
            addSumEq (Blame anno "a door needs the closure's own box") [d, slack] bpkg
        pure . Sigma bpkg $ PairT sa (Sigma bCap (CapT p))
      _notCode -> plainSigma anno "pair constructor is locally unboxed" $
        PairT sa sb

-- | An occurrence of the env at a projection path. In EAL a variable is
-- used exactly as many box doors deep as its type has bangs, so the
-- occurrence's depth (the boxes on the path from the frame root down
-- to it) equals the bangs this body opens on the way to the component,
-- and the value it yields is that component fully opened. No slack: an
-- unopened box above a variable is not weakening, it is a use at the
-- wrong level.
--
-- Which bangs the body opens depends on the half of the env (the
-- compiled convention: argument on the Left, captures on the Right).
-- The env's top bang and the bangs along an ARGUMENT path are opened
-- here: a duplicated argument is used inside a box of this body. The
-- bangs along a CAPTURE path were opened by the closure's own box: in
-- EAL a closure duplicating a captured variable is
-- @\\g. !(\\x. g (g x))@ — the contraction happens outside the box, at the
-- construction site, and each copy enters through its own door to be
-- used once at depth zero inside. So a duplicated capture is charged to
-- the component's bang at construction (its occurrence there sits one
-- level down) and costs nothing in the body. This is what types Church
-- numerals as @!(A -o A) -o !(A -o A)@ instead of demanding a box
-- around every application.
envOccurrence :: DeferCtx -> Paths -> LocTag -> [Step] -> EALM Sigma
envOccurrence ctx paths anno steps = do
  recordLeaf ctx paths
  (bangs, Sigma _ t) <- envComponent anno ctx steps
  d <- nodeDepth paths
  let opened = case steps of
        -- argument side: every bang is opened here
        (SL : _) -> dcBang ctx : bangs
        -- capture side: every bang too, except that a duplicated
        -- capture's own bang had one door consumed outside the box
        (SR : _) | Just inner <- Map.lookup steps (dcDoors ctx) ->
          dcBang ctx : init bangs <> [inner]
        _captureOrWhole -> dcBang ctx : bangs
  addSumEq (Blame anno "env occurrence depth = the bangs this body opens")
    opened d
  b <- forcedZeroB $ Blame anno "variable occurrence is locally unboxed"
  pure (Sigma b t)

-- | The env component at a projection path, refining the env type into
-- pair structure as needed: the bangs of the components stepped
-- through (outermost first) and the component's sigma.
envComponent :: LocTag -> DeferCtx -> [Step] -> EALM ([BVar], Sigma)
envComponent loc ctx = go (Sigma (dcBang ctx) (dcTau ctx)) [] where
  go sig acc [] = pure (reverse acc, sig)
  go (Sigma _ t) acc (s : rest) = do
    sl <- freshSigma
    sr <- freshSigma
    unifyTau loc t (PairT sl sr)
    let next@(Sigma b _) = case s of
          SL -> sl
          SR -> sr
    go next (b : acc) rest

projection :: DeferCtx -> Paths -> LocTag -> Term3Lifting
  -> ((Sigma, Sigma) -> Sigma) -> EALM Sigma
projection ctx paths anno x pick = do
  sx <- viewNode ctx paths x
  sl <- freshSigma
  sr <- freshSigma
  -- boxes pass through a projection: the component of a pair under k
  -- boxes comes out under k boxes plus its own (@!(A x B) |- !A@)
  pB <- freshB
  unifySigma anno sx . Sigma pB $ PairT sl sr
  let Sigma bc tc = pick (sl, sr)
  out <- freshB
  addSumEq (Blame anno "projected component boxes = pair boxes + its own")
    [pB, bc] out
  pure (Sigma out tc)

-- * Body instantiation

-- | Instantiate a lifted body at a DeferRef occurrence: a fresh copy of
-- its constraints, served from the body's template (captured by walking
-- the body on its first occurrence). The result is the instance's
-- interface, which rides with the occurrence's tag.
--
-- Instances are finite by construction: one per occurrence per enclosing
-- instance, and the DeferMap is a DAG, so the walk of a body — which
-- instantiates the bodies it references — bottoms out. No budget is
-- needed, and none exists.
instantiateBody :: BVar -> Paths -> Digest SHA256 -> EALM Iface
instantiateBody unit paths h = do
  (fi, body) <- State.gets (Map.lookup h . esBodies) >>= \case
    Just fb -> pure fb
    Nothing -> throwError . EALInternal $
      "referenced code not in the DeferMap " <> show h
  -- the instance's base: this occurrence's global depth. Minted outside
  -- the template block, so copies of the block refer to their own base
  d <- nodeDepth paths
  base <- freshB
  addSumEq (Blame (GeneratedLoc "instance base" Nothing)
              "an occurrence's global depth = its frame's base + its depth")
    [pBase paths, d] base
  State.gets (Map.lookup h . esTemplates) >>= \case
    Just t  -> instantiateTemplate base t
    Nothing -> captureTemplate unit base h fi body

-- | First occurrence of a body: walk it, and capture the walk's state
-- delta as a 'BodyTemplate' for later occurrences. The capture relies on
-- the walk's writes staying inside the fresh variable block — the body
-- is closed, so unions, class constraints, type bindings and tag classes
-- all live on block variables (nested instances included) — plus the
-- append-only channels (sum equations, leaf paths, apply sites, instance
-- env bangs) whose deltas are taken by count.
captureTemplate :: BVar -> BVar -> Digest SHA256 -> FunctionIndex
                -> Term3Lifting -> EALM Iface
captureTemplate unit base h fi body = do
  st0 <- State.get
  let v0 = esNextVar st0
      a0 = esNextApply st0
      eq0 = esSumEqCount st0
      leaf0 = esLeafCount st0
      defer0 = esDeferCount st0
  bEnv <- freshB
  tEnv <- freshTau
  let frame0 = esFrame st0
  State.modify $ \st -> st { esFrame = Just fi }
  ctx <- frameContext unit (Just fi) ("env of " <> show fi) bEnv tEnv body
  recordDefer fi bEnv
  sBody <- viewNode ctx (Paths Nothing base) body
  State.modify $ \st -> st { esFrame = frame0 }
  st1 <- State.get
  let blockOf :: Map Int a -> [(Int, a)]
      blockOf = Map.toAscList . snd . Map.split (v0 - 1)
      -- leaves are [base, depth]; the base is the occurrence's and is
      -- replaced at instantiation
      stripBase = fmap (drop 1)
      template = BodyTemplate
        { btIndex = fi
        , btBase = v0
        , btSize = esNextVar st1 - v0
        , btParents = blockOf (esParents st1)
        , btClasses = blockOf (esClasses st1)
        , btTVarBinds = blockOf (esTVarBinds st1)
        , btTagParents = blockOf (esTagParents st1)
        , btTagSets = blockOf (esTagSets st1)
        , btSumEqs = take (esSumEqCount st1 - eq0) (esSumEqs st1)
        , btLeafPrefixes = fmap stripBase
            (take (esLeafCount st1 - leaf0) (esLeafPaths st1))
        , btApplies = Map.elems (snd (Map.split (a0 - 1) (esApplies st1)))
        , btDefers = take (esDeferCount st1 - defer0) (esDefers st1)
        , btEnvBang = bEnv
        , btEnvTau = tEnv
        , btResult = sBody
        , btDoors = dcDoorList ctx
        }
  State.modify $ \st ->
    st { esTemplates = Map.insert h template (esTemplates st) }
  pure $ Iface (Sigma bEnv tEnv) sBody (dcDoorList ctx)

recordDefer :: FunctionIndex -> BVar -> EALM ()
recordDefer fi b = State.modify $ \st ->
  st { esDefers = (fi, b) : esDefers st
     , esDeferCount = esDeferCount st + 1 }

-- | Serve an occurrence from the body's captured template: allocate a
-- fresh contiguous variable block, offset-copy every constraint of the
-- walk into it, and splice this occurrence's global path where the
-- capturing occurrence's was stripped. Emits exactly the constraints a
-- fresh walk would, at the cost of copying the delta instead of
-- re-running the walk.
instantiateTemplate :: BVar -> BodyTemplate -> EALM Iface
instantiateTemplate newBase t = do
  base <- State.gets esNextVar
  withinBudget (base + btSize t)
  let shift = base - btBase t
      sh i = if i >= btBase t then i + shift else i
      shB (BVar i) = BVar (sh i)
      shTau = \case
        VarT i -> VarT (sh i)
        CodeT i -> CodeT (sh i)
        CapT i -> CapT (sh i)
        PairT a b -> PairT (shSig a) (shSig b)
        DataT -> DataT
        AbortedT -> AbortedT
      shSig (Sigma b tau) = Sigma (shB b) (shTau tau)
      shIface (Iface e r ds) = Iface (shSig e) (shSig r) (fmap shB ds)
      shInfo (TagInfo c i) = TagInfo (fmap shSig c) (fmap shIface i)
      shEq (SumEq lhs rhs blame) = SumEq (fmap shB lhs) (shB rhs) blame
      shKV f (k, v) = (sh k, f v)
      splice (fi, p) = (fi, newBase : fmap shB p)
      instApply s = s
        { apFn = shTau (apFn s)
        , apEnv = shSig (apEnv s)
        , apRes = shSig (apRes s)
        , apDispatched = mempty
        }
  State.modify $ \st -> st
    { esNextVar = base + btSize t
    , esParents = Map.union
        (Map.fromAscList (fmap (shKV sh) (btParents t))) (esParents st)
    , esClasses = Map.union
        (Map.fromAscList (fmap (shKV id) (btClasses t))) (esClasses st)
    , esTVarBinds = Map.union
        (Map.fromAscList (fmap (shKV shTau) (btTVarBinds t))) (esTVarBinds st)
    , esTagParents = Map.union
        (Map.fromAscList (fmap (shKV sh) (btTagParents t))) (esTagParents st)
    , esTagSets = Map.union
        (Map.fromAscList (fmap (shKV (fmap shInfo)) (btTagSets t)))
        (esTagSets st)
    , esSumEqs = fmap shEq (btSumEqs t) <> esSumEqs st
    , esSumEqCount = esSumEqCount st + length (btSumEqs t)
    , esLeafPaths = fmap splice (btLeafPrefixes t) <> esLeafPaths st
    , esLeafCount = esLeafCount st + length (btLeafPrefixes t)
    , esApplies = Map.union
        (Map.fromAscList
          (zip [esNextApply st ..] (fmap instApply (btApplies t))))
        (esApplies st)
    , esNextApply = esNextApply st + length (btApplies t)
    , esDefers = fmap (fmap shB) (btDefers t) <> esDefers st
    , esDeferCount = esDeferCount st + length (btDefers t)
    }
  pure $ Iface (Sigma (shB (btEnvBang t)) (shTau (btEnvTau t)))
               (shSig (btResult t)) (fmap shB (btDoors t))

-- * Application dispatch

-- | Dispatch every tag that has flowed into every apply site's function
-- position, to a fixpoint: dispatching unifies the site with the tag's
-- interface, which can grow other sites' tag sets. Nothing is derived
-- here — the set of sites is fixed once the walk is done and the tags
-- are the finite DeferMap namespace plus the built-ins — so every round
-- that changes anything dispatches at least one new (site, tag) pair and
-- the loop terminates by construction. A function position that never
-- resolves (nothing flows there: a parameter no application supplies)
-- is tolerated without constraints. Data in function position is
-- rejected ('EALAppliedData'), whether or not any run reaches it.
resolveApplies :: EALM ()
resolveApplies = do
  changed <- dispatchRound
  when changed resolveApplies
  where
  dispatchRound = do
    keys <- State.gets (Map.keys . esApplies)
    foldM (\acc k -> (acc ||) <$> resolveSite k) False keys
  resolveSite k = State.gets (Map.lookup k . esApplies) >>= \case
    Nothing -> pure False
    Just site -> walkTau (apFn site) >>= \case
      VarT _ -> pure False
      CodeT i -> dispatchNew k site =<< capturesOf i
      -- a capture selection applied directly: any code its package's
      -- captures can hold may run here
      CapT i ->
        dispatchNew k site =<< codeInfosOfCaptures (apLoc site) i
      -- applying data would get stuck at runtime: rejected by type, so
      -- also in branches no run takes. Program input is data by the
      -- runtime contract, so main may not apply it either.
      DataT -> do
        let Sigma _ envT = apEnv site
        envShape <- deepShowTau 4 envT
        throwError $ EALAppliedData (apLoc site) envShape
      -- applying a value that never exists yields a value that never
      -- exists (the runtime propagates the aborted value)
      AbortedT -> do
        bottomSigma >>= unifySigma (apLoc site) (apRes site)
        pure False
      other -> do
        fnShape <- deepShowTau 4 other
        let Sigma _ envT = apEnv site
        envShape <- deepShowTau 4 envT
        throwError . EALTypeMismatch (apLoc site) $
          "applied value is " <> describeTau other <> ", not code: "
            <> fnShape <> " applied to " <> envShape
  dispatchNew k site infos = do
    let new = Map.withoutKeys infos (apDispatched site)
    if Map.null new
      then pure False
      else do
        -- mark first: dispatch can grow this very set, and the next
        -- round picks up only what is genuinely new
        adjustDispatched k (Set.union (Map.keysSet new))
        mapM_ (dispatchTag site) (Map.toList new)
        pure True
  adjustDispatched k f = State.modify $ \st -> st
    { esApplies = Map.adjust
        (\s -> s { apDispatched = f (apDispatched s) }) k (esApplies st) }

-- | The code records a capture position can hold, for a capture applied
-- as a function: the union over the package's captures' own code,
-- chasing nested selections coinductively. Two records of one tag met
-- this way are two instances flowing to one position and are unified.
codeInfosOfCaptures :: LocTag -> Int -> EALM (Map Tag TagInfo)
codeInfosOfCaptures loc = go mempty where
  go vis i = do
    r <- findTag i
    if Set.member r vis
      then pure mempty
      else do
        caps <- capturesOf r
        foldM (\acc c -> infosIn (Set.insert r vis) c >>= merge acc)
          mempty (Map.elems caps)
  infosIn vis' = \case
    TagInfo (Just (Sigma _ t)) _ -> walkTau t >>= \case
      CodeT j -> capturesOf j
      CapT j  -> go vis' j
      _       -> pure mempty
    TagInfo Nothing _ -> pure mempty
  merge acc m = do
    forM_ (Map.toList (Map.intersectionWith (,) acc m)) $ \(_t, (a, b)) ->
      unifyTagInfo loc a b
    pure (Map.unionWith mergeTagInfo acc m)

-- | Emit the constraints of applying one tag at one site.
dispatchTag :: ApplySite -> (Tag, TagInfo) -> EALM ()
dispatchTag site (tag, info) = case tag of
  TCode h -> do
    Iface envS resS _ <- case tiIface info of
      Just i  -> pure i
      Nothing -> throwError . EALInternal $
        "code tag without an interface: " <> show h
    -- the operand meets the instance's env under this tag's mode:
    -- capture selections inside it resolve to THIS tag's capture
    unifySigmaAt mempty (Just tag) (apLoc site) (apEnv site) envS
    unifySigma (apLoc site) (apRes site) resS
  TGate -> do
    -- data is level-free, so the scrutinee may sit under any boxes
    scrB <- freshB
    unifySigma loc (apEnv site) (Sigma scrB DataT)
    gfn <- plainSigma loc "gate switch function is locally unboxed"
      =<< builtinCode TGateFn
    unifySigma loc (apRes site) gfn
  TGateFn -> do
    sbE@(Sigma bE tE) <- freshSigma
    sbT@(Sigma bT tT) <- freshSigma
    -- boxes on the branch pair pass through to whichever branch is taken
    branchesB <- freshB
    unifySigma loc (apEnv site) (Sigma branchesB (PairT sbE sbT))
    -- the switch can yield either branch: both JOIN into the result (code
    -- positions union, data collapses) instead of the branches unifying
    -- with each other structurally
    rE <- freshB
    addSumEq (Blame loc "taken branch boxes = branch pair boxes + its own") [branchesB, bE] rE
    unifySigma loc (apRes site) (Sigma rE tE)
    rT <- freshB
    addSumEq (Blame loc "taken branch boxes = branch pair boxes + its own") [branchesB, bT] rT
    unifySigma loc (apRes site) (Sigma rT tT)
  where loc = apLoc site

-- | The sigma of a value that never exists; its bang is free, since no
-- box discipline applies to a value nothing ever consumes.
bottomSigma :: EALM Sigma
bottomSigma = flip Sigma AbortedT <$> freshB

-- * Constraint solving

-- | A sum equation over class roots.
data EqR = EqR
  { eqLhs   :: [Int]
  , eqRhs   :: Int
  , eqBlame :: Blame
  }

resolveEqs :: EALM [EqR]
resolveEqs = eqsList <$> snapshotEqs

-- | The equations resolved against the union-find as it is now, every
-- root in flat unboxed arrays: equation i's summands are
-- @vars[start[i] .. start[i+1])@ and its total @totals[i]@; its blame
-- stays in the equation it came from. A pass makes each 'EqR' as it
-- reaches it and drops it after: the resolved system as a list of
-- 'EqR's, and 'cycleStep''s filtered copy of it, were most of what a
-- presolve round kept alive on a big system.
data Eqs = Eqs
  { eqsStart  :: !(UArray Int Int)
  , eqsVars   :: !(UArray Int Int)
  , eqsTotals :: !(UArray Int Int)
  , eqsMade   :: [SumEq]
  }

-- a read-only resolution: no path compression, so a resolution writes
-- nothing
snapshotEqs :: EALM Eqs
snapshotEqs = do
  parents <- State.gets esParents
  sumEqs <- State.gets esSumEqs
  let root i = maybe i root (Map.lookup i parents)
      n = length sumEqs
      m = foldl' (\k s -> k + length (seLhs s)) 0 sumEqs
  pure $! runST $ do
    start <- newArray (0, n) 0 :: ST s (STUArray s Int Int)
    vars <- newArray (0, max 0 (m - 1)) 0 :: ST s (STUArray s Int Int)
    totals <- newArray (0, max 0 (n - 1)) 0 :: ST s (STUArray s Int Int)
    let go !i !k [] = writeArray start i k
        go !i !k (SumEq lhs rhs _ : rest) = do
          writeArray start i k
          writeArray totals i (root (unBVar rhs))
          k' <- foldM (\j (BVar v) -> writeArray vars j (root v) >> pure (j + 1)) k lhs
          go (i + 1) k' rest
    go 0 0 sumEqs
    Eqs <$> freeze start <*> freeze vars <*> freeze totals <*> pure sumEqs

-- | Equation i, as 'EqR': made whole, so nothing kept from it (a blame's
-- text names its summands) keeps the arrays alive.
eqAt :: Eqs -> Int -> SumEq -> EqR
eqAt (Eqs start vars totals _) i s =
  let from = start ! i
      summands j acc
        | j < from = acc
        | otherwise = let !v = vars ! j in summands (j - 1) (v : acc)
      !lhs = summands (start ! (i + 1) - 1) []
      !total = totals ! i
  in EqR lhs total (seBlame s)

eqsList :: Eqs -> [EqR]
eqsList eqs = zipWith (eqAt eqs) [0 ..] (eqsMade eqs)

-- | 'foldM' over the resolved equations, each made as it is reached.
foldEqsM :: Monad m => (a -> EqR -> m a) -> a -> Eqs -> m a
foldEqsM f z0 eqs = go z0 0 (eqsMade eqs) where
  go acc !_ []      = pure acc
  go acc i (s : ss) = f acc (eqAt eqs i s) >>= \acc' -> go acc' (i + 1) ss

-- | A strict left fold over the resolved equations.
foldEqs' :: (a -> EqR -> a) -> a -> Eqs -> a
foldEqs' f z0 eqs = go z0 0 (eqsMade eqs) where
  go !acc !_ []      = acc
  go !acc i (s : ss) = go (f acc (eqAt eqs i s)) (i + 1) ss

-- | Solve the box constraints exactly: every sum equation holds, every
-- unboxed class is zero, every boxed class meets its lower bound, and all
-- values are naturals. The system is homogeneous (sums of variables equal
-- a variable, no constants), so a rational solution scales to a natural
-- one, and feasibility over the rationals decides feasibility over the
-- naturals. Three stages, each terminating by construction:
--
--   1. 'presolve' draws every consequence that needs no arithmetic —
--      zeros propagate down and up, a total equal to a single summand
--      merges the two classes, a cycle of @summand <= total@ edges makes
--      its members equal and its other summands zero, lower bounds add up
--      the chain — and reports a boxed/unboxed clash as 'EALBoxConflict'
--      with both blames.
--   2. 'solveLinear' eliminates every variable that occurs once (a fresh
--      view or a slack), then runs an exact simplex over the residual.
--      Infeasibility names the rows the simplex could not satisfy
--      together ('EALUnsatisfiable').
--   3. The assignment is verified against every equation exactly.
--
-- The solution is a vertex minimizing the sum of the box variables over
-- the rationals, scaled to naturals; it is a small decoration, not a
-- canonical least one.
solveConstraints :: EALM (Map Int Int)
solveConstraints = do
  -- no 'presolve' here: its one caller, 'analyzeTopWith', runs this right
  -- after 'walkTop', which ends by drawing presolve to its fixpoint, and a
  -- round at a fixpoint changes nothing (it only cost a pass over every
  -- equation)
  eqs <- resolveEqs
  classes <- State.gets esClasses
  let info r = fromMaybe Unrestricted (Map.lookup r classes)
      lb = getLowerBound . info
      zero = isForcedZero . info
      live = [ EqR (filter (not . zero) lhs) rhs b
             | EqR lhs rhs b <- eqs, not (zero rhs) ]
  -- phase two of the solve minimizes total leaf depth: an edge weighs
  -- as many leaf paths as run through it, plus one so nothing is free
  leafRoots <- State.gets esLeafPaths >>= mapM (mapM findB . snd)
  let multiplicity = Map.fromListWith (+) [ (r, 1 :: Integer) | p <- leafRoots, r <- p ]
      weight r = 1 + Map.findWithDefault 0 r multiplicity
  sol <- case solveLinear lb weight live of
    Left bad -> throwError . EALUnsatisfiable $ fmap
      (\e -> derivedBlame ("[eq " <> show (eqLhs e) <> " = " <> show (eqRhs e) <> "]")
               (eqBlame e))
      bad
    Right s  -> pure s
  let roots = Set.fromList $
        Map.keys classes <> concatMap (\e -> eqRhs e : eqLhs e) eqs
      value r
        | zero r = 0
        | otherwise = fromMaybe (lb r) (Map.lookup r sol)
      vals = Map.fromSet value roots
  forM_ eqs $ \(EqR lhs rhs blame) ->
    when (sum (fmap value lhs) /= value rhs) . throwError . EALInternal $
      "solver assignment violates an equation: " <> show blame
  pure vals

-- | Draw the arithmetic-free consequences of the constraints to a
-- fixpoint. Merges and zero-forcings are finitely many; lower bounds
-- only rise once the graph is acyclic (the cycle step runs first in
-- every round), and then only along a DAG, so the loop terminates.
presolve :: EALM ()
presolve = do
  -- one resolution per round: a step that merges classes may leave a
  -- later step in the same round looking at a stale root, which only
  -- delays that consequence to the next round (the merge itself counts
  -- as a change). A round without change saw no merge, so it saw every
  -- root fresh and the fixpoint is genuine.
  eqs <- snapshotEqs
  changed <- or <$> sequence
    [zeroStep eqs, equalityStep eqs, cycleStep eqs, boundStep eqs]
  when changed presolve

derivedBlame :: String -> Blame -> Blame
derivedBlame what (BlameIn l s frame) = BlameIn l (what <> ": " <> s) frame

-- | A blame made in this frame names its body, unless it names one already
-- (an instance's blames name the body they were first made in).
inFrame :: Maybe FunctionIndex -> Blame -> Blame
inFrame frame blame@(BlameIn l s Nothing) = maybe blame (BlameIn l s . Just) frame
inFrame _ blame                           = blame

-- | The lifted bodies a failed certification's blames were made in.
errorBodies :: EALError -> Set FunctionIndex
errorBodies = \case
  EALBoxConflict need forbid -> Set.fromList (mapMaybe bodyOf [need, forbid])
  EALUnsatisfiable blames    -> Set.fromList (mapMaybe bodyOf blames)
  _noBlames                  -> mempty
  where bodyOf (BlameIn _ _ frame) = frame

-- | Zeros propagate: an unboxed total has unboxed summands; a total whose
-- summands are all unboxed (none, in particular) is unboxed.
zeroStep :: Eqs -> EALM Bool
zeroStep = foldEqsM step False where
  step acc (EqR lhs rhs blame) = do
    rhsZero <- isForcedZero <$> classInfo rhs
    lhsZero <- mapM (fmap isForcedZero . classInfo) lhs
    let eqNote = " [eq " <> show lhs <> " = " <> show rhs <> "]"
    c1 <- if rhsZero
      then foldM (\a l -> (a ||) <$> constrainB (BVar l)
                   (ForcedZero (derivedBlame ("summand of an unboxed total" <> eqNote) blame)))
             False lhs
      else pure False
    c2 <- if and lhsZero
      then constrainB (BVar rhs)
             (ForcedZero (derivedBlame ("all summands unboxed" <> eqNote) blame))
      else pure False
    pure (acc || c1 || c2)

-- | A total with exactly one boxable summand equals it: merge the classes.
equalityStep :: Eqs -> EALM Bool
equalityStep = foldEqsM step False where
  step acc (EqR lhs rhs _) = do
    rhs' <- findB (BVar rhs)
    lhs' <- mapM (findB . BVar) lhs
    boxable <- filterM (fmap (not . isForcedZero) . classInfo) lhs'
    case boxable of
      [l] | l /= rhs' -> unionB (BVar l) (BVar rhs') >> pure True
      _notLone        -> pure acc

-- | On the graph with an edge from every summand to its total (summand
-- <= total), the members of a cycle are all equal. Merge them, and in
-- every equation whose total is on a cycle: with one summand on the same
-- cycle the other summands are zero; with two or more the total itself
-- is zero.
cycleStep :: Eqs -> EALM Bool
cycleStep eqs = do
  classes <- State.gets esClasses
  let zero r = maybe False isForcedZero (Map.lookup r classes)
      -- the live part of each equation, made as a pass reaches it
      liveOf (EqR lhs rhs b)
        | zero rhs = Nothing
        | otherwise = Just (EqR (filter (not . zero) lhs) rhs b)
      forLive :: Monad m => (a -> EqR -> m a) -> a -> m a
      forLive f z = foldEqsM (\a e -> maybe (pure a) (f a) (liveOf e)) z eqs
      cyclic = cyclicComponents forLive
      sccOf = IntMap.fromList [ (m, i) | (i, ms) <- zip [0 :: Int ..] cyclic, m <- ms ]
      -- what a cycle's blame names: its members, and the equations
      -- touching it, gathered in one pass over the equations. Read only
      -- when an error is rendered, but made here, so a blame neither
      -- searches every equation nor holds on to them all
      membersOf = IntMap.fromList (zip [0 ..] cyclic)
      touchingOf = IntMap.map reverse $ foldEqs'
        (\m e0 -> case liveOf e0 of
           Nothing -> m
           Just e -> foldl'
             (\m' i -> IntMap.insertWith (<>) i
                 [(eqLhs e, eqRhs e, take 24 (let Blame _ s = eqBlame e in s))] m')
             m
             (IntSet.toList . IntSet.fromList $
                mapMaybe (`IntMap.lookup` sccOf) (eqRhs e : eqLhs e)))
        IntMap.empty eqs
      cycleNoteOf i = " [cycle " <> show (IntMap.findWithDefault [] i membersOf)
        <> " through " <> show (IntMap.findWithDefault [] i touchingOf) <> "]"
  c1 <- foldM (\acc ms -> case ms of
                  (m : rest) -> foldM (\a m' -> (a ||) <$> unionBChanged m m') acc rest
                  [] -> pure acc)
          False cyclic
  -- built now, not when a blame is read: unbuilt, it would keep this
  -- round's equations alive in every blame made from them
  unless (null cyclic) $ touchingOf `seq` pure ()
  c2 <- forLive (\acc (EqR lhs rhs blame) -> case IntMap.lookup rhs sccOf of
          Nothing -> pure acc
          Just i ->
            let (members, others) = partition (\l -> IntMap.lookup l sccOf == Just i) lhs
                cycleNote = cycleNoteOf i
            in case members of
              [] -> pure acc
              [_] -> foldM (\a l -> (a ||) <$> constrainB (BVar l)
                             (ForcedZero (derivedBlame
                               ("summand beside one equal to the total" <> cycleNote) blame)))
                       acc others
              _twoOrMore -> (acc ||) <$> constrainB (BVar rhs)
                (ForcedZero (derivedBlame
                  ("total equal to two of its own summands" <> cycleNote) blame)))
          False
  pure (c1 || c2)
  where
    unionBChanged a b = do
      ra <- findB (BVar a)
      rb <- findB (BVar b)
      if ra == rb then pure False else unionB (BVar a) (BVar b) >> pure True

-- | The cycles of the graph with an edge from every summand to its total:
-- the components 'stronglyConnComp' reports as 'CyclicSCC' when given
-- every node in ascending order, each with its totals in reverse order of
-- occurrence. Same components, in the same order, members in the same
-- order (so the merges 'cycleStep' makes pick the same roots), but built
-- over unboxed arrays: the boxed graph, its transpose and its key table
-- were the largest thing alive while certifying a big system, and a
-- presolve round builds them anew.
--
-- 'scc' is a depth-first forest of the graph, rooted in the reverse
-- postorder of a depth-first forest of the transpose; each tree, read in
-- preorder, is a component. A component of one node is a cycle only
-- through an edge to itself.
--
-- The equations come as a fold (see 'Eqs'), each pass making them anew.
cyclicComponents :: (forall m a. Monad m => (a -> EqR -> m a) -> a -> m a)
                 -> [[Int]]
cyclicComponents forLive
  | n == 0 = []
  | otherwise = fmap (fmap (nodeAt !)) (runST cycles)
  where
    nodeSet = runST $ forLive
      (\s e -> pure $! foldl' (flip IntSet.insert) (IntSet.insert (eqRhs e) s) (eqLhs e))
      IntSet.empty
    n = IntSet.size nodeSet
    -- vertex v is the v-th smallest node, as in 'graphFromEdges'
    nodeAt :: UArray Int Int
    nodeAt = listArray (0, n - 1) (IntSet.toAscList nodeSet)
    vertexOf k = go 0 (n - 1) where
      go lo hi
        | lo > hi = error "cyclicComponents: a node outside the system"
        | otherwise =
            let mid = (lo + hi) `div` 2
            in case compare (nodeAt ! mid) k of
                 EQ -> mid
                 LT -> go (mid + 1) hi
                 GT -> go lo (mid - 1)
    -- a vertex's edges are the slice [off ! v, off ! (v + 1)) of tgt
    (gOff, gTgt) = adjacency $ \f -> forLive (\() e ->
      let w = vertexOf (eqRhs e) in forM_ (eqLhs e) $ \l -> f (vertexOf l) w) ()
    -- the transpose as 'transposeG' builds it, from g's edges in order
    (tOff, tTgt) = adjacency $ \f -> forM_ [0 .. n - 1] $ \v ->
      forM_ [gOff ! v .. gOff ! (v + 1) - 1] $ \i -> f (gTgt ! i) v
    -- the edges given, each source's targets in reverse order, as
    -- 'accumArray' (flip (:)) leaves them
    adjacency :: (forall s. (Int -> Int -> ST s ()) -> ST s ())
              -> (UArray Int Int, UArray Int Int)
    adjacency edges = runST $ do
      deg <- newArray (0, n) 0 :: ST s (STUArray s Int Int)
      edges $ \v _ -> readArray deg v >>= writeArray deg v . (+ 1)
      off <- newArray (0, n) 0 :: ST s (STUArray s Int Int)
      end <- newArray (0, n) 0 :: ST s (STUArray s Int Int)
      let sums v acc = do
            writeArray off v acc
            unless (v == n) $ do
              d <- readArray deg v
              writeArray end v (acc + d)
              sums (v + 1) (acc + d)
      sums 0 0
      m <- readArray off n
      tgt <- newArray (0, max 0 (m - 1)) 0 :: ST s (STUArray s Int Int)
      edges $ \v w -> do
        i <- subtract 1 <$> readArray end v
        writeArray end v i
        writeArray tgt i w
      (,) <$> freeze off <*> freeze tgt
    cycles :: forall s. ST s [[Int]]
    cycles = do
      seen <- newArray (0, n - 1) False :: ST s (STUArray s Int Bool)
      stackV <- newArray (0, n - 1) 0 :: ST s (STUArray s Int Int)
      stackI <- newArray (0, n - 1) 0 :: ST s (STUArray s Int Int)
      post <- newArray (0, n - 1) 0 :: ST s (STUArray s Int Int)
      postN <- newSTRef (0 :: Int)
      -- depth first from r, children in adjacency order, as 'dfs':
      -- @pre@ on reaching a vertex, @leave@ on finishing it
      let walk :: UArray Int Int -> UArray Int Int -> (Int -> ST s ())
               -> (Int -> ST s ()) -> Int -> ST s ()
          walk off tgt pre leave r = do
            writeArray seen r True
            pre r
            writeArray stackV 0 r
            writeArray stackI 0 (off ! r)
            let loop sp = unless (sp < 0) $ do
                  v <- readArray stackV sp
                  i <- readArray stackI sp
                  if i < off ! (v + 1)
                    then do
                      writeArray stackI sp (i + 1)
                      let w = tgt ! i
                      s <- readArray seen w
                      if s then loop sp else do
                        writeArray seen w True
                        pre w
                        writeArray stackV (sp + 1) w
                        writeArray stackI (sp + 1) (off ! w)
                        loop (sp + 1)
                    else leave v >> loop (sp - 1)
            loop 0
      forM_ [0 .. n - 1] $ \r -> do
        s <- readArray seen r
        unless s $ walk tOff tTgt (const (pure ())) (\v -> do
          k <- readSTRef postN
          writeArray post k v
          modifySTRef' postN (+ 1)) r
      forM_ [0 .. n - 1] $ \v -> writeArray seen v False
      found <- newSTRef []
      forM_ [n - 1, n - 2 .. 0] $ \k -> do
        r <- readArray post k
        s <- readArray seen r
        unless s $ do
          members <- newSTRef []
          walk gOff gTgt (\v -> modifySTRef' members (v :)) (const (pure ())) r
          ms <- reverse <$> readSTRef members
          let selfEdge = r `elem` [ gTgt ! i | i <- [gOff ! r .. gOff ! (r + 1) - 1] ]
          case ms of
            [_] | not selfEdge -> pure ()
            _cycle             -> modifySTRef' found (ms :)
      reverse <$> readSTRef found

-- | Lower bounds add up: a total is at least the sum of its summands'
-- lower bounds.
boundStep :: Eqs -> EALM Bool
boundStep = foldEqsM step False where
  step acc (EqR lhs rhs blame) = do
    s <- sum <$> mapM (fmap getLowerBound . classInfo) lhs
    if s > 0
      then (acc ||) <$> constrainB (BVar rhs)
             (ForcedLevel s (derivedBlame ("sum of summand lower bounds [eq " <> show lhs <> " = " <> show rhs <> "]") blame))
      else pure acc

-- ** Exact linear solving

-- | A linear row over the substituted variables @y_r = x_r - lb r@:
-- @sum coef*y (= | <=) const@, with the equations it was derived from.
--
-- Strict but for 'rowFrom' (read only to blame): a substituted row made
-- lazily kept every row it was made from alive until something read it.
data Row = Row
  { rowCoefs :: !(IntMap Rational)
  , rowConst :: !Rational
  , rowIsEq  :: !Bool
  , rowFrom  :: [EqR]
  }

-- | A variable eliminated from the system: @y_v = max 0 ((const - sum
-- coefs*y) / k)@, where the max only matters for a variable whose row
-- was already an inequality.
data Elim = Elim
  { elVar   :: !Int
  , elCoefs :: !(IntMap Rational)
  , elConst :: !Rational
  , elK     :: !Rational
  }

-- | Solve the live equations over naturals with the given lower bounds.
-- Returns the value of every variable mentioned, or the equations of an
-- inconsistent subsystem.
solveLinear :: (Int -> Int) -> (Int -> Integer) -> [EqR] -> Either [EqR] (Map Int Int)
solveLinear lb weight eqs = do
  let rows0 = IntMap.fromList (zip [0 ..] (fmap toRow eqs))
      (rows1, elims) = eliminate (const True) rows0
      (trivial, residual0) = IntMap.partition (IntMap.null . rowCoefs) rows1
      -- an inequality every nonnegative assignment satisfies (nonpositive
      -- coefficients, nonnegative constant) says nothing
      residual = IntMap.filter (not . vacuous) residual0
      violated = concat [ rowFrom r | r <- IntMap.elems trivial, not (trivialOk r) ]
  unless (null violated) $ Left violated
  -- the residual splits into connected components; one that the all-zero
  -- assignment satisfies needs no simplex (zero is also optimal, every
  -- weight being positive), and the rest are solved separately
  ys <- IntMap.unions <$> mapM (simplexSolve weight)
    [ comp | comp <- components residual, not (all zeroSatisfies (IntMap.elems comp)) ]
  -- elims holds the last elimination first; it depends only on
  -- variables still in the residual, so substitute in that order
  let ysAll = foldl (flip backSubstitute) ys elims
      vars = Set.toList . Set.fromList $ concatMap (\e -> eqRhs e : eqLhs e) eqs
      xs = [ (v, fromIntegral (lb v) + IntMap.findWithDefault 0 v ysAll) | v <- vars ]
      scale = foldr (lcm . denominator . snd) 1 xs :: Integer
  pure $ Map.fromList
    [ (v, fromInteger (numerator (x * fromInteger scale))) | (v, x) <- xs ]
  where
    toRow e@(EqR lhs rhs _) = Row
      { rowCoefs = IntMap.filter (/= 0) $ IntMap.fromListWith (+)
          ([ (l, 1) | l <- lhs ] <> [ (rhs, -1) ])
      , rowConst = fromIntegral (lb rhs) - sum (fmap (fromIntegral . lb) lhs)
      , rowIsEq = True
      , rowFrom = [e]
      }
    trivialOk r
      | rowIsEq r = rowConst r == 0
      | otherwise = rowConst r >= 0
    zeroSatisfies = trivialOk
    vacuous r = not (rowIsEq r) && rowConst r >= 0 && all (<= 0) (IntMap.elems (rowCoefs r))
    backSubstitute (Elim v coefs c k) ys =
      let s = sum [ a * IntMap.findWithDefault 0 u ys | (u, a) <- IntMap.toList coefs ]
      in IntMap.insert v (max 0 ((c - s) / k)) ys

-- | Sparse Gaussian elimination that keeps nonnegativity: every variable
-- occurring in some equality is solved for from one of them (the
-- shortest), substituted into every other row it occurs in, and the
-- solving row becomes the inequality @y_v >= 0@ over the rest. Variables
-- with the fewest occurrences go first to limit fill-in. Afterwards no
-- equality has a variable left, so the residual is a system of
-- inequalities over the free variables only. Each step removes one
-- variable from the system, so this terminates.
eliminate :: (Int -> Bool) -> IntMap Row -> (IntMap Row, [Elim])
eliminate eligible rows0 = passes rows0 (occurrences rows0) [] where
  occurrences rows = IntMap.fromListWith IntSet.union
    [ (v, IntSet.singleton i) | (i, r) <- IntMap.toList rows
    , v <- IntMap.keys (rowCoefs r) ]
  passes rows occ elims =
    let candidates = sortOn snd
          [ (v, IntSet.size is) | (v, is) <- IntMap.toList occ, eligible v
          , any (\i -> maybe False rowIsEq (IntMap.lookup i rows)) (IntSet.toList is) ]
    in if null candidates
      then (rows, elims)
      else let (rows', occ', elims') = foldl' step (rows, occ, elims) (fmap fst candidates)
           in passes rows' occ' elims'
  step (rows, occ, elims) v =
    let is = IntSet.toList (IntMap.findWithDefault IntSet.empty v occ)
        eqRows = [ (i, r) | i <- is, Just r <- [IntMap.lookup i rows], rowIsEq r
                 , IntMap.member v (rowCoefs r) ]
    in case sortOn (IntMap.size . rowCoefs . snd) eqRows of
      [] -> (rows, occ, elims)
      ((i, r) : _) ->
        let k = rowCoefs r IntMap.! v
            rest = IntMap.delete v (rowCoefs r)
            c = rowConst r
            pivotRow = if k > 0
              then r { rowCoefs = rest, rowIsEq = False }
              else r { rowCoefs = IntMap.map negate rest, rowConst = negate c
                     , rowIsEq = False }
            substitute (rs, oc) j = case IntMap.lookup j rs of
              Just rj | Just a <- IntMap.lookup v (rowCoefs rj) ->
                let f = a / k
                    coefs' = IntMap.filter (/= 0) $ IntMap.unionWith (+)
                      (IntMap.delete v (rowCoefs rj)) (IntMap.map (negate . (f *)) rest)
                    -- the derivations, taken out of their rows first: an
                    -- unread append of the rows' fields would keep both
                    -- rows, coefficients and all, alive
                    !fromJ = rowFrom rj
                    !fromR = rowFrom r
                    rj' = rj { rowCoefs = coefs', rowConst = rowConst rj - f * c
                             , rowFrom = fromJ <> fromR }
                    gone = IntMap.keys (IntMap.difference (rowCoefs rj) coefs')
                    new = IntMap.keys (IntMap.difference coefs' (rowCoefs rj))
                    !oc' = foldr (IntMap.insertWith IntSet.union `flip` IntSet.singleton j)
                            (foldr (IntMap.adjust (IntSet.delete j)) oc gone) new
                    !rs' = IntMap.insert j rj' rs
                in (rs', oc')
              _unchanged -> (rs, oc)
            (rows1, occ1) = foldl' substitute (rows, occ) (filter (/= i) is)
            !rows2 = IntMap.insert i pivotRow rows1
            !occ2 = IntMap.delete v occ1
        in (rows2, occ2, Elim v rest c k : elims)

-- | Values of the residual system's variables from a two-phase exact
-- simplex: phase one finds a feasible vertex or names the rows that
-- cannot hold together, phase two minimizes the weighted sum of the
-- variables.
simplexSolve :: (Int -> Integer) -> IntMap Row -> Either [EqR] (IntMap Rational)
simplexSolve weight rows
  | IntMap.null rows = Right IntMap.empty
  | not (any rowIsEq (IntMap.elems rows)) = dualSolve weight rows
  | otherwise =
      let vars = IntSet.toList . IntSet.unions $ fmap (IntMap.keysSet . rowCoefs) (IntMap.elems rows)
          nVars = length vars
          colOf = IntMap.fromList (zip vars [0 ..])
          varOf = IntMap.fromList (zip [0 ..] vars)
          rowList = zip [0 ..] (IntMap.elems rows)
          rowByIndex = IntMap.fromList rowList
          nRows = length rowList
          slackBase = nVars
          artBase = nVars + nRows
          -- row i: coefs over var columns (+ slack column for an
          -- inequality), rhs made nonnegative. An inequality with a
          -- nonnegative constant starts from its slack; only the other
          -- rows get an artificial column artBase+i, so phase one is as
          -- small as the lower bounds make it
          build (i, r) =
            let base = IntMap.fromList [ (colOf IntMap.! v, a) | (v, a) <- IntMap.toList (rowCoefs r) ]
                withSlack = if rowIsEq r then base else IntMap.insert (slackBase + i) 1 base
                (coefs, b) = if rowConst r >= 0
                  then (withSlack, rowConst r)
                  else (IntMap.map negate withSlack, negate (rowConst r))
                slackStarts = not (rowIsEq r) && rowConst r >= 0
            in if slackStarts
              then (i, ((coefs, b), slackBase + i))
              else (i, ((IntMap.insert (artBase + i) 1 coefs, b), artBase + i))
          built = fmap build rowList
          tRows = IntMap.fromList [ (i, rb) | (i, (rb, _)) <- built ]
          basis0 = IntMap.fromList [ (i, c) | (i, (_, c)) <- built ]
          artRowsInit = [ i | (i, (_, c)) <- built, c >= artBase ]
          obj1 = IntMap.filter (/= 0) . IntMap.unionsWith (+) $
            [ IntMap.map negate (IntMap.filterWithKey (\c _ -> c < artBase) coefs)
            | i <- artRowsInit, let (coefs, _) = tRows IntMap.! i ]
          phase1 = if null artRowsInit
            then mkTab tRows basis0 IntMap.empty
            else runSimplex (mkTab tRows basis0 obj1)
          blamed = concat
            [ rowFrom (rowByIndex IntMap.! i)
            | (i, (_, b)) <- IntMap.toList (tbRows phase1)
            , tbBasis phase1 IntMap.! i >= artBase, b > 0 ]
      in if not (null blamed)
        then Left blamed
        else
          let cleaned = dropArtificials artBase phase1
              cost c = if c < slackBase then fromInteger (weight (varOf IntMap.! c)) else 0 :: Rational
              obj2 = IntMap.filter (/= 0) . IntMap.unionsWith (+) $
                IntMap.fromList [ (c, cost c) | c <- [0 .. artBase - 1] ]
                  : [ IntMap.map (negate . (cost (tbBasis cleaned IntMap.! i) *)) coefs
                    | (i, (coefs, _)) <- IntMap.toList (tbRows cleaned)
                    , cost (tbBasis cleaned IntMap.! i) /= 0 ]
              obj2' = foldr IntMap.delete obj2 (IntMap.elems (tbBasis cleaned))
              phase2 = runSimplex cleaned { tbObj = obj2' }
              values = IntMap.fromList
                [ (varOf IntMap.! c, b)
                | (i, (_, b)) <- IntMap.toList (tbRows phase2)
                , let c = tbBasis phase2 IntMap.! i, c < slackBase ]
          in Right values

data Tab = Tab
  { tbRows  :: IntMap (IntMap Rational, Rational) -- ^ row: coefficients by column, rhs
  , tbBasis :: IntMap Int                         -- ^ row: its basic column
  , tbObj   :: IntMap Rational                    -- ^ reduced costs of nonbasic columns
  , tbCols  :: IntMap IntSet                      -- ^ column: the rows with a nonzero
                                                  --   entry in it (the sparse column
                                                  --   index a pivot walks)
  , tbNeg   :: IntSet                             -- ^ rows whose rhs is negative
  }

-- | A tableau with its indices built from the rows.
mkTab :: IntMap (IntMap Rational, Rational) -> IntMap Int -> IntMap Rational -> Tab
mkTab rows basis obj = Tab rows basis obj cols neg where
  cols = IntMap.fromListWith IntSet.union
    [ (c, IntSet.singleton i) | (i, (row, _)) <- IntMap.toList rows, c <- IntMap.keys row ]
  neg = IntMap.keysSet (IntMap.filter ((< 0) . snd) rows)

-- | Remove a row, keeping the indices consistent.
deleteRow :: Int -> Tab -> Tab
deleteRow i tab = case IntMap.lookup i (tbRows tab) of
  Nothing -> tab
  Just (row, _) -> tab
    { tbRows = IntMap.delete i (tbRows tab)
    , tbBasis = IntMap.delete i (tbBasis tab)
    , tbCols = foldr (IntMap.adjust (IntSet.delete i)) (tbCols tab) (IntMap.keys row)
    , tbNeg = IntSet.delete i (tbNeg tab)
    }

-- | Pivot row @r@ on column @c@. Only the rows with a nonzero entry in
-- column @c@ change, and the column index says which those are, so a
-- pivot costs the column's density times the pivot row's length rather
-- than a pass over the whole tableau.
pivot :: Int -> Int -> Tab -> Tab
pivot r c (Tab rows basis obj cols neg) =
  let (prow, pb) = rows IntMap.! r
      p = prow IntMap.! c
      prow' = IntMap.map (/ p) prow
      pb' = pb / p
      -- row - a*prow', dropping what cancels; rows hold no zeros, so
      -- only the overlap can cancel
      combine a row = IntMap.mergeWithKey
        (\_ x y -> let z = subMul x a y in if z == 0 then Nothing else Just z)
        id (IntMap.map (negate . (a *))) row prow'
      -- the column index is a superset: an entry that cancelled to zero,
      -- or a row since deleted, stays listed and is skipped here, which is
      -- cheaper than keeping the index exact
      affected = IntSet.filter
        (\j -> j /= r && maybe False (IntMap.member c . fst) (IntMap.lookup j rows))
        (IntMap.findWithDefault IntSet.empty c cols)
      step (rs, ng) j =
        let (row, b) = rs IntMap.! j
            a = row IntMap.! c
            row' = combine a row
            b' = subMul b a pb'
            ng' = if b' < 0 then IntSet.insert j ng else IntSet.delete j ng
        in (IntMap.insert j (row', b') rs, ng')
      (rows1, neg1) = IntSet.foldl' step (rows, neg) affected
      -- every affected row now has an entry in each column of the pivot
      -- row (but where it cancelled), so those columns take the affected
      -- rows as a set; column c is nonzero in row r alone
      cols' = IntMap.insert c (IntSet.singleton r) $ IntMap.unionWith IntSet.union cols
        (IntMap.fromSet (const affected) (IntSet.delete c (IntMap.keysSet prow')))
      rows' = IntMap.insert r (prow', pb') rows1
      neg' = if pb' < 0 then IntSet.insert r neg1 else IntSet.delete r neg1
      obj' = maybe obj (`combine` obj) (IntMap.lookup c obj)
  in Tab rows' (IntMap.insert r c basis) obj' cols' neg'

-- | @x - a*y@, on the integers when all three are (nearly always: the
-- coefficients stay small integers), which skips 'Rational''s gcds.
subMul :: Rational -> Rational -> Rational -> Rational
subMul x a y
  | denominator x == 1 && denominator a == 1 && denominator y == 1 =
      fromInteger (numerator x - numerator a * numerator y)
  | otherwise = x - a * y

-- | Minimize. Pricing is Dantzig.s (the most negative reduced cost
-- enters) while pivots are non-degenerate, and Bland.s (the
-- lowest-numbered improving column enters, the minimum-ratio row with the
-- lowest-numbered basic column leaves) after a degenerate pivot. Every
-- non-degenerate pivot lowers an objective bounded below over finitely
-- many vertices, and a run of degenerate pivots under Bland.s rule cannot
-- cycle, so this terminates.
runSimplex :: Tab -> Tab
runSimplex = go False where
  go bland tab = case entering of
    Nothing -> tab
    Just c -> case leaving c of
      Nothing              -> tab -- unbounded: impossible for a nonnegative objective
      Just (r, degenerate) -> go degenerate (pivot r c tab)
    where
      improving = filter ((< 0) . snd) (IntMap.toAscList (tbObj tab))
      entering = case improving of
        []                  -> Nothing
        (first : _) | bland -> Just (fst first)
        _                   -> Just (fst (minimumBy (comparing snd) improving))
      leaving c =
        let candidates = [ (b / a, tbBasis tab IntMap.! i, i)
                         | i <- IntSet.toList (IntMap.findWithDefault IntSet.empty c (tbCols tab))
                         , Just (row, b) <- [IntMap.lookup i (tbRows tab)]
                         , Just a <- [IntMap.lookup c row], a > 0 ]
        in case candidates of
          [] -> Nothing
          _  -> let (ratio, _, i) = minimum candidates in Just (i, ratio == 0)

-- | After phase one, pivot every artificial column out of the basis (its
-- value is zero, so any nonzero entry of a real column will do) or drop
-- the row if it has none (it was redundant), then forget the artificial
-- columns.
dropArtificials :: Int -> Tab -> Tab
dropArtificials artBase tab0 =
  let tab1 = foldr step tab0 (IntMap.toList (tbBasis tab0))
      step (i, c) tab
        | c < artBase = tab
        | otherwise = case IntMap.lookup i (tbRows tab) of
            Nothing -> tab
            Just (row, _) ->
              case [ j | (j, a) <- IntMap.toAscList row, j < artBase, a /= 0 ] of
                (j : _) -> pivot i j tab
                []      -> deleteRow i tab
      strip = IntMap.filterWithKey (\c _ -> c < artBase)
  in mkTab (IntMap.map (first strip) (tbRows tab1)) (tbBasis tab1)
       (strip (tbObj tab1))

-- * Entry points

-- | Shared driver: constrain one top-level term (the main program, or one
-- lifted body treated as a program over its own env), dispatch its
-- applications, solve, and verify.
analyzeTop :: String -> Term3Lifting -> EALM (BVar, Tau, Sigma, Map Int Int)
analyzeTop = analyzeTopWith False

-- | 'analyzeTop', optionally also certifying one application of the
-- program's value to its (data) input — the main pass runs with this on.
analyzeTopWith :: Bool -> String -> Term3Lifting
               -> EALM (BVar, Tau, Sigma, Map Int Int)
analyzeTopWith applyToInput what term = do
  (bEnv, tEnv, sRes) <- walkTop applyToInput what term
  vals <- solveConstraints
  pure (bEnv, tEnv, sRes, vals)

-- | The structural part of 'analyzeTopWith': walk, dispatch, and presolve
-- (which is where type cycles and boxed/unboxed clashes surface, with
-- blame), without the solve.
walkTop :: Bool -> String -> Term3Lifting -> EALM (BVar, Tau, Sigma)
walkTop applyToInput what term = do
  unit <- freshB
  void . constrainB unit . ForcedLevel 1 $
    Blame (GeneratedLoc "EAL unit" Nothing) "the unit box count"
  bEnv <- freshB
  tEnv <- freshTau
  ctx <- frameContext unit Nothing what bEnv tEnv term
  rootBase <- forcedZeroB $
    Blame (GeneratedLoc "EAL root" Nothing) "the program's root sits at depth zero"
  sRes <- viewNode ctx (Paths Nothing rootBase) term
  resolveApplies
  when applyToInput $ virtualMainApply sRes >> resolveApplies
  presolve
  pure (bEnv, tEnv, sRes)

-- | The runtime applies the whole program to its input every iteration,
-- so the certificate must cover main's body running against data — a
-- divergence sitting under main's outermost lambda is invisible in the
-- program-as-value alone (its body is derived nowhere, and the
-- standalone body pass cannot see the captures that feed it). This is
-- the moral successor of the old checker's main-against-@Zero -> Zero@
-- comparison. One application level matches the run loop's contract
-- exactly: an iteration's result must be a data pair, never a closure
-- that gets applied further.
--
-- Registered against the RESOLVED shape of the program's value, after
-- the first dispatch fixpoint: a closure package applies its code to
-- @(input, captures)@ (the compiled convention: a body's argument is
-- @Left Env@, its captures @Right Env@), bare code applies to the input
-- alone, and anything else — data, or a shape nothing constrains — has
-- no derivable body to cover (and no apply site: a data main is the
-- compile gate's to reject, 'certifyMain').
virtualMainApply :: Sigma -> EALM ()
virtualMainApply (Sigma _ tRes) = walkTau tRes >>= \case
  PairT (Sigma _ tCode) sCap -> walkTau tCode >>= \case
    tc | appliable tc -> do
      inputS <- inputSigma
      envB <- freshB
      register tc (Sigma envB (PairT inputS sCap))
    _notCode -> pure ()
  tc | appliable tc -> register tc =<< inputSigma
  _notAppliable -> pure ()
  where
    vAnno = GeneratedLoc "virtual application of main to input" Nothing
    appliable = \case
      CodeT _ -> True
      CapT _  -> True
      _other  -> False
    inputSigma = flip Sigma DataT <$> freshB
    register fnT env = do
      so <- freshSigma
      State.modify $ \st -> st
        { esApplies = Map.insert (esNextApply st)
            (ApplySite fnT env so vAnno mempty)
            (esApplies st)
        , esNextApply = esNextApply st + 1 }

leafDepths :: Map Int Int -> EALM [Int]
leafDepths vals = State.gets esLeafPaths >>= mapM (depth . snd) where
  value r = fromMaybe 0 $ Map.lookup r vals
  depth vs = sum . fmap value <$> mapM findB vs

-- | The deepest leaf of each body, relative to its instances' bases: the
-- max box depth inside the body as the global pass solved it.
bodyLeafDepths :: Map Int Int -> EALM (Map FunctionIndex Int)
bodyLeafDepths vals = do
  leaves <- State.gets esLeafPaths
  depths <- forM [ (fi, d) | (Just fi, [_, d]) <- leaves ] $ \(fi, d) ->
    (,) fi . (\r -> fromMaybe 0 (Map.lookup r vals)) <$> findB d
  pure (Map.fromListWith max depths)

-- * Lifted inference

-- | Direct DeferRef dependencies of a lifted term.
refsOf :: Term3Lifting -> Set (Digest SHA256)
refsOf (_ :< t) = case t of
  Term3LDeferRef h -> Set.singleton h
  x                -> foldMap refsOf x

-- | Does this term, or any body it references, still contain an unsized
-- recursion oracle? (The map is a DAG, so the walk terminates.)
unsizedIn :: Map (Digest SHA256) (FunctionIndex, Term3Lifting)
          -> Term3Lifting -> Bool
unsizedIn bodies = go where
  go (_ :< t) = case t of
    Term3LUnsized _  -> True
    Term3LDeferRef h -> maybe False (go . snd) (Map.lookup h bodies)
    x                -> any go x

-- | The syntactic half of a body's guidance: usage and speculatability
-- need no derivation. Bangs, levels and the capture layout are the
-- global pass's to fill.
syntacticGuidance :: Map (Digest SHA256) (FunctionIndex, Term3Lifting)
                  -> FunctionIndex -> Term3Lifting -> CodeGuidance
syntacticGuidance bodies fi body = CodeGuidance
  { cgIndex = fi
  , cgUsage = fmap fst (envUsageL body)
  , cgEnvBang = 0
  , cgMaxLevel = 0
  , cgSpeculatable = not (unsizedIn bodies body)
  , cgCaptureLayout = Nothing
  }

-- | Infer one lifted body standalone, dispatching the code it applies from
-- the DeferMap, and package the result as guidance. This localizes a
-- failure of main to the bodies that fail on their own: structure only
-- (walk, dispatch, presolve), since the standalone system is never
-- solved and its levels are never reported.
summarizeBody :: VariableBudget -> Bool
              -> Map (Digest SHA256) (FunctionIndex, Term3Lifting)
              -> FunctionIndex -> Term3Lifting
              -> Either EALError CodeGuidance
summarizeBody budget uniform bodies fi body =
  State.evalState (runExceptT go)
    (initEALState { esBodies = bodies, esUniformChains = uniform
                  , esBudget = budget }) where
    go = do
      _ <- walkTop False ("env of lifted body " <> show fi) body
      pure (syntacticGuidance bodies fi body)

-- | Ground every package class into capture shapes, merged per hash over
-- all the construction sites this run saw.
groundCaptureShapes :: EALM (Map (Digest SHA256) CapShape)
groundCaptureShapes = do
  classes <- State.gets (Map.elems . esTagSets)
  fmap (Map.fromListWith meetShape . concat . concat) .
    forM classes $ \m ->
      forM (Map.toList m) $ \case
        (TCode h, TagInfo (Just sig) _) -> do
          s <- shapeOfSigma sig
          pure [(h, s)]
        _bare -> pure []

-- | The resolved shape of a value, as 'CapShape' grades it: data, bare
-- code, known pair structure, or unknown.
shapeOfSigma :: Sigma -> EALM CapShape
shapeOfSigma (Sigma _ t) = walkTau t >>= \case
  DataT     -> pure CapData
  PairT a b -> CapPair <$> shapeOfSigma a <*> shapeOfSigma b
  CodeT _   -> pure CapCode
  _other    -> pure CapOther

-- | Infer EAL annotations over a lifted program. Main is analyzed
-- globally first: every DeferRef occurrence instantiates its body there,
-- so a certified main has certified every body's instances in the
-- program, and bodies the program carries but never applies are covered
-- too — the certificate covers all the code the program contains. A
-- body's standalone constraints are a subset of its instance's (the
-- standalone frame assumes nothing about the env, and every derivation
-- step only adds constraints), so when main certifies no body can fail
-- on its own and the per-body guidance is read off the global pass with
-- no further derivation. Only when main fails does each unique body get
-- a standalone verdict, to localize the failure (which bodies fail on
-- their own, and why) and to blame main's own failure on a failing
-- dependency.
inferEALLifted :: DeferMap -> Term3Lifting -> EALLiftedResult
inferEALLifted = inferEALLiftedWith defaultVariableBudget False

-- | 'inferEALLifted' under a variable budget ('withinBudget') for each
-- reading, optionally typing sized recursion chains uniformly
-- ('esUniformChains').
inferEALLiftedWith :: VariableBudget -> Bool -> DeferMap -> Term3Lifting
                   -> EALLiftedResult
inferEALLiftedWith budget uniform (DeferMap dm) mainTerm = case runMain dm mainTerm of
  Right (r, layouts, bodyLevels) -> certified r layouts bodyLevels
  -- the let-polymorphic reading (see 'specializeLets'): narrow first, as
  -- it keeps the system near its unspecialized size, then shallow, and
  -- deep only where shallow fails
  Left mainError -> case narrowed (located dm mainTerm mainError) <|> specialized False <|> specialized True of
    Just (r, layouts, bodyLevels, originS) ->
      certified r (originLayouts originS layouts) bodyLevels
    Nothing ->
      EALLiftedResult bodyResults (withDeps mainTerm (Left mainError))
  where
    certified r layouts bodyLevels =
      let guidanceOf h (fi, body) = Right (syntacticGuidance dm fi body)
            { cgCaptureLayout = Map.lookup h layouts
            , cgEnvBang = Map.findWithDefault 0 fi (ealDeferBangs r)
            , cgMaxLevel = Map.findWithDefault 0 fi bodyLevels }
      in EALLiftedResult (Map.mapWithKey guidanceOf dm) (Right r)
    specialized deep =
      let (dmS, originS, mainS, _) = specializeLets Nothing deep dm mainTerm
      in if Map.null originS then Nothing
         else case runMain dmS mainS of
           Right (r, layouts, bodyLevels) -> Just (r, layouts, bodyLevels, originS)
           Left _notCertified             -> Nothing
    -- the narrow reading: deep, but substituting only the definitions a
    -- failure points at, and adding those the next failure points at
    -- until the program certifies or there is none left to add (each
    -- round adds one at least, of finitely many). A round costs a whole
    -- analysis, but substituting everything multiplies the system:
    -- tictactoe runs out of memory shallow or deep and certifies narrow.
    --
    -- Smallest first: a round adds only the definitions pointed at whose
    -- code reaches at most a limit of bodies, and the limit doubles when
    -- none is that small. The definition a conflict needs copies of is
    -- typically a small leaf every bigger definition pointed at reaches
    -- (@toBool@, used inside an iterated refinement and passed to @map@),
    -- and copying a bigger one copies all it reaches besides: a whole
    -- round of what a failure points at made tictactoe with a refined
    -- board ~100 times the system, where @toBool@ alone certifies. Each
    -- round adds a definition or raises the limit, so this still ends.
    narrowed = narrowFrom 1 mempty
    narrowFrom limit allowed err =
      let pointed = pointedAt (errorBodies err) `Set.difference` allowed
          new = Set.filter ((<= limit) . reachSize) pointed
          allowed' = allowed <> new
          (dmS, originS, mainS, _) = specializeLets (Just allowed') True dm mainTerm
      in if Set.null pointed then Nothing
         else if Set.null new then narrowFrom (limit * 2) allowed err
         else case runMain dmS mainS of
           Right (r, layouts, bodyLevels) -> Just (r, layouts, bodyLevels, originS)
           Left err' -> narrowFrom limit allowed' (located dmS mainS err')
    reachSize = maybe 0 (Set.size . reachOf)
    -- what substituting everything deep substitutes, and where
    (_, _, _, SpecInfo everything readsIn) = specializeLets Nothing True dm mainTerm
    -- the bodies each body reaches, itself included (a lazy
    -- self-reference, finite as 'withDeps' below is)
    reach = Map.map (\(fi, body) -> Set.insert fi
      (foldMap reachOf (Set.toList (refsOf body)))) dm
    reachOf h = Map.findWithDefault mempty h reach
    readIn fis = foldMap (\fi -> Map.findWithDefault mempty fi readsIn) (Set.toList fis)
    -- a failure in these bodies points at the definitions whose code
    -- reaches one of them, the definitions they read, and what the
    -- bodies of all those read in turn
    pointedAt fis =
      let owners = Set.fromList [ Just h | h <- Set.toList everything
                                , not (Set.disjoint (reachOf h) fis) ]
                   <> readIn fis
      in owners <> foldMap (maybe mempty (readIn . reachOf)) (Set.toList owners)
    -- a specialized body's packages are, at runtime, packages of the
    -- body it was specialized from: their layouts meet there
    originLayouts originS ls = Map.fromListWith meetShape
      [ (Map.findWithDefault h h originS, s) | (h, s) <- Map.toList ls ]
    -- the localizing pass: structural per-body verdicts, with levels and
    -- layouts left at their defaults (nothing here is a certificate; a
    -- consumer only reads guidance under a certified main)
    bodyResults = Map.mapWithKey summarize dm
    summarize _h (fi, body) = withDeps body $ summarizeBody budget uniform dm fi body
    resultOf d = case Map.lookup d bodyResults of
      Just r  -> r
      Nothing -> Left $ EALDependencyFailed d
    -- gate on direct dependencies' verdicts; transitive failures propagate
    -- through the verdicts themselves. The map is a DAG (bodies reference
    -- only hashes of subterms), so this lazy self-reference through
    -- bodyResults terminates.
    withDeps :: Term3Lifting -> Either EALError a -> Either EALError a
    withDeps term k =
      case [d | d <- Set.toList (refsOf term), Left _ <- [resultOf d]] of
        (d:_) -> Left $ EALDependencyFailed d
        []    -> k
    runMain = runMainAs uniform
    runMainAs u bodies term = State.evalState (runExceptT (goMain term))
      (initEALState { esBodies = bodies, esUniformChains = u, esBudget = budget })
    -- the failure to narrow by. A uniform chain types its links as one, so
    -- a conflict a shared definition causes can surface first inside code
    -- every chain reaches, which points at every definition; the per-link
    -- reading of the same program blames the definition itself, and what
    -- it needs copies of is the same
    located bodies term err
      | uniform, Left e <- runMainAs False bodies term = e
      | otherwise = err
    goMain term = do
      (bMain, _, sRes, vals) <- analyzeTopWith True "program input" term
      let value r = fromMaybe 0 $ Map.lookup r vals
      topBang <- value <$> findB bMain
      defers <- State.gets esDefers >>= fmap (Map.fromListWith max) .
        traverse (\(fi, b) -> (,) fi . value <$> findB b)
      depths <- leafDepths vals
      levels <- bodyLeafDepths vals
      shapes <- groundCaptureShapes
      mainShape <- shapeOfSigma sRes
      pure ( EALResult
               { ealTopLevelBang = topBang
               , ealDeferBangs = defers
               , ealMaxLevel = maximum (0 : depths)
               , ealMainShape = mainShape
               }
           , shapes, levels )

-- | The composed pipeline: lift, then infer over the lifted form.
inferEALWithLifting :: Term3 -> EALLiftedResult
inferEALWithLifting = inferEALWithLiftingWithin defaultVariableBudget

-- | 'inferEALWithLifting' under a chosen variable budget.
inferEALWithLiftingWithin :: VariableBudget -> Term3 -> EALLiftedResult
inferEALWithLiftingWithin budget = uncurry (inferEALLiftedWith budget False) . deferLift

-- | Infer over a sized, runnable term: the candidate post-sizing gate
-- position. Sizing has already resolved Unsized recursion to concrete
-- iteration machinery, so the verdict here is about the code that will
-- actually run — the pre-sizing verdict is about the recursion scaffolding
-- as well.
inferEALCompiled :: CompiledExpr -> EALLiftedResult
inferEALCompiled = inferEALCompiledWithin defaultVariableBudget

-- | 'inferEALCompiled' under a chosen variable budget.
inferEALCompiledWithin :: VariableBudget -> CompiledExpr -> EALLiftedResult
inferEALCompiledWithin budget = inferEALWithLiftingWithin budget . compiled2Term3

-- * Size-independent certification

-- | Certify, before sizing, the program sizing will produce — for every
-- size at once. Sizing is a substitution ('Telomare.Size.sizeTermM'):
-- each recursion hole becomes an n-link approximant chain and each
-- refinement wrapper the check it compiles to, and nothing else changes.
-- So this certifies the unsized program under that substitution with
-- n = 2 ('faithfulProgram'), typing the chain's links as one
-- ('chainLink'), which a derivation of the chain for any n >= 1 unrolls
-- from. A certificate here is a certificate of the sized program,
-- whatever the sizes turn out to be; post-sizing guidance is then read
-- off it rather than inferred again (see 'deriveSizedGuidance').
--
-- It is stricter than the post-sizing inference: a chain whose links need
-- levels growing with n — a step passing its argument through, as in
-- @d2c 1 id@ — has a derivation for each n but no uniform one.
inferEALFaithful :: Term3 -> EALLiftedResult
inferEALFaithful = inferEALFaithfulWithin defaultVariableBudget

-- | 'inferEALFaithful' under a chosen variable budget.
inferEALFaithfulWithin :: VariableBudget -> Term3 -> EALLiftedResult
inferEALFaithfulWithin budget =
  uncurry (inferEALLiftedWith budget True) . uncurry faithfulProgram . deferLift

-- | Post-sizing guidance read off 'inferEALFaithful''s certificate of the
-- unsized program, instead of inferring the sized program again. The
-- sized program is the unsized one under the sizing substitution, so its
-- bodies are the images of the unsized bodies, plus the chain and check
-- bodies, which are constants the certificate holds under their own keys.
-- An image takes its preimages' solved bangs, levels and capture
-- layouts (bodies whose images coincide meet); usage and speculatability
-- are read off the image itself.
--
-- Left when the certificate is a refusal, or when the sized program is
-- not the image of the unsized one (the substitution this assumes is not
-- the one sizing made): the image of main must be the sized main, which,
-- bodies being keyed by content, makes every body the image of one.
--
-- The checks sizing found can never fail are erased from the sized program
-- ('Telomare.Machine.eraseChecks'); the image erases the same ones, so
-- the bodies they sat in take their guidance from the bodies with them.
deriveSizedGuidance :: (UnsizedRecursionToken -> Int) -> (AbortOrigin -> Bool) -> Term3
                    -> EALLiftedResult -> CompiledExpr
                    -> Either String EALLiftedResult
deriveSizedGuidance links erased unsized cert sized = do
  r <- first renderEALError (ealLiftedMain cert)
  let (DeferMap pre, preMain) = deferLift unsized
      (DeferMap post, postMain) = deferLift (compiled2Term3 sized)
      images = Map.map (liftedBodyHash . image . snd) pre
      image (anno :< t) = case t of
        Term3LDeferRef h -> anno :< Term3LDeferRef (Map.findWithDefault h h images)
        Term3LUnsized tok -> snd (liftedChain (links tok))
        Term3LCheckingWrapper o tc c
          | erased o  -> image c
          | otherwise -> snd (refinementCheckL o anno (image tc) (image c))
        other -> anno :< fmap image other
      preimages = Map.fromListWith (<>) [ (h', [h]) | (h, h') <- Map.toList images ]
      solved h = case Map.lookup h (ealGuidance cert) of
        Just (Right g) -> Just g
        _uncertified   -> Nothing
      derive h' (fi, body) =
        case traverse solved (Map.findWithDefault [h'] h' preimages) of
          Just gs@(_ : _) -> Right $ Right (syntacticGuidance post fi body)
            { cgEnvBang = maximum (fmap cgEnvBang gs)
            , cgMaxLevel = maximum (fmap cgMaxLevel gs)
            , cgCaptureLayout = case mapMaybe cgCaptureLayout gs of
                [] -> Nothing
                ls -> Just (foldr1 meetShape ls)
            }
          _uncovered -> Left $ "no certified preimage for sized body " <> show fi
  unless (forgetL (image preMain) == forgetL postMain) $
    Left "the sized program is not the sizing substitution of the certified one"
  guidance <- Map.traverseWithKey derive post
  pure (EALLiftedResult guidance (Right r))

-- | The sizing substitution, with a two-link chain for every hole. Bodies
-- keep the keys they had (the map is a namespace, and nothing reads a key
-- back as a hash); the chain and check bodies are added under theirs.
faithfulProgram :: DeferMap -> Term3Lifting -> (DeferMap, Term3Lifting)
faithfulProgram (DeferMap dm) mainTerm =
  let (extraMain, main') = rewrite mainTerm
      rewritten = fmap (second rewrite) dm
      DeferMap extras = extraMain <> foldMap (fst . snd) rewritten
  in (DeferMap (Map.union (fmap (fmap snd) rewritten) extras), main')
  where
    rewrite :: Term3Lifting -> (DeferMap, Term3Lifting)
    rewrite (anno :< t) = case t of
      Term3LUnsized _ -> (anno <$) <$> liftedChain 2
      Term3LCheckingWrapper o tc c -> do
        tc' <- rewrite tc
        c' <- rewrite c
        refinementCheckL o anno tc' c'
      other -> (anno :<) <$> traverse rewrite other

-- | A sized recursion chain of n links, lifted: its constant bodies (the
-- link, 'Telomare.Machine.unsizedStepMrfb', and the base) and the
-- chain value.
liftedChain :: Int -> (DeferMap, Term3Lifting)
liftedChain n = deferLift . compiled2Term3 $ sizedRecursionChain n

-- | The check a refinement wrapper compiles to, lifted, around lifted
-- operands.
refinementCheckL :: AbortOrigin -> LocTag -> Term3Lifting -> Term3Lifting
                 -> (DeferMap, Term3Lifting)
refinementCheckL o anno tc c = case deferLift (compiled2Term3 template) of
  (dm, _ :< Term3LS (SetEnvSF (_ :< Term3LB (PairSF perform _)))) ->
    (dm, anno :< Term3LS (SetEnvSF (anno :< Term3LB (PairSF (anno <$ perform)
      (anno :< Term3LB (PairSF tc c))))))
  _unexpected -> error "refinementCheckL: unexpected refinement check shape"
  where
    template :: CompiledExpr
    template = refinementCheckB o ZeroB ZeroB

-- | The compile gate: certify a whole program, additionally requiring
-- that main is an appliable function. Certification itself accepts a
-- hereditarily-data program (nothing in it is applied), but a main that
-- can never consume input is a mistake
-- worth naming at compile time, as the type checker used to.
certifyMain :: Term3 -> Either EALError EALResult
certifyMain = certifyMainWithin defaultVariableBudget

-- | 'certifyMain' under a chosen variable budget.
certifyMainWithin :: VariableBudget -> Term3 -> Either EALError EALResult
certifyMainWithin budget t = do
  let lr = inferEALWithLiftingWithin budget t
  r <- first (rootCauseBeneath lr) (ealLiftedMain lr)
  if allDataShape (ealMainShape r)
    then Left $ EALTypeMismatch
           (GeneratedLoc "EAL certification" Nothing)
           "main is data through and through; a program must be a function of its input"
    else pure r

-- | Why main failed, for a user. A main that fails because a body it
-- depends on gave up is refused with that give-up, not with the body's
-- hash: a larger budget may change the verdict, and the give-up says so,
-- and how to raise it ('withinBudget'). A body that applies data is
-- refused with where it does, a fact about that body wherever it is
-- used. Bodies reference only hashes of subterms, so following
-- dependency failures down ends.
rootCauseBeneath :: EALLiftedResult -> EALError -> EALError
rootCauseBeneath lr err = case rootOf err of
  gaveUp@(EALSolverGaveUp _)   -> gaveUp
  applied@(EALAppliedData _ _) -> applied
  _otherRoot                   -> err
  where
    rootOf (EALDependencyFailed d)
      | Just (Left e) <- Map.lookup d (ealGuidance lr) = rootOf e
    rootOf e = e

-- | One-line human rendering of a whole-program verdict, for the REPL
-- and diagnostics.
renderEALVerdict :: EALLiftedResult -> String
renderEALVerdict lr = case ealLiftedMain lr of
  Left e -> "does not certify: " <> renderEALError e
  Right r ->
    "certifies: max box level " <> show (ealMaxLevel r)
      <> ", input bang " <> show (ealTopLevelBang r)

-- | Split rows into connected components (rows sharing a variable are
-- connected), by union-find over the variables.
components :: IntMap Row -> [IntMap Row]
components rows =
  let vars = IntSet.toList . IntSet.unions $ fmap (IntMap.keysSet . rowCoefs) (IntMap.elems rows)
      -- a bipartite graph of rows and variables; 'Graph.components'
      -- reads it undirected, so one direction of edge is enough
      rowNodes = [ ((), (0 :: Int, i), [ (1, v) | v <- IntMap.keys (rowCoefs r) ])
                 | (i, r) <- IntMap.toList rows, not (IntMap.null (rowCoefs r)) ]
      varNodes = [ ((), (1, v), []) | v <- vars ]
      (g, nodeFromVertex, _) = Graph.graphFromEdges (rowNodes <> varNodes)
      keyOf v = let (_, k, _) = nodeFromVertex v in k
      rowsOf t = IntMap.fromList
        [ (i, rows IntMap.! i) | (0, i) <- fmap keyOf (Tree.flatten t) ]
  in filter (not . IntMap.null) (fmap rowsOf (Graph.components g))

-- | Dual simplex for a residual of inequalities only (what 'eliminate'
-- leaves). The slack basis is dual feasible from the start, because every
-- weight is positive and slacks cost nothing, and it is primal infeasible
-- only on the rows a lower bound made negative. Each pivot repairs one
-- such row: an infeasible row leaves, and the column minimizing reduced
-- cost over its negative entry enters, lowest index on ties, which keeps
-- the basis dual feasible. The leaving row is the shortest infeasible one
-- (lowest basic column on ties): a pivot costs the pivot row's length
-- times the entering column's density, and a short pivot row also spreads
-- the least fill. A pivot never lowers the objective and a non-degenerate
-- one raises it, so no basis comes back across a non-degenerate pivot; a
-- run of 'blandAfter' degenerate pivots switches to Bland's rule (the
-- infeasible row whose basic column is lowest leaves) until the next
-- non-degenerate pivot, and under Bland's rule a run of degenerate pivots
-- cannot cycle, so this terminates. A row with no negative entry cannot be
-- repaired: the system is infeasible and the row's origins are blamed.
--
-- Rows enter the tableau lazily: only the rows the current point violates
-- are in it (initially those a lower bound made negative), and once the
-- active rows are satisfied the waiting rows are evaluated at the point,
-- the violated ones are rewritten over the current nonbasic columns and
-- added (primal infeasible, dual feasibility untouched), and the dual
-- simplex resumes. The active set is a relaxation, so a point satisfying
-- every row is optimal for the whole system.
--
-- Rows leave it too. At that same moment every row whose basic column is
-- its own slack holds at the point and carries no dual weight; deleting
-- it changes neither the point nor any other row, so it goes back to
-- waiting, to be added again if the point moves to violate it. Most
-- active rows are of this kind (a row added once and since satisfied),
-- and every pivot would otherwise pay for them. Rows are deleted only
-- when the objective has risen since the last deletion: it never falls
-- (adding or deleting a row leaves the point alone), and it takes
-- finitely many values, so deletions happen finitely often, and between
-- two of them each outer step adds at least one of finitely many rows.
dualSolve :: (Int -> Integer) -> IntMap Row -> Either [EqR] (IntMap Rational)
dualSolve weight rows =
  let vars = IntSet.toList . IntSet.unions $ fmap (IntMap.keysSet . rowCoefs) (IntMap.elems rows)
      colOf = IntMap.fromList (zip vars [0 ..])
      varOf = IntMap.fromList (zip [0 ..] vars)
      rowList = zip [0 ..] (IntMap.elems rows)
      rowByIndex = IntMap.fromList rowList
      slackBase = length vars
      coefsOf r = IntMap.fromList
        [ (colOf IntMap.! v, a) | (v, a) <- IntMap.toList (rowCoefs r) ]
      build (i, r) = (i, (IntMap.insert (slackBase + i) 1 (coefsOf r), rowConst r))
      (active0, waiting0) = partition (\(_, r) -> rowConst r < 0) rowList
      tRows = IntMap.fromList (fmap build active0)
      basis0 = IntMap.fromList [ (i, slackBase + i) | (i, _) <- active0 ]
      obj0 = IntMap.fromList [ (colOf IntMap.! v, fromInteger (weight v)) | v <- vars ]
      -- the argument counts the degenerate pivots in a row
      go :: Int -> Tab -> Either [EqR] Tab
      go degenerate tab
        | IntSet.null (tbNeg tab) = Right tab
        | otherwise =
            let infeasible = IntMap.restrictKeys (tbBasis tab) (tbNeg tab)
                r | degenerate >= blandAfter = snd $ IntMap.foldlWithKey'
                      (\acc i c -> if c < fst acc then (c, i) else acc)
                      (maxBound, -1) infeasible
                  | otherwise = (\(_, _, i) -> i) $ IntMap.foldlWithKey'
                      (\acc i c -> min acc (IntMap.size (fst (tbRows tab IntMap.! i)), c, i))
                      (maxBound, maxBound, -1) infeasible
                (row, _) = tbRows tab IntMap.! r
                candidates =
                  [ (IntMap.findWithDefault 0 j (tbObj tab) / negate a, j)
                  | (j, a) <- IntMap.toList row, a < 0 ]
            in case candidates of
                 [] -> Left (rowFrom (rowByIndex IntMap.! r))
                 _  -> let (ratio, c) = minimum candidates
                       in go (if ratio == 0 then degenerate + 1 else 0) (pivot r c tab)
      -- the current point: basic structural columns carry their row's
      -- rhs, every other column is zero
      pointOf tab = IntMap.fromList
        [ (c, b) | (i, (_, b)) <- IntMap.toList (tbRows tab)
        , let c = tbBasis tab IntMap.! i, c < slackBase ]
      -- a waiting row over the current nonbasic columns: substitute every
      -- basic structural column by its tableau row
      -- the structural basic columns' rows: built once per batch, since an
      -- added row's basic column is its own slack
      rowsOfBasics tab = IntMap.fromList
        [ (c, ri) | (ri, c) <- IntMap.toList (tbBasis tab), c < slackBase ]
      addRow rowOfCol tab (i, r) =
        let coefs0 = coefsOf r
            substitute (cs, b) (j, a) = case IntMap.lookup j rowOfCol of
              Nothing -> (cs, b)
              Just ri ->
                let (prow, pb) = tbRows tab IntMap.! ri
                in ( IntMap.filter (/= 0) $
                       IntMap.unionWith (+) cs (IntMap.map (negate . (a *)) prow)
                   , b - a * pb )
            (coefs, b') = foldl substitute (coefs0, rowConst r)
                            (IntMap.toList coefs0)
            coefs' = IntMap.insert (slackBase + i) 1 coefs
        in tab { tbRows = IntMap.insert i (coefs', b') (tbRows tab)
               , tbBasis = IntMap.insert i (slackBase + i) (tbBasis tab)
               , tbCols = foldr (\k -> IntMap.insertWith IntSet.union k (IntSet.singleton i))
                            (tbCols tab) (IntMap.keys coefs')
               , tbNeg = if b' < 0 then IntSet.insert i (tbNeg tab) else tbNeg tab }
      -- every row by the columns it mentions (any row can wait: a deleted
      -- one waits again)
      waitingAt = IntMap.fromListWith IntSet.union
        [ (colOf IntMap.! v, IntSet.singleton i)
        | (i, r) <- rowList, v <- IntMap.keys (rowCoefs r) ]
      -- a waiting row held at the last point, so it can fail at this one
      -- only if one of its columns moved (the first point's predecessor is
      -- zero, which every waiting row holds at: its constant is nonnegative)
      moved p0 p1 = IntMap.keysSet $ IntMap.mergeWithKey
        (\_ x y -> if x /= y then Just () else Nothing)
        (void . IntMap.filter (/= 0)) (void . IntMap.filter (/= 0)) p0 p1
      objectiveAt point = sum
        [ fromInteger (weight (varOf IntMap.! c)) * b | (c, b) <- IntMap.toList point ]
      loop tab prev waitSet lastDeletion = do
        tab' <- go 0 tab
        let point = pointOf tab'
            value r = sum [ a * IntMap.findWithDefault 0 (colOf IntMap.! v) point
                          | (v, a) <- IntMap.toList (rowCoefs r) ]
            suspects = IntSet.intersection waitSet . IntSet.unions $
              [ IntMap.findWithDefault IntSet.empty c waitingAt
              | c <- IntSet.toList (moved prev point) ]
            violated = [ (i, r) | i <- IntSet.toAscList suspects
                       , let r = rowByIndex IntMap.! i, value r > rowConst r ]
            waiting' = IntSet.difference waitSet (IntSet.fromList (fmap fst violated))
            objective = objectiveAt point
            deleting = objective > lastDeletion
            idle = [ i | deleting, (i, c) <- IntMap.toList (tbBasis tab'), c == slackBase + i ]
            kept = foldr deleteRow tab' idle
        if null violated
          then pure tab'
          else loop (foldl (addRow (rowsOfBasics kept)) kept violated) point
                 (IntSet.union waiting' (IntSet.fromList idle))
                 (if deleting then objective else lastDeletion)
  in do
    tab <- loop (mkTab tRows basis0 obj0) IntMap.empty
      (IntSet.fromList (fmap fst waiting0)) (-1)
    pure $ IntMap.fromList
      [ (varOf IntMap.! c, b)
      | (i, (_, b)) <- IntMap.toList (tbRows tab)
      , let c = tbBasis tab IntMap.! i, c < slackBase ]

-- | How many degenerate pivots in a row 'dualSolve' makes by its own rule
-- before it falls back to Bland's.
blandAfter :: Int
blandAfter = 1000

-- | A closed data tree: Zero, or a pair of closed data trees.
dataLiteral :: Term3Lifting -> Bool
dataLiteral (_ :< t) = case t of
  BasicFW ZeroSF       -> True
  BasicFW (PairSF a b) -> dataLiteral a && dataLiteral b
  _notData             -> False

-- * Let specialization

-- | Closed values standing at env paths of a frame: the substitution a
-- specialized body is built under. Paths are steps from the env root,
-- in application order (as 'envPath' gives them); no key is a prefix of
-- another.
type SpecSubst = Map [Step] Term3Lifting

data SpecState = SpecState
  { ssBodies  :: Map (Digest SHA256) (FunctionIndex, Term3Lifting)
    -- ^ the DeferMap, growing by the specialized bodies
  , ssOrigin  :: Map (Digest SHA256) (Digest SHA256)
    -- ^ specialized body -> the body of the original program it came from
  , ssMemo    :: Map (Digest SHA256, String) (Digest SHA256)
  , ssDeep    :: Bool
    -- ^ whether closures get specialized too, or only let bodies
  , ssAllowed :: Maybe (Set SpecKey)
    -- ^ the definitions that may be substituted (all, if none given)
  , ssBody    :: Maybe FunctionIndex
    -- ^ the body being specialized
  , ssInfo    :: SpecInfo
  }

-- | A substituted value by the code at its head ('codeOf'), as the body of
-- the original program it came from; data and other values share Nothing.
type SpecKey = Maybe (Digest SHA256)

-- | What a specialization met, whatever it was allowed to substitute.
data SpecInfo = SpecInfo
  { siDefinitions :: Set (Digest SHA256)
    -- ^ the code of every value it could substitute
  , siReads       :: Map FunctionIndex (Set SpecKey)
    -- ^ per body, the values it could substitute in it
  }

-- | The let-polymorphic reading of a program. The executed pipeline
-- compiles @let x = v in e@ to an application of a lambda
-- ('Telomare.Resolve.letsToApps'), so a definition reaches its uses
-- through an env, as one value, and the faithful box discipline makes
-- it monomorphic in level: a definition used both at depth zero and
-- inside a box (a Prelude function used directly and inside a closure
-- that is iterated) has no decoration, though each use alone has one.
--
-- When the bound value is CLOSED — no env occurrence of the frame it is
-- built in, after the enclosing definitions are substituted — this pass
-- substitutes it into the body for every use, and into every closure
-- that captures it, so each use is a DeferRef occurrence of its own:
-- its own instance, typed at its own depth. This is HM's let rule, read
-- as substitution. It changes nothing the program computes. What the
-- runtime does differs only in sharing: it duplicates the one value,
-- and a duplicator meeting a closed value only ever copies it — the
-- value is a tree of data and code pointers ('ICRef' is copied as a
-- pointer), and being closed, its construction never consumes what the
-- duplicator emits, so the copies cannot meet each other.
--
-- Only applications of a literal closure to an operand are sources (the
-- shape 'appS' compiles @(\\x -> e) v@ to), only values that carry code
-- are substituted (data is level-free already), and a closure is
-- specialized only on what its captures take from the substitution —
-- closed values a capture builds itself (the links of a sized recursion
-- chain) are left alone, so chains keep their regular shape.
--
-- Shallow (the first argument False), closures are not specialized at
-- all: a closure built in a specialized body captures its own instances
-- of the closed values it takes, but its body reads them from its env, so
-- every call of that one closure shares them. Deep, the closure's body is
-- specialized too, and each call gets instances of its own. Shallow is
-- not always enough (@let t = \f x -> f (f x) in t (\b -> t id 0) 0@
-- needs deep), but deep makes every substituted value a whole instance
-- at every use inside every closure, which on a sized program multiplies
-- the system many times over (simpleplus: 132K equations shallow, 473K
-- deep, 21K before sizing).
--
-- So substitution can be narrowed (the first argument): only the values
-- whose code is a given definition's are substituted, the rest stay env
-- occurrences. Each use of a definition left alone shares its one level
-- again, but a definition that is only ever used at one depth needs no
-- copies, and the copies are what grows the system. Which definitions
-- need them is what a failed certification says: its blames name the
-- bodies they were made in ('errorBodies'), and 'SpecInfo' says which
-- definitions reach those bodies and which they read.
specializeLets :: Maybe (Set SpecKey) -> Bool
               -> Map (Digest SHA256) (FunctionIndex, Term3Lifting)
               -> Term3Lifting
               -> ( Map (Digest SHA256) (FunctionIndex, Term3Lifting)
                  , Map (Digest SHA256) (Digest SHA256)
                  , Term3Lifting
                  , SpecInfo )
specializeLets allowed deep dm term =
  let (term', st) = State.runState (specTerm mempty term)
        (SpecState dm mempty mempty deep allowed Nothing (SpecInfo mempty mempty))
  in (ssBodies st, ssOrigin st, term', ssInfo st)

specTerm :: SpecSubst -> Term3Lifting -> State SpecState Term3Lifting
specTerm sub term@(anno :< t)
  | Just p <- envPath term = case substAt anno sub p of
      Nothing -> pure term
      Just v -> do
        st <- State.get
        let key = (\h -> Map.findWithDefault h h (ssOrigin st)) <$> codeOf v
            SpecInfo defs readsIn = ssInfo st
        State.put st { ssInfo = SpecInfo
          (maybe defs (`Set.insert` defs) key)
          (maybe readsIn (\fi -> Map.insertWith (<>) fi (Set.singleton key) readsIn) (ssBody st)) }
        pure $ if maybe True (Set.member key) (ssAllowed st) then v else term
  | Just (operand, code, cap, rebuild) <- appliedClosure term = do
      bodies <- State.gets ssBodies
      if not (twiddleRef bodies term)
        then plain
        else do
          operand' <- specTerm sub operand
          cap' <- specTerm sub cap
          let fromOperand
                | closedTerm operand' = Map.singleton [] operand'
                | otherwise = closedParts sub operand
              sub' = Map.filter carriesCode $
                Map.mapKeys (SL :) fromOperand <> Map.mapKeys (SR :) (closedParts sub cap)
          code' <- specBody code sub'
          pure (rebuild operand' code' cap')
  | BasicFW (PairSF (codeAnno :< Term3LDeferRef code) cap) <- t = do
      bodies <- State.gets ssBodies
      deep <- State.gets ssDeep
      cap' <- specTerm sub cap
      -- the twiddle of an application whose function is not a literal
      -- closure only reroutes its operands: it is never specialized
      code' <- if not deep || maybe False (isTwiddle . snd) (Map.lookup code bodies)
        then pure code
        else specBody code . Map.filter carriesCode . Map.mapKeys (SR :) $
          closedParts sub cap
      pure (anno :< Term3LB (PairSF (codeAnno :< Term3LDeferRef code') cap'))
  -- any other body still gets walked, for the applied closures inside it
  | Term3LDeferRef h <- t = (\h' -> anno :< Term3LDeferRef h') <$> specBody h mempty
  | otherwise = plain
  where plain = (anno :<) <$> traverse (specTerm sub) t

-- | A body specialized under a substitution, as a hash of the growing
-- map (the body itself when the substitution touches nothing in it).
specBody :: Digest SHA256 -> SpecSubst -> State SpecState (Digest SHA256)
specBody h sub = do
      let key = (h, show (Map.toList (fmap forgetL sub)))
      State.gets (Map.lookup key . ssMemo) >>= \case
        Just h' -> pure h'
        Nothing -> State.gets (Map.lookup h . ssBodies) >>= \case
          Nothing -> pure h
          Just (fi, body) -> do
            outer <- State.gets ssBody
            State.modify $ \st -> st { ssBody = Just fi }
            body' <- specTerm sub body
            State.modify $ \st -> st { ssBody = outer }
            h' <- if forgetL body' == forgetL body
              then pure h
              else do
                let h' = hashBody body'
                State.modify $ \st -> st
                  { ssBodies = Map.insert h' (fi, body') (ssBodies st)
                  , ssOrigin = Map.insert h'
                      (Map.findWithDefault h h (ssOrigin st)) (ssOrigin st) }
                pure h'
            State.modify $ \st -> st { ssMemo = Map.insert key h' (ssMemo st) }
            pure h'
  where
    hashBody b =
      let hash' :: BS.ByteString -> Digest SHA256
          hash' = hash
      in hash' . BS.pack . encode . show $ forgetL b

forgetL :: Term3Lifting -> Fix Term3LiftingF
forgetL = forget

-- | The value the substitution holds for an env occurrence at this path,
-- projected the rest of the way (through literal pairs directly).
substAt :: LocTag -> SpecSubst -> [Step] -> Maybe Term3Lifting
substAt anno sub p =
  case [ (q, v) | (q, v) <- Map.toList sub, q `isPrefixOf` p ] of
    (q, v) : _ -> Just $ foldl project v (drop (length q) p)
    []         -> Nothing
  where
    project (_ :< BasicFW (PairSF a b)) s = case s of
      SL -> a
      SR -> b
    project v s = anno :< Term3LS (case s of
      SL -> LeftSF v
      SR -> RightSF v)

-- | The closed parts of a value built in this frame, by path into the
-- value: only what it takes from the substitution, through env
-- occurrences and pair structure.
closedParts :: SpecSubst -> Term3Lifting -> SpecSubst
closedParts sub term@(_ :< t) = case envPath term of
  Just p -> case substAt UnknownLoc sub p of
    Just v  -> Map.singleton [] v
    Nothing -> Map.fromList
      [ (drop (length p) q, v) | (q, v) <- Map.toList sub
      , p `isPrefixOf` q, q /= p ]
  Nothing -> case t of
    BasicFW (PairSF a b) ->
      Map.mapKeys (SL :) (closedParts sub a) <> Map.mapKeys (SR :) (closedParts sub b)
    Term3LCheckingWrapper _ _ c -> closedParts sub c
    _other -> mempty

-- | No env occurrence of the frame (DeferRefs are closed).
closedTerm :: Term3Lifting -> Bool
closedTerm (_ :< t) = case t of
  StuckFW EnvSF   -> False
  Term3LUnsized _ -> False
  other           -> all closedTerm other

-- | The code at a value's head: a closure's, or a defer's itself.
codeOf :: Term3Lifting -> Maybe (Digest SHA256)
codeOf (_ :< t) = case t of
  Term3LDeferRef h                           -> Just h
  BasicFW (PairSF (_ :< Term3LDeferRef h) _) -> Just h
  _noCode                                    -> Nothing

carriesCode :: Term3Lifting -> Bool
carriesCode (_ :< t) = case t of
  Term3LDeferRef _ -> True
  StuckFW GateSF   -> True
  other            -> any carriesCode other

-- | @SetEnv (SetEnv (Pair tw (Pair operand (Pair (DeferRef code) cap))))@:
-- the shape 'Telomare.IR.Builder.appS' gives an application whose
-- function is a literal closure, with a rebuilder.
appliedClosure :: Term3Lifting
  -> Maybe ( Term3Lifting, Digest SHA256, Term3Lifting
           , Term3Lifting -> Digest SHA256 -> Term3Lifting -> Term3Lifting )
appliedClosure
  (a1 :< Term3LS (SetEnvSF (a2 :< Term3LS (SetEnvSF
    (a3 :< Term3LB (PairSF tw
      (a4 :< Term3LB (PairSF operand
        (a5 :< Term3LB (PairSF (a6 :< Term3LDeferRef code) cap)))))))))) =
  Just ( operand, code, cap
       , \o c k -> a1 :< Term3LS (SetEnvSF (a2 :< Term3LS (SetEnvSF
           (a3 :< Term3LB (PairSF tw
             (a4 :< Term3LB (PairSF o
               (a5 :< Term3LB (PairSF (a6 :< Term3LDeferRef c) k)))))))))
       )
appliedClosure _ = Nothing

-- | Is the applied pair's head the twiddle defer 'appS' routes every
-- application through, @(Left (Right Env), (Left Env, Right (Right Env)))@?
twiddleRef :: Map (Digest SHA256) (FunctionIndex, Term3Lifting) -> Term3Lifting -> Bool
twiddleRef bodies = \case
  _ :< Term3LS (SetEnvSF (_ :< Term3LS (SetEnvSF
    (_ :< Term3LB (PairSF (_ :< Term3LDeferRef tw) _))))) ->
      maybe False (isTwiddle . snd) (Map.lookup tw bodies)
  _notApp -> False

isTwiddle :: Term3Lifting -> Bool
isTwiddle = \case
  _ :< Term3LB (PairSF x (_ :< Term3LB (PairSF y z))) ->
    envPath x == Just [SR, SL] && envPath y == Just [SL] && envPath z == Just [SR, SR]
  _notTwiddle -> False
