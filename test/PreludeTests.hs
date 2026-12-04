{-# LANGUAGE FlexibleInstances     #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE PartialTypeSignatures #-}
{-# LANGUAGE ScopedTypeVariables   #-}

module Main where

import RefinementTests (assertErrorWith, assertExprWith, evalWithBindings,
                        loadPreludeBindings, refinementTests)

import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck as QC


main :: IO ()
main = defaultMain tests

tests :: TestTree
tests = testGroup "Prelude Tests" [ unitTestsNatArithmetic
                                 , qcPropsNatArithmetic
                                 , refinementTests
                                 ]

-- |Evaluate @expr@ in the scope of @Prelude.tel@ ('loadPreludeBindings').
evalExprString :: String -> IO (Either String String)
evalExprString input = do
  preludeBindings <- loadPreludeBindings
  evalWithBindings preludeBindings input

assertExpr :: String -> String -> Assertion
assertExpr = assertExprWith evalExprString

assertError :: String -> String -> Assertion
assertError = assertErrorWith evalExprString

genInt :: Gen Int
genInt = choose (0, 100)

genInt2 :: Gen Int
genInt2 = choose (0, 85)

genInt3 :: Gen Int
genInt3 = choose (0, 15) -- products stay within a byte (Num 255)

genInt4 :: Gen Int
genInt4 = choose (0, 6)

-----------------
------ Unit Tests
-----------------

unitTestsNatArithmetic :: TestTree
unitTestsNatArithmetic = testGroup "Unit tests on natural arithmetic expresions"
  [ testCase "test addition" $ assertExpr "plus 1 2" (show (1 + 2 :: Integer))
  , testCase "test subtraction" $ assertExpr "minus 5 3" (show (5 - 3 :: Integer))
  , testCase "test subtraction below zero fails dec's check" $ assertError "minus 0 1" "check failed on 0"
  , testCase "test multiplication" $ assertExpr "times 3 4" (show (3 * 4 :: Integer))
  , testCase "test division" $ assertExpr "div 8 2" (show (8 `div` 2 :: Integer))
  , testCase "test division by zero" $ assertError "div 1 0" "check failed on 0"
  , testCase "test equality" $ assertExpr "numEqual 3 3" "1"
  , testCase "test inequality" $ assertExpr "numEqual 3 4" "0"
  , testCase "test modulo" $ assertExpr "mod 10 3" (show (10 `mod` 3 :: Integer))
  , testCase "test gcd" $ assertExpr "gcd 48 18" (show (gcd 48 18 :: Integer))
  , testCase "test lcm" $ assertExpr "lcm 12 15" (show (lcm 12 15 :: Integer))
  , testCase "test exponentiation" $ assertExpr "pow 2 3" (show (2 ^ (3 :: Integer) :: Integer))
  , testCase "test exponentiation with zero exponent" $ assertExpr "pow 5 0" "1"
  , testCase "test raise zero to the zero power" $ assertExpr "pow 0 0" "1"
  ]

---------------------
------ Property Tests
---------------------

qcPropsNatArithmetic :: TestTree
qcPropsNatArithmetic = testGroup "Property tests on natural arithmetic expressions (QuickCheck)"
  [ QC.testProperty "Commutative Additive" $
      \() -> withMaxSuccess 16 . QC.idempotentIOProperty $ do
        x <- generate genInt
        y <- generate genInt
        res <- evalExprString
                 ( "numEqual (plus " <> show x <> " " <> show y <>
                   ") (plus " <> show y <> " " <> show x <> ")" )
        pure $ case res of
          Left err  -> err === "1"
          Right val -> val === "1"
  , QC.testProperty "Associative Additive" $
      \() -> withMaxSuccess 16 . QC.idempotentIOProperty $ do
        x <- generate genInt2
        y <- generate genInt2
        z <- generate genInt2
        res <- evalExprString
                 ( "numEqual (plus (plus " <> show x <> " " <> show y
                 <> ")" <> show z <> ") (plus " <> show x <> "(plus "
                 <> show y <> " " <> show z <>"))" )
        pure $ case res of
          Left err  -> err === "1"
          Right val -> val === "1"
  , QC.testProperty "Neutral Additive" $
      \() -> withMaxSuccess 16 . QC.idempotentIOProperty $ do
        x   <- generate genInt
        res <- evalExprString ("plus " <> show x <> " 0")
        pure $ case res of
          Left err  -> err === show x
          Right val -> val === show x
  , QC.testProperty "Commutative Multiplicative" $
      \() -> withMaxSuccess 16 . QC.idempotentIOProperty $ do
        x <- generate genInt3
        y <- generate genInt3
        res <- evalExprString
                 ( "numEqual (times " <> show x <> " " <> show y <>
                   ") (times " <> show y <> " " <> show x <> ")" )
        pure $ case res of
          Left err  -> err === "1"
          Right val -> val === "1"
  , QC.testProperty "Associative Multiplicative" $
      \() -> withMaxSuccess 16 . QC.idempotentIOProperty $ do
        x <- generate genInt4
        y <- generate genInt4
        z <- generate genInt4
        res <- evalExprString
                 ( "numEqual (times (times " <> show x <> " " <> show y
                 <> ")" <> show z <> ") (times " <> show x <> "(times "
                 <> show y <> " " <> show z <>"))" )
        pure $ case res of
          Left err  -> err === "1"
          Right val -> val === "1"
  , QC.testProperty "Neutral Multiplicative" $
      \() -> withMaxSuccess 16 . QC.idempotentIOProperty $ do
        x   <- generate genInt
        res <- evalExprString ("times " <> show x <> " 1")
        pure $ case res of
          Left err  -> err === show x
          Right val -> val === show x
  ]

