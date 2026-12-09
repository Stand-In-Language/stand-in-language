import Base

type C is Data:
  A{}
  B{+x: C}
  D{+x: C, +y: C}
  E{}

def f(c: C) -> C:
  match c:
    case D{B{x}, A{}}:
      x
    case B{A{}}:
      E{}
    case z:
      z

def g(+c: C) -> C:
  match c:
    case A{}:
      A{}
    case B{x}:
      B{x}
    case D{x, y}:
      D{x, y}
    case E{}:
      E{}

# default arm in a proof: does the goal reduce per constructor?
law fg:
  for +c: C
  {f(c) == f(g(c)) : C}

def fg(c):
  match c:
    case D{B{x}, A{}}:
      {==}
    case B{A{}}:
      {==}
    case z:
      {==}
