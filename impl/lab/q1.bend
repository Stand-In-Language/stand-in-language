import Base

def kind(x: U32) -> U32:
  match x:
    case 40:
      1
    case 41:
      2
    case _:
      0

def k2(s: String) -> U32:
  match s:
    case SCon{Chr{40}, t}:
      1
    case SCon{Chr{x}, t}:
      2
    case SNil{}:
      0

def main() -> IO(Unit):
  IO.print(U32.show(kind(41)) ++ U32.show(k2("(a")) ++ U32.show(k2("a")))
