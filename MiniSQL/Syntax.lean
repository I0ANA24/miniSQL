import MiniSQL.Value

/-! Abstract syntax of queries. -/

namespace MiniSQL

/-- Something that has a value on each row: a constant or a column. -/
inductive Expr where
  | lit : Value → Expr
  | col : String → Expr
deriving DecidableEq, Repr

#guard Expr.lit (.int 18) == Expr.lit (.int 18)
#guard Expr.col "name" != Expr.lit (.str "name")

end MiniSQL
