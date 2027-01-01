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

/-- Comparison operators: `=`, `<>`, `<`, `<=`, `>`, `>=`. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
deriving DecidableEq, Repr

/-- A condition that is true or false on each row, as used by `WHERE`. -/
inductive Cond where
  | cmp : CmpOp → Expr → Expr → Cond
  | and : Cond → Cond → Cond
  | or  : Cond → Cond → Cond
  | not : Cond → Cond
deriving DecidableEq, Repr

-- `NOT age < 18` and `age >= 18` mean the same, but they are different trees.
#guard Cond.not (.cmp .lt (.col "age") (.lit (.int 18)))
  != Cond.cmp .ge (.col "age") (.lit (.int 18))

end MiniSQL
