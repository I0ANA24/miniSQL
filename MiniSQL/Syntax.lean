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

/-- What `SELECT` keeps: every column (`*`), or the named ones in the given order. -/
inductive Projection where
  | all  : Projection
  | cols : List String → Projection
deriving DecidableEq, Repr

/-- Sorting direction: `ASC` or `DESC`. -/
inductive Direction where
  | asc | desc
deriving DecidableEq, Repr

/-- An `ORDER BY` clause. The direction is ascending unless stated. -/
structure OrderBy where
  column    : String
  direction : Direction := .asc
deriving DecidableEq, Repr

/-- A query: `SELECT select FROM table [WHERE filter] [ORDER BY orderBy]`. -/
structure Query where
  select  : Projection
  table   : String
  filter  : Option Cond := none
  orderBy : Option OrderBy := none
deriving DecidableEq, Repr

#guard Projection.all != Projection.cols []
#guard ({ column := "age" } : OrderBy).direction == Direction.asc
#guard ({ select := .all, table := "users" } : Query).filter == none

end MiniSQL
