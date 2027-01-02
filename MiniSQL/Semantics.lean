import MiniSQL.Table
import MiniSQL.Syntax

/-! The evaluator: the meaning of a query as a function from database to table. -/

namespace MiniSQL

/-- The value of an expression on one row of a table. -/
def Expr.eval (e : Expr) (t : Table) (row : Row) : Except String Value :=
  match e with
  | .lit v    => .ok v
  | .col name => t.getValue row name

#guard (Expr.eval (.lit (.int 18)) sampleUsers []).toOption == some (Value.int 18)
#guard (sampleUsers.rows.mapM (Expr.eval (.col "age") sampleUsers)).toOption
  == some [Value.int 22, Value.int 17, Value.int 20, Value.int 25]
#guard (sampleUsers.rows.mapM (Expr.eval (.col "email") sampleUsers)).toOption == none

/-- Whether an operator accepts the result of comparing its two sides. -/
def CmpOp.holds : CmpOp → Ordering → Bool
  | .eq, o => o.isEq
  | .ne, o => o.isNe
  | .lt, o => o.isLT
  | .le, o => o.isLE
  | .gt, o => o.isGT
  | .ge, o => o.isGE

#guard CmpOp.ge.holds .eq
#guard !CmpOp.gt.holds .eq

/-- Whether a condition is true on one row of a table.
Both sides of `AND` and `OR` are always evaluated, so an error is never hidden. -/
def Cond.eval (c : Cond) (t : Table) (row : Row) : Except String Bool :=
  match c with
  | .cmp op l r => do
    let a ← l.eval t row
    let b ← r.eval t row
    let o ← a.cmp b
    return op.holds o
  | .and p q => do
    let a ← p.eval t row
    let b ← q.eval t row
    return a && b
  | .or p q => do
    let a ← p.eval t row
    let b ← q.eval t row
    return a || b
  | .not p => do
    let a ← p.eval t row
    return !a

-- `age >= 18`
#guard (sampleUsers.rows.mapM
    (Cond.eval (.cmp .ge (.col "age") (.lit (.int 18))) sampleUsers)).toOption
  == some [true, false, true, true]
-- `NOT name = 'Andrei'`
#guard (sampleUsers.rows.mapM
    (Cond.eval (.not (.cmp .eq (.col "name") (.lit (.str "Andrei")))) sampleUsers)).toOption
  == some [true, false, true, false]
-- `age < 20 OR age > 22`
#guard (sampleUsers.rows.mapM
    (Cond.eval (.or (.cmp .lt (.col "age") (.lit (.int 20)))
      (.cmp .gt (.col "age") (.lit (.int 22)))) sampleUsers)).toOption
  == some [false, true, false, true]
-- `id = '3'` mixes types.
#guard (sampleUsers.rows.mapM
    (Cond.eval (.cmp .eq (.col "id") (.lit (.str "3"))) sampleUsers)).toOption == none
-- `1 = 1 OR 3 < 'abc'` is an error even though the left side is true.
#guard (Cond.eval (.or (.cmp .eq (.lit (.int 1)) (.lit (.int 1)))
    (.cmp .lt (.lit (.int 3)) (.lit (.str "abc")))) sampleUsers []).toOption == none

/-- `WHERE`: keep the rows on which the condition is true, in their original order. -/
def Table.filterRows (t : Table) (c : Cond) : Except String Table := do
  let kept ← t.rows.filterM (c.eval t)
  return { t with rows := kept }

-- `WHERE name = 'Andrei'` keeps whole rows, in order.
#guard (sampleUsers.filterRows (.cmp .eq (.col "name") (.lit (.str "Andrei")))).toOption
  == some ({ sampleUsers with rows := [
    [.int 2, .str "Andrei", .int 17, .bool false],
    [.int 4, .str "Andrei", .int 25, .bool true]] } : Table)
-- `WHERE age > 100` keeps no rows, which is not an error.
#guard (sampleUsers.filterRows (.cmp .gt (.col "age") (.lit (.int 100)))).toOption
  == some ({ sampleUsers with rows := [] } : Table)
-- `WHERE email = 'x'` names an unknown column.
#guard (sampleUsers.filterRows (.cmp .eq (.col "email") (.lit (.str "x")))).toOption == none

end MiniSQL
