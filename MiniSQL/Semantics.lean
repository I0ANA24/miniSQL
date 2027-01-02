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

/-- `SELECT`: keep every column, or only the named ones in the given order.
The names are checked first, so an unknown column is an error even if there are no rows. -/
def Table.project (t : Table) (p : Projection) : Except String Table :=
  match p with
  | .all => .ok t
  | .cols names => do
    let _ ← names.mapM t.columnIndex
    let rows ← t.rows.mapM (fun row => names.mapM (t.getValue row))
    return { columns := names, rows := rows }

-- `SELECT *`
#guard (sampleUsers.project .all).toOption == some sampleUsers
-- `SELECT name, id` follows the order of the query, not of the table.
#guard (sampleUsers.project (.cols ["name", "id"])).toOption
  == some ({ columns := ["name", "id"], rows := [
    [.str "Maria",  .int 1],
    [.str "Andrei", .int 2],
    [.str "Ioana",  .int 3],
    [.str "Andrei", .int 4]] } : Table)
-- `SELECT email` names an unknown column, with or without rows.
#guard (sampleUsers.project (.cols ["email"])).toOption == none
#guard (({ sampleUsers with rows := [] } : Table).project (.cols ["email"])).toOption == none

/-- Whether a value may be placed before another, given how they compare.
Equal values may, so rows with equal keys keep their original order. -/
def Direction.allows : Direction → Ordering → Bool
  | .asc,  o => o.isLE
  | .desc, o => o.isGE

/-- Insert a row into rows that are already sorted by `key`. -/
def insertRow (dir : Direction) (key : Row → Except String Value) (row : Row) :
    List Row → Except String (List Row)
  | [] => .ok [row]
  | r :: rest => do
    let a ← key row
    let b ← key r
    let o ← a.cmp b
    if dir.allows o then
      return row :: r :: rest
    else
      let inserted ← insertRow dir key row rest
      return r :: inserted

/-- `ORDER BY`: sort the rows by one column, using insertion sort. -/
def Table.sortRows (t : Table) (o : OrderBy) : Except String Table := do
  let _ ← t.columnIndex o.column
  let sorted ← t.rows.foldrM (insertRow o.direction (t.getValue · o.column)) []
  return { t with rows := sorted }

-- `ORDER BY age`, showing only the ids.
#guard (sampleUsers.sortRows { column := "age" } >>= (·.project (.cols ["id"]))).toOption
  == some ({ columns := ["id"], rows := [[.int 2], [.int 3], [.int 1], [.int 4]] } : Table)
-- `ORDER BY name DESC`: the two rows named Andrei stay in their original order.
#guard (sampleUsers.sortRows { column := "name", direction := .desc }
    >>= (·.project (.cols ["id"]))).toOption
  == some ({ columns := ["id"], rows := [[.int 1], [.int 3], [.int 2], [.int 4]] } : Table)
-- `ORDER BY email` names an unknown column.
#guard (sampleUsers.sortRows { column := "email" }).toOption == none
-- A column that mixes types cannot be sorted.
#guard (({ columns := ["x"], rows := [[.int 1], [.str "a"]] } : Table).sortRows
  { column := "x" }).toOption == none

/-- The meaning of a query: `FROM`, then `WHERE`, then `ORDER BY`, then `SELECT`.
Sorting comes before projecting, so a query may sort by a column it does not show. -/
def Query.eval (q : Query) (db : Database) : Except String Table := do
  let source ← match db.lookup q.table with
    | some t => .ok t
    | none   => .error s!"unknown table '{q.table}'"
  let filtered ← match q.filter with
    | some c => source.filterRows c
    | none   => .ok source
  let sorted ← match q.orderBy with
    | some o => filtered.sortRows o
    | none   => .ok filtered
  sorted.project q.select

#guard (queryAll.eval sampleDb).toOption == some sampleUsers
#guard (queryActiveAdults.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"], [.str "Ioana"], [.str "Andrei"]] } : Table)
-- Sorted by `age`, which is not in the result.
#guard (queryNotAndrei.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"], [.str "Ioana"]] } : Table)
-- Grouping the same conditions differently changes the result.
#guard (queryOrAnd.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"], [.str "Andrei"]] } : Table)
#guard (queryGrouped.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"]] } : Table)
-- `SELECT * FROM orders` names an unknown table.
#guard (Query.eval { select := .all, table := "orders" } sampleDb).toOption == none

end MiniSQL
