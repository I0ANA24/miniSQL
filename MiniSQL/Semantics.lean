import MiniSQL.Table
import MiniSQL.Syntax

/-! The evaluator: the meaning of a query as a function from database to table. -/

namespace MiniSQL

def Expr.eval (e : Expr) (t : Table) (row : Row) : Except String Value :=
  match e with
  | .lit v    => .ok v
  | .col name => t.getValue row name

#guard (sampleUsers.rows.mapM (Expr.eval (.col "age") sampleUsers)).toOption
  == some [Value.int 22, Value.int 17, Value.int 20, Value.int 25]
#guard (sampleUsers.rows.mapM (Expr.eval (.col "email") sampleUsers)).toOption == none

-- Whether an operator accepts the result of a comparison.
def CmpOp.holds : CmpOp → Ordering → Bool
  | .eq, o => o.isEq
  | .ne, o => o.isNe
  | .lt, o => o.isLT
  | .le, o => o.isLE
  | .gt, o => o.isGT
  | .ge, o => o.isGE

-- Both sides of `AND` and `OR` are always evaluated, so an error is never hidden.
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
-- `id = '3'` mixes types.
#guard (sampleUsers.rows.mapM
    (Cond.eval (.cmp .eq (.col "id") (.lit (.str "3"))) sampleUsers)).toOption == none

-- `WHERE`
def Table.filterRows (t : Table) (c : Cond) : Except String Table := do
  let kept ← t.rows.filterM (c.eval t)
  return { t with rows := kept }

#guard (sampleUsers.filterRows (.cmp .eq (.col "name") (.lit (.str "Andrei")))).toOption
  == some ({ sampleUsers with rows := [
    [.int 2, .str "Andrei", .int 17, .bool false],
    [.int 4, .str "Andrei", .int 25, .bool true]] } : Table)

-- `SELECT`. The names are checked first, in case the table has no rows.
def Table.project (t : Table) (p : Projection) : Except String Table :=
  match p with
  | .all => .ok t
  | .cols names => do
    let _ ← names.mapM t.columnIndex
    let rows ← t.rows.mapM (fun row => names.mapM (t.getValue row))
    return { columns := names, rows := rows }

#guard (sampleUsers.project (.cols ["name", "id"])).toOption
  == some ({ columns := ["name", "id"], rows := [
    [.str "Maria",  .int 1],
    [.str "Andrei", .int 2],
    [.str "Ioana",  .int 3],
    [.str "Andrei", .int 4]] } : Table)
#guard (sampleUsers.project (.cols ["email"])).toOption == none

-- Whether a value can be placed before another. Equal values keep their original order.
def Direction.allows : Direction → Ordering → Bool
  | .asc,  o => o.isLE
  | .desc, o => o.isGE

-- Insert a row into an already sorted list.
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

-- `ORDER BY`, using insertion sort.
def Table.sortRows (t : Table) (o : OrderBy) : Except String Table := do
  let _ ← t.columnIndex o.column
  let sorted ← t.rows.foldrM (insertRow o.direction (t.getValue · o.column)) []
  return { t with rows := sorted }

#guard (sampleUsers.sortRows { column := "age" } >>= (·.project (.cols ["id"]))).toOption
  == some ({ columns := ["id"], rows := [[.int 2], [.int 3], [.int 1], [.int 4]] } : Table)
#guard (sampleUsers.sortRows { column := "name", direction := .desc }
    >>= (·.project (.cols ["id"]))).toOption
  == some ({ columns := ["id"], rows := [[.int 1], [.int 3], [.int 2], [.int 4]] } : Table)

def Database.findTable (db : Database) (name : String) : Except String Table :=
  match db.lookup name with
  | some t => .ok t
  | none   => .error s!"unknown table '{name}'"

-- Put the table name in front of every column: `id` becomes `users.id`.
def Table.qualify (t : Table) (name : String) : Table :=
  { t with columns := t.columns.map (fun c => name ++ "." ++ c) }

-- Every row of `a` paired with every row of `b`.
def Table.cross (a b : Table) : Table where
  columns := a.columns ++ b.columns
  rows := a.rows.flatMap (fun r => b.rows.map (fun s => r ++ s))

#guard (sampleUsers.cross sampleOrders).rows.length == 12

-- `FROM` and `JOIN`: a cross product, then a filter.
def Query.source (q : Query) (db : Database) : Except String Table := do
  let left ← db.findTable q.table
  match q.join with
  | none => return left
  | some j =>
    let right ← db.findTable j.table
    ((left.qualify q.table).cross (right.qualify j.table)).filterRows j.cond

-- Sorting comes before `SELECT`, so a query can sort by a column it does not show.
def Query.eval (q : Query) (db : Database) : Except String Table := do
  let source ← q.source db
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
#guard (queryNotAndrei.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"], [.str "Ioana"]] } : Table)
#guard (queryOrAnd.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"], [.str "Andrei"]] } : Table)
#guard (queryGrouped.eval sampleDb).toOption
  == some ({ columns := ["name"], rows := [[.str "Maria"]] } : Table)
#guard (queryJoin.eval sampleDb).toOption
  == some ({ columns := ["name", "product"], rows := [
    [.str "Maria", .str "Laptop"],
    [.str "Maria", .str "Mouse"],
    [.str "Ioana", .str "Phone"]] } : Table)
-- After the JOIN, `id` could be `users.id` or `orders.id`.
#guard (Query.eval { queryJoin with select := .cols ["id"] } sampleDb).toOption == none
#guard (Query.eval { select := .all, table := "products" } sampleDb).toOption == none

end MiniSQL
