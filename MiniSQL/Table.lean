import MiniSQL.Value

/-! Rows, tables and databases. -/

namespace MiniSQL

-- One value per column, in the same order as the table's columns.
abbrev Row := List Value

-- Column names and a list of rows. Duplicate rows are allowed, and order matters.
structure Table where
  columns : List String
  rows: List Row
deriving DecidableEq, Repr

-- Tables paired with their names.
abbrev Database := List (String × Table)

-- Every row has exactly one value per column
def Table.wellFormed (t : Table) : Bool :=
  t.rows.all (fun row => row.length == t.columns.length)

#guard ({ columns := ["id", "name"], rows := [[.int 1, .str "Ana"]] } : Table).wellFormed
#guard !({ columns := ["id", "name"], rows := [[.int 1]] } : Table).wellFormed


-- After a JOIN, the column `users.id` can also be called just `id`.
def sameColumn (name column : String) : Bool :=
  column == name || column.endsWith ("." ++ name)

-- The position of a column, or an error if the name matches no column or several
def Table.columnIndex (t : Table) (name : String) : Except String Nat :=
  match (List.range t.columns.length).filter (fun i => sameColumn name t.columns[i]!) with
  | [i] => .ok i
  | []  => .error s!"unknown column '{name}'"
  | _   => .error s!"ambiguous column '{name}'"

-- The value a row holds in the named column
def Table.getValue (t : Table) (row : Row) (name : String) : Except String Value := do
  let i ← t.columnIndex name
  match row[i]? with
  | some v => return v
  | none   => throw s!"row has no value for column '{name}'"

#guard (({ columns := ["id", "name"], rows := [] } : Table).columnIndex "name").toOption == some 1
#guard (({ columns := ["id", "name"], rows := [] } : Table).columnIndex "age").toOption == none
#guard (({ columns := ["id", "name"], rows := [] } : Table).getValue
  [.int 1, .str "Ana"] "name").toOption == some (Value.str "Ana")
#guard (({ columns := ["users.id", "orders.id", "orders.product"], rows := [] } : Table).columnIndex
  "product").toOption == some 2
#guard (({ columns := ["users.id", "orders.id"], rows := [] } : Table).columnIndex
  "id").toOption == none



/-- A small table used in checks and examples. -/
def sampleUsers : Table where
  columns := ["id", "name", "age", "active"]
  rows := [
    [.int 1, .str "Maria",  .int 22, .bool true],
    [.int 2, .str "Andrei", .int 17, .bool false],
    [.int 3, .str "Ioana",  .int 20, .bool true],
    [.int 4, .str "Andrei", .int 25, .bool true]
  ]

def sampleOrders : Table where
  columns := ["id", "user_id", "product"]
  rows := [
    [.int 1, .int 1, .str "Laptop"],
    [.int 2, .int 3, .str "Phone"],
    [.int 3, .int 1, .str "Mouse"]
  ]

def sampleDb : Database := [("users", sampleUsers), ("orders", sampleOrders)]

#guard sampleUsers.wellFormed
#guard (sampleUsers.columnIndex "age").toOption == some 2
#guard (sampleUsers.columnIndex "email").toOption == none
#guard sampleDb.lookup "users" == some sampleUsers
#guard (sampleDb.lookup "products").isNone

-- Reading one column from every row, as `SELECT name` will do.
#guard (sampleUsers.rows.mapM (sampleUsers.getValue · "name")).toOption
  == some [Value.str "Maria", Value.str "Andrei", Value.str "Ioana", Value.str "Andrei"]

end MiniSQL
