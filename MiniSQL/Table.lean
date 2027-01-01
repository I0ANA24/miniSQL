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


-- The position of a column, or an error if the table does not have it
def Table.columnIndex (t : Table) (name : String) : Except String Nat :=
  match t.columns.idxOf? name with
  | some i => .ok i
  | none   => .error s!"unknown column '{name}'"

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

end MiniSQL
