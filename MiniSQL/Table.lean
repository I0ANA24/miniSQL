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

end MiniSQL
