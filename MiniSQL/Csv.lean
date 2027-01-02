import MiniSQL.Table

/-! Reading tables from CSV text and printing them. -/

namespace MiniSQL

inductive ColType where
  | int | bool | str

def splitLine (line : String) : List String :=
  (line.splitOn ",").map (fun s => s.trimAscii.toString)

-- The type that fits every cell of a column.
def columnType (cells : List String) : ColType :=
  if cells.all (fun s => s.isInt) then .int
  else if cells.all (fun s => s == "true" || s == "false") then .bool
  else .str

def parseCell (type : ColType) (s : String) : Value :=
  match type with
  | .int  => .int s.toInt!
  | .bool => .bool (s == "true")
  | .str  => .str s

def parseCsv (text : String) : Except String Table := do
  let lines := (text.splitOn "\n").map splitLine
  match lines.filter (fun l => l != [""]) with
  | [] => throw "the file is empty"
  | header :: rows =>
    if rows.any (fun r => r.length != header.length) then
      throw "a row has the wrong number of values"
    let types := (List.range header.length).map (fun i =>
      columnType (rows.map (fun r => r[i]!)))
    return { columns := header, rows := rows.map (fun r => List.zipWith parseCell types r) }

#guard (parseCsv "id,name,age,active
1,Maria,22,true
2,Andrei,17,false
3,Ioana,20,true
4,Andrei,25,true
").toOption == some sampleUsers
#guard (parseCsv "id,name\n1").toOption == none

-- Add spaces until the text has length `n`.
def pad (n : Nat) (s : String) : String :=
  s.pushn ' ' (n - s.length)

def Table.render (t : Table) : String :=
  let rows := t.rows.map (fun r => r.map toString)
  let widths := (List.range t.columns.length).map (fun i =>
    ((t.columns :: rows).map (fun r => r[i]!.length)).foldl max 0)
  let showRow := fun (r : List String) => " | ".intercalate (List.zipWith pad widths r)
  let line := "-+-".intercalate (widths.map (fun n => "".pushn '-' n))
  "\n".intercalate (showRow t.columns :: line :: rows.map showRow)

#guard ({ columns := ["id", "name"], rows := [[.int 1, .str "Ana"]] } : Table).render
  == "id | name\n---+-----\n1  | Ana "

end MiniSQL
