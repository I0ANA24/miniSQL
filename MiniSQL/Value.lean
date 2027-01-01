/-! Values stored in table cells, and how to compare them. -/

namespace MiniSQL

/-- The contents of one table cell. There is no `NULL`. -/
inductive Value where
  | int  : Int → Value
  | str  : String → Value
  | bool : Bool → Value
deriving DecidableEq, Repr

/-- How a value is shown to the user in a result table. -/
instance : ToString Value where
  toString v := match v with
    | .int n  => toString n
    | .str s  => s
    | .bool b => toString b

#guard Value.int 3 == Value.int 3
#guard Value.int 3 != Value.str "3"
#guard toString (Value.int (-5)) == "-5"
#guard toString (Value.str "Ana") == "Ana"
#guard toString (Value.bool true) == "true"

end MiniSQL
