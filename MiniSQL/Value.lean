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

-- The name of a value's type, used in error messages.
def Value.typeName : Value → String
  | .int _  => "Int"
  | .str _  => "String"
  | .bool _ => "Bool"


-- Compare two values of the same type. Mixed types are an error.
def Value.cmp : Value → Value → Except String Ordering
  | .int a,  .int b  => .ok (compare a b)
  | .str a,  .str b  => .ok (compare a b)
  | .bool a, .bool b => .ok (compare a b)
  | a, b => .error s!"cannot compare {a.typeName} with {b.typeName}"

#guard (Value.cmp (.int 3) (.int 5)).toOption == some Ordering.lt
#guard (Value.cmp (.str "b") (.str "a")).toOption == some Ordering.gt
#guard (Value.cmp (.bool true) (.bool true)).toOption == some Ordering.eq
#guard (Value.cmp (.str "10") (.str "9")).toOption == some Ordering.lt
#guard (Value.cmp (.int 3) (.str "abc")).toOption == none

end MiniSQL
