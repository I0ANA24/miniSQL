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

end MiniSQL
