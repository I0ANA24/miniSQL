import MiniSQL.Semantics
import MiniSQL.Parser
import MiniSQL.Csv

/-! Loading files and running queries given as text. -/

namespace MiniSQL

-- The table is named after its file: `examples/users.csv` becomes `users`.
def loadTable (path : String) : IO (String × Table) := do
  let text ← IO.FS.readFile path
  let name := (System.FilePath.mk path).fileStem.getD path
  match parseCsv text with
  | .ok t    => return (name, t)
  | .error e => throw (IO.userError s!"{path}: {e}")

def runQuery (db : Database) (text : String) : Except String Table := do
  let q ← parse text
  q.eval db

end MiniSQL
