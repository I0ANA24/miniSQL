import MiniSQL

open MiniSQL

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

def main (args : List String) : IO Unit := do
  match args with
  | query :: files =>
    let db ← files.mapM loadTable
    match runQuery db query with
    | .ok t    => IO.println t.render
    | .error e => IO.println s!"Error: {e}"
  | [] => IO.println "Usage: minisql \"<query>\" <file.csv> ..."
