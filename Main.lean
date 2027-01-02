import MiniSQL

open MiniSQL

def main (args : List String) : IO Unit := do
  match args with
  | query :: files =>
    let db ← files.mapM loadTable
    match runQuery db query with
    | .ok t    => IO.println t.render
    | .error e => IO.println s!"Error: {e}"
  | [] => IO.println "Usage: minisql \"<query>\" <file.csv> ..."
