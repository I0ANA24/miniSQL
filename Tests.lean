import MiniSQL

open MiniSQL

-- Each test is a query and the lines it should give.
def tests : List (String × List String) := [
  ("SELECT * FROM courses",
    ["1,Logic,6", "2,Databases,5", "3,Networks,4"]),
  ("SELECT name FROM students WHERE year = 2",
    ["Bogdan", "Carmen"]),
  ("SELECT name FROM students WHERE name <> 'Ana' AND year <= 1",
    ["Elena"]),
  ("SELECT name, year FROM students WHERE budget = true AND NOT year = 1",
    ["Carmen,2", "Dan,3"]),
  ("SELECT name FROM students WHERE year = 1 OR year = 3 AND budget = true",
    ["Ana", "Dan", "Elena"]),
  ("SELECT name FROM students WHERE (year = 1 OR year = 3) AND budget = true",
    ["Ana", "Dan"]),
  ("SELECT name FROM students WHERE year > 3",
    []),
  ("SELECT title FROM courses ORDER BY credits",
    ["Networks", "Databases", "Logic"]),
  ("SELECT name FROM students ORDER BY year DESC",
    ["Dan", "Florin", "Bogdan", "Carmen", "Ana", "Elena"]),

  -- Longer queries
  ("SELECT name, grade FROM students JOIN enrolments ON students.id = student_id
    WHERE grade >= 8 ORDER BY grade DESC",
    ["Carmen,10", "Ana,9", "Florin,9", "Dan,8"]),
  ("SELECT name, course_id, grade FROM students JOIN enrolments ON students.id = student_id
    WHERE grade < 5",
    ["Dan,3,4"]),
  ("SELECT name FROM students JOIN enrolments ON students.id = student_id AND course_id = 1
    WHERE budget = false",
    ["Bogdan", "Elena"]),
  ("SELECT student_id, title FROM enrolments JOIN courses ON course_id = courses.id
    WHERE credits > 4 AND grade > 6 ORDER BY title",
    ["2,Databases", "3,Databases", "4,Databases", "1,Logic"]),

  -- Errors
  ("SELECT name students",
    ["Error: expected FROM, got students"]),
  ("SELECT name FROM students WHERE year >",
    ["Error: expected a column or a value, got end of input"]),
  ("SELECT name FROM students LIMIT 2",
    ["Error: unexpected LIMIT after the query"]),
  ("SELECT * FROM teachers",
    ["Error: unknown table 'teachers'"]),
  ("SELECT age FROM students",
    ["Error: unknown column 'age'"]),
  ("SELECT id FROM students JOIN courses ON year = credits",
    ["Error: ambiguous column 'id'"]),
  ("SELECT name FROM students WHERE year = 'two'",
    ["Error: cannot compare Int with String"])
]

def resultLines (db : Database) (query : String) : List String :=
  match runQuery db query with
  | .ok t    => t.rows.map (fun r => ",".intercalate (r.map toString))
  | .error e => [s!"Error: {e}"]

def main : IO UInt32 := do
  let files := ["examples/students.csv", "examples/courses.csv", "examples/enrolments.csv"]
  let db ← files.mapM loadTable
  let mut failed := 0
  for (query, expected) in tests do
    let actual := resultLines db query
    if actual == expected then
      IO.println s!"ok    {query}"
    else
      failed := failed + 1
      IO.println s!"FAIL  {query}\n      expected {expected}\n      got      {actual}"
  IO.println s!"{failed} of {tests.length} tests failed"
  return if failed == 0 then 0 else 1
