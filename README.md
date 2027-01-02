# Mini-SQL

A small SQL-like language written in Lean 4. It runs queries on tables loaded from CSV files.

```text
query text → tokens → syntax tree → evaluator (+ tables from CSV) → result table
```

## How to run it

You need Lean 4, installed with [elan](https://github.com/leanprover/elan). The version is in `lean-toolchain`.

```bash
lake build
lake exe minisql "<query>" <file.csv> ...
lake test
```

Each table is named after its file, so `examples/students.csv` becomes `students`.

The first line of a CSV file has the column names. A column is `Int` if all its values are integers, `Bool` if they are all `true` or `false`, and `String` otherwise.

## Examples

Students who are in year 1 or 3 and have a budget place:

```bash
lake exe minisql "SELECT name, year FROM students WHERE (year = 1 OR year = 3) AND budget = true" examples/students.csv
```

```text
name | year
-----+-----
Ana  | 1
Dan  | 3
```

Grades of at least 8, highest first:

```bash
lake exe minisql "SELECT name, grade FROM students JOIN enrolments ON students.id = student_id WHERE grade >= 8 ORDER BY grade DESC" examples/students.csv examples/enrolments.csv
```

```text
name   | grade
-------+------
Carmen | 10
Ana    | 9
Florin | 9
Dan    | 8
```

A wrong query gives an error message:

```bash
lake exe minisql "SELECT age FROM students" examples/students.csv
```

```text
Error: unknown column 'age'
```

More queries, with their expected results, are in `Tests.lean`.

## Concrete syntax

`[ ]` means optional and `{ }` means zero or more times.

```text
query ::= SELECT names FROM name [JOIN name ON cond] [WHERE cond] [ORDER BY name [ASC | DESC]]
names ::= * | name {, name}
cond  ::= conj [OR cond]
conj  ::= neg [AND conj]
neg   ::= NOT neg | ( cond ) | expr op expr
expr  ::= name | integer | 'string' | TRUE | FALSE
op    ::= = | == | <> | != | < | <= | > | >=
```

- `NOT` binds tighter than `AND`, which binds tighter than `OR`.
- Keywords can be written in any letter case. Names are case-sensitive.
- A name starts with a letter and can contain letters, digits, `_` and `.`.
- `==` means the same as `=`, and `!=` the same as `<>`.

## Abstract syntax

The definitions are in `MiniSQL/Syntax.lean`.

```lean
inductive Value where   -- in `MiniSQL/Value.lean`
  | int  : Int → Value
  | str  : String → Value
  | bool : Bool → Value

inductive Expr where
  | lit : Value → Expr
  | col : String → Expr

inductive CmpOp where
  | eq | ne | lt | le | gt | ge

inductive Cond where
  | cmp : CmpOp → Expr → Expr → Cond
  | and : Cond → Cond → Cond
  | or  : Cond → Cond → Cond
  | not : Cond → Cond

inductive Projection where
  | all  : Projection
  | cols : List String → Projection

inductive Direction where
  | asc | desc

structure OrderBy where
  column    : String
  direction : Direction := .asc

structure Join where
  table : String
  cond  : Cond

structure Query where
  select  : Projection
  table   : String
  join    : Option Join := none
  filter  : Option Cond := none
  orderBy : Option OrderBy := none
```

For example, `SELECT name FROM users WHERE NOT name = 'Andrei' ORDER BY age DESC` becomes:

```lean
{ select  := .cols ["name"]
  table   := "users"
  filter  := some (.not (.cmp .eq (.col "name") (.lit (.str "Andrei"))))
  orderBy := some { column := "age", direction := .desc } }
```

## Semantics

A query is a function from a database to a table, or to an error. A table has a list of column names and a list of rows. The definitions are in `MiniSQL/Semantics.lean`.

### Expressions

The value of an expression on a row `r` of a table `t`:

```text
⟦v⟧ t r = v
⟦x⟧ t r = the value of r in column x     (error if x is unknown or ambiguous)
```

### Conditions

`c ⇓ v` means that the condition `c` has the value `v` on the current row.

```text
⟦e1⟧ t r = a    ⟦e2⟧ t r = b    a and b have the same type
----------------------------------------------------------
                e1 op e2 ⇓ (a op b)

c1 ⇓ a    c2 ⇓ b         c1 ⇓ a    c2 ⇓ b           c ⇓ a
------------------       -----------------       ------------
c1 AND c2 ⇓ a && b       c1 OR c2 ⇓ a || b       NOT c ⇓ !a
```

There is no rule for comparing different types, so `3 < 'abc'` is an error. Both sides of `AND` and `OR` are always evaluated, so an error is never hidden.

### Queries

```text
⟦FROM a⟧ db             = the table named a in db     (error if there is none)
⟦FROM a JOIN b ON c⟧ db = the rows r ++ s, with r from a and s from b, for which c is true
⟦WHERE c⟧ t             = the rows of t for which c is true, in the same order
⟦ORDER BY x d⟧ t        = the rows of t sorted by column x in direction d
⟦SELECT *⟧ t            = t
⟦SELECT x1, ..., xn⟧ t  = the columns x1, ..., xn of t, in this order
```

A full query applies them in this order, skipping the clauses that are missing:

```text
FROM / JOIN → WHERE → ORDER BY → SELECT
```

After a `JOIN`, columns are named `table.column`. The short name also works if only one column matches it.

## Proofs

`MiniSQL/Proofs.lean` proves that:

- `WHERE` returns the same table if the condition is true on every row (`filterRows_true`);
- `WHERE` never adds rows (`filterRows_length`);
- the evaluator for conditions agrees with the big-step rules above (`eval_iff_condEval`).

## Design decisions

- **No `NULL`.** It would need a third truth value besides true and false.
- **Rows are a list, not a set.** SQL keeps duplicate rows, and `ORDER BY` needs an order.
- **Errors are values.** Functions return `Except String ...`, so a wrong query gives a message.
- **Sorting comes before `SELECT`.** A query can sort by a column it does not show.
- **`JOIN` is a cross product followed by a filter.** This is simple, but slow on large tables.

## Limitations

- A query can have only one `JOIN`, and tables cannot be renamed with `AS`.
- There is no `GROUP BY`, arithmetic or nested query.
- `table.column` names work only in queries with a `JOIN`.
- Strings cannot contain `'`, and CSV values cannot contain commas.
- Keywords cannot be used as column names.
- An unknown column in `WHERE` is not reported if the table has no rows.
- Sorting uses insertion sort, which is slow on large tables.

## Files

| File | Contents |
|---|---|
| `MiniSQL/Value.lean` | Values and how to compare them |
| `MiniSQL/Table.lean` | Rows, tables and databases |
| `MiniSQL/Syntax.lean` | Abstract syntax |
| `MiniSQL/Semantics.lean` | The evaluator |
| `MiniSQL/Parser.lean` | Tokenizer and parser |
| `MiniSQL/Csv.lean` | Reading CSV text and printing tables |
| `MiniSQL/Run.lean` | Loading files and running query text |
| `MiniSQL/Proofs.lean` | Proofs |
| `Main.lean` | The command line program |
| `Tests.lean` | The test suite |
