# Mini-SQL project plan

Implementation language: **Lean 4**.

**Pipeline:** `query text → tokens → AST → evaluator (+ tables from CSV) → result table`

Each feature is a branch, and each task is a commit.

## Design decisions

| Topic | Decision | Why |
|---|---|---|
| Values | `Int`, `String`, `Bool`, no `NULL` | `NULL` needs three-valued logic |
| Tables | Column names + a **list** of rows | SQL keeps duplicates, and `ORDER BY` needs order |
| Errors | `Except String Table` | Unknown columns and type mismatches should give clear messages |
| `FROM` | Included | The brief's example omits it, but `JOIN` needs table names |
| JOIN / GROUP BY | `JOIN` required, `GROUP BY` as a bonus | `JOIN` is just "all row pairs, then filter" |

## Features

### 1. `feature/project-setup`

**Objective:** a project that builds.

- [x] Commit `.gitignore`, adding `.lake/`.
- [x] Initialise the Lake project with a library and an executable.
- [x] Create the module structure: `Value`, `Table`, `Syntax`, `Semantics`, `Parser`, `Csv`.

### 2. `feature/data-model`

**Objective:** represent the data being queried.

- [x] Define `Value`, with equality and printing.
- [x] Define `Row`, `Table` and `Database` (table name → table).
- [x] Write column lookup, which fails if the column is missing.
- [ ] Write value comparison, which rejects mixed types such as `3 < "abc"`.
- [ ] Add a small `users` table and `#guard` checks.

### 3. `feature/abstract-syntax`

**Objective:** describe queries as trees (**required by the brief**).

- [ ] Define `Expr`: a literal or a column.
- [ ] Define `Cond`: comparisons, `AND`, `OR`, `NOT`.
- [ ] Define `Query`: selected columns, table, optional condition, optional ordering.
- [ ] Write 4-5 example queries by hand as ASTs.

### 4. `feature/semantics`

**Objective:** give each query its meaning, a function from database to table (**required by the brief**).

- [ ] Evaluate `Expr` on a row.
- [ ] Evaluate `Cond` on a row.
- [ ] Implement `WHERE` (filter rows).
- [ ] Implement `SELECT` (keep columns, including `*`).
- [ ] Implement `ORDER BY` with `ASC`/`DESC`.
- [ ] Combine them: `FROM → WHERE → ORDER BY → SELECT`.

Sorting before projecting allows ordering by a column that is not displayed. Unlike IMP, there are no loops, so `partial` should not be needed here.

### 5. `feature/parser`

**Objective:** turn text into an AST.

- [ ] Write the grammar, with precedence `NOT` > `AND` > `OR`.
- [ ] Define a `Token` type and the tokenizer, including quoted strings.
- [ ] Write the parser helpers (`expect`, etc.).
- [ ] Parse expressions and comparisons.
- [ ] Parse conditions with precedence and parentheses.
- [ ] Parse full queries and reject leftover tokens.

The course tokenizer silently skips unknown characters. This one should report an error.

### 6. `feature/csv-and-cli`

**Objective:** run queries on real files (**required by the brief**).

- [ ] Parse CSV text into a header and rows.
- [ ] Infer column types: all integers → `Int`, all `true`/`false` → `Bool`, otherwise `String`.
- [ ] Pretty-print tables.
- [ ] Load CSV files and run a query from the command line.
- [ ] Optional: an interactive prompt.

**Milestone:** a working Mini-SQL. Everything after this builds on it.

### 7. `feature/join`

**Objective:** query two tables.

- [ ] Support qualified names (`users.id`) and detect ambiguous ones.
- [ ] Extend the AST with `JOIN ... ON ...`.
- [ ] Implement it as a cross product followed by a filter.
- [ ] Extend the parser.

### 8. `feature/tests-and-examples`

**Objective:** compare results with expected output (**required by the brief**).

- [ ] Create realistic CSVs, such as students, courses and enrolments.
- [ ] Write a runner that compares actual and expected results.
- [ ] Add success cases for every feature.
- [ ] Add error cases: bad syntax, unknown column, type mismatch.
- [ ] Add 4-5 non-trivial example queries.

### 9. `feature/proofs` (optional, but a strong addition)

**Objective:** use Lean to prove properties of the language.

- [ ] `WHERE true` returns the same table.
- [ ] `WHERE` never increases the number of rows.
- [ ] Define a big-step relation for `Cond` and prove the evaluator agrees with it, as in lab 6.

### 10. `feature/documentation`

**Objective:** the documentation, which the brief marks as **mandatory**.

- [ ] Concrete syntax (grammar) and abstract syntax.
- [ ] Semantic rules, one equation per construct.
- [ ] How to run it, with examples.
- [ ] Design decisions and limitations.

### Bonus: `feature/group-by`

**Objective:** summarise groups of rows.

- [ ] Add `GROUP BY` with `COUNT`, `SUM`, `MIN` and `MAX`.

## Workflow

- Merge each branch into `main` only when it builds.
- Add small `#guard` checks along the way instead of saving all testing for feature 8.
- Draft each documentation section while the feature is fresh.
- If time is short, drop the bonus first, then the proofs.
