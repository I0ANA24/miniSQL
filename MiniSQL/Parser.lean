import MiniSQL.Syntax

/-! From query text to abstract syntax, in two steps: text → tokens → `Query`.

```text
query      ::= SELECT projection FROM name [WHERE cond] [ORDER BY name [ASC | DESC]]
projection ::= * | name {, name}
cond       ::= conj [OR cond]
conj       ::= neg [AND conj]
neg        ::= NOT neg | ( cond ) | expr op expr
expr       ::= name | integer | 'string' | TRUE | FALSE
op         ::= = | == | <> | != | < | <= | > | >=
```

Each level of `cond` binds tighter than the one above it: `NOT`, then `AND`, then `OR`. -/

namespace MiniSQL

/-! ## Tokens -/

/-- The smallest meaningful pieces of a query. -/
inductive Token where
  | keyword : String → Token
  | ident   : String → Token
  | int     : Int → Token
  | str     : String → Token
  | sym     : String → Token
deriving DecidableEq, Repr

/-- How a token is shown in error messages. -/
def Token.describe : Token → String
  | .keyword s => s!"'{s}'"
  | .ident s   => s!"'{s}'"
  | .int n     => s!"'{n}'"
  | .str s     => s!"string '{s}'"
  | .sym s     => s!"'{s}'"

/-- Reserved words, which cannot be used as names. -/
def keywords : List String :=
  ["SELECT", "FROM", "WHERE", "ORDER", "BY", "ASC", "DESC", "AND", "OR", "NOT", "TRUE", "FALSE"]

/-- A word is a keyword in any letter case, otherwise a name. -/
def wordToken (word : String) : Token :=
  if keywords.contains word.toUpper then .keyword word.toUpper else .ident word

/-- Read the rest of a string, after its opening quote. A doubled quote stands for one quote. -/
def readString (acc : List Char) : List Char → Except String (String × List Char)
  | '\'' :: '\'' :: rest => readString ('\'' :: acc) rest
  | '\'' :: rest => .ok (String.ofList acc.reverse, rest)
  | c :: rest => readString (c :: acc) rest
  | [] => .error "unterminated string"

/-- Read the digits at the start of the input as a number. -/
def readNat (input : List Char) : Nat × List Char :=
  let (digits, rest) := input.span Char.isDigit
  ((String.ofList digits).toNat!, rest)

/-- Read one token that starts with `c`, which is not a space.
Two-character symbols are tried first, so `<=` is not read as `<` and `=`. -/
def nextToken (c : Char) (rest : List Char) : Except String (Token × List Char) :=
  match c, rest with
  | '<', '=' :: rest => .ok (.sym "<=", rest)
  | '>', '=' :: rest => .ok (.sym ">=", rest)
  | '<', '>' :: rest => .ok (.sym "<>", rest)
  | '!', '=' :: rest => .ok (.sym "<>", rest)
  | '=', '=' :: rest => .ok (.sym "=", rest)
  | '\'', rest => do
    let (s, rest) ← readString [] rest
    return (.str s, rest)
  | c, rest =>
    if ['=', '<', '>', '(', ')', ',', '*'].contains c then
      .ok (.sym (String.singleton c), rest)
    else if c.isDigit then
      let (n, rest) := readNat (c :: rest)
      .ok (.int n, rest)
    else if c == '-' && rest.head?.any Char.isDigit then
      let (n, rest) := readNat rest
      .ok (.int (-(n : Int)), rest)
    else if c.isAlpha || c == '_' then
      let (word, rest) := (c :: rest).span (fun c => c.isAlphanum || c == '_')
      .ok (wordToken (String.ofList word), rest)
    else
      .error s!"unexpected character '{c}'"

/-- Split characters into tokens, skipping spaces between them. -/
partial def tokenizeChars : List Char → Except String (List Token)
  | [] => .ok []
  | c :: rest =>
    if c.isWhitespace then
      tokenizeChars rest
    else do
      let (tok, rest) ← nextToken c rest
      let toks ← tokenizeChars rest
      return tok :: toks

/-- Split query text into tokens. -/
def tokenize (input : String) : Except String (List Token) :=
  tokenizeChars input.toList

/-- The message of a failed result, used in checks. -/
def errorMessage {α : Type} : Except String α → Option String
  | .ok _    => none
  | .error e => some e

#guard (tokenize "select age>=-18").toOption
  == some ([.keyword "SELECT", .ident "age", .sym ">=", .int (-18)] : List Token)
#guard (tokenize "user_id2 != 'it''s  ok'").toOption
  == some ([.ident "user_id2", .sym "<>", .str "it's  ok"] : List Token)
#guard (tokenize " \n ").toOption == some ([] : List Token)
#guard errorMessage (tokenize "name = 'Ana") == some "unterminated string"
#guard errorMessage (tokenize "age # 18") == some "unexpected character '#'"

/-! ## Parser helpers -/

/-- A parser reads some tokens and returns a result with the remaining tokens, or an error. -/
abbrev Parser (α : Type) := List Token → Except String (α × List Token)

/-- What comes next in the input, for error messages. -/
def found : List Token → String
  | []       => "end of input"
  | tok :: _ => tok.describe

/-- Require one specific token. -/
def expect (t : Token) : Parser Unit := fun toks =>
  match toks with
  | tok :: rest =>
    if tok == t then .ok ((), rest)
    else .error s!"expected {t.describe}, got {tok.describe}"
  | [] => .error s!"expected {t.describe}, got end of input"

/-- Parse a name. `kind` says what it names, for error messages. -/
def parseName (kind : String) : Parser String := fun toks =>
  match toks with
  | .ident x :: rest => .ok (x, rest)
  | _ => .error s!"expected a {kind} name, got {found toks}"

/-! ## Conditions -/

/-- Parse a column or a literal. -/
def parseExpr : Parser Expr := fun toks =>
  match toks with
  | .ident x :: rest         => .ok (.col x, rest)
  | .int n :: rest           => .ok (.lit (.int n), rest)
  | .str s :: rest           => .ok (.lit (.str s), rest)
  | .keyword "TRUE" :: rest  => .ok (.lit (.bool true), rest)
  | .keyword "FALSE" :: rest => .ok (.lit (.bool false), rest)
  | _ => .error s!"expected a column or a value, got {found toks}"

/-- Parse a comparison operator. -/
def parseCmpOp : Parser CmpOp := fun toks =>
  match toks with
  | .sym "=" :: rest  => .ok (.eq, rest)
  | .sym "<>" :: rest => .ok (.ne, rest)
  | .sym "<" :: rest  => .ok (.lt, rest)
  | .sym "<=" :: rest => .ok (.le, rest)
  | .sym ">" :: rest  => .ok (.gt, rest)
  | .sym ">=" :: rest => .ok (.ge, rest)
  | _ => .error s!"expected a comparison operator, got {found toks}"

/-- Parse `expr op expr`. -/
def parseComparison : Parser Cond := fun toks => do
  let (l, rest)  ← parseExpr toks
  let (op, rest) ← parseCmpOp rest
  let (r, rest)  ← parseExpr rest
  return (.cmp op l r, rest)

mutual
  /-- Parse a negation, a condition in parentheses, or a comparison. -/
  partial def parseNeg : Parser Cond := fun toks =>
    match toks with
    | .keyword "NOT" :: rest => do
      let (c, rest) ← parseNeg rest
      return (.not c, rest)
    | .sym "(" :: rest => do
      let (c, rest) ← parseCond rest
      let (_, rest) ← expect (.sym ")") rest
      return (c, rest)
    | _ => parseComparison toks

  /-- Parse negations joined by `AND`. -/
  partial def parseConj : Parser Cond := fun toks => do
    let (p, rest) ← parseNeg toks
    match rest with
    | .keyword "AND" :: rest => do
      let (q, rest) ← parseConj rest
      return (.and p q, rest)
    | _ => return (p, rest)

  /-- Parse a full condition: conjunctions joined by `OR`. -/
  partial def parseCond : Parser Cond := fun toks => do
    let (p, rest) ← parseConj toks
    match rest with
    | .keyword "OR" :: rest => do
      let (q, rest) ← parseCond rest
      return (.or p q, rest)
    | _ => return (p, rest)
end

/-! ## Queries -/

/-- Parse one or more column names separated by commas. -/
partial def parseNames : Parser (List String) := fun toks => do
  let (x, rest) ← parseName "column" toks
  match rest with
  | .sym "," :: rest => do
    let (xs, rest) ← parseNames rest
    return (x :: xs, rest)
  | _ => return ([x], rest)

/-- Parse what follows `SELECT`. -/
def parseProjection : Parser Projection := fun toks =>
  match toks with
  | .sym "*" :: rest => .ok (.all, rest)
  | _ => do
    let (names, rest) ← parseNames toks
    return (.cols names, rest)

/-- Parse an optional `WHERE` clause. -/
def parseWhere : Parser (Option Cond) := fun toks =>
  match toks with
  | .keyword "WHERE" :: rest => do
    let (c, rest) ← parseCond rest
    return (some c, rest)
  | _ => .ok (none, toks)

/-- Parse an optional sorting direction, ascending if missing. -/
def parseDirection : Parser Direction := fun toks =>
  match toks with
  | .keyword "ASC" :: rest  => .ok (.asc, rest)
  | .keyword "DESC" :: rest => .ok (.desc, rest)
  | _ => .ok (.asc, toks)

/-- Parse an optional `ORDER BY` clause. -/
def parseOrderBy : Parser (Option OrderBy) := fun toks =>
  match toks with
  | .keyword "ORDER" :: rest => do
    let (_, rest)   ← expect (.keyword "BY") rest
    let (col, rest) ← parseName "column" rest
    let (dir, rest) ← parseDirection rest
    return (some { column := col, direction := dir }, rest)
  | _ => .ok (none, toks)

/-- Parse a query, clause by clause. -/
def parseQuery : Parser Query := fun toks => do
  let (_, rest)     ← expect (.keyword "SELECT") toks
  let (proj, rest)  ← parseProjection rest
  let (_, rest)     ← expect (.keyword "FROM") rest
  let (name, rest)  ← parseName "table" rest
  let (cond, rest)  ← parseWhere rest
  let (order, rest) ← parseOrderBy rest
  return ({ select := proj, table := name, filter := cond, orderBy := order }, rest)

/-- Turn query text into a `Query`. The whole text must be used. -/
def parse (input : String) : Except String Query := do
  let toks ← tokenize input
  let (q, rest) ← parseQuery toks
  if rest.isEmpty then
    return q
  else
    throw s!"unexpected {found rest} after the query"

-- The example queries from `Syntax.lean`, now written as text.
#guard (parse "SELECT * FROM users").toOption == some queryAll
#guard (parse "SELECT name FROM users WHERE age > 18 AND active = true").toOption
  == some queryActiveAdults
#guard (parse "SELECT name FROM users WHERE NOT name = 'Andrei' ORDER BY age DESC").toOption
  == some queryNotAndrei
#guard (parse "SELECT name FROM users WHERE age < 18 OR name = 'Maria' AND active = true").toOption
  == some queryOrAnd
#guard (parse
    "SELECT name FROM users WHERE (age < 18 OR name = 'Maria') AND active = true").toOption
  == some queryGrouped
-- Keywords ignore case, `==` means `=`, and spacing does not matter.
#guard (parse "select name\nfrom users where age>18 and active==TRUE").toOption
  == some queryActiveAdults
-- `NOT` applies only to the comparison after it, not to the whole `AND`.
#guard (parse "SELECT * FROM t WHERE NOT a = 1 AND b = 2").toOption
  == (parse "SELECT * FROM t WHERE (NOT a = 1) AND b = 2").toOption
#guard (parse "SELECT * FROM t WHERE NOT a = 1 AND b = 2").toOption
  != (parse "SELECT * FROM t WHERE NOT (a = 1 AND b = 2)").toOption
#guard (parse "SELECT id, name FROM users ORDER BY id").toOption
  == some ({
    select  := .cols ["id", "name"]
    table   := "users"
    orderBy := some { column := "id" } } : Query)

#guard errorMessage (parse "") == some "expected 'SELECT', got end of input"
#guard errorMessage (parse "SELECT name users") == some "expected 'FROM', got 'users'"
#guard errorMessage (parse "SELECT name, FROM users") == some "expected a column name, got 'FROM'"
#guard errorMessage (parse "SELECT 'name' FROM users")
  == some "expected a column name, got string 'name'"
#guard errorMessage (parse "SELECT * FROM users WHERE age")
  == some "expected a comparison operator, got end of input"
#guard errorMessage (parse "SELECT * FROM users WHERE (age > 18")
  == some "expected ')', got end of input"
#guard errorMessage (parse "SELECT * FROM users LIMIT 5")
  == some "unexpected 'LIMIT' after the query"

end MiniSQL
