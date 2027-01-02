import MiniSQL.Syntax

/-! From query text to abstract syntax: text → tokens → `Query`.

```text
query ::= SELECT names FROM name [JOIN name ON cond] [WHERE cond] [ORDER BY name [ASC | DESC]]
names ::= * | name {, name}
cond  ::= conj [OR cond]
conj  ::= neg [AND conj]
neg   ::= NOT neg | ( cond ) | expr op expr
expr  ::= name | integer | 'string' | TRUE | FALSE
op    ::= = | == | <> | != | < | <= | > | >=
``` -/

namespace MiniSQL

inductive Token where
  | keyword : String → Token
  | ident   : String → Token
  | int     : Int → Token
  | str     : String → Token
  | sym     : String → Token
deriving DecidableEq, Repr

def Token.describe : Token → String
  | .keyword s => s
  | .ident s   => s
  | .int n     => toString n
  | .str s     => s!"'{s}'"
  | .sym s     => s

def keywords : List String :=
  ["SELECT", "FROM", "WHERE", "ORDER", "BY", "ASC", "DESC", "AND", "OR", "NOT", "TRUE", "FALSE",
   "JOIN", "ON"]

-- Keywords can be written in any letter case.
def wordToken (word : String) : Token :=
  if keywords.contains word.toUpper then .keyword word.toUpper else .ident word

def readNat (input : List Char) : Nat × List Char :=
  let (digits, rest) := input.span Char.isDigit
  ((String.ofList digits).toNat!, rest)

-- Read one token that starts with `c`. Two-character symbols are tried first.
def nextToken (c : Char) (rest : List Char) : Except String (Token × List Char) :=
  match c, rest with
  | '<', '=' :: rest => .ok (.sym "<=", rest)
  | '>', '=' :: rest => .ok (.sym ">=", rest)
  | '<', '>' :: rest => .ok (.sym "<>", rest)
  | '!', '=' :: rest => .ok (.sym "<>", rest)
  | '=', '=' :: rest => .ok (.sym "=", rest)
  | '\'', rest =>
    match rest.span (fun c => c != '\'') with
    | (s, _ :: rest) => .ok (.str (String.ofList s), rest)
    | (_, [])        => .error "unterminated string"
  | c, rest =>
    if ['=', '<', '>', '(', ')', ',', '*'].contains c then
      .ok (.sym (String.singleton c), rest)
    else if c.isDigit then
      let (n, rest) := readNat (c :: rest)
      .ok (.int n, rest)
    else if c == '-' && rest.head?.any Char.isDigit then
      let (n, rest) := readNat rest
      .ok (.int (-(n : Int)), rest)
    else if c.isAlpha then
      let (word, rest) := (c :: rest).span (fun c => c.isAlphanum || c == '_' || c == '.')
      .ok (wordToken (String.ofList word), rest)
    else
      .error s!"unexpected character '{c}'"

partial def tokenizeChars : List Char → Except String (List Token)
  | [] => .ok []
  | c :: rest =>
    if c.isWhitespace then
      tokenizeChars rest
    else do
      let (tok, rest) ← nextToken c rest
      let toks ← tokenizeChars rest
      return tok :: toks

def tokenize (input : String) : Except String (List Token) :=
  tokenizeChars input.toList

#guard (tokenize "select age >= -18").toOption
  == some ([.keyword "SELECT", .ident "age", .sym ">=", .int (-18)] : List Token)
#guard (tokenize "age # 18").toOption == none

-- A parser returns its result and the tokens that are left.
abbrev Parser (α : Type) := List Token → Except String (α × List Token)

-- What comes next, for error messages.
def found : List Token → String
  | []       => "end of input"
  | tok :: _ => tok.describe

def expect (t : Token) : Parser Unit := fun toks =>
  if toks.head? == some t then .ok ((), toks.tail)
  else .error s!"expected {t.describe}, got {found toks}"

def parseName : Parser String
  | .ident x :: rest => .ok (x, rest)
  | toks => .error s!"expected a name, got {found toks}"

def parseExpr : Parser Expr
  | .ident x :: rest         => .ok (.col x, rest)
  | .int n :: rest           => .ok (.lit (.int n), rest)
  | .str s :: rest           => .ok (.lit (.str s), rest)
  | .keyword "TRUE" :: rest  => .ok (.lit (.bool true), rest)
  | .keyword "FALSE" :: rest => .ok (.lit (.bool false), rest)
  | toks => .error s!"expected a column or a value, got {found toks}"

def parseCmpOp : Parser CmpOp
  | .sym "=" :: rest  => .ok (.eq, rest)
  | .sym "<>" :: rest => .ok (.ne, rest)
  | .sym "<" :: rest  => .ok (.lt, rest)
  | .sym "<=" :: rest => .ok (.le, rest)
  | .sym ">" :: rest  => .ok (.gt, rest)
  | .sym ">=" :: rest => .ok (.ge, rest)
  | toks => .error s!"expected a comparison operator, got {found toks}"

def parseComparison : Parser Cond := fun toks => do
  let (l, rest)  ← parseExpr toks
  let (op, rest) ← parseCmpOp rest
  let (r, rest)  ← parseExpr rest
  return (.cmp op l r, rest)

mutual
  partial def parseNeg : Parser Cond
    | .keyword "NOT" :: rest => do
      let (c, rest) ← parseNeg rest
      return (.not c, rest)
    | .sym "(" :: rest => do
      let (c, rest) ← parseCond rest
      let (_, rest) ← expect (.sym ")") rest
      return (c, rest)
    | toks => parseComparison toks

  partial def parseConj : Parser Cond := fun toks => do
    let (p, rest) ← parseNeg toks
    match rest with
    | .keyword "AND" :: rest => do
      let (q, rest) ← parseConj rest
      return (.and p q, rest)
    | _ => return (p, rest)

  partial def parseCond : Parser Cond := fun toks => do
    let (p, rest) ← parseConj toks
    match rest with
    | .keyword "OR" :: rest => do
      let (q, rest) ← parseCond rest
      return (.or p q, rest)
    | _ => return (p, rest)
end

partial def parseNames : Parser (List String) := fun toks => do
  let (x, rest) ← parseName toks
  match rest with
  | .sym "," :: rest => do
    let (xs, rest) ← parseNames rest
    return (x :: xs, rest)
  | _ => return ([x], rest)

def parseProjection : Parser Projection
  | .sym "*" :: rest => .ok (.all, rest)
  | toks => do
    let (names, rest) ← parseNames toks
    return (.cols names, rest)

def parseJoin : Parser (Option Join)
  | .keyword "JOIN" :: rest => do
    let (name, rest) ← parseName rest
    let (_, rest)    ← expect (.keyword "ON") rest
    let (c, rest)    ← parseCond rest
    return (some { table := name, cond := c }, rest)
  | toks => .ok (none, toks)

def parseWhere : Parser (Option Cond)
  | .keyword "WHERE" :: rest => do
    let (c, rest) ← parseCond rest
    return (some c, rest)
  | toks => .ok (none, toks)

def parseOrderBy : Parser (Option OrderBy)
  | .keyword "ORDER" :: rest => do
    let (_, rest) ← expect (.keyword "BY") rest
    let (x, rest) ← parseName rest
    match rest with
    | .keyword "DESC" :: rest => return (some { column := x, direction := .desc }, rest)
    | .keyword "ASC" :: rest  => return (some { column := x }, rest)
    | _ => return (some { column := x }, rest)
  | toks => .ok (none, toks)

def parseQuery : Parser Query := fun toks => do
  let (_, rest)     ← expect (.keyword "SELECT") toks
  let (proj, rest)  ← parseProjection rest
  let (_, rest)     ← expect (.keyword "FROM") rest
  let (name, rest)  ← parseName rest
  let (join, rest)  ← parseJoin rest
  let (cond, rest)  ← parseWhere rest
  let (order, rest) ← parseOrderBy rest
  return ({ select := proj, table := name, join := join, filter := cond, orderBy := order }, rest)

def parse (input : String) : Except String Query := do
  let toks ← tokenize input
  let (q, rest) ← parseQuery toks
  if rest.isEmpty then
    return q
  else
    throw s!"unexpected {found rest} after the query"

-- The example queries from `Syntax.lean`, written as text.
#guard (parse "SELECT * FROM users").toOption == some queryAll
#guard (parse "select name from users where age > 18 and active == true").toOption
  == some queryActiveAdults
#guard (parse "SELECT name FROM users WHERE NOT name = 'Andrei' ORDER BY age DESC").toOption
  == some queryNotAndrei
#guard (parse "SELECT name FROM users WHERE age < 18 OR name = 'Maria' AND active = true").toOption
  == some queryOrAnd
#guard (parse
    "SELECT name FROM users WHERE (age < 18 OR name = 'Maria') AND active = true").toOption
  == some queryGrouped
#guard (parse "SELECT name, product FROM users JOIN orders ON users.id = user_id").toOption
  == some queryJoin
#guard (parse "SELECT name users").toOption == none
#guard (parse "SELECT * FROM users LIMIT 5").toOption == none

end MiniSQL
