import ChaoticComputation.Golem.Core

/-!
# Reading `.golem` files

A `.golem` file declares one mind. Its body can use the **core statements**
every engine understands:

```
touch NAME;                       a place where the mind touches the world
grow NAME from NAME STRENGTHS;    a new node, grown off an existing one
link NAME -> NAME STRENGTHS;      a connection between two nodes
resources = NUMBER;   birth-maturity = NUMBER;   schedule = { AGE = NUMBER; … };
```

and **growth rules**: a small Nix-like language of functions, lists, `let` and
bindings, which unfolds into exactly those core steps.

```
mind NAME let RULES in { BINDINGS }
rule        := name: body                (a function; `a: b: body` takes two)
application := f x y                     (call f with x and y)
let         := let x = e; … in e
list        := [ e e … ]
strengths   := { excite = N; inhibit = N; modulate = N; }
binding     := NAME = e;
```

Built-in growth moves:

* `touch` — a new node touching the world;
* `grow from x S` — a new node grown off `x` with strengths `S`;
* `link a b S` — connect `a` to `b`;
* `chain n f x` — apply rule `f` `n` times, each step growing off the last;
* `cycle n S` — `n` new nodes linked in a loop;
* `map f xs` — apply `f` to each of `xs`;
* `each-pair f xs` — apply `f` to each neighbouring pair in `xs`.

Evaluation is strict and in order: every binding is worked out where it is
written, so the steps it grows happen there. A node gets the name of the
binding it is first made for, where possible; names are only for whoever wrote
the file.

`#` starts a comment. Missing strengths are zero, missing resources zero,
missing birth maturity one.

The reader is written for running, not yet for proving: its loops are marked
`partial`. A total, proved version can replace it once the language settles.
-/

/-! ## Tokens -/

inductive Tok where
  | name (s : String)
  | num (d : Decimal)
  | sym (s : String)
  deriving Repr, DecidableEq, Inhabited

def Tok.show : Tok → String
  | .name s => s!"name '{s}'"
  | .num d => s!"number {d.digits}e-{d.places}"
  | .sym s => s!"'{s}'"

private def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_'

private def symbols : List Char := ['{', '}', ';', '=', '[', ']', '(', ')', ':']

/-- Split the source into tokens. -/
partial def tokenize (src : String) : Except String (List Tok) :=
  go src.toList []
where
  takeName : List Char → List Char × List Char
    | '-' :: '>' :: r => ([], '-' :: '>' :: r)
    | x :: r => if isNameChar x then
        let (n, r') := takeName r; (x :: n, r') else ([], x :: r)
    | [] => ([], [])
  go : List Char → List Tok → Except String (List Tok)
    | [], acc => .ok acc.reverse
    | '#' :: rest, acc => go (rest.dropWhile (· != '\n')) acc
    | '-' :: '>' :: rest, acc => go rest (.sym "->" :: acc)
    | c :: rest, acc =>
      if c.isWhitespace then go rest acc
      else if symbols.contains c then go rest (.sym c.toString :: acc)
      else if c.isDigit then
        let (whole, r1) := (c :: rest).span Char.isDigit
        match r1 with
        | '.' :: r2 =>
          let (frac, r3) := r2.span Char.isDigit
          go r3 (.num ⟨(String.ofList (whole ++ frac)).toNat!, frac.length⟩ :: acc)
        | _ => go r1 (.num ⟨(String.ofList whole).toNat!, 0⟩ :: acc)
      else if isNameChar c then
        let (n, r) := takeName (c :: rest)
        go r (.name (String.ofList n) :: acc)
      else .error s!"unexpected character '{c}'"

/-! ## Syntax -/

/-- A key in a set of bindings: a name, or (in a schedule) an age. -/
inductive Key where
  | name (s : String)
  | num (d : Decimal)
  deriving Repr, Inhabited

/-- Expressions of the growth-rule language. -/
inductive Expr where
  | var (s : String)
  | num (d : Decimal)
  | list (es : List Expr)
  | attrs (bs : List (Key × Expr))
  | lam (x : String) (body : Expr)
  | app (f a : Expr)
  | letE (bs : List (String × Expr)) (body : Expr)
  deriving Repr, Inhabited

/-- One item in a mind's body. -/
inductive Item where
  | touch (x : String)
  | grow (x parent : String) (s : Expr)
  | link (a b : String) (s : Expr)
  | bind (k : Key) (e : Expr)
  deriving Repr, Inhabited

/-- A whole file: the mind's name, its rules, and its body. -/
structure Source where
  name : String
  rules : List (String × Expr)
  body : List Item

/-! ## Parsing -/

abbrev Parser := StateT (List Tok) (Except String)

private def next : Parser Tok := do
  match (← get) with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end of file"

private def peek : Parser (Option Tok) := do pure (← get).head?

private def peek2 : Parser (Option Tok) := do pure ((← get).drop 1).head?

private def expect (t : Tok) : Parser Unit := do
  let got ← next
  if got != t then throw s!"expected {t.show}, found {got.show}"

private def readName : Parser String := do
  match ← next with
  | .name s => pure s
  | t => throw s!"expected a name, found {t.show}"

private def readKey : Parser Key := do
  match ← next with
  | .name s => pure (.name s)
  | .num d => pure (.num d)
  | t => throw s!"expected a name or number, found {t.show}"

private def startsAtom : Option Tok → Bool
  | some (.name s) => s != "in" && s != "let"
  | some (.num _) => true
  | some (.sym "[") | some (.sym "(") | some (.sym "{") => true
  | _ => false

mutual
  /-- An expression: `let`, a function, or an application. -/
  partial def readExpr : Parser Expr := do
    match ← peek, ← peek2 with
    | some (.name "let"), _ =>
      let _ ← next
      let bs ← readLetBindings []
      let body ← readExpr
      pure (.letE bs body)
    | some (.name x), some (.sym ":") =>
      let _ ← next; let _ ← next
      pure (.lam x (← readExpr))
    | _, _ =>
      let f ← readAtom
      readApps f

  partial def readApps (f : Expr) : Parser Expr := do
    if startsAtom (← peek) then
      -- `from` is decoration, as in `grow from x S`
      if (← peek) == some (.name "from") then
        let _ ← next; readApps f
      else
        let a ← readAtom
        readApps (.app f a)
    else pure f

  partial def readAtom : Parser Expr := do
    match ← next with
    | .name s => pure (.var s)
    | .num d => pure (.num d)
    | .sym "(" => let e ← readExpr; expect (.sym ")"); pure e
    | .sym "[" => pure (.list (← readListItems []))
    | .sym "{" => pure (.attrs (← readAttrBindings []))
    | t => throw s!"expected an expression, found {t.show}"

  partial def readListItems (acc : List Expr) : Parser (List Expr) := do
    if (← peek) == some (.sym "]") then
      let _ ← next; pure acc.reverse
    else readListItems ((← readAtom) :: acc)

  partial def readAttrBindings (acc : List (Key × Expr)) : Parser (List (Key × Expr)) := do
    if (← peek) == some (.sym "}") then
      let _ ← next; pure acc.reverse
    else
      let k ← readKey; expect (.sym "="); let e ← readExpr; expect (.sym ";")
      readAttrBindings ((k, e) :: acc)

  partial def readLetBindings (acc : List (String × Expr)) : Parser (List (String × Expr)) := do
    if (← peek) == some (.name "in") then
      let _ ← next; pure acc.reverse
    else
      let x ← readName; expect (.sym "="); let e ← readExpr; expect (.sym ";")
      readLetBindings ((x, e) :: acc)
end

/-- The items in a mind's body. -/
private partial def readItems (acc : List Item) : Parser (List Item) := do
  if (← peek) == some (.sym "}") then
    let _ ← next; pure acc.reverse
  else
    match ← peek, ← peek2 with
    | some (.name "touch"), some (.name _) =>
      let _ ← next; let x ← readName; expect (.sym ";")
      readItems (.touch x :: acc)
    | some (.name "grow"), some (.name n) =>
      if n == "from" then
        let k ← readKey; expect (.sym "="); let e ← readExpr; expect (.sym ";")
        readItems (.bind k e :: acc)
      else
        let _ ← next; let x ← readName; expect (.name "from"); let p ← readName
        let s ← readAtom; expect (.sym ";")
        readItems (.grow x p s :: acc)
    | some (.name "link"), some (.name _) =>
      let _ ← next; let a ← readName; expect (.sym "->"); let b ← readName
      let s ← readAtom; expect (.sym ";")
      readItems (.link a b s :: acc)
    | _, _ =>
      let k ← readKey; expect (.sym "="); let e ← readExpr; expect (.sym ";")
      readItems (.bind k e :: acc)

/-- Parse a whole file. -/
def parseSource (src : String) : Except String Source := do
  let toks ← tokenize src
  let (s, rest) ← (do
      expect (.name "mind")
      let n ← readName
      let rules ← if (← peek) == some (.name "let") then
          (do let _ ← next; readLetBindings []) else pure []
      expect (.sym "{")
      let body ← readItems []
      pure { name := n, rules := rules, body := body } : Parser Source).run toks
  if rest.isEmpty then pure s
  else throw s!"unexpected {rest.head!.show} after the end of the mind"

/-! ## Unfolding growth rules into core steps -/

/-- Values the growth rules compute with. -/
inductive Value where
  | num (d : Decimal)
  | node (id : String)
  | list (vs : List Value)
  | attrs (bs : List (Key × Value))
  | closure (x : String) (body : Expr) (env : List (String × Value))
  | prim (name : String) (args : List Value)
  | unit
  deriving Inhabited

private def Value.kind : Value → String
  | .num _ => "a number" | .node _ => "a node" | .list _ => "a list"
  | .attrs _ => "a set of bindings" | .closure .. => "a rule"
  | .prim .. => "a built-in move" | .unit => "nothing"

structure EvalState where
  steps : List (Step String Decimal) := []
  used : List String := []
  counter : Nat := 0
  hint : Option String := none
  resources : Decimal := Decimal.zero
  birthMaturity : Decimal := Decimal.one
  schedule : List (Decimal × Decimal) := []

abbrev Eval := StateT EvalState (Except String)

/-- A new node name: the hinted binding name if it's free, else a numbered one. -/
private def fresh (base : String) : Eval String := do
  let st ← get
  match st.hint with
  | some h =>
    if !st.used.contains h then
      set { st with used := h :: st.used, hint := none }; return h
  | none => pure ()
  let st ← get
  let n := st.counter + 1
  let id := s!"{base}-{n}"
  set { st with used := id :: st.used, counter := n }
  return id

private def emit (s : Step String Decimal) : Eval Unit :=
  modify fun st => { st with steps := s :: st.steps }

private def asNode : Value → Eval String
  | .node id => pure id
  | .list (v :: _) => asNode v
  | v => throw s!"expected a node, got {v.kind}"

private def asNat : Value → Eval Nat
  | .num ⟨d, 0⟩ => pure d
  | v => throw s!"expected a whole number, got {v.kind}"

private def asStrengths : Value → Eval (Strengths Decimal)
  | .attrs bs => bs.foldlM (init := ⟨Decimal.zero, Decimal.zero, Decimal.zero⟩) fun s (k, v) =>
      match k, v with
      | .name "excite", .num d => pure { s with excite := d }
      | .name "inhibit", .num d => pure { s with inhibit := d }
      | .name "modulate", .num d => pure { s with modulate := d }
      | .name k, _ => throw s!"unknown strength '{k}' (expected excite, inhibit or modulate)"
      | .num _, _ => throw "strengths are named excite, inhibit or modulate"
  | v => throw s!"expected strengths like \{ excite = 0.5; }, got {v.kind}"

/-- How many arguments each built-in move takes. -/
private def arity : String → Nat
  | "grow" => 2 | "link" => 3 | "chain" => 3 | "cycle" => 2
  | "map" => 2 | "each-pair" => 2 | _ => 0

private def builtins : List String := ["touch", "grow", "link", "chain", "cycle", "map", "each-pair"]

mutual
  partial def eval (env : List (String × Value)) : Expr → Eval Value
    | .var x =>
      match env.lookup x with
      | some v => pure v
      | none =>
        if x == "touch" then do
          let r ← fresh "touch"; emit (.touch r); pure (.node r)
        else if builtins.contains x then pure (.prim x [])
        else throw s!"unknown name '{x}'"
    | .num d => pure (.num d)
    | .list es => do pure (.list (← es.mapM (eval env)))
    | .attrs bs => do
      pure (.attrs (← bs.mapM fun (k, e) => do pure (k, ← eval env e)))
    | .lam x body => pure (.closure x body env)
    | .app f a => do
      let fv ← eval env f
      let av ← eval env a
      apply fv av
    | .letE bs body => do
      let env' ← bs.foldlM (init := env) fun env (x, e) => do
        pure ((x, ← evalNamed env x e) :: env)
      eval env' body

  /-- Evaluate `e`, offering `x` as the name for the first node it makes. -/
  partial def evalNamed (env : List (String × Value)) (x : String) (e : Expr) : Eval Value := do
    modify fun st => { st with hint := some x }
    let v ← eval env e
    modify fun st => { st with hint := none }
    pure v

  partial def apply : Value → Value → Eval Value
    | .closure x body cenv, a => eval ((x, a) :: cenv) body
    | .prim name args, a => do
      let args := args ++ [a]
      if args.length < arity name then pure (.prim name args)
      else runPrim name args
    | v, _ => throw s!"{v.kind} can't be applied to anything"

  partial def runPrim : String → List Value → Eval Value
    | "grow", [p, s] => do
      let parent ← asNode p
      let str ← asStrengths s
      let x ← fresh "node"
      emit (.grow parent x str)
      pure (.node x)
    | "link", [a, b, s] => do
      let a ← asNode a; let b ← asNode b; let str ← asStrengths s
      emit (.link a b str); pure .unit
    | "chain", [n, f, x] => do
      let n ← asNat n
      let mut cur := x
      let mut out := #[]
      for _ in [0:n] do
        let r ← apply f cur
        out := out.push r
        cur := .node (← asNode r)
      pure (.list out.toList)
    | "cycle", [n, s] => do
      let n ← asNat n
      let str ← asStrengths s
      let mut ids := #[]
      for _ in [0:n] do ids := ids.push (← fresh "ring")
      for i in [0:n] do
        emit (.link ids[i]! ids[(i + 1) % n]! str)
      pure (.list (ids.toList.map .node))
    | "map", [f, xs] => do
      match xs with
      | .list vs => pure (.list (← vs.mapM (apply f)))
      | v => throw s!"map needs a list, got {v.kind}"
    | "each-pair", [f, xs] => do
      match xs with
      | .list vs =>
        let pairs := vs.zip (vs.drop 1)
        pure (.list (← pairs.mapM fun (a, b) => do apply (← apply f a) b))
      | v => throw s!"each-pair needs a list, got {v.kind}"
    | name, _ => throw s!"wrong arguments for '{name}'"
end

private def readParams (k : Key) (v : Value) : Eval Bool := do
  match k, v with
  | .name "resources", .num d => modify (fun st => { st with resources := d }); pure true
  | .name "birth-maturity", .num d => modify (fun st => { st with birthMaturity := d }); pure true
  | .name "schedule", .attrs bs => do
    let sch ← bs.mapM fun
      | (.num a, .num r) => pure (a, r)
      | _ => throw "a schedule maps ages to numbers, like { 0 = 1.0; 100 = 0.5; }"
    modify (fun st => { st with schedule := sch }); pure true
  | _, _ => pure false

private def claim (x : String) : Eval Unit := do
  let st ← get
  if st.used.contains x then throw s!"the name '{x}' is already used"
  set { st with used := x :: st.used }

/-- Unfold a parsed file into a core program. -/
def unfold (src : Source) : Except String CoreProgram := do
  let prog : Eval (List (String × Value)) := do
    let env ← src.rules.foldlM (init := []) fun env (x, e) => do
      pure ((x, ← evalNamed env x e) :: env)
    src.body.foldlM (init := env) fun env item => do
      match item with
      | .touch x => do
        claim x; emit (.touch x); pure ((x, .node x) :: env)
      | .grow x p s => do
        let parent ← match env.lookup p with
          | some v => asNode v
          | none => throw s!"unknown node '{p}'"
        let str ← asStrengths (← eval env s)
        claim x; emit (.grow parent x str); pure ((x, .node x) :: env)
      | .link a b s => do
        let a' ← match env.lookup a with
          | some v => asNode v | none => throw s!"unknown node '{a}'"
        let b' ← match env.lookup b with
          | some v => asNode v | none => throw s!"unknown node '{b}'"
        let str ← asStrengths (← eval env s)
        emit (.link a' b' str); pure env
      | .bind k e => do
        let v ← match k with
          | .name x => evalNamed env x e
          | .num _ => eval env e
        if ← readParams k v then pure env
        else match k with
          | .name x => pure ((x, v) :: env)
          | .num _ => throw "a binding in a mind's body needs a name"
  let (_, st) ← prog.run {}
  pure { name := src.name, genome := st.steps.reverse, resources := st.resources,
         birthMaturity := st.birthMaturity, schedule := st.schedule }

/-- Read a `.golem` program from its source text. -/
def readGolem (src : String) : Except String CoreProgram := do
  unfold (← parseSource src)
