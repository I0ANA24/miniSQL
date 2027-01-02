import MiniSQL.Semantics

/-! Properties of `WHERE` and of conditions. -/

namespace MiniSQL

-- How `←` and `return` behave for `Except`.
theorem ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

theorem error_bind {α β : Type} (e : String) (f : α → Except String β) :
    (Except.error e >>= f) = .error e := rfl

theorem pure_ok {α : Type} (x : α) : (pure x : Except String α) = .ok x := rfl

/-! ## `WHERE` -/

-- `filterM` is defined with a helper, `filterAuxM`, which collects the rows in `acc`.
theorem filterAux_true (p : Row → Except String Bool) (rows : List Row) :
    (∀ r ∈ rows, p r = .ok true) →
    ∀ acc, List.filterAuxM p rows acc = .ok (rows.reverse ++ acc) := by
  induction rows with
  | nil => intro _ acc; rfl
  | cons r rest ih =>
    intro h acc
    have hr : p r = .ok true := h r (by simp)
    have hrest : ∀ x ∈ rest, p x = .ok true := fun x hx => h x (by simp [hx])
    show (p r >>= fun b => List.filterAuxM p rest (cond b (r :: acc) acc)) = _
    rw [hr]
    show List.filterAuxM p rest (r :: acc) = _
    rw [ih hrest (r :: acc)]
    simp

-- If the condition is true on every row, `WHERE` changes nothing.
theorem filterRows_true (t : Table) (c : Cond)
    (h : ∀ r ∈ t.rows, c.eval t r = .ok true) : t.filterRows c = .ok t := by
  have hrows : t.rows.filterM (c.eval t) = .ok t.rows := by
    show (List.filterAuxM (c.eval t) t.rows [] >>= fun rows => pure rows.reverse) = _
    rw [filterAux_true (c.eval t) t.rows h []]
    show Except.ok (t.rows.reverse ++ []).reverse = _
    simp
  show (t.rows.filterM (c.eval t) >>= fun kept => pure ({ t with rows := kept } : Table)) = _
  rw [hrows]
  rfl

theorem filterAux_length (p : Row → Except String Bool) (rows result : List Row) :
    ∀ acc, List.filterAuxM p rows acc = .ok result →
    result.length ≤ rows.length + acc.length := by
  induction rows with
  | nil =>
    intro acc h
    have h : (Except.ok acc : Except String (List Row)) = .ok result := h
    cases h
    simp
  | cons r rest ih =>
    intro acc h
    have h : (p r >>= fun b => List.filterAuxM p rest (cond b (r :: acc) acc)) = .ok result := h
    cases hp : p r with
    | error e => simp only [hp, error_bind, reduceCtorEq] at h
    | ok b =>
      simp only [hp, ok_bind] at h
      have hlen := ih _ h
      cases b <;> simp at hlen ⊢ <;> omega

-- `WHERE` never adds rows.
theorem filterRows_length (t result : Table) (c : Cond)
    (h : t.filterRows c = .ok result) : result.rows.length ≤ t.rows.length := by
  have h : ((List.filterAuxM (c.eval t) t.rows [] >>= fun rows => pure rows.reverse)
      >>= fun kept => pure ({ t with rows := kept } : Table)) = .ok result := h
  cases hrows : List.filterAuxM (c.eval t) t.rows [] with
  | error e => simp only [hrows, error_bind, reduceCtorEq] at h
  | ok rows =>
    simp only [hrows, ok_bind, pure_ok, Except.ok.injEq] at h
    have hlen := filterAux_length (c.eval t) t.rows rows [] hrows
    subst h
    simpa using hlen

/-! ## Big-step semantics of conditions -/

-- `CondEval t row c v` means that `c` evaluates to `v` on this row.
inductive CondEval (t : Table) (row : Row) : Cond → Bool → Prop where
  | cmp {op : CmpOp} {l r : Expr} {a b : Value} {o : Ordering} :
      l.eval t row = .ok a → r.eval t row = .ok b → a.cmp b = .ok o →
      CondEval t row (.cmp op l r) (op.holds o)
  | and {p q : Cond} {a b : Bool} :
      CondEval t row p a → CondEval t row q b → CondEval t row (.and p q) (a && b)
  | or {p q : Cond} {a b : Bool} :
      CondEval t row p a → CondEval t row q b → CondEval t row (.or p q) (a || b)
  | not {p : Cond} {a : Bool} :
      CondEval t row p a → CondEval t row (.not p) (!a)

-- What the rules derive, the evaluator computes.
theorem eval_of_condEval {t : Table} {row : Row} {c : Cond} {v : Bool}
    (h : CondEval t row c v) : c.eval t row = .ok v := by
  induction h with
  | cmp hl hr ho => simp only [Cond.eval, hl, hr, ho, ok_bind, pure_ok]
  | and _ _ ihp ihq => simp only [Cond.eval, ihp, ihq, ok_bind, pure_ok]
  | or _ _ ihp ihq => simp only [Cond.eval, ihp, ihq, ok_bind, pure_ok]
  | not _ ih => simp only [Cond.eval, ih, ok_bind, pure_ok]

-- What the evaluator computes, the rules derive.
theorem condEval_of_eval {t : Table} {row : Row} {c : Cond} :
    ∀ v, c.eval t row = .ok v → CondEval t row c v := by
  induction c with
  | cmp op l r =>
    intro v h
    cases hl : l.eval t row with
    | error e => simp only [Cond.eval, hl, error_bind, reduceCtorEq] at h
    | ok a =>
      cases hr : r.eval t row with
      | error e => simp only [Cond.eval, hl, hr, ok_bind, error_bind, reduceCtorEq] at h
      | ok b =>
        cases ho : a.cmp b with
        | error e => simp only [Cond.eval, hl, hr, ho, ok_bind, error_bind, reduceCtorEq] at h
        | ok o =>
          simp only [Cond.eval, hl, hr, ho, ok_bind, pure_ok, Except.ok.injEq] at h
          subst h
          exact .cmp hl hr ho
  | and p q ihp ihq =>
    intro v h
    cases hp : p.eval t row with
    | error e => simp only [Cond.eval, hp, error_bind, reduceCtorEq] at h
    | ok a =>
      cases hq : q.eval t row with
      | error e => simp only [Cond.eval, hp, hq, ok_bind, error_bind, reduceCtorEq] at h
      | ok b =>
        simp only [Cond.eval, hp, hq, ok_bind, pure_ok, Except.ok.injEq] at h
        subst h
        exact .and (ihp a hp) (ihq b hq)
  | or p q ihp ihq =>
    intro v h
    cases hp : p.eval t row with
    | error e => simp only [Cond.eval, hp, error_bind, reduceCtorEq] at h
    | ok a =>
      cases hq : q.eval t row with
      | error e => simp only [Cond.eval, hp, hq, ok_bind, error_bind, reduceCtorEq] at h
      | ok b =>
        simp only [Cond.eval, hp, hq, ok_bind, pure_ok, Except.ok.injEq] at h
        subst h
        exact .or (ihp a hp) (ihq b hq)
  | not p ih =>
    intro v h
    cases hp : p.eval t row with
    | error e => simp only [Cond.eval, hp, error_bind, reduceCtorEq] at h
    | ok a =>
      simp only [Cond.eval, hp, ok_bind, pure_ok, Except.ok.injEq] at h
      subst h
      exact .not (ih a hp)

-- The evaluator and the big-step rules agree.
theorem eval_iff_condEval (t : Table) (row : Row) (c : Cond) (v : Bool) :
    c.eval t row = .ok v ↔ CondEval t row c v :=
  ⟨condEval_of_eval v, eval_of_condEval⟩

end MiniSQL
