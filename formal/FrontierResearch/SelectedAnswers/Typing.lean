import FrontierResearch.SelectedAnswers.Recovery

namespace F17.SelectedAnswers
open Tm

private theorem shift {n Γ m t} (h : Has n Γ m t) (k : Nat) (Δ : List Ty)
    (move : ∀ i a, Γ[i]? = some a → Δ[if i < k then i else i+1]? = some a) :
    Has n Δ (m.liftAt k) t := by
  induction h generalizing k Δ with
  | var e => exact .var (move _ _ e)
  | app _ _ f x => exact .app (f k Δ move) (x k Δ move)
  | inst _ ok f => exact .inst (f k Δ move) ok
  | lam ok _ body =>
    refine .lam ok (body (k+1) _ ?_)
    intro i a hi
    cases i with
    | zero => simpa using hi
    | succ i =>
      have r := move i a hi
      by_cases e : i < k <;> simpa [e] using r
  | gen _ body =>
    refine .gen (body k _ ?_)
    intro i a hi
    rw [List.getElem?_map] at hi ⊢
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [move i b hb]
    rfl

def context (t b : Ty) (Γ : List Ty) :=
  Ty.arr t Y :: t :: Ty.put 0 t b :: Γ

/-- The type argument to each selector simultaneously substitutes in
    its domain B and its result X. Both sides have the fresh answer type. -/
theorem typed {n Γ m t b} (ht : Ty.ok n t) (hb : Ty.ok (n+2) b)
    (hm : Has (n+1) (t.liftAt 0 :: Ty.put 0 (t.liftAt 0) b :: Γ) m (.arr (answers b) Y)) :
    let u := t.liftAt 0
    let Δ := context u b Γ
    Has (n+1) Δ (offer b u) (answers b) ∧
    Has (n+1) Δ (supplyTo m b u) Y ∧ Has (n+1) Δ target Y := by
  let u := t.liftAt 0
  let Δ := context u b Γ
  have sel : Has (n+1) (selectors b :: Δ) (var 0) (selectors b) := .var rfl
  have instanceAt : Has (n+1) (selectors b :: Δ) (inst (var 0) u) (.arr (Ty.put 0 u b) u) :=
    .inst (b := .arr b (.var 0)) sel (Ty.up ht 0)
  have input : Has (n+1) Δ (offer b u) (answers b) :=
    .lam ⟨hb,Nat.zero_lt_succ _⟩
      (.app (a := u) (.var rfl) (.app instanceAt (.var rfl)))
  have e := shift hm 0 Δ (fun _ _ h => h)
  exact ⟨input,.app e input,.app (a := u) (.var rfl) (.var rfl)⟩

end F17.SelectedAnswers
