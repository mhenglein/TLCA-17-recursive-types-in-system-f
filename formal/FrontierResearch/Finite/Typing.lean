import FrontierResearch.Finite.Conversion

/-! Interpret the original type of a term. Only its raw type
arguments have changed. All closed instances, including impredicative
ones, use the original structural predicate. -/
namespace F17.Finite
open Pure.Model Diagonal
open Tags (ap cp eval initial)

structure Ready (n : Ty) (W : Policy) : Prop where
  free : ∀ q, W (other n) q
  special : W n (interp W n initial)

theorem allowed {n W} (o : Ty.ok 0 n) (u : Ready n W)
    {τ σ} (l : legal τ) (h : agrees W τ σ) (a : Ty) :
    (fill τ (pick n a) 0).ok 0 ∧ W (fill τ (pick n a) 0) (interp W a σ) := by
  refine ⟨filledClosed l _ _,?_⟩
  by_cases v : ∃ j, a = Ty.var j
  · obtain ⟨i,rfl⟩ := v
    simpa [pick,interp,fill,holds] using h i
  rw [compound v]
  split
  · subst a
    rw [literal o,show interp W n σ = interp W n initial by
      unfold interp; congr 1; exact fixed o _ _ _]
    exact u.special
  · rw [literal (differs _).1]
    exact u.free _

theorem typing {n W} (o : Ty.ok 0 n) (u : Ready n W) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ} (l : legal τ) (h : agrees W τ σ) (r : Valid ρ) (v : matchesEnv W σ Γ ρ) :
    holds W t σ (val (mark n m) (coded τ) ρ) := by
  induction p generalizing τ σ ρ with
  | var e => exact v _ _ e
  | app _ _ a b => exact a l h r v _ (closedVal _ (valid τ) r) (b l h r v)
  | lam _ _ a =>
    intro x hx w
    rw [mark,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) hx]
    apply a l h (r.pushD hx)
    intro i t e
    cases i with
    | zero => simp at e; subst t; exact w
    | succ j => exact v _ _ e
  | @inst k Γ f a b _ _ ih =>
    rw [mark,val,packed l,substitute]
    have m := allowed o u l h a
    exact ih l h r v _ m.1 _ m.2
  | gen _ p =>
    intro i g c w
    rw [mark,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code i) from cp _),
      envEq]
    apply p _ _ r
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,y⟩ := Option.map_eq_some_iff.mp e
      subst a
      rw [weaken]; exact v j b x
    · intro j; cases j with
      | zero => exact g
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact w
      | succ j => exact h j

theorem typed {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    holds W t initial (raw n (mark n m)) :=
  typing o u p (legalBase n) (fun _ => u.free _) Stream.Raw.valid (by intro i a e; simp at e)

end F17.Finite
