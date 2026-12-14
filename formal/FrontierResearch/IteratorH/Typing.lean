import FrontierResearch.IteratorH.Relation

/-! The compound case is separated from the typing induction. -/
namespace F17.Layered.IteratorH.Second
open Pure.Model PairLaw
open Tags (Can Assignment codes ap bot cb cp)
open Diagonal (legal Assign coded code fill filledClosed valid packed envEq)

structure Ready (W : PairLaw.Policy) (j : Nat) : Prop where
  eventual : PairLaw.stable W
  indices : ∀ {t i p e q}, W t i p e q → i ≠ 1
  compound : ∀ {τ σ π δ μ ν}, legal τ → Eventually π δ →
    ∀ t, (¬ ∃ i, t = Ty.var i) →
      allow W j (fill τ t 0) 0 (lowCan t π) (interp t δ) (lowCan t μ)
        (Refine.pred 0 t μ ν) (pred W j t σ π δ μ ν)

def choices (W j) (τ : Assign) (ζ : Env) (σ : Relations) (π : Assignment)
    (δ : Table) (μ ν : Assignment) :=
  ∀ k, ∃ i, ζ k = codes.get i ∧ allow W j (τ k) i (π k) (fun r => δ r k) (μ k) (ν k) (σ k)

theorem assign {W j τ ζ σ π δ μ ν} (ok : Ready W j) (l : legal τ) (v : choices W j τ ζ σ π δ μ ν)
    (ev : Eventually π δ) (t : Ty) :
    ∃ i, Tags.tag t ζ = codes.get i ∧ allow W j (fill τ t 0) i (lowCan t π)
      (interp t δ) (lowCan t μ) (Refine.pred 0 t μ ν) (pred W j t σ π δ μ ν) := by
  by_cases k : ∃ k, t = Ty.var k
  · obtain ⟨k,rfl⟩ := k
    obtain ⟨i,e,p⟩ := v k
    refine ⟨i,e,?_⟩
    simp only [fill,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact p
  refine ⟨0,?_,ok.compound l ev t k⟩
  cases t with
  | var i => exact False.elim (k ⟨i,rfl⟩)
  | _ => rfl

def matchesPairs (W j σ π δ μ ν) (Γ : List Ty) (s ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds W j a σ π δ μ ν (s i) (ρ i)

theorem compatible {W j τ ζ σ π δ μ ν} (ok : Ready W j) (u : choices W j τ ζ σ π δ μ ν) (k) :
    Refine.Compatible 0 k ζ μ ν := by
  intro i _
  obtain ⟨r,tag,h⟩ := u i
  refine ⟨r,tag,?_⟩
  exact fun e => False.elim (ok.indices h.1 e)

theorem typing {W j k Γ m t} (ok : Ready W j) (p : Has k Γ m t)
    {τ ζ σ π δ μ ν ρ s} (l : legal τ) (u : choices W j τ ζ σ π δ μ ν)
    (ev : Eventually π δ) (y : Valid ρ) (g : Both π δ Γ ζ s)
    (b : Good μ Γ ζ s) (r : Refine.Matches 0 μ ν Γ s)
    (pairs : matchesPairs W j σ π δ μ ν Γ s ρ) :
    holds W j t σ π δ μ ν (Tags.val m ζ s) (val m (coded τ) ζ ρ s) := by
  induction p generalizing τ ζ σ π δ μ ν ρ s with
  | var e => exact pairs _ _ e
  | app _ hx f x =>
    exact f l u ev y g b r pairs _ (Tags.closedVal _ g.left.g g.left.r)
      (g.left.get _ _ _ hx) (g.get _ _ _ hx) (b.get _ _ _ hx)
      (Refine.typing hx b (compatible ok u _) r)
      _ (closed _ (valid τ) g.left.g y g.left.r) (x l u ev y g b r pairs)
  | lam _ _ f =>
    intro x cx px qx bx dx z cz pz
    rw [lam _ _ _ _ _ _ cx cz,ReplyRange.arg _ _ _ _ cx]
    apply f l u ev (y.pushD cz) (g.tm _ cx px qx) (b.tm _ cx bx)
    · rintro (_|i) t e
      · simp at e; subst t; exact dx
      exact r i t e
    rintro (_|i) t e
    · simp at e; subst t; exact pz
    exact pairs i t e
  | @inst k Γ f a b' e _ ih =>
    obtain ⟨i,tagEq,perm⟩ := assign ok l u ev a
    rw [val,Tags.val,packed l,substitute,tagEq]
    exact ih l u ev y g b r pairs _ (filledClosed l _ _) _ _ _ _ _ _ perm
  | gen _ ih =>
    intro t ot i d e X Y q w
    rw [gen _ _ _ _ _ (codes.valid i) (show Closed (code t) from cp _),envEq,
      Tags.val,Tags.eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) (codes.valid i)]
    apply ih _ _ (extend ev (ok.eventual w.1)) y (g.ty i d e) (BottomChild.Both.ty ⟨b,b⟩ i a X).right
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [Refine.weaken]; exact r j b x
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [weaken]; exact pairs j b x
    · intro j; cases j with
      | zero => exact ot
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact ⟨i,rfl,w⟩
      | succ j => exact u j

end F17.Layered.IteratorH.Second
