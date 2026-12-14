import FrontierResearch.AllPredicates.Policy

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can Assignment codes cp)
open Diagonal (legal coded code fill filledClosed valid packed envEq)
open FiniteSpecialisation.Joint (N rigidN)
open F17.Layered.Rows

/-- Local check on an outside leaf. Track the slot of the child under binders.
The other forbidden case is the literal type argument N, even under a binder. -/
def outside (n : Nat) : Tm → Bool
  | .var i => i != n
  | .app f x => outside n f && outside n x
  | .lam _ b => outside (n+1) b
  | .inst f t => decide (t ≠ N) && outside n f
  | .gen b => outside n b

variable {R : Can → Can} {out : D}

local notation "W" => Rows.policy R out

/-- Rigidity handles all compound instances except N itself. This lemma
does not need a proof that the constructor output passes N. -/
theorem assignAt {τ ζ σ π δ} (l : legal τ)
    (u : Rows.choices W τ ζ σ π δ) (v : Named π) (ev : Eventually π δ)
    (a : Ty) (ne : a ≠ N) :
    ∃ i d, Tags.tag a ζ = codes.get i ∧ name d = lowCan a π ∧
      W (fill τ a 0) i d (interp a δ) (Rows.pred W a σ π δ) := by
  by_cases k : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := k
    obtain ⟨i,t,e,f,b⟩ := u j
    refine ⟨i,t,e,f,?_⟩
    simp only [fill,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact b
  obtain ⟨d,e⟩ := describe v a
  obtain ⟨i,h⟩ := ev
  refine ⟨0,d,?_,e,⟨i,?_⟩,fun _ f => by contradiction,?_⟩
  · cases a with
    | var j => exact False.elim (k ⟨j,rfl⟩)
    | _ => rfl
  · intro r b
    rw [e,interp,h r b]
  intro eq
  exact False.elim (ne (rigidN a ⟨k,τ,l,eq⟩))

/-- The upper child need not pass. All lower slots, including the child,
are tested as before. -/
theorem outsideOK {k Γ m t n} (p : Has k Γ m t) (leaf : outside n m = true)
    {τ ζ σ π δ ρ s} (l : legal τ) (u : Rows.choices W τ ζ σ π δ)
    (v : Named π) (ev : Eventually π δ) (y : Valid ρ) (g : Both π δ Γ ζ s)
    (upper : ∀ i a, Γ[i]? = some a → i ≠ n → Rows.holds W a σ π δ (ρ i)) :
    Rows.holds W t σ π δ (val m (coded τ) ζ ρ s) := by
  induction p generalizing n τ ζ σ π δ ρ s with
  | var e => exact upper _ _ e (by simpa [outside] using leaf)
  | app _ hx a b =>
    obtain ⟨f,x⟩ := Bool.and_eq_true _ _ |>.mp leaf
    exact a f l u v ev y g upper _ (Tags.closedVal _ g.left.g g.left.r)
      (g.left.get _ _ _ hx) (g.get _ _ _ hx)
      _ (closed _ (valid τ) g.left.g y g.left.r) (b x l u v ev y g upper)
  | lam _ _ a =>
    intro x cx px qx z cz pz
    rw [lam _ _ _ _ _ _ cx cz]
    apply a (n := n+1) leaf l u v ev (y.pushD cz) (g.tm _ cx px qx)
    intro i t e diff
    cases i with
    | zero => simp at e; subst t; exact pz
    | succ j => exact upper _ _ e (by omega)
  | @inst k Γ f a b e _ ih =>
    simp only [outside,Bool.and_eq_true,decide_eq_true_eq] at leaf
    obtain ⟨i,d,tagEq,canEq,perm⟩ := assignAt l u v ev a leaf.1
    rw [val,packed l,Rows.substitute,tagEq,← canEq]
    exact ih leaf.2 l u v ev y g upper _ (filledClosed l _ _) _ _ _ _ perm
  | gen _ ih =>
    intro t ot i d c q w
    rw [gen _ _ _ _ _ (codes.valid i) (show Closed (code t) from cp _),envEq]
    apply ih (n := n) leaf _ _ (v.cons d) (Rows.extend ev w.1) y (g.ty i d c)
    · intro j a e diff
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [Rows.weaken]; exact upper j b x diff
    · intro j; cases j with
      | zero => exact ot
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact ⟨i,d,rfl,rfl,w⟩
      | succ j => exact u j

end F17.Layered.CombinedCalls
