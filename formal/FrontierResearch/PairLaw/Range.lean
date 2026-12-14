import FrontierResearch.PairLaw.Criterion

/-! The K test can choose a new relation. Its result variable is
independent of that choice. The reader supplies both entries at once. -/
namespace F17.Layered.PairLaw
open Pure.Model
open Tags (Can ap codes bot cb cp closedAp)
open Diagonal (code)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open CombinedCalls (trial)

def Response (c : Tm) (q₀ q x y : D) : Prop :=
  ∃ t : Ty, t.ok 0 ∧ ∃ i d e R, policy c t i d e R ∧
    ∃ z₀ z, Closed z₀ ∧ d.holds z₀ ∧ (∀ r, (e r).holds z₀) ∧ Closed z ∧ R.holds z₀ z ∧
      x = ap (ap q₀ (codes.get i)) z₀ ∧ y = run (run q (codes.get i) (code t)) z₀ z

def range (c : Tm) (t : Ty) (j : Nat) (q₀ q : D) : Binary :=
  ⟨fun x y => (x = bot ∧ y = bot) ∨ Response c q₀ q x y ∨
    (t = N ∧ x = bot ∧ y = (trial j).probe 0), .inl ⟨rfl,rfl⟩⟩

theorem allowed {d e} (ev : Eventually d e) (c t j q₀ q) :
    policy c t 0 d e (range c t j q₀ q) :=
  ⟨ev,.inl rfl,fun eq => .inr ⟨j,.inr (.inr ⟨eq,rfl,rfl⟩)⟩⟩

theorem reader (c t j q₀ q σ d π e δ) :
    holds (policy c) (P a) (bind 0 (range c t j q₀ q) σ) (add d π) (more e δ) q₀ q := by
  intro u hu i b r R p z₀ cz₀ dz₀ ez₀ z cz rz
  exact Or.inr (Or.inl ⟨u,hu,i,b,r,R,p,z₀,z,cz₀,dz₀,ez₀,cz,rz,rfl,rfl⟩)

/-- Both lower arguments use the actual primary predicate and rows.
No premise assumes canonical binary typing of F or q at the instance. -/
theorem atK {c σ π δ k₀ k t d e f₀ f q₀ q} (j : Nat)
    (hk : holds (policy c) (FiniteSpecialisation.Joint.K a) σ π δ k₀ k) (ht : Ty.ok 0 t) (ev : Eventually d e)
    (cf₀ : Closed f₀) (cf : Closed f) (cq₀ : Closed q₀) (cq : Closed q)
    (lf : low (.arr a (.var 1)) (add d π) f₀)
    (rf : test (.arr a (.var 1)) (more e δ) f₀)
    (lq : low (P a) (add d π) q₀) (rq : test (P a) (more e δ) q₀)
    (use : ∀ x, Closed x → d.holds x → (∀ r, (e r).holds x) →
      ∀ y, Closed y → (range c t j q₀ q).holds x y →
        (σ 0).holds (ap f₀ x) (run f x y)) :
    (σ 0).holds (ap (ap (ap k₀ bot) f₀) q₀) (run (run (run k bot (code t)) f₀ f) q₀ q) :=
  hk t ht 0 d e _ (allowed ev c t j q₀ q) f₀ cf₀ lf rf f cf use
    q₀ cq₀ lq rq q cq (reader c t j q₀ q σ d π e δ)

end F17.Layered.PairLaw
