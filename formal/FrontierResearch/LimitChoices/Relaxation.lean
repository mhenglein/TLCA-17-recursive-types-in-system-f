import FrontierResearch.LimitChoices.Exclusion

namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can ap closedAp)
open PredicateChoices (F subset)
open FiniteSpecialisation.Relative (a)
open CarrierAmplification (closedRequest)

variable {W : Policy} {n b : Ty} {c r : Tm} {m : Nat}

def boundary (W : Policy) (n : Ty) (x : D) :=
  ∃ g, Closed g ∧ x = Height.limit g ∧ (∀ i, (J W n).holds (Height.chain g i)) ∧
    ¬ (J W n).holds x

theorem simultaneous (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (L : Nat → Can) (loose : ∀ i, ¬ subset (L i) (J W n)) :
    ∃ p, Closed p ∧ (∀ i, input W m (L i) p) ∧
      boundary W n (ap (raw n c) p) := by
  have existsZ (i) : ∃ x, Closed x ∧ (L i).holds x ∧ ¬ (J W n).holds x := by
    apply Classical.byContradiction
    intro no
    exact loose i fun x cx px => Classical.byContradiction fun b => no ⟨x,cx,px,b⟩
  let z := fun i => Classical.choose (existsZ i)
  have hz (i) := Classical.choose_spec (existsZ i)
  have closed (i) : Closed (z i) := (hz i).1
  let w := result n c b z
  refine ⟨trial b (list z w), closedRequest _ _ _, ?_, ?_⟩
  · intro i
    apply (shape s.legal s.slots (CarrierAmplification.free s.narrow)
      (listClosed (resultGood n c b z) closed) _ _ _).mpr
    exact ⟨i+1,(hz i).2.1⟩
  exact ⟨source (raw n c) b z,good (closedRaw _ _) _ _,equation (closedRaw _ _) _ _,
    approximations s closed,fun v => fails s t law closed (fun i => (hz i).2.2)
      ((congrArg (J W n).holds (equation (closedRaw n c) b z)).mp v)⟩

theorem slice (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (L : Nat → Can) (test : Nat → D → Prop)
    (all : ∀ x, boundary W n x → ¬ ∀ i, test i x)
    (localize : ∀ i p, Closed p → input W m (L i) p → test i (ap (raw n c) p)) :
    ∃ i, subset (L i) (J W n) := by
  apply Classical.byContradiction
  intro none
  obtain ⟨p,h,v,g⟩ := simultaneous s t law L fun i k => none ⟨i,k⟩
  exact all _ g (fun i => localize _ _ h (v i))

end F17.LimitChoices
