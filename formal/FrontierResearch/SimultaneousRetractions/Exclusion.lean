import FrontierResearch.SimultaneousRetractions.Lift
import FrontierResearch.CarrierAmplification.Full

namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (bot)
open Diagonal (code)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Relative (T)

def returns (j : Row) (i : Colour) (X) (f g : Row) :=
  act (act (act (act j (trial answer i)) (diag (code X))) f) g

/-- The encoder may vary the map and transported handler.
Only returns on the trials and on bottom are constrained. -/
structure Carries (A : Can) (k j : Row) : Prop where
  closed : good j
  base : holds W (V a) (extendAt 0 A initial) (act j (diag bot))
  off : ∀ i X f g, X ≠ answer → good f → good g → returns j i X f g = diag bot
  on : ∀ i f g, good f → good g →
    ∃ t, transportTest k f g t ∧ returns j i answer f g = message i t

theorem select {A k j} (ck : good k) (v : legalK A k) (u : Carries A k j) :
    ∃ i, holds W (V a) (extendAt 0 A initial) (act j (trial answer i)) := by
  obtain ⟨i,bad⟩ := missed ck v
  refine ⟨i,?_⟩
  intro X _ q w f cf hf g cg hg
  change q.holds (returns j i X f g)
  by_cases p : X = answer
  · subst X
    obtain ⟨l,rfl⟩ := w.2 rfl
    obtain ⟨t,yes,e⟩ := u.on i f g cf cg
    rw [e]
    apply accepts.mpr
    by_cases e : i = l
    · subst l
      exact Or.inr (fun eq => bad _ _ cf hf cg hg (eq ▸ yes))
    exact Or.inl e
  rw [u.off _ _ _ _ p cf cg]
  exact q.base

def factors (e : Tm) :=
  ∀ X : Ty, X.ok 0 → ∀ A, W X A → ∀ k, good k → legalK A k →
    ∃ j, Carries A k j ∧ act (act (encode e (query active)) (diag (code X))) k =
      run k active j (diag bot) (diag bot)

theorem succeeds {e} (h : factors e) : holds W N initial (encode e (query active)) := by
  intro X o A w k ck hk
  obtain ⟨j,p,u⟩ := h X o A w k ck hk
  obtain ⟨i,hi⟩ := select ck hk p
  rw [u]
  apply hk active (ArbitraryCarrier.legalLabel 2) _ (allow chosen i) _ p.closed _
    _ goodBot (basic _ _ _) _ goodBot (basic _ _ _)
  intro x cx v
  rw [show V (a.liftAt 0) = (V a).liftAt 0 by rfl,weaken]
  change x = diag bot ∨ x = trial answer i at v
  rcases v with rfl|rfl
  · exact p.base
  exact hi

theorem exclusion {e d} (h : factors e) : ¬ Embeds 0 (T N) N e d :=
  fun p => challenge testGood passes p (succeeds h)

theorem noLaw {e r} (h : factors e) (u : Has 0 [] e (.arr (T N) N))
    (t : Has 0 [] r (Interaction.recursion N (T a))) : ¬ Algebra.Law N e r :=
  fun law => exclusion h (CarrierAmplification.Full.split ok u t law)

theorem carries {A k} (ck : good k) : Carries A k (supply k) := by
  refine ⟨goodSupply ck,?_,?_,?_⟩
  · intro i _ q _ f cf _ g cg _
    rw [supplyAt _ _ goodBot cf cg,actBot,actBot]
    exact q.base
  · intro i X f g ne cf cg
    rw [returns,supplyAt _ _ (goodTrial _ _) cf cg,trialAt _ _ _ (goodChange ck cf cg),if_neg ne]
  intro i f g cf cg
  refine ⟨_,testChange k f g,?_⟩
  rw [returns,supplyAt _ _ (goodTrial _ _) cf cg,trialAt _ _ _ (goodChange ck cf cg),if_pos rfl]

theorem factorsEncoder : factors encoder :=
  fun X _ _ _ _ ck _ => ⟨_,carries ck,atRequest X ck⟩

theorem noDecoder (d) : ¬ Embeds 0 (T N) N encoder d := exclusion factorsEncoder

theorem noFull (r) (t : Has 0 [] r (Interaction.recursion N (T a))) :
    ¬ Algebra.Law N encoder r := noLaw factorsEncoder typeE t

end F17.SimultaneousRetractions
