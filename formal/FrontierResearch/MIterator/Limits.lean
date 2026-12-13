import FrontierResearch.MIterator.Bound

namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

/-! Each of the two signs has a separate purpose. -/
open Tags (absD closedAbs eval cp)
open Tags.Boundary (finId)

def badTail := stepBody (.var 0) (.var 0)
def free : Assignment := fun _ => total

/-- X as the tail has the wrong sign. At a total B the maximal
candidate is total, but the bottom-only candidate rejects H. -/
theorem wrongTail :
    (∀ r, good r → holds full (.var 0) free (act r (diag bot)) →
      holds full (.var 0)
        (extendAt 0 (pre (test (.var 0) free) (r .a) (r .b)) free)
        (act (diag hi) r)) ∧
    ¬ (∀ c, holds full badTail (extendAt 0 c free) (diag hi)) := by
  constructor
  · exact fun _ _ _ => Or.inr trivial
  · intro h
    let c : Can := ⟨fun y => y .a = bot,rfl⟩
    have bad : ap hi bot = bot := h c (diag bot) (fun _ => cb) (fun _ _ _ => trivial)
    exact different ((hiAp cb).symm.trans bad)

def testStep := step (.var 0) (.var 1)
def sample := two (absD (call hi)) (absD (call bot))

theorem sampleGood : good (guardAt 2 sample) :=
  guards (goodTwo (closedAbs (cf hi) (fun _ g => closedAp g _))
    (closedAbs (cf bot) (fun _ g => closedAp g _))) 2

theorem sampling {r} (g : good r) :
    bits.holds (act sample r) ↔ bit (ap (r .a) hi) = bit (ap (r .b) bot) := by
  change bit (ap (absD (call hi)) (r .a)) = bit (ap (absD (call bot)) (r .b)) ↔ _
  rw [eval (cf hi) (g .a),eval (cf bot) (g .b)]
  rfl

/-- At a positive occurrence of the new binder the baseline need
not imply the full test. At tag 3 the two sides read H and bottom. -/
theorem wrongDirection :
    Shape false testStep ∧ good (guardAt 2 sample) ∧
    holds (policy False) testStep σ (guardAt 2 sample) ∧
    ¬ holds full testStep σ (guardAt 2 sample) := by
  refine ⟨.call (.var _ _) (.var _ _) (by simp [sign]),sampleGood,?_,?_⟩
  · intro i c a
    by_cases u : i = 2+1
    · subst i
      rcases a.2 with bad|rfl|bad
      · contradiction
      · rw [hit]
        intro r g f
        exact (sampling g).mpr (f (two hi bot) (goodTwo (cp _) cb) trivial)
      · exact False.elim bad.1
    · rw [skipAt _ _ _ u]
      exact basic _ _ _
  · intro h
    have f := h 3 bits ⟨Nat.le_refl _,Or.inr (Or.inr ⟨trivial,rfl,rfl⟩)⟩
    rw [hit] at f
    have c : Closed identity := closedAbs finId (fun _ a => a)
    have r : holds full (.arr (.var 0) (.var 1)) (extendAt 0 bits σ) (diag identity) := by
      intro x g a
      rw [show act (diag identity) x = x from funext fun j => eval finId (g j)]
      exact a
    have z := (sampling (r := diag identity) (fun _ => c)).mp (f _ (fun _ => c) r)
    change bit (ap identity hi) = bit (ap identity bot) at z
    rw [identity, eval finId (show Closed hi from cp _),eval finId cb] at z
    simp [hi] at z

end F17.MIterator
