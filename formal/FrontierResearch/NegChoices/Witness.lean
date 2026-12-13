import FrontierResearch.NegChoices.Tests

/-! At a failing coordinate one closed input suffices. It must
return an empty extracted answer, or saturation would hide failure. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Tags (bot cb ap apBot closedAp cp)
open Rows (Below apBelow same)
open Fibre (hi)

theorem oneArrow {k s t m i f} (cf : Closed f) (u : ∀ y, Closed y →
    (∀ z, ¬ look k s (m,some i) y z) → Below (ap f y) (peak k t (m,some i))) :
    Below f (peak k (.arr s t) (m,some i)) := by
  apply Growth.applications cf (peakGood _ _ _)
  intro x c a v
  rw [arrowAt c]
  by_cases e : ∃ z, look k s (m,some i) x z
  · left
    have greatest (p : Growth.Form) (w : Tok) :
        Growth.constant p (Growth.extend (index (m,some i)) (look k s (m,some i) x)) w := by
      induction p generalizing w with
      | atom => exact e
      | fn _ _ _ ih => exact ih (cod w)
    exact greatest _ _
  exact Or.inr (u _ c (fun z h => e ⟨z,h⟩) a v)

theorem oneChoice {k p m i f} (cf : Closed f) (u : ∀ a ∈ k m,
    Below (ap (ap f (Diagonal.code a)) hi) (peak k p (m,some i))) :
    Below f (peak k (.poly p) (m,some i)) := by
  apply Growth.applications cf (peakGood _ _ _)
  intro t c
  apply Growth.applications (closedAp cf _) (closedAp (peakGood _ _ _) _)
  intro x h z v
  rw [atType c h]
  by_cases b : away (k m) t
  · exact .inr b
  obtain ⟨a,y⟩ := Classical.not_forall.mp b
  have e : a ∈ k m := Classical.byContradiction (fun g => y (fun w => False.elim (g w)))
  have low : Below t (Diagonal.code a) :=
    fun w r => Classical.byContradiction (fun j => y (fun _ => ⟨w,r,j⟩))
  exact .inl (u a e z (apBelow (apBelow (same f) low) (fun _ _ => Square.greatest _) z v))

theorem isolated.testAt {u x} (h : isolated u x) (W p n) : test W full p n x := by
  induction p generalizing n x with
  | base => exact h.fullAt _
  | arr _ _ _ ih => exact fun _ _ y _ _ => ih (h.apply y) _
  | poly _ ih => exact fun _ _ a _ _ _ _ _ y _ _ => ih ((h.apply (markTag a)).apply y) _

theorem lookBot (k p j) : look k p j bot = bot := by
  induction p <;> simp_all [look,apBot]

def bounded (k : Lists) (p : Tree) (s : Lists) (f : Row) :=
  Soon (fun m => ∀ i ∉ s m, Below (f (m,some i)) (peak k p (m,some i)))

theorem polyBound {W k p s f} (cf : good f) (a : Alphabet W k)
    (h : ∀ t, over k t → bounded k p s (act (act f (markTag t)) (diag hi))) :
    bounded k (.poly p) s f := by
  have y : Soon (fun m => ∀ t ∈ k m, ∀ i ∉ s m,
      Below (ap (ap (f (m,some i)) (Diagonal.code t)) hi) (peak k p (m,some i))) :=
    allSoon a h
  exact y.imp fun _ v i e => oneChoice (cf _) (fun t w => v t w i e)

end F17.NegChoices
