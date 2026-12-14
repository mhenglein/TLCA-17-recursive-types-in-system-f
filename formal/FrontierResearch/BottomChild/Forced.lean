import FrontierResearch.BottomChild.Admission

namespace F17.Layered.BottomChild
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Request (Shape Later ctor)

/-- An extension may depend on the description T, the tag j+1 and
the entire requested graph w. The earlier variables are unchanged. -/
def Extends (m : Tm) (d B : Ty) (ζ s : Env) (T : Ty) (j : Nat) (w : D) :=
  ∃ Z ζ' s',
    Good (add (name T) (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ' s' ∧
    ζ' 0 = codes.get (j+1) ∧ Later ζ s ζ' s' ∧ s' 4 = bot ∧ Tags.val m ζ' s' = w

/-- One prefix, before any choices of the later description, tag and handler. -/
def Required (m : Tm) :=
  ∃ d B ζ s, Good (add (name B) (add (name d) seed)) ΓK ζ s ∧ s 5 = bot ∧
    ∀ (T : Ty) (j : Nat) (w : D), Closed w → low (H a) (add (name T) seed) w →
      Extends m d B ζ s T j w

theorem necessary {m r f} (ht : Has 4 ΓD m (H a)) (hr : Has 0 [] r (Interaction.recursion N f))
    (law : Algebra.Law N (ctor m) r) : Required m := by
  apply Classical.byContradiction
  intro no
  have block : Stops m := by
    intro d B ζ s v zero
    apply Classical.byContradiction
    intro e
    apply no
    refine ⟨d,B,ζ,s,v,zero,fun T j w cw pw => ?_⟩
    apply Classical.byContradiction
    intro gap
    apply e
    refine ⟨⟨T,j,w,cw,pw⟩,?_⟩
    intro Z ζ' s' good tag later zero' eq
    exact gap ⟨Z,ζ',s',good,tag,later,zero',eq⟩
  exact noRule (m := m) ⟨reader,ht⟩ block hr law

/-- Neither projection to the previous condition changes a description,
an environment, or the order in which they are chosen. -/
theorem forget {m} (p : Required m) : Paired.Required m := by
  obtain ⟨d,B,ζ,s,v,z,k⟩ := p
  refine ⟨d,B,ζ,s,v,z,fun t j w cw pw => ?_⟩
  obtain ⟨Z,ζ',s',good,tag,later,zero,eq⟩ := k t j w cw pw
  refine ⟨Z,ζ',s',good,tag,later,?_,eq⟩
  intro i
  rw [zero,Tags.apBot]

end F17.Layered.BottomChild
