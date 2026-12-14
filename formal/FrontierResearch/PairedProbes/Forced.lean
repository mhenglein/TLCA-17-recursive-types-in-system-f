import FrontierResearch.PairedProbes.Admission
import FrontierResearch.FixedPrefix.Forced

namespace F17.Layered.Paired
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
    ζ' 0 = codes.get (j+1) ∧ Later ζ s ζ' s' ∧ Silent (s' 4) ∧ Tags.val m ζ' s' = w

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
    intro Z ζ' s' good tag later silent eq
    exact gap ⟨Z,ζ',s',good,tag,later,silent,eq⟩
  exact noRule (m := m) ⟨reader,ht⟩ block hr law

theorem previous {m} (p : Required m) (sample : Sample) :
    FixedPrefix.Required m sample := by
  obtain ⟨d,B,ζ,s,v,z,k⟩ := p
  refine ⟨d,B,ζ,s,v,z,fun t _ => ?_⟩
  obtain ⟨Z,ζ',s',good,tag,later,_,e⟩ := k (large t) 0 _ sample.legal (sample.passes t)
  exact ⟨Z,ζ',s',good,tag,later,e⟩

theorem persistent {m} (h : Has 4 ΓD m (H a)) (p : Required m) :
    FixedPrefix.Persistent m :=
  FixedPrefix.persist h (previous p ReplyFinite.sample)

theorem constant {m} (p : Required m) :
    ∃ d B ζ s, Good (add (name B) (add (name d) seed)) ΓK ζ s ∧ s 5 = bot ∧
      ∀ (T : Ty) (j : Nat) (x : D), Closed x → (name T).holds x →
        Extends m d B ζ s T j (ReplyRange.const x) := by
  obtain ⟨d,B,ζ,s,v,z,k⟩ := p
  refine ⟨d,B,ζ,s,v,z,fun T j x cx px => k T j _ (ReplyRange.cc cx) ?_⟩
  intro q cq _
  rw [ReplyRange.kc cq]
  exact px

end F17.Layered.Paired
