import FrontierResearch.Layered.Exclusion
import FrontierResearch.Cofinal.Control

namespace F17.FixedPrefix
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Layered.Request
open Tags (val)

def Extends (m : Tm) (sample : Layered.Sample) (d B t : Ty) (ζ s : Env) :=
  ∃ Z ζ' s',
    Good (add (name (large t)) (add (name Z) (add (name B) (add (name d) seed)))) ΓD ζ' s' ∧
    ζ' 0 = codes.get 1 ∧ Later ζ s ζ' s' ∧ val m ζ' s' = sample.value

def Required (m : Tm) (sample : Layered.Sample) :=
  ∃ d B ζ s, Good (add (name B) (add (name d) seed)) Layered.ΓK ζ s ∧
    s 5 = bot ∧ ∀ t, d ≠ large t → Extends m sample d B t ζ s

/-- The same six lower inputs and two earlier tags must work for every legal target. -/
theorem necessary {m r f} (ht : Has 4 ΓD m (H a)) (hr : Has 0 [] r (Interaction.recursion N f))
    (law : Algebra.Law N (ctor m) r) (sample : Layered.Sample) : Required m sample := by
  apply Classical.byContradiction
  intro no
  let test : Shape m := ⟨sample,ht⟩
  have block : test.Stops := by
    intro d B ζ s v zero
    apply Classical.byContradiction
    intro e
    apply no
    refine ⟨d,B,ζ,s,v,zero,fun t ne => ?_⟩
    apply Classical.byContradiction
    intro gap
    apply e
    refine ⟨t,ne,?_⟩
    intro Z ζ' s' w tag l eq
    exact gap ⟨Z,ζ',s',w,tag,l,eq⟩
  exact test.noRule block hr law

theorem forget {m sample} (p : Required m sample) :
    ∃ d, ∀ t, d ≠ large t → ReplyArguments.Copies m sample d t := by
  obtain ⟨d,B,ζ,s,_,_,k⟩ := p
  refine ⟨d,fun t ne => ?_⟩
  obtain ⟨Z,ζ',s',v,tag,_,eq⟩ := k t ne
  exact ⟨B,Z,ζ',s',v,tag,eq⟩

theorem eventuallyFresh {ζ} (l : Tags.Allowed codes allTags ζ) :
    ∃ J, ∀ j ≥ J, Cofinal.Fresh ζ j := by
  obtain ⟨w,_,a⟩ := l 0
  obtain ⟨x,_,b⟩ := l 1
  obtain ⟨y,_,c⟩ := l 2
  obtain ⟨z,_,d⟩ := l 3
  refine ⟨w+x+y+z,?_⟩
  intro j ge i h
  have u : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases u with rfl|rfl|rfl|rfl
  · exact ⟨w,a,by omega⟩
  · exact ⟨x,b,by omega⟩
  · exact ⟨y,c,by omega⟩
  · exact ⟨z,d,by omega⟩

def Persistent (m : Tm) :=
  ∃ d B ζ s, Good (add (name B) (add (name d) seed)) Layered.ΓK ζ s ∧
    s 5 = bot ∧ (∀ t, d ≠ large t → Extends m ReplyFinite.sample d B t ζ s) ∧
    ∃ J, ∀ j ≥ J, ¬ Cofinal.holds j (H a) (add (name d) seed) (s 4)

theorem persist {m} (ht : Has 4 ΓD m (H a)) (p : Required m ReplyFinite.sample) :
    Persistent m := by
  obtain ⟨d,B,ζ,s,v,zero,k⟩ := p
  obtain ⟨Z,ζ',s',w,_,l,eq⟩ := k d (Layered.notLarge d)
  obtain ⟨J,fresh⟩ := eventuallyFresh w.l
  refine ⟨d,B,ζ,s,v,zero,k,J,fun j ge => ?_⟩
  have loss := Cofinal.lost w (fresh j ge) ht eq
  rw [show s' 9 = s 4 from l.2 4] at loss
  exact loss

end F17.FixedPrefix
