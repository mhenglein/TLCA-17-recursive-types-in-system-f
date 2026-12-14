import FrontierResearch.HiddenRefinement.Amplify

/-! One omitted test can be restored after seeing the lower argument.
In V the entire image is preserved, even on arguments failing refinement. -/
namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Layered (stamp stampOk)

theorem reader {Z d σ π δ v t}
    (h : holds (less Z d) (P (.var t)) σ π δ v) :
    holds (full Z) (P (.var t)) σ π δ v := by
  intro a o i u C q w x cx px rx y cy py
  by_cases r : less Z d a i u C q
  · exact h a o i u C q r x cx px rx y cy py
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := absent w r
  obtain ⟨E,b,m⟩ := keep (d := d) cx px
  exact h _ o _ _ _ _ (stillHere Z b) _ cx px m _ cy py

theorem field {Z d σ π δ v t} (bound : π t = name d)
    (h : holds (less Z d) (V (.var t)) σ π δ v) :
    holds (full Z) (V (.var t)) σ π δ v := by
  intro a o i u C q w f cf pf rf k ck hk g cg pg rg l cl hl
  by_cases r : less Z d a i u C q
  · exact h a o i u C q r f cf pf rf k ck hk g cg pg rg l cl hl
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := absent w r
  have maps : ∀ x, Closed x → (name d).holds x → (L d).holds (ap g x) := by
    rw [← bound]
    exact pg
  obtain ⟨E,b,m⟩ := avoid cg maps
  apply h _ o _ _ _ _ (stillHere Z b) _ cf pf _ _ ck _ _ cg pg _ _ cl _
  · exact fun x cx px _ => rf x cx px px
  · exact fun x cx px _ y cy py => hk x cx px px y cy py
  · rw [← bound] at m
    exact fun x cx px _ => m _ cx px
  · exact fun x cx px rx y cy py => hl x cx px rx y cy py

theorem transfer {Z d q C v}
    (h : holds (full Z) (SimultaneousRetractions.K a) (extendAt 0 q initial) (add (name d)) (add C) v) :
    holds (less Z d) (SimultaneousRetractions.K a) (extendAt 0 q initial) (add (name d)) (add C) v := by
  intro t o i u B r w x cx px rx y cy py f cf pf rf g cg pg b cb' pb rb z cz pz
  apply h t o _ _ _ _ (bigger w) _ cx px rx _ cy _ _ cf pf rf _ cg _ _ cb' pb rb _ cz _
  · intro l cl pl rl m cm pm
    exact field (t := 1) rfl (py _ cl pl rl _ cm pm)
  · exact fun l cl pl rl m cm pm => pg l cl pl rl m cm pm
  · exact reader (t := 0) pz

theorem localN : localized N := by
  intro Z x _ h t o i d C q w r cr p u k ck v
  exact h d t o i d C q (stays w) _ cr p u _ ck (transfer v)

open FiniteSpecialisation.Relative (T)
theorem noSplit (e r) : ¬ Embeds 0 (T N) N e r := fun p => needed p localN

theorem noLaw {e r} (c : Has 0 [] e (.arr (T N) N))
    (h : Has 0 [] r (Interaction.recursion N (T a))) : ¬ Algebra.Law N e r :=
  fun g => noSplit e _ (CarrierAmplification.Full.split SimultaneousRetractions.ok c h g)

end F17.HiddenRefinement
