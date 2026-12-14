import FrontierResearch.LayerRecovery.Observe

/-! The two lost requests both satisfy the source test. They
need not be graphs of closed System F programs. -/
namespace F17.LayerRecovery
open Pure.Model Diagonal
open Tags (ap bot cb cp initial token)
open Positions (big bigAp)
open Tower.Option (marker markerClosed)
open CarrierAmplification (menu closedRequest access)
open FiniteSpecialisation.Relative (T)

theorem active {W : Policy} : holds W N initial marker := by
  intro i _ q _ l cl _ g cg hg
  simp only [marker,token,Tags.supply [] _ (show Closed (code i) from cp _) (by simp [Fits]),
    Tags.supply [] _ cl (by simp [Fits])]
  by_cases v : g .ground
  · have e : g = big := funext fun b => propext
      ⟨fun _ => trivial,fun _ => cg (Square.greatest b) v⟩
    have k : q.holds (ap g bot) := hg _ cb (basic _ _ _)
    rw [e,bigAp] at k
    rw [Tags.supply [.ground] _ cg (by simpa [Fits] using v)]
    have z : Tags.point .ground = big :=
      funext fun b => propext ⟨fun _ => trivial,fun _ => Square.greatest b⟩
    rwa [z]
  have m : ¬ Fits g [.ground] := fun t => v (t _ (by simp))
  rw [Tags.miss _ _ cg m]
  exact q.base

theorem passes {W : Policy} (a : menu W make read) {x} (c : Closed x)
    (u : holds W N initial x) : holds W (T N) initial (ask vv x bot) := by
  apply (access validVV a (constClosed c) cb).mpr
  refine ⟨Tags.tiny,CarrierAmplification.free a _,?_,?_⟩
  · intro y cy _
    rwa [constant,Tags.eval (Tags.constFin _) cy]
  intro _ _ _ _ _ _ _
  rw [Tags.apBot,Tags.apBot]
  exact Tags.tiny.base

theorem lost {W : Policy} (a : menu W make read) :
    ∃ x y, Closed x ∧ Closed y ∧ holds W (T N) initial x ∧ holds W (T N) initial y ∧
      x ≠ y ∧ ap (raw I make) x = ap (raw I make) y :=
  ⟨_,_,closedRequest _ _ _,closedRequest _ _ _,passes a markerClosed active,
    passes a cb (basic _ _ _),different _ _ cb,same _ _ cb⟩

end F17.LayerRecovery
