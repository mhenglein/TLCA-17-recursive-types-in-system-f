import FrontierResearch.HiddenRefinement.Typing

/-! A single missing successor suffices. -/
namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Tags (absD eval constFin closedAbs finAp)
open Tags.Boundary (finId)
open Diagonal (grow)

def upTree (y : D) := absD (Layered.diagonal (fun _ => y))

theorem upFin : Tags.Fin upTree :=
  fun y t => Halving.packFin (constFin Fibre.hi)
    (fun x z => finAp finId (constFin _) x (cod (cod z))) y (cod t)
theorem upClosed {y} (cy : Closed y) : Closed (upTree y) :=
  Layered.diagClosed (constFin _) fun _ _ => cy
theorem upAt (y) {x} (c : Closed x) : ap (upTree y) x = grow (ap y x) :=
  eval (Layered.diagFin (constFin _)) c

theorem live (y) : upTree y ≠ bot := by
  intro h
  have e := upAt y cb
  rw [h,Tags.apBot] at e
  have bad : Height.marked bot := e.symm ▸ (show Height.marked (grow (ap y bot)) from Height.mark _)
  simp [Height.marked,Square.obs,Tags.apBot,bot] at bad

abbrev L (d) := name (large d)

theorem upPass {d y} (h : (L d).holds y) : (L d).holds (upTree y) := by
  intro x c p
  rw [upAt _ c]
  exact Diagonal.builds (h x c p)

def breach (d) (C : Can) :=
  ∃ y, Closed y ∧ (L d).holds y ∧ C.holds y ∧ ¬ C.holds (upTree y)

def drop (d : Ty) (y : D) : Can := ⟨fun z => (L d).holds z ∧ z ≠ upTree y,(L d).base,(live y).symm⟩

theorem lost {d y} (c : Closed y) (p : (L d).holds y) : breach d (drop d y) := by
  refine ⟨y,c,p,⟨p,?_⟩,fun h => h.2 rfl⟩
  intro e
  have u := congrArg (fun z => ap z bot) e
  exact Diagonal.noFix (p bot cb (name d).base) (u.trans (upAt _ cb))

/-- Keep the whole image. The deleted successor depends on the supplied map. -/
theorem avoid {d g} (c : Closed g)
    (h : ∀ x, Closed x → (name d).holds x → (L d).holds (ap g x)) :
    ∃ C, breach d C ∧ ∀ x, Closed x → (name d).holds x → C.holds (ap g x) := by
  let y := absD fun x => ap (ap g x) x
  have fin : Tags.Fin (fun x => ap (ap g x) x) := finAp (finAp (constFin _) finId) finId
  have p : (L d).holds y := by
    intro x cx px
    unfold y
    rw [eval fin cx]
    exact h x cx px x cx px
  refine ⟨drop d y,lost (closedAbs fin (fun _ _ => closedAp (closedAp c _) _)) p,?_⟩
  intro x cx px
  refine ⟨h x cx px,?_⟩
  intro e
  apply Diagonal.noFix (p x cx px)
  have b : ap y x = ap (ap g x) x := eval fin cx
  exact b.trans ((congrArg (fun z => ap z x) e).trans (upAt _ cx))

theorem keep {d x} (c : Closed x) (p : (L d).holds x) : ∃ C, breach d C ∧ C.holds x := by
  obtain ⟨C,h,f⟩ := avoid (d := d) (closedAbs (constFin x) (fun _ _ => c))
    (fun _ cx _ => (eval (constFin x) cx).symm ▸ p)
  have v := f bot cb (name d).base
  rw [eval (constFin _) cb] at v
  exact ⟨C,h,v⟩

end F17.HiddenRefinement
