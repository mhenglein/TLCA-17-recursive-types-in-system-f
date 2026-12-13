import FrontierResearch.Six.Infinite

/-! The two-binder counterexample suggested in the independent reading.
Deleting an ordinary tag really can give a larger input relation. -/
namespace F17.Six
open Pure.Model
open Tags (bot cb codes ap absD)
open Fibre (guard hi hiAp guardClosed onTag offTag)

def exampleType := Ty.all (.all (.arr (.var 0) (.var 1)))
theorem examplePrefix : Prenex exampleType := .all (.all (.done (.arr (.var 0) (.var 1))))
theorem exampleClosed : exampleType.ok 0 := by simp [exampleType,Ty.ok]

def remote := absD (fun _ => guard 0 hi)
def minimum : Can := ⟨fun x => x = diag bot,rfl⟩

theorem remoteClosed : Closed remote :=
  Tags.closedAbs (Tags.constFin _) (fun _ _ => guardClosed _ (Tags.cp _))

theorem remoteTest {i j} (x : D) :
    ap (ap (ap remote (codes.get i)) (codes.get j)) x =
      if j = 1 then ap hi x else bot := by
  rw [remote,Tags.eval (Tags.constFin _) (codes.valid i)]
  split
  · subst j; rw [onTag]
  · rename_i ne
    rw [offTag _ _ _ ne,Tags.apBot]

theorem passesLess : holds (tests (without 0) True) exampleType env (diag remote) := by
  intro i c _ j d ok x _ _
  have e : act (act (act (diag remote) (diag (codes.get i))) (diag (codes.get j))) x =
      diag bot := by
    funext l
    exact (remoteTest (i := i) (j := j) (x l)).trans (if_neg ok.1.2)
  rw [e]
  exact c.base

theorem failsMore : ¬ holds (tests Square.three True) exampleType env (diag remote) := by
  intro h
  have a := h 0 minimum (defaultOK at0 _ _) 1 top (allOK at1 _) (diag bot) (fun _ => cb) trivial
  change act _ _ = diag bot at a
  have e : ap (ap (ap remote (codes.get 0)) (codes.get 1)) bot = bot := congrFun a .a
  rw [remoteTest,if_pos rfl,hiAp cb] at e
  have v : hi .ground := Ent.refl
  rw [e] at v
  exact v

end F17.Six
