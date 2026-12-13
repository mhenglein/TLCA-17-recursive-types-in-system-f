import FrontierResearch.BooleanPairing.Samples
import FrontierResearch.Tower.Branch

namespace F17.BooleanPairing
open Tm Pure.Model F17.Stream
open Tower.Option (marker markerLive markerClosed blind)
open Tags (val bot cb)

def op := Ty.arr (.var 0) (.arr (.var 0) (.var 0))
def tree (a : Ty) := Ty.all (.arr a (.arr op (.var 0)))
def child (i : Nat) := app (app (inst (var (i+2)) (.var 0)) (var 1)) (var 0)
def node (a : Ty) := gen (lam a (lam op (app (app (var 0) (child 0)) (child 1))))

theorem nodeTyped {a} (ha : Ty.ok 1 a) :
    Has 0 [tree a,tree a] (node a) (tree a) := by
  have keep {b : Ty} {j} (h : Ty.ok (j+1) b) : Ty.put j (.var j) b = b := by
    induction b generalizing j with
    | var i =>
      have v : i < j+1 := h
      rcases (show i < j ∨ i = j by omega) with w | rfl <;> simp [Ty.put, *]
    | arr _ _ x y => simp [Ty.put,x h.1,y h.2]
    | all _ x => simp [Ty.put,Ty.liftAt,x (j := j+1) h]
  have ht : Ty.ok 0 (tree a) := ⟨ha,by simp [op,Ty.ok]⟩
  have c (i : Nat) (h : i < 2) :
      Has 1 [op,a,tree a,tree a] (child i) (.var 0) := by
    apply Has.app (a := op)
    · apply Has.app (a := a)
      · rw [← show Ty.put 0 (.var 0) (.arr a (.arr op (.var 0))) = .arr a (.arr op (.var 0)) by
          simp [Ty.put,keep ha]; rfl]
        apply Has.inst
        · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact .var rfl
        · exact Nat.zero_lt_succ 0
      · exact .var rfl
    · exact .var rfl
  apply Has.gen
  simp only [List.map,liftClosed ht]
  exact (.lam ha (.lam (by simp [op,Ty.ok])
    (.app (a := .var 0) (.app (a := .var 0) (.var rfl) (c 0 (by decide))) (c 1 (by decide)))))

def env (x : D) := push x (push bot Raw.empty)

theorem collision (b) :
    val (node b) Raw.empty (env marker) = val (node b) Raw.empty (env bot) := by
  simp only [node,child,val]
  apply Tags.absEq
  intro i u
  apply Tags.absEq
  intro l v
  apply Tags.absEq
  intro a w
  exact congrArg (fun f => Tags.ap f (Tags.ap (Tags.ap (Tags.ap bot i) l) a))
    (blind u v w id)

theorem noFirst {d b} (hd : Has 0 [] d (.arr (tree b) (tree b))) :
    ¬ Conv (app d (node b)) (var 0) := by
  intro e
  have test {x} (hx : Closed x) := Tags.sound e Raw.valid ((Raw.valid.pushD cb).pushD hx)
  have a := test markerClosed
  have z := test cb
  simp only [val,Raw.ignore hd] at a z
  have eq := collision b
  unfold env at eq
  rw [eq] at a
  exact markerLive (a.symm.trans z)

end F17.BooleanPairing
