import FrontierResearch.Hidden.Test

namespace F17.Hidden
open Pure.Model Positions F17.Stream
open Tags (ap bot cb val absD eval finVal fixed change closedAp closedVal)

def call (k : D) (x : D) := ap (ap x bot) k
def recur (k : D) := absD (call k)

theorem callFin (k) : Tags.Fin (call k) :=
  Tags.finAp (Tags.finAp Tags.Boundary.finId (Tags.constFin _)) (Tags.constFin _)
theorem recurClosed (k) : Closed (recur k) :=
  Tags.closedAbs (callFin k) (fun _ h => closedAp (closedAp h _) _)
theorem strict (k) : ap (recur k) bot = bot := by
  rw [recur,eval (callFin k) cb,call,Tags.apBot,Tags.apBot]

def ask (k p : D) := ap (ap (ap k bot) (recur k)) p

theorem compute (f) {p k} (hp : Closed p) (hk : Closed k) :
    ap (ap (ap (Raw.value (wrap f)) p) bot) k = ask k p := by
  unfold Raw.value wrap
  rw [val,eval (finVal _ (fixed _) (change _)) hp]
  rw [val,eval (finVal _ (change _) (fixed _)) cb]
  rw [val,eval (finVal _ (fixed _) (change _)) hk]
  rfl

def sectionTy (f : Ty) := Ty.all (.arr (.var 0) f)
def inject (j : Tm) (x : D) := ap (ap (Raw.value j) bot) x

variable {f : Ty} {j : Tm} (hj : Has 0 [] j (sectionTy f))
theorem injClosed (x) : Closed (inject j x) :=
  closedAp (closedAp (closedVal _ Raw.valid Raw.valid) _) _

include hj

theorem related (q c : Can) {x y} (a : Closed x) (b : Closed y) (e : c.rel x y) :
    check base f (insertAt 0 c (insertAt 0 q σ)) (inject j x) (inject j y) := by
  have w := typing (e := base) (ρ := insertAt 0 q σ) hj
    Raw.valid Raw.valid Raw.valid Raw.valid (fun _ => ⟨(),trivial,rfl,rfl⟩)
    (fun _ _ h => by simp at h)
  exact w () c trivial x y a b e

end F17.Hidden
