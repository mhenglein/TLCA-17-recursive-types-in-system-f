import FrontierResearch.ContinuumRequests.Menu

/-! A single handler maps sources to targets. It preserves the
full relation but loses a legal call after a target is removed. -/
namespace F17.ContinuumRequests
open Pure.Model FiniteSpecialisation.Relative
open Diagonal (code)
open Tags (bot cb cp ap absD closedAp closedAbs constFin eval finAp)
open Joins (identity ci)
open PositiveRequests (dispatch atCode atBot)

def convert (t : Ty) := if t = alarm then bot else code tgt
def translate : Row
  | .main => identity
  | .bit _ => bot
  | .flag _ => dispatch convert

theorem goodTrans : good translate := by
  intro j; cases j with
  | main => exact ci
  | bit => exact cb
  | flag =>
    apply PositiveRequests.closed
    intro t; unfold convert; split <;> first | exact cb | exact cp _

theorem changes {b} (u : b ≠ alarm) (r) : act translate (flag b r) = target r := by
  funext j
  cases j with
  | main => exact eval Tags.Boundary.finId (outClosed _)
  | bit => exact Tags.apBot _
  | flag =>
    simp only [act,translate,target,flag]
    split
    · rw [atCode]; simp [convert,u]
    · exact atBot _

theorem erases (k l) : act translate (signal k l) = diag bot := by
  funext j
  cases j with
  | main => exact eval Tags.Boundary.finId cb
  | bit => exact Tags.apBot _
  | flag =>
    simp only [act,translate,signal]
    split
    · rw [atCode]; simp [convert,diag]
    · exact atBot _

theorem preserves {s x} (h : (full s).holds x) : (full s).holds (act translate x) := by
  rcases h with rfl|⟨i,u,rfl⟩|⟨i,u,rfl⟩|⟨k,l,_,rfl⟩
  · have e : act translate (diag bot) = diag bot := by
      funext j
      cases j with
      | main => exact eval Tags.Boundary.finId cb
      | bit => exact Tags.apBot _
      | flag => exact atBot _
    rw [e]; exact (full _).base
  · rw [source,changes (by decide : src ≠ alarm)]
    exact accepted.mpr u
  · rw [target,changes (by decide : tgt ≠ alarm)]
    exact accepted.mpr u
  · rw [erases]; exact (full _).base

def consume (j : Slot) (r : D) := absD (fun _ => ap (translate j) (ap r bot))
def handler : Row := fun j => absD fun _ => absD fun _ => absD (consume j)

theorem third (j) : Tags.Fin (consume j) :=
  fun x u => finAp (constFin (translate j)) (finAp Tags.Boundary.finId (constFin bot)) x (cod u)

theorem goodHandler : good handler :=
  fun j => closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
    closedAbs (third j) fun _ _ => closedAbs (constFin _) fun _ _ => closedAp (goodTrans j) _

theorem invoke (i) {x y z} (u : good x) (v : good y) (w : good z) :
    act (act (act (act handler (diag (code i))) x) y) z = act translate (act y (diag bot)) := by
  funext j
  simp only [act,handler,diag]
  rw [eval (constFin _) (show Closed (code i) from cp _),eval (constFin _) (u j),
    eval (third _) (v j),consume,eval (constFin _) (w j)]

theorem passes {W : Policy} {n : Ty} {s} :
    holds W (RAlg (n.liftAt 0) a) (extendAt 0 (full s) initial) handler := by
  intro i _ q _ x u _ y v g z w _
  rw [invoke i u v w]
  exact preserves (g _ goodBot q.base)

def constant (x : Row) := fun j => absD (fun _ => x j)
theorem goodConst {x} (h : good x) : good (constant x) :=
  fun j => closedAbs (constFin _) (fun _ _ => h j)
theorem value (x) {y} (v : good y) : act (constant x) y = x :=
  funext fun j => eval (constFin _) (v j)

end F17.ContinuumRequests
