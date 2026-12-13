import FrontierResearch.Arrays.Supply

/-! The same finite-word handler is used in every copy. It
ignores ordinary arguments, so the larger grammar costs nothing. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code vv)
open Tags (ap bot cb)
open Rows (paint prefixAt color output handler)
open Finite (joinCode)

def handle (l : List Path) (i : Ty) : Row := fun j => handler (paths l) i j.2

theorem handleGood (l i) : good (handle l i) := fun _ => Rows.handlerClosed _ _ _

theorem handlerPasses {W : Policy} {i} (o : Ty.ok 0 i) (h : W (fixed i) full) (l σ n) :
    holds W (.all (body l)) (extendAt 0 full σ) n (handle l i) := by
  intro m _ a _ q _ r _ z c g s e u b _ t v p w _
  have y : act (act (act (act (handle l i) (markTag a)) z) u) p =
      fun j => output j.2 (paths l) i (code (a j.1)) (z j) :=
    funext fun j => Rows.invoke _ _ _ _ (c j) (b j) (w j)
  rw [y]
  change full.holds t _
  by_cases empty : paths l = []
  · simp only [output,if_pos empty,prefixAt,joinCode]
    have g (j : Slot) : Rows.component j.2 (code (.arr (a j.1) vv)) =
        paint (.arr (a j.1) vv) j.2 := congrFun (color _) j.2
    simp only [g]
    exact row (fun m => .arr (a m) vv) t
  have y := (manyTest _ _ _ _ _).mp (g t (move e v) (fixed i) (fun _ => o) full h)
    t (stay _) _ (samplePasses a l W t) (diag bot) (fun _ => cb) (q.base t)
  rw [feeding] at y
  simp only [output,if_neg empty]
  exact y

theorem unseen {W : Policy} {i l σ n x} (o : Ty.ok 0 i) (v : W (fixed i) full)
    (u : holds W (N l) σ n x) :
    Soon (fun m => ¬ Rows.seen (paths l) i (x (m,none))) := by
  have q := u n (stay _) (fixed i) (fun _ => o) _ v n (stay _) (handle l i)
    (handleGood _ _) (handlerPasses o v _ _ _)
  exact (show full.holds n _ from q).1.imp fun _ h => h.1

end F17.Arrays
