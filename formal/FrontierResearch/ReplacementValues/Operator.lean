import FrontierResearch.ErasedArguments.Intervene
import FrontierResearch.ErasedArguments.Mask

/-! A replacement can depend on the particular input graph at an
inactive coordinate. Semantic admissibility is imposed separately. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)

open Tags (constFin)

structure Rule where
  atGap : Ty → Nat → Nat → D → D
  closed : ∀ u r i {z}, Closed z → Closed (atGap u r i z)
  small : ∀ u r i {x}, Tags.Fin x → Tags.Fin (fun y => atGap u r i (x y))

variable (P : Rule) (w : Window)

def trans : Ty → Nat → Nat → D → D
  | .var j, r, i, f => if on w r i then f else P.atGap (.var j) r i f
  | .all b, r, i, f => if on w r i then
      SwappedModels.bind (i+1) (fun x => trans b r i (feed (i+1) f x))
    else P.atGap (.all b) r i f
  | .arr a b, r, i, f => if on w r i then
      SwappedModels.bind (i+1) (fun x => trans b r i (feed (i+1) f
        (fun j => trans a (r+1) j (x j))))
    else P.atGap (.arr a b) r i f

def change (u : Ty) (r : Nat) (x : Row) : Row := fun i => trans P w u r i (x i)

theorem dormant (u r i x) (l : ¬ on w r i) :
    trans P w u r i x = P.atGap u r i x := by
  cases u <;> rw [trans,if_neg l]

theorem small (u r i) {f} (c : Tags.Fin f) :
    Tags.Fin (fun y => trans P w u r i (f y)) := by
  induction u generalizing i r f with
  | var j =>
    by_cases l : on w r i
    · simpa only [trans,l,if_true] using (show Tags.Fin f from c)
    simpa only [trans,l,if_false] using P.small (.var j) r i c
  | all b h =>
    by_cases l : on w r i
    · simp only [trans,l,if_true]
      exact bindFin (f := fun y x => trans P w b r i (feed (i+1) (f y) x)) _
        (fun v => h _ _ (feedFin c v _))
    simpa only [trans,l,if_false] using P.small (.all b) r i c
  | arr a b h z =>
    by_cases l : on w r i
    · simp only [trans,l,if_true]
      exact bindFin (f := fun y x => trans P w b r i (feed (i+1) (f y)
        (change P w a (r+1) x))) _ (fun {x} v => z _ _ (feedFin
          (x := fun y => change P w a (r+1) (x y)) c (fun j => h _ _ (v j)) _))
    simpa only [trans,l,if_false] using P.small (.arr a b) r i c

theorem canAll (f r i b) : continuous
    (fun x => trans P w b r i (feed (i+1) f x)) :=
  fun v => small P w _ _ _ (feedFin (constFin _) v _)

theorem canArr (f r i a b) : continuous
    (fun x => trans P w b r i (feed (i+1) f (change P w a (r+1) x))) :=
  fun {x} v => small P w _ _ _ (feedFin (x := fun y => change P w a (r+1) (x y))
    (constFin _) (fun j => small P w _ _ j (v j)) _)

theorem closed (u r i) {f} (c : Closed f) : Closed (trans P w u r i f) := by
  induction u generalizing i r f with
  | var j =>
    rw [trans]
    split
    · exact c
    exact P.closed _ _ _ c
  | all b h =>
    rw [trans]
    split
    · exact bindClosed (canAll P w _ _ _ _) (fun _ _ => h _ _ (feedClosed c _ _)) _
    exact P.closed _ _ _ c
  | arr a b _ z =>
    rw [trans]
    split
    · exact bindClosed (canArr P w _ _ _ _ _) (fun _ _ => z _ _ (feedClosed c _ _)) _
    exact P.closed _ _ _ c

theorem goodChange (u r) {x} (c : valid x) : valid (change P w u r x) :=
  fun i => closed P w _ _ _ (c i)

theorem feedEq {x y} (n : Nat) (b : same n x y) (f) :
    feed n f x = feed n f y := by
  induction n generalizing f with
  | zero => rfl
  | succ n h =>
    rw [feed,feed,b n (by omega)]
    exact h (fun i l => b i (by omega)) _

theorem applyAll {x} (v : valid x) (b r i f) (l : on w r i) :
    feed (i+1) (trans P w (.all b) r i f) x = trans P w b r i (feed (i+1) f x) := by
  rw [trans,if_pos l,evalBind (canAll P w _ _ _ _) v,
    feedEq (x := clip (i+1) x) (y := x) _ (fun i h => by simp [clip,h])]

theorem applyArr {x} (v : valid x) (a b r i f) (l : on w r i) :
    feed (i+1) (trans P w (.arr a b) r i f) x =
      trans P w b r i (feed (i+1) f (change P w a (r+1) x)) := by
  rw [trans,if_pos l]
  have eq : same (i+1) (change P w a (r+1) (clip (i+1) x)) (change P w a (r+1) x) :=
    fun _ h => by simp [change,clip,h]
  exact (evalBind (canArr P w _ _ _ _ _) v _).trans (congrArg _ (feedEq _ eq f))

end F17.ReplacementValues
