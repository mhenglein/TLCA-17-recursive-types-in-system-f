import FrontierResearch.Continuation.Observe

/-! The branch of the case program reports its observation at tag 1.
The outer result need only be E, even when reading a default-tag slice. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Tags (ap bot cb codes)
open Positions (bit call)
open Markers (probe applyProbe probeClosed tell)
open Fibre (guard onTag)

theorem reflect {m z s h x y} (q : Case (wrap m) (wrap m) z s h)
    (cx : Closed x) (cy : Closed y) (u : R (wrap m) (step s x) (step s y))
    {i} (hi : i ≤ 1) : Thin m (slice x i) (slice y i) := by
  intro k l ck cl a
  let us := [codes.get i,k]
  let vs := [codes.get i,l]
  have g : R (seq (wrap m)) (probe us) (probe vs) := by
    intro w r cw cr rel x' y' cx' cy' _
    rw [applyProbe us cw cx',applyProbe vs cr cy']
    exact tell ((wrapTest _ _ _).mp rel i bit (Or.inr ⟨hi,rfl⟩) _ _ ck cl a)
  have law := Positions.run q.choose (Markers.test (Markers.all 1)) bot bot cb cb
    (Positions.bottom _ _ _) _ _ (probeClosed us) (probeClosed vs) g _ _
    (stepClosed _ _) (stepClosed _ _) u
  unfold step at law
  rw [Raw.next q cb (probeClosed us) cx,Raw.next q cb (probeClosed vs) cy] at law
  have d := law bot bot cb cb (Positions.bottom _ _ _)
  rw [applyProbe us cx cb,applyProbe vs cy cb] at d
  have e : bit.rel (ap (guard 0 (call x us)) (codes.get 1))
      (ap (guard 0 (call y vs)) (codes.get 1)) :=
    d 1 bit (Or.inr ⟨Nat.le_refl _,rfl⟩)
  rw [onTag,onTag] at e
  exact e

variable {b : Ty} {z s h} (p : Six.Simple b)
  (q : Case (wrap (.all b)) (wrap (.all b)) z s h)
  {x y} (vx : ValidAt (wrap (.all b)) x) (vy : ValidAt (wrap (.all b)) y)
  (o : Ty.ok 1 b)
include p q vx vy o

theorem undo (u : R (wrap (.all b)) (step s (step s x)) (step s (step s y))) :
    R (wrap (.all b)) (step s x) (step s y) :=
  assemble p q vx vy fun _ hi =>
    recover p q vx vy o hi (reflect q (stepClosed _ _) (stepClosed _ _) u hi)

theorem paired
    (u : ∀ i, i ≤ 1 → R (wrap (.all b))
      (step s (store (step s x) i)) (step s (store (step s y) i))) :
    R (wrap (.all b)) (step s x) (step s y) := by
  apply assemble p q vx vy
  intro i hi
  apply recover p q vx vy o hi
  have e := reflect q ((vx.step q.step).stored hi).closed ((vy.step q.step).stored hi).closed
    (u i hi) (Nat.le_refl 1)
  rw [privateSlice,privateSlice] at e
  exact e

end F17.Continuation
