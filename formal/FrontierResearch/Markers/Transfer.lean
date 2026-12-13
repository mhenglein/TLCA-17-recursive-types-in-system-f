import FrontierResearch.Markers.Trace

/-! Keep the default tag, even in each reduced world. A pair that passes
every reduced test can fail only on a complete trace. -/
namespace F17.Markers
open Pure.Model
open Positions (σ bit call)
open Tags (bot count)
variable {t x y}

def cut (t : Ty) (x : D) := cap x (mask t (count t))

theorem cutClosed (t) (cx : Closed x) : Closed (cut t x) :=
  closedCap cx (maskClosed _ _)

open Classical in
theorem result {is us} (p : Route t is us) (cx : Closed x) :
    call (cut t x) us = if Complete (count t) is then call x us else bot := by
  rw [cut,capCall cx (maskClosed _ _) _,maskCall p]
  split <;> simp

theorem safe (p : Shape t) (cx : Closed x) (cy : Closed y) :
    reduced (count t) t (cut t x) (cut t y) := by
  intro j hj
  apply Classical.byContradiction
  intro bad
  obtain ⟨is,us,vs,c,r,f⟩ := trace p bad
  have m : ¬ Complete (count t) is :=
    fun e => (r.allowed (e j hj)).2 rfl
  rw [result r.routes.1 cx,result r.routes.2 cy,if_neg m,if_neg m] at f
  exact f c.base

theorem keep (p : Shape t) (cx : Closed x) (cy : Closed y)
    (h : full (count t) t x y) : full (count t) t (cut t x) (cut t y) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨is,us,vs,c,r,f⟩ := trace p bad
  rw [result r.routes.1 cx,result r.routes.2 cy] at f
  split at f
  · exact f (r.sound h)
  · exact f c.base

theorem expose (p : Shape t) (l : reduced (count t) t x y)
    (h : ¬ full (count t) t x y) :
    ∃ is us vs, Trace (all (count t)) t σ is us vs bit ∧ Complete (count t) is ∧
      ¬ bit.rel (call x us) (call y vs) := by
  obtain ⟨is,us,vs,c,r,f⟩ := trace p h
  have m : Complete (count t) is := by
    intro j hj
    exact Classical.byContradiction fun d => f ((r.drop d).sound (l j hj))
  obtain ⟨rfl,_⟩ := r.privateTest (noZero m r.routes.1.length) rfl
  exact ⟨is,us,vs,r,m,f⟩

theorem upgrade (p : Shape t) (l : reduced (count t) t x y)
    (h : privateOnly (count t) t x y) : full (count t) t x y := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨is,us,vs,r,m,f⟩ := expose p l bad
  exact f ((r.privateTest (noZero m r.routes.1.length) rfl).2 _ _ h)

end F17.Markers
