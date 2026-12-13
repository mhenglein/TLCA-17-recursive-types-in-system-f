import FrontierResearch.Markers.Live

/-! The single answer type E still suffices to report any complete trace. -/
namespace F17.Markers
open Pure.Model F17.Stream
open Tags (ap absD eval closedAbs closedAp bot cb constFin codes count)
open Positions (bit σ call callFin callClosed bottom run)
open Fibre (guard guardClosed onTag offTag)

def answer (us : List D) (x : D) := absD (fun _ => guard 0 (call x us))
def probe (us) := absD (answer us)

theorem answerFin (us) : Tags.Fin (answer us) := by
  rintro x a ⟨q,g⟩
  obtain ⟨l,m,r⟩ := callFin us Tags.Boundary.finId x (cod (cod a)) g
  exact ⟨l,m,fun y u => ⟨q,r y u⟩⟩

theorem probeClosed (us) : Closed (probe us) :=
  closedAbs (answerFin us) (fun _ h => closedAbs (constFin _)
    (fun _ _ => guardClosed 0 (callClosed us h)))

theorem applyProbe (us) {x a} (cx : Closed x) (ca : Closed a) :
    ap (ap (probe us) x) a = guard 0 (call x us) := by
  rw [probe,eval (answerFin _) cx,answer,eval (constFin _) ca]

theorem tell {k x y} (r : bit.rel x y) : full k O (guard 0 x) (guard 0 y) := by
  intro i c e
  change c.rel (ap (guard 0 x) (codes.get i)) (ap (guard 0 y) (codes.get i))
  by_cases m : i = 1
  · subst i
    rw [onTag,onTag]
    rcases e with bad|⟨_,rfl⟩
    · contradiction
    · exact r
  · rw [offTag _ _ _ m,offTag _ _ _ m]
    exact c.base

theorem positive {t} (h : Ty.ok 0 t) : 1 ≤ count t := by
  induction t with
  | var i => exact False.elim (Nat.not_lt_zero i h)
  | arr _ _ _ ih => exact ih h.2
  | all => exact Nat.succ_le_succ (Nat.zero_le _)

variable {t z s h} (p : Shape t) (q : Case t t z s h)
  {x y} (cx : Closed x) (cy : Closed y) (l : reduced (count t) t x y)
include p q cx cy l

theorem reflect (u : full (count t) t (ap (Raw.value s) x) (ap (Raw.value s) y)) :
    full (count t) t x y := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨is,us,vs,r,_,f⟩ := expose p l bad
  have g : full (count t) (seq t) (probe us) (probe vs) := by
    intro a b ca cb' m i j ci cj _
    rw [applyProbe us ca ci,applyProbe vs cb' cj]
    exact tell (r.sound m)
  have cs : Closed (Raw.value s) := Tags.closedVal _ Raw.valid Raw.valid
  have law := run q.choose (test (all (count t))) bot bot cb cb (bottom _ _ _)
    _ _ (probeClosed us) (probeClosed vs) g _ _ (closedAp cs _) (closedAp cs _) u
  rw [Raw.next q cb (probeClosed us) cx,Raw.next q cb (probeClosed vs) cy] at law
  have d := law bot bot cb cb (bottom _ _ _)
  rw [applyProbe us cx cb,applyProbe vs cy cb] at d
  have e : bit.rel (ap (guard 0 (call x us)) (codes.get 1))
      (ap (guard 0 (call y vs)) (codes.get 1)) :=
    d 1 bit (Or.inr ⟨positive q.input,rfl⟩)
  rw [onTag,onTag] at e
  exact f e

theorem undo (u : full (count t) t (cut t (ap (Raw.value s) x)) (cut t (ap (Raw.value s) y))) :
    full (count t) t x y := by
  apply reflect p q cx cy l
  have d : reduced (count t) t (ap (Raw.value s) x) (ap (Raw.value s) y) :=
    fun j hj => run q.step _ x y cx cy (l j hj)
  apply Classical.byContradiction
  intro bad
  obtain ⟨is,us,vs,r,m,f⟩ := expose p d bad
  have b := r.sound u
  have cs : Closed (Raw.value s) := Tags.closedVal _ Raw.valid Raw.valid
  rw [result r.routes.1 (closedAp cs x),result r.routes.2 (closedAp cs y),
    if_pos m,if_pos m] at b
  exact f b

end F17.Markers
