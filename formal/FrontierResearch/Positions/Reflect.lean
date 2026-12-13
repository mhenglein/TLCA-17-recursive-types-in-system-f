import FrontierResearch.Positions.Mask

/-! Recover a body observation using the single answer type E = P(O) → O.
The two observers may make different calls. -/
namespace F17.Positions
open Pure.Model F17.Stream
open Tags (ap absD eval closedAbs closedAp bot cb constFin finAp)
open Fibre (Body)

theorem callClosed (us) {x} (c : Closed x) : Closed (call x us) := by
  induction us generalizing x with
  | nil => exact c
  | cons _ _ ih => exact ih (closedAp c _)

theorem callFin (us) {f} (h : Tags.Fin f) : Tags.Fin (fun x => call (f x) us) := by
  induction us generalizing f with
  | nil => exact h
  | cons _ _ ih => exact ih (finAp h (constFin _))

theorem maskFin {f} (h : Tags.Fin f) : Tags.Fin (fun x => mask (f x)) := by
  rintro x a ⟨k,g⟩
  obtain ⟨us,m,b⟩ := h x (cod a) g
  exact ⟨us,m,fun y r => ⟨k,b y r⟩⟩

def answer (us : List D) (x : D) := absD (fun _ => mask (call (read x) us))
def probe (us) := absD (answer us)

theorem answerFin (us) : Tags.Fin (answer us) :=
  fun x a => maskFin (callFin us (finAp Tags.Boundary.finId (constFin big))) x (cod a)

theorem probeClosed (us) : Closed (probe us) :=
  closedAbs (answerFin us) (fun _ h => closedAbs (constFin _)
    (fun _ _ => closedMask (callClosed us (closedAp h _))))

theorem applyProbe (us) {x a} (cx : Closed x) (ca : Closed a) :
    ap (ap (probe us) x) a = mask (call (read x) us) := by
  rw [probe,eval (answerFin _) cx,answer,eval (constFin _) ca]

theorem tell {x y} (r : bit.rel x y) : R O (mask x) (mask y) := by
  intro i c e
  cases i with
  | false =>
    simp only [two,codeAt,off]
    exact c.base
  | true =>
    rcases e with h|rfl|⟨_,rfl⟩
    · contradiction
    · exact trivial
    · change bit.rel (read (mask x)) (read (mask y))
      rwa [back,back]

theorem reflect {t z s h} (p : Body t) (a : Returning.endsAt 0 t = true)
    (q : Case (.all t) (.all t) z s h) {x y} (cx : Closed x) (cy : Closed y)
    (r : R t (step s x) (step s y)) : R t x y := by
  apply observe p
  intro us vs test
  have g : R (seq (.all t)) (probe us) (probe vs) := by
    intro u v cu cv rel i j ci cj _
    rw [applyProbe us cu ci,applyProbe vs cv cj]
    exact tell (test _ _ (closedAp cu _) (closedAp cv _) (readPair rel))
  have cs : Closed (Raw.value s) := Tags.closedVal _ Raw.valid Raw.valid
  have law := program q.choose True bot bot cb cb (basic _ _ _)
    _ _ (probeClosed us) (probeClosed vs) g _ _ (closedAp cs _) (closedAp cs _)
    (restore p a q cx cy r)
  rw [Raw.next q cb (probeClosed us) (closedMask cx),
      Raw.next q cb (probeClosed vs) (closedMask cy)] at law
  have d := law bot bot cb cb (basic _ _ _)
  rw [applyProbe us (closedMask cx) cb,applyProbe vs (closedMask cy) cb,back,back] at d
  have e : bit.rel (read (mask (call x us))) (read (mask (call y vs))) :=
    d true bit (Or.inr (Or.inr ⟨trivial,rfl⟩))
  rwa [back,back] at e

end F17.Positions
