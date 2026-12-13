import FrontierResearch.Positions.Body

/-! Mask every input, including intermediate results. Read at the greatest
tag so that a nonempty result is still nonempty after reading. -/
namespace F17.Positions
open Pure.Model F17.Stream
open Tags (ap absD eval closedAbs closedAp bot cb apBot)
open Fibre (Body)

def read (x : D) := ap x big
def gate (v x : D) : D := fun a => x .ground ∧ v a
def mask (v : D) := absD (gate v)

theorem finiteGate (v) : Tags.Fin (gate v) := by
  rintro x a ⟨h,k⟩
  exact ⟨[.ground],by simpa [Fits],fun _ m => ⟨m _ (by simp),k⟩⟩

theorem closedMask {v} (h : Closed v) : Closed (mask v) :=
  closedAbs (finiteGate v) (fun _ _ _ _ e a => ⟨a.1,h e a.2⟩)

theorem off (v) : ap (mask v) bot = bot := by
  rw [mask,eval (finiteGate _) cb]
  exact funext fun _ => propext ⟨And.left,False.elim⟩

theorem back (v) : read (mask v) = v := by
  rw [read,mask,eval (finiteGate _) bigClosed]
  exact funext fun _ => propext ⟨And.right,fun h => ⟨trivial,h⟩⟩

theorem endTotal {ρ : Assignment} {j t} (r : Returning.endsAt j t = true)
    (e : ρ j = total) (x y) : holds False t ρ x y := by
  induction t generalizing ρ j x y with
  | var i =>
    simp [Returning.endsAt] at r
    subst i
    change (ρ j).rel x y
    rw [e]; exact trivial
  | arr a b _ ih => intro u v _ _ _; exact ih r e _ _
  | all b ih => intro i c _; exact ih (j := j+1) r (ρ := insertAt 0 c ρ) e _ _

theorem safe {t} (a : Returning.endsAt 0 t = true) (x y) :
    holds False (.all t) σ (mask x) (mask y) := by
  intro i c e
  cases i with
  | false =>
    simp only [two,codeAt,off]
    exact basic _ _ _
  | true =>
    rcases e with e|rfl|bad
    · contradiction
    · exact endTotal a rfl _ _
    · exact False.elim bad.1

theorem readPair {t x y} (r : R (.all t) x y) : R t (read x) (read y) := by
  have a := r true bit (Or.inr (Or.inr ⟨trivial,rfl⟩))
  rw [show insertAt 0 bit σ = σ by funext i; cases i <;> rfl] at a
  exact a

theorem combine {t x y} (p : Body t) (a : holds False (.all t) σ x y)
    (r : R t (read x) (read y)) : R (.all t) x y := by
  intro i c e
  by_cases b : i = false ∨ c = total
  · change holds True t (insertAt 0 c σ) _ _
    rw [← same p]
    exact a i c (b.imp_right Or.inl)
  · rcases e with h|h|⟨_,rfl⟩
    · exact False.elim (b (Or.inl h))
    · exact False.elim (b (Or.inr h))
    · have : i = true := by cases i <;> simp_all
      subst i
      rw [show insertAt 0 bit σ = σ by funext i; cases i <;> rfl]
      exact r

def step (s : Tm) (x : D) := read (ap (Raw.value s) (mask x))

theorem stepClosed (s x) : Closed (step s x) :=
  closedAp (closedAp (Tags.closedVal s Raw.valid Raw.valid) _) _

theorem stepLive {n z s h} (q : Case n n z s h) (x) : step s x ≠ bot := by
  intro e
  have d : ap (Raw.value s) (mask x) = bot :=
    detect (closedAp (Tags.closedVal s Raw.valid Raw.valid) _) e
  apply Raw.live q
  funext t
  apply propext
  refine ⟨?_,False.elim⟩
  rintro ⟨us,a,b⟩
  have e' : ap (Raw.value s) (mask x) t := ⟨us,a,fun i m => False.elim (b i m)⟩
  rw [d] at e'
  exact e'

variable {t : Ty} {z s h : Tm} (p : Body t) (a : Returning.endsAt 0 t = true)
  (q : Case (.all t) (.all t) z s h)

include p a q

theorem forward {x y} (cx : Closed x) (cy : Closed y) (r : R t x y) :
    R t (step s x) (step s y) := by
  apply readPair
  apply program q.step True _ _ (closedMask cx) (closedMask cy)
  exact combine p (safe a x y) (by rwa [back,back])

theorem restore {x y} (cx : Closed x) (cy : Closed y) (r : R t (step s x) (step s y)) :
    R (.all t) (ap (Raw.value s) (mask x)) (ap (Raw.value s) (mask y)) :=
  combine p (program q.step False _ _ (closedMask cx) (closedMask cy) (safe a x y)) r

end F17.Positions
