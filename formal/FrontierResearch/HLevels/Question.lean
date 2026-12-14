import FrontierResearch.HLevels.Raw

/-! A single H input that tests all answer labels simultaneously.
Only the menu for the countertest will depend on the decoder. -/
namespace F17.HLevels.Experiment
open Pure.Model
open Diagonal hiding skip
open Tags (Can ap absD closedAbs closedAp bot cb cp initial eval constFin)
open Probes (width limit)
open ArbitraryCarrier (legalLabel label)
open PositiveRequests (dispatch atCode atBot one)
open CarrierAmplification (invoke supported request closedRequest)
open LimitChoices (input)
open LimitChoices.Iteration (M wrap skip)
open FiniteSpecialisation.Relative (a T)

def next (t : Ty) := label (width t + 1)
theorem wider (t) : width (next t) = width t + 1 := by
  simp [next,label,width,(Probes.shape _).2.2.2]

-- Hide the choice of a carrier in the inputs to one map.
def leading : Ty → Nat
  | .arr _ b => leading b + 1
  | .all _ | .var _ => 0

def pulse (t : Ty) : Nat → D
  | 0 => MenuDiagonal.atTag t Fibre.hi
  | n+1 => absD fun _ => pulse t n

theorem pulseClosed (t n) : Closed (pulse t n) := by
  induction n with
  | zero => exact MenuDiagonal.tagGood _ (cp _)
  | succ _ ih => exact closedAbs (constFin _) fun _ _ => ih

theorem pulseBad {W : Policy} {i : Ty} (o : i.ok 0) (u : W i Tags.tiny)
    {N : Ty} (on : N.ok 0) : ¬ holds W N initial (pulse i (leading N)) := by
  induction N with
  | var => exact False.elim (Nat.not_lt_zero _ on)
  | arr a b _ ih =>
    intro h
    have k := h bot cb (basic _ _ _)
    rw [leading,pulse,eval (constFin _) cb] at k
    exact ih on.2 k
  | all b _ =>
    intro h
    have k := h i o _ u
    rw [Tags.same,leading,pulse,MenuDiagonal.atTag,atCode,if_pos rfl] at k
    exact Diagonal.rejects o u b k

def value (i : Ty) := pulse (if width i % 2 = 0 then vv else I) (width i / 2)
def pin (n : Nat) (i : Ty) := label (2*n + width i)
def send := dispatch value

theorem sendClosed : Closed send := PositiveRequests.closed fun _ => pulseClosed _ _

theorem sendAt (n i) (h : i = vv ∨ i = I) :
    ap send (code (pin n i)) = pulse i n := by
  have l (k) : width (label k) = k := (Probes.shape _).2.2.2
  rw [send,atCode,value,pin,l]
  rcases h with rfl|rfl
  · rw [show width vv = 0 from rfl,if_pos (by omega),show (2*n+0)/2 = n by omega]
  rw [show width I = 1 from rfl,if_neg (by omega),show (2*n+1)/2 = n by omega]

def question := dispatch fun t => absD (invoke (next t) send bot)
theorem closed : Closed question :=
  PositiveRequests.closed fun _ => closedAbs (supported _ _ _) fun _ s =>
    closedAp (closedAp (closedAp (closedAp s _) _) _) _

theorem ask (t) {s} (c : Closed s) :
    ap (ap question (code t)) s = invoke (next t) send bot s := by
  rw [question,atCode,eval (supported _ _ _) c]

/-- Under the unrestricted menu the very same input passes H(X)
for every interpretation of X. -/
theorem passes (x σ) : holds full (T x) σ question := by
  intro t _ q _ s cs h
  rw [ask t cs]
  apply h (next t) (legalLabel _) Tags.tiny trivial send sendClosed _ bot cb
    (basic _ _ _) bot cb (basic _ _ _)
  intro x _ hx
  have h : x = bot := hx
  rw [h,send,atBot]
  exact basic _ _ _

def restrict (n : Nat) (t : Ty) : Policy := fun i q =>
  i = next t → q = one (pin n vv) ∨ q = one (pin n I)

theorem allowed {n t i} (g : width i ≤ width t) (q) : restrict n t i q := by
  intro h
  rw [h,wider] at g
  omega

theorem otherAnswers (W t) : (skip W t).holds (pulse t 0) := by
  intro i _ ne q _ s cs _
  change q.holds (ap (ap (pulse t 0) (code i)) s)
  rw [pulse,MenuDiagonal.atTag,atCode,if_neg ne,Tags.apBot]
  exact q.base

theorem skipped (t i) (h : i = vv ∨ i = I) :
    input (restrict 0 t) 0 (skip (restrict 0 t) i) question := by
  intro v _ q _ s cs u
  rw [ask v cs]
  have p : restrict 0 t (next v) (one i) := by
    intro _
    rcases h with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  apply u (next v) (legalLabel _) _ p send sendClosed _ bot cb (basic _ _ _)
    bot cb (basic _ _ _)
  intro x _ hx
  rw [weaken,weaken]
  rcases hx with rfl|rfl
  · rw [send,atBot]
    exact (skip (restrict 0 t) i).base
  have e : pin 0 i = i := by rcases h with rfl|rfl <;> rfl
  rw [← show ap send (code (pin 0 i)) = ap send (code i) by rw [e],sendAt _ _ h]
  exact otherAnswers _ _

def image := ap (raw I wrap) question
theorem imageClosed : Closed image := closedAp (closedRaw _ _) _

theorem imagePass (t) (u : 1 ≤ width t) :
    holds (restrict 0 t) M initial image :=
  LimitChoices.Iteration.pair (allowed (t := t) (i := M) u) closed
    (skipped _ vv (.inl rfl)) (skipped _ I (.inr rfl))

end F17.HLevels.Experiment
