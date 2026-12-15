# Recover the exact probe and argument at the selected child

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Carry

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Read the captured labelled environment through the exact
    pending list, before the selected argument. -/
def reached {s} (u : Colours s) :
    {l : Fs} → {d : Deck l} → Rack d → (k : Nat) → Colours (through s l k)
  | _, _, .nil, _ => u
  | _, _, .arg _ _, 0 => u
  | _, _, .inst _ _, 0 => u
  | _, _, .arg _ y, k+1 => reached u y k
  | _, _, .inst p y, k+1 => reached (save u p) y k
  | _, _, .up _ _, _ | _, _, .down _ _, _ => u

theorem reachedBook {b book s l} {u : Colours s} {d : Deck l} {y : Rack d}
    (h : InEnv b book u) (g : InRack b book y) (k) : InEnv b book (reached u y k) := by
  induction y generalizing s k with
  | nil => exact h
  | up | down => exact h
  | arg _ _ ih =>
    cases k with
    | zero => exact h
    | succ => exact ih h g.2 _
  | inst _ _ ih =>
    cases k with
    | zero => exact h
    | succ => exact ih (h.push g.1) g.2 _

theorem childType {s l d e k t p w v c q goal} {u : Colours s} {deck : Deck l} {a : D v}
    {y : Rack deck} {x : Tape a}
    (sa : Safe s) (ft : Fit (at0 s d) l) (slot : Pick e d (drop l) k t p w)
    (sel : Picked y k x) (ok : Valid c q u)
    (out : Carries c y (instAt c q u d) goal) :
    Valid c q (reached u y k) ∧ Checked c x (instAt c q (reached u y k) t) := by
  induction d generalizing s l e k with
  | var => cases slot
  | arr _ _ _ ih =>
    cases ft with
    | stop h => exact False.elim (terminal h)
    | @app _ _ _ tail _ fit =>
      cases y
      cases out with
      | arg x rest =>
        simp only [drop] at slot
        cases slot with
        | here => cases sel; exact ⟨ok,x⟩
        | later p => cases sel with
          | arg h => exact ih (l:=tail) sa fit p h ok rest
  | all _ ih =>
    cases ft with
    | stop h => exact False.elim (terminal h)
    | inst valid fit =>
      rw [openRead sa] at fit
      cases y with
      | inst a r =>
        cases out with
        | inst closed allow rest =>
          simp only [drop] at slot
          cases slot with
          | all _ p =>
            cases sel with
            | inst h =>
              apply ih (push sa valid) fit p h (ok.save closed allow)
              unfold instAt K.at0
              rw [paintsSave,← K.openRead ok.1]
              exact rest

def expected {s} (q : Region) (u : Colours s) (j : Nat) (d : Ty) (k : Nat) (child : Ty) : Incoming :=
  ⟨j+k,j+k,at0 (through s (enter s j d) k) child,.probe,q,
    paintRead q (reached u (startRack q u j d) k) 0 child⟩

def Need (i : Nat) (r : Incoming) : Check :=
  fun j o a p q c => j = i → (⟨j,o,a,p,q,c⟩ : Incoming) = r

theorem belowRack {s} (u : Colours s) (q) (j d) {f : Check}
    (early : ∀ i a p q t, j ≤ i → f i i a p q t) :
    Every f (startRack q u j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr _ _ _ ih => exact ⟨early _ _ _ _ _ (Nat.le_refl j),ih _ _ (fun i _ _ _ _ l => early i _ _ _ _ (by omega))⟩
  | all _ ih => exact ih _ _ (fun i _ _ _ _ l => early i _ _ _ _ (by omega))

theorem actualProbe {e d l k t p w} (slot : Pick e d l k t p w)
    {s} (q) (u : Colours s) (j) :
    Every (Need (j+k) (expected q u j d k t)) (startRack q u j d) := by
  induction slot generalizing j s with
  | here =>
    refine ⟨fun _ => rfl,belowRack _ _ _ _ ?_⟩
    intro i a p q v h eq
    omega
  | later _ ih =>
    refine ⟨fun eq => by omega,?_⟩
    simpa only [expected,startRack,reached,Every,enter,through,Nat.add_assoc,Nat.add_comm 1] using ih u (j+1)
  | all _ _ ih =>
    simpa only [expected,startRack,reached,Every,enter,through,Nat.add_assoc,Nat.add_comm 1] using
      ih (save u (.fresh q j)) (j+1)

end Colour117
````
