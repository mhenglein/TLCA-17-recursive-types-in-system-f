# Recover its unique introducing region

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Wire

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Only a whole bare operand can carry a fresh name as such.
    A compound cannot emit a projected subfield as a type argument. -/
def Originates (j : Nat) (q : Region) : {a : A} → Paint a → Prop
  | _, .fresh r i => j ≤ i → r = q
  | _, .rx _ _ _ x => Originates j q x
  | _, _ => True

def Given (j : Nat) (q : Region) {s} (u : Colours s) := ∀ i, Originates j q (u i)
def Source (j : Nat) (q : Region) : {v : FirstPass.V} → {a : D v} → Tape a → Prop
  | _, _, .ref .. => True
  | _, _, .code _ u p => Given j q u ∧ ∀ l i, Source j q (p l i)
  | _, _, .gate _ _ _ x => Source j q x

def Sources (j : Nat) (q : Region) : {l : Fs} → {d : Deck l} → Rack d → Prop
  | _, _, .nil => True
  | _, _, .arg p y => Source j q p ∧ Sources j q y
  | _, _, .inst x y => Originates j q x ∧ Sources j q y
  | _, _, .down _ y | _, _, .up _ y => Sources j q y

variable {j : Nat} {q : Region}

theorem beforeName {a} (h : Below j a) (x : Paint a) : Originates j q x := by
  induction x with
  | fresh r i => exact fun le => False.elim (Nat.not_le_of_lt (show i < j from h) le)
  | rx _ _ _ _ ih => exact ih h
  | _ => trivial

theorem startLow {v} {a : D v} (h : Stored (Below j) v) (x : Tape a) : Source j q x := by
  induction x with
  | ref => trivial
  | code _ _ _ ih => exact ⟨fun i => beforeName (h.1 i) _,fun l i => ih l i (h.2 i)⟩
  | gate _ _ _ _ ih => exact ih h.2.2

theorem entrySource {s} (u : Colours s) (k d) : Sources j q (startRack q u k d) := by
  induction d generalizing s k with
  | var => trivial
  | arr _ _ _ ih => exact ⟨trivial,ih _ _⟩
  | all _ ih => exact ⟨fun _ => rfl,ih _ _⟩

theorem givenRead {s} {u : Colours s} (h : Given j q u) (r d) :
    Originates j q (paintRead r u 0 d) := by
  cases d with
  | var i =>
    have r0 : Nat.decLt i 0 = .isFalse (Nat.not_lt_zero _) := Subsingleton.elim _ _
    have castOK : ∀ {a a'} (e : a = a') (w : Paint a' = Paint a) (x : Paint a),
        Originates j q x → Originates j q (w.mpr x) := by
      intro a a' e w x
      cases e
      exact id
    simp only [paintRead,r0,id]
    apply castOK
    · simp [FirstPass.read]
    · exact h _
  | _ => trivial

theorem sourceMove {v x l u} {a : D v} {b : Deck l} {e : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape e} {w : Rack d}
    (h : Hop k s t w) (g : Source j q k) (r : Sources j q s) :
    Source j q t ∧ Sources j q w := by
  cases h with
  | fetch => exact ⟨g.2 0 _,r⟩
  | app => exact ⟨g,⟨g.1,fun _ => g.2 _⟩,r⟩
  | inst => exact ⟨g,givenRead g.1 _ _,r⟩
  | gen =>
    refine ⟨⟨?_,g.2⟩,r.2⟩
    rintro (_|i)
    · exact r.1
    · exact g.1 i
  | lam =>
    refine ⟨⟨g.1,?_⟩,r.2⟩
    intro l i
    cases i with
    | zero => exact r.1
    | succ => exact g.2 _ _

theorem sourceGate {ev path r d s t w pos n h l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}
    (op : Aperture ev path r d left right w pos n h x y m k log)
    (src : Sources j q x) : Sources j q y := by
  induction op with
  | stop _ f => cases f <;> exact src
  | arr _ _ ih | all _ ih => exact ⟨src.1,ih src.2⟩

theorem Trip.source {v l n m past z f j' k hist}
    {a : D v} {w : Deck l} {e : D z} {d : Deck f}
    {p : Tape a} {u : Rack w} {x : Tape e} {y : Rack d} {log : List Entry}
    (h : Trip n m past j' k hist p u x y log)
    (low : Source j q p) (args : Sources j q u) : Sources j q y := by
  induction h with
  | done => exact args
  | step _ _ _ mv _ ih =>
    obtain ⟨a,b⟩ := sourceMove mv low args
    exact ih a b
  | gate _ _ op _ ih => exact ih low (sourceGate op args)

theorem Supplied.source {l a i} {deck : Deck l} {y : Rack deck} {x : Paint a}
    (p : Supplied y i x) (h : Sources j q y) : Originates j q x := by
  induction p with
  | here => exact h.1
  | arg _ ih | inst _ ih => exact ih h.2

end Colour117
````
