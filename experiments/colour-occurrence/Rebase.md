# Pair operands at the start of a later comparison

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Remember

namespace Colour117
open F17 FirstPass Cut17.Numbered R2Split R2Head

/-- Restart at a later cut, on the same stored operands. Only fields
    already at the cut can be reclassified as old. New receptions keep
    their id, demand and recursively paired payload even under ∀. -/
inductive Rebase (c : Cut) : {a : A} → Paint a → Paint a → Prop where
  | previous {a q} {x : Paint a} :
      Below c.name a → Under c.choice a → Rebase c x (.old q a)
  | fresh {q r i} : c.name ≤ i → Rebase c (.fresh q i) (.fresh r i)
  | idx {i} : Rebase c (.idx i) (.idx i)
  | arr {a b} {x x' : Paint a} {y y' : Paint b} :
      Rebase c x x' → Rebase c y y' → Rebase c (.arr x y) (.arr x' y')
  | all {a q r} {x y : Paint a} : Rebase c x y → Rebase c (.all q x) (.all r y)
  | rx {a i ev r s} {x y : Paint a} : c.choice ≤ i →
      Rebase c x y → Rebase c (.rx i ev r x) (.rx i ev s y)

def ReEnv (c : Cut) {s} (x y : Colours s) := ∀ i, Rebase c (x i) (y i)
def ReTape (c : Cut) : {v : FirstPass.V} → {a : D v} → Tape a → Tape a → Prop
  | .ref .., _, .ref _ _ x, .ref _ _ y => Rebase c x y
  | .code .., _, .code _ u p, .code _ w z => ReEnv c u w ∧ ∀ l i, ReTape c (p l i) (z l i)
  | .gate .., _, .gate _ u w p, .gate _ x y z =>
      ReEnv c u x ∧ ReEnv c w y ∧ ReTape c p z

def ReRack (c : Cut) : {l : Fs} → {b : Deck l} → Rack b → Rack b → Prop
  | _, _, .nil, .nil => True
  | _, _, .arg x y, .arg p q => ReTape c x p ∧ ReRack c y q
  | _, _, .inst x y, .inst p q => Rebase c x p ∧ ReRack c y q
  | _, _, .up _ y, .up _ q | _, _, .down _ y, .down _ q => ReRack c y q

variable {c : Cut} {s : FirstPass.Env}

theorem ReEnv.save {a} {u v : Colours s} {x y : Paint a} (h : ReEnv c u v) (g : Rebase c x y) :
    ReEnv c (Colour117.save u x) (Colour117.save v y) := by
  rintro (_|i)
  · exact g
  · exact h i

theorem ReEnv.read {u v : Colours s} (h : ReEnv c u v) (q r k d) :
    Rebase c (paintRead q u k d) (paintRead r v k d) := by
  induction d generalizing k with
  | arr _ _ a b => exact .arr (a k) (b k)
  | all _ ih => exact .all (ih (k+1))
  | var i =>
    have castOK : ∀ {a b} (e : a = b) (w : Paint a = Paint b) (x y : Paint a),
        Rebase c x y → Rebase c (cast w x) (cast w y) := by
      intro a b e w x y
      cases e
      exact id
    simp only [paintRead]
    by_cases hi : i < k
    · have z : Nat.decLt i k = .isTrue hi := Subsingleton.elim _ _
      simp only [z,id]
      apply castOK
      · simp [FirstPass.read,hi]
      · exact .idx
    · have z : Nat.decLt i k = .isFalse hi := Subsingleton.elim _ _
      simp only [z,id]
      apply castOK
      · simp [FirstPass.read,hi]
      · exact h _

theorem reEntry {u v : Colours s} (h : ReEnv c u v) (q r) {j} (lt : c.name ≤ j) (d) :
    ReRack c (startRack q u j d) (startRack r v j d) := by
  induction d generalizing j s with
  | var => trivial
  | arr _ _ _ ih => exact ⟨h.read q r 0 _,ih h (by omega)⟩
  | all _ ih => exact ⟨.fresh lt,ih (h.save (.fresh lt)) (by omega)⟩

theorem reEnv {ds} (h : Shelf (AtDate c.choice c.name ds) s) (u : Colours s) (q) :
    ReEnv c u (old q) := fun i => .previous (h i).1 (h i).2.1

theorem reInput {v ds} {a : D v} (h : Stored (AtDate c.choice c.name ds) v)
    (p : Tape a) (n q) : ReTape c p (prime a n q) := by
  induction p generalizing n q with
  | ref => exact Rebase.previous h.1 h.2.1
  | code _ _ _ ih => exact ⟨reEnv h.1 _ _,fun l i => ih l i (h.2 i) _ _⟩
  | gate _ _ _ _ ih => exact ⟨reEnv h.1 _ _,reEnv h.2.1 _ _,ih h.2.2 _ _⟩

inductive Pairs {α : Type} (P : α → α → Prop) : List α → List α → Prop where
  | nil : Pairs P [] []
  | cons {a b s t} : P a b → Pairs P s t → Pairs P (a::s) (b::t)

theorem Pairs.endOne {α} {P : α → α → Prop} {s t} (h : Pairs P s t)
    {x y} (p : P x y) : Pairs P (s ++ [x]) (t ++ [y]) := by
  induction h with
  | nil => exact .cons p .nil
  | cons u _ ih => exact .cons u ih

inductive ReItem (b : Cut) : Item → Item → Prop where
  | sent {i a} {x y : Paint a} :
      b.choice ≤ i → Rebase b x y → ReItem b (.sent i x) (.sent i y)
  | born {s t g d} {x x' : Colours s} {y y' : Colours t} :
      ReEnv b x x' → ReEnv b y y' → ReItem b (.born g d x y) (.born g d x' y')
  | tip {a w} {x x' : Paint a} {y y' : Paint w} :
      Rebase b x x' → Rebase b y y' → ReItem b (.tip x y) (.tip x' y')

def ReEntry (b : Cut) (x y : Entry) :=
  x.id = y.id ∧ x.event = y.event ∧ Pairs (ReItem b) x.items y.items

end Colour117
````
