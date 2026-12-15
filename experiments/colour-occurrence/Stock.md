# Bound all old assignments through the actual transitions

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Slots

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Quantify over the *whole* annotated type in every cell. This
    includes hidden fields and both environments of any saved gate. -/
def Shelf (P : A → Prop) (s : FirstPass.Env) := ∀ i, P (s i)
def Stored (P : A → Prop) : FirstPass.V → Prop
  | .ref _ a => P a
  | .code _ s e => Shelf P s ∧ ∀ i, Stored P (e i)
  | .gate _ s t x => Shelf P s ∧ Shelf P t ∧ Stored P x

def Pending (P : A → Prop) : Fs → Prop
  | [] => True
  | .arg v::l => Stored P v ∧ Pending P l
  | .inst a::l => P a ∧ Pending P l
  | _::l => Pending P l

structure Rules (P : A → Prop) : Prop where
  idx : ∀ i, P (.idx i)
  arr : ∀ {a b}, P a → P b → P (.arr a b)
  all : ∀ {a}, P a → P (.all a)

variable {P Q : A → Prop}

theorem Shelf.map {s} (h : Shelf P s) (e : ∀ a, P a → Q a) : Shelf Q s :=
  fun i => e _ (h i)

theorem Stored.map {v} (h : Stored P v) (e : ∀ a, P a → Q a) : Stored Q v := by
  induction v with
  | ref => exact e _ h
  | code _ _ _ ih => exact ⟨h.1.map e, fun i => ih i (h.2 i)⟩
  | gate _ _ _ _ ih => exact ⟨h.1.map e,h.2.1.map e,ih h.2.2⟩

theorem Shelf.save {s a} (h : Shelf P s) (d : P a) : Shelf P (add s a) := by
  rintro (_|i)
  · exact d
  · exact h i

theorem Shelf.read (r : Rules P) {s} (h : Shelf P s) (k) (d) :
    P (FirstPass.read s k d) := by
  induction d generalizing k with
  | var =>
    simp only [FirstPass.read]
    split
    · exact r.idx _
    · exact h _
  | arr _ _ l t => exact r.arr (l _) (t _)
  | all _ a => exact r.all (a _)

theorem Pending.onPath {s l} (h : Shelf P s) (t : Pending P l) (k) :
    Shelf P (through s l k) := by
  induction l generalizing s k with
  | nil => exact h
  | cons z l ih =>
    cases k with
    | zero => cases z <;> exact h
    | succ k =>
      cases z with
      | arg => exact ih h t.2 k
      | inst => exact ih (h.save t.1) t.2 k
      | up | down => exact h

theorem Pending.get {l v k} {b : Deck l} {a : D v}
    (s : Selected b k a) (t : Pending P l) : Stored P v := by
  induction s with
  | here => exact t.1
  | arg _ ih | inst _ ih => exact ih t.2
  | up _ ih | down _ ih => exact ih t

theorem enteringStock {s j d} (r : Rules P) (h : Shelf P s)
    (ext : ∀ i, j ≤ i → i < j + width d → P (.ext i)) :
    Pending P (enter s j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr a b _ ih =>
    simp only [width] at ext
    exact ⟨Shelf.read r h 0 a,ih h (fun i _ _ => ext _ (by omega) (by omega))⟩
  | all b ih =>
    simp only [width] at ext
    have n := ext j (by omega) (by omega)
    exact ⟨n,ih (h.save n) (fun i _ _ => ext _ (by omega) (by omega))⟩

theorem stockMove {v x l u} (r : Rules P) (f : Local v l x u) (h : Stored P v)
    (p : Pending P l) : Stored P x ∧ Pending P u := by
  cases f with
  | fetch => exact ⟨h.2 _,p⟩
  | app => exact ⟨h,h,p⟩
  | inst => exact ⟨h,Shelf.read r h.1 0 _,p⟩
  | gen => exact ⟨⟨h.1.save p.1,h.2⟩,p.2⟩
  | lam =>
    refine ⟨⟨h.1,?_⟩,p.2⟩
    rintro (_|i)
    · exact p.1
    · exact h.2 i

theorem stockTurn {x y l u} (w : Turn x y l u) (h : Pending P l) : Pending P u := by
  cases w <;> exact h

structure Clock (P : Nat → A → Prop) (start : Nat) : Prop where
  fresh : ∀ i, start ≤ i → ∀ a, P i a → P (i+1) (.rx i a)
  grows : ∀ {i j}, i ≤ j → ∀ a, P i a → P j a
  legal : ∀ i, Rules (P i)

theorem Pending.map {l} (h : Pending P l) (e : ∀ a, P a → Q a) : Pending Q l := by
  induction l with
  | nil => trivial
  | cons z _ ih =>
    cases z with
    | arg => exact ⟨Stored.map h.1 e,ih h.2⟩
    | inst => exact ⟨e _ h.1,ih h.2⟩
    | up | down => exact ih h

variable {M : Nat → A → Prop} {lo : Nat}

theorem stockGate {d s t n l j u} (r : Clock M lo)
    (f : Jump d s t n l j u) (le : lo ≤ n)
    (a : Shelf (M n) s) (b : Shelf (M n) t) (h : Pending (M n) l) :
    Pending (M j) u := by
  have bound : ∀ {d s t n l j u}, Jump d s t n l j u → n ≤ j := by
    intro d s t n l j u w
    induction w <;> omega
  induction f with
  | done e => exact stockTurn e h
  | arr f ih =>
    exact ⟨Stored.map (v:=.gate _ _ _ _) ⟨b,a,h.1⟩ (r.grows (bound f)),ih le a b h.2⟩
  | @all _ _ _ z _ _ _ x f ih =>
    have step := r.grows (Nat.le_succ z)
    have rx := r.fresh z le x h.1
    exact ⟨r.grows (bound f) _ rx,ih (by omega) ((a.map step).save rx)
      ((b.save h.1).map step) (Pending.map h.2 step)⟩

theorem stockRun {v l n m past z f j k hist}
    {a : D v} {b : Deck l} {c : D z} {e : Deck f}
    (r : Clock M lo) (w : Run n m past j k hist a b c e) (le : lo ≤ n)
    (h : Stored (M n) v) (p : Pending (M n) l) : Stored (M j) z ∧ Pending (M j) f := by
  induction w with
  | done => exact ⟨h,p⟩
  | step _ u _ _ ih =>
    obtain ⟨x,y⟩ := stockMove (r.legal _) u h p
    exact ih le x y
  | gate _ u ap _ ih =>
    have l := (bounds ap).1
    exact ih (Nat.le_trans le l) (Stored.map h.2.2 (r.grows l)) (stockGate r u le h.1 h.2.1 p)

end Colour117
````
