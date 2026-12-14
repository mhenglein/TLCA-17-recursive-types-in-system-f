import FrontierResearch.SimultaneousRetractions.Count

/-! The three operations determine every natural number. Their
graphs can be read in three separate coordinates of a row. -/
namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Diagonal (code key hit)
open Tags (ap bot cb cp finAp constFin)
open Tags.Boundary (finId)
open Halving (pack packClosed readPack)

def mark (n : Nat) := pack (code (.var n)) bot
def read (v : D) := Square.obs v 1 bot
def shows (n : Nat) (x : D) := read x (key (.var n))

theorem readFin : Tags.Fin read := finAp (finAp finId (constFin _)) (constFin _)
theorem inspect (a b) : read (pack a b) = a := by simp [read,readPack _ _ _ cb]
theorem marked (n m) : shows n (mark m) ↔ m = n := by
  simp [shows,mark,inspect]
theorem absent (n) : ¬ shows n bot := by
  simp [shows,read,Square.obs,Tags.apBot,bot]
theorem closedMark (n) : Closed (mark n) := packClosed (cp _) cb
theorem distinct {m n} (e : mark m = mark n) : m = n :=
  (marked n m).mp (e.symm ▸ (marked n n).mpr rfl)

def record (x k : D) := pack (code (.var 3)) (pack x k)
theorem recorded {x k n} (p : shows n (record x k)) : n = 3 := by
  simp [shows,record,inspect] at p
  exact p.symm

def left := Slot.bit ⟨bot,cb⟩
def right := Slot.flag ⟨bot,cb⟩

def triple (k x y : Nat) : Row
  | .main => mark k
  | .bit _ => mark x
  | .flag _ => mark y

theorem tripleGood (k x y) : good (triple k x y) := by
  intro i; cases i <;> exact closedMark _

noncomputable def bit (i : Colour) (n : Nat) : Nat := by
  classical
  exact if i n then 1 else 0

theorem bitOne (i n) : bit i n = 1 ↔ i n := by
  classical
  simp [bit]

noncomputable def operation (i : Colour) : Nat → Nat → Nat
  | 0, n => n
  | 1, n => n+1
  | _, n => bit i n

/-- The graph of each operation is present. The only rows
with a matching tag must give an actual value of that operation.
Other rows can carry arbitrary data with a separate tag. -/
structure Presents (i : Colour) (B : Can) : Prop where
  has : ∀ k, k < 3 → ∀ n, B.holds (triple k n (operation i k n))
  only : ∀ v, B.holds v → ∀ k, k < 3 → shows k (v .main) →
    ∃ n, v left = mark n ∧ v right = mark (operation i k n)

def maps (A B : Can) (f : Row) :=
  ∀ x, good x → A.holds x → B.holds (act f x)

def through (A B : Can) (f g : Row) :=
  good f ∧ good g ∧ maps A B f ∧ maps B A g ∧ ∀ x, good x → act g (act f x) = x

end F17.SimultaneousRetractions
