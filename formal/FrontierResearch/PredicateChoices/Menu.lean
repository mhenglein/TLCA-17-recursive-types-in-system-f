import FrontierResearch.PredicateChoices.Payload

/-! Each newly assigned row shrinks the permitted data. Agreement at
all earlier rows can be checked by the identity map alone. -/
namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (Can bot cb ap cp initial)
open Joins (identity ci)

def bad d r z := record r z (code (tag d r)) identity (payloadAt r z)
def agree (r : Nat) (A B : Table) := ∀ i, r ≤ i → ∀ x, A i x ↔ B i x

def U (d r : Nat) (A : Table) : Can where
  holds w := (∀ i, r ≤ i → ∀ (b : Bool) (x : Value), w = pin i b x.1 → (b = true ↔ A i x)) ∧
    ∀ j (z : Value), w ≠ bad d j z.1
  base := ⟨fun _ _ _ _ h => False.elim (nonempty _ _ _ _ h.symm),
    fun _ _ h => nonempty _ _ _ _ h.symm⟩

def terminal (d : Nat) (A : Table) (z : Value) : Can where
  holds w := (U d 0 A).holds w ∧ (∀ y, w = prompt y → y = z.1)
  base := ⟨(U _ _ _).base,fun _ h => False.elim (nonempty _ _ _ _ h.symm)⟩

def full : Can := ⟨fun _ => True,trivial⟩
def subset (x y : Can) := ∀ u, Closed u → x.holds u → y.holds u

theorem probe {d r A} (i : Nat) (b : Bool) (x : Value) :
    (U d r A).holds (pin i b x.1) ↔ (r ≤ i → (b = true ↔ A i x)) := by
  constructor
  · exact fun h k => h.1 i k b x rfl
  intro t
  constructor
  · intro j l b' y h
    obtain ⟨rfl,rfl,e⟩ := pinEq h
    have f : x = y := Subtype.ext e
    subst y
    exact t l
  intro j z h
  have := (equal h).1
  omega

theorem reserved {d A z} (i : Nat) (b : Bool) (x : Value) :
    (terminal d A z).holds (pin i b x.1) ↔ (b = true ↔ A i x) := by
  constructor
  · exact fun h => (probe _ _ _).mp h.1 (Nat.zero_le _)
  intro t
  refine ⟨(probe _ _ _).mpr (fun _ => t),?_⟩
  intro y h
  have := (equal h).1; contradiction

theorem promptAt (d A z y) : (terminal d A z).holds (prompt y) ↔ y = z.1 := by
  constructor
  · exact fun h => h.2 y rfl
  intro g
  refine ⟨⟨?_,?_⟩,fun _ h => (equal h).2.1.symm.trans g⟩
  · intro i _ b x h; have := (equal h).1; contradiction
  intro j x h; have := (equal h).1; omega

theorem badGood (d r) (z : Value) : Closed (bad d r z.1) :=
  good _ z.2 (cp _) (Halving.packClosed ci (payloadGood _ z.2))

theorem misses (d r A j) (z : Value) : ¬ (U d r A).holds (bad d j z.1) :=
  fun h => h.2 j z rfl
theorem noFull (d r A) : ¬ subset full (U d r A) :=
  fun h => misses d r A 0 ⟨bot,cb⟩ (h _ (badGood d 0 ⟨bot,cb⟩) trivial)

variable {d r i : Nat} {A B : Table} {z : Value}

theorem toTail (l : i ≤ r) (a : agree r A B) :
    subset (U d i B) (U d r A) := by
  intro x _ t
  exact ⟨fun j k b y h => (t.1 j (Nat.le_trans l k) b y h).trans (a j k y).symm,t.2⟩

theorem fromPins {u : Can} (f : ∀ i, r ≤ i → ∀ (b : Bool) (x : Value),
    (b = true ↔ B i x) → u.holds (pin i b x.1))
    (k : subset u (U d r A)) : agree r A B := by
  classical
  intro j l x
  let b := decide (B j x)
  have g : b = true ↔ B j x := decide_eq_true_iff
  exact ((probe _ _ _).mp (k _ (pinGood _ _ x.2) (f j l b x g)) l).symm.trans g

theorem next (l : i ≤ r) : subset (U d i B) (U d r A) ↔ agree r A B :=
  ⟨fromPins (fun _ _ _ _ t => (probe _ _ _).mpr (fun _ => t)),toTail l⟩

theorem atEnd : subset (terminal d B z) (U d r A) ↔ agree r A B :=
  ⟨fromPins (fun _ _ _ _ t => (reserved _ _ _).mpr t),
    fun a _ h t => toTail (Nat.zero_le _) a _ h t.1⟩

end F17.PredicateChoices
