import FrontierResearch.FamilyTraces.Tree

/-! There is one row for parity and one for each bit. Turning the omitted bit changes exactly the parity row among those retained. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open Path
def turnBit (i : Nat) : {n : Nat} → Path n → Path n
  | _, tip => tip
  | n+1, bit b p => bit (if i = n then !b else b) (turnBit i p)

def digit (j : Nat) : {n : Nat} → Path n → Bool
  | _, tip => false
  | n+1, bit b p => if j = n then b else digit j p

def odd : {n : Nat} → Path n → Bool
  | _, tip => false
  | _, bit b p => if b then !(odd p) else odd p

def zeros : (n : Nat) → Path n
  | 0 => tip
  | n+1 => bit false (zeros n)

theorem twiceBit {n} (i) (p : Path n) : turnBit i (turnBit i p) = p := by
  induction p with
  | tip => rfl
  | @bit n b p ih => by_cases e : i = n <;> simp [turnBit,ih,e] <;> exact e ▸ ih

theorem outside {n i} (h : n ≤ i) (p : Path n) : turnBit i p = p := by
  induction p with
  | tip => rfl
  | @bit n b p ih => simp [turnBit,show i ≠ n by omega,ih (by omega)]

theorem otherDigit {n i j} (e : i ≠ j) (p : Path n) :
    digit j (turnBit i p) = digit j p := by
  induction p with
  | tip => rfl
  | @bit n b p ih =>
    by_cases g : j = n
    · subst n
      simp [turnBit,digit,e]
    simp [turnBit,digit,g,ih]

theorem parity {n i} (h : i < n) (p : Path n) : odd (turnBit i p) = !(odd p) := by
  induction p with
  | tip => omega
  | @bit n b p ih =>
    by_cases e : i = n
    · subst i
      cases b <;> simp [turnBit,odd,outside (Nat.le_refl n)]
    cases b <;> simp [turnBit,odd,e,ih (by omega)]

theorem atZeros (n) : odd (zeros n) = false ∧ ∀ j, digit j (zeros n) = false := by
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n h => simp [zeros,odd,digit,h.1,h.2]

theorem onlyZero {n} (p : Path n) (a : ∀ j, j < n → digit j p = false) : p = zeros n := by
  induction p with
  | tip => rfl
  | @bit n b p ih =>
    have e : b = false := by simpa [digit] using a n (by omega)
    have r : p = zeros n := ih fun j l => by
      simpa [digit,show j ≠ n by omega] using a j (by omega)
    rw [e,r]
    rfl

def row (b : Bool) (n : Nat) (i : Fin (n+1)) (p : Path n) :=
  if i.val = 0 then odd p == b else !(digit (i.val-1) p)

theorem evenAll (n) : ∃ p, ∀ i, row false n i p = true :=
  ⟨zeros n,fun _ => by simp [row,(atZeros n).1,(atZeros n).2]⟩

theorem oddNone (n) : ¬ ∃ p, ∀ i, row true n i p = true := by
  rintro ⟨p,a⟩
  have e := onlyZero p fun j h => by simpa [row] using a ⟨j+1,by omega⟩
  have q := a ⟨0,by omega⟩
  simp [e,row,(atZeros n).1] at q

theorem matchRow {n} {i j : Fin (n+1)} (e : i ≠ j) (p : Path n) :
    row false n j (turnBit (if i.val = 0 then n else i.val-1) p) = row true n j p := by
  have ne : i.val ≠ j.val := fun h => e (Fin.ext h)
  by_cases z : i.val = 0
  · simp [row,z,show j.val ≠ 0 by omega,outside (Nat.le_refl n)]
  by_cases g : j.val = 0
  · simp [row,z,g,parity (show i.val-1 < n by omega)]
  simp [row,z,g,otherDigit (show i.val-1 ≠ j.val-1 by omega)]

end F17.FamilyTraces
