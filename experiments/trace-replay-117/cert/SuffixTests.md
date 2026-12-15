# cert/SuffixTests.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Odd

open F17 FirstPass
namespace Cut17.Numbered.Shadow.Test

/-- The terminal uses an omitted slot in this gate. Its private
    compound has a binder and a hidden exterior atom. -/
def inner (i : Nat) : A := .all (.arr (.idx 0) (.ext i))
def left (i : Nat) := add (add base (.rx 0 (inner i))) (.rx 1 (.ext 1))
def right (i : Nat) := add (add base (inner i)) (.ext 1)
def g : Tag := ⟨2,[1],some 0,[1,0]⟩
def d : Ty := .arr (.var 0) (.var 1)
def ink : Ink := ⟨fun i => decide (i = 1),fun _ => true⟩

theorem dated : Dated 1 1 (left 0) (right 0) g.slots := by
  rintro (_|_|i) n e lt
  · simp [g] at e; omega
  · exact ⟨⟨trivial,Nat.zero_lt_succ _⟩,trivial,Nat.zero_lt_succ _⟩
  · simp [g] at e

theorem linked : Aligned (left 0) (right 0) g.slots := by
  rintro (_|_|i)
  · exact Or.inl rfl
  · exact Or.inl rfl
  · simp [g,left,right,add]

theorem valid : at0 (seen 1 ink true (left 0)) d = at0 (seen 1 ink false (right 0)) d := by
  refine meet (g:=g) (p:=ink) false linked ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩ dated ?_
  intro i le used
  simp [d,slotAt,slotAt.seen,g] at used
  have : i = 1 := by omega
  subst i; rfl

/-- Forcing the omitted terminal to have the gate bit fails. -/
example : ¬ Talks ink (ink.gate g.birth) d g.slots := by
  intro h
  have e := h.2 0 (.inr ⟨Nat.zero_le _,rfl⟩)
  cases e

/-- If the hidden atom were later, the two readings would disagree. -/
example : ¬ Dated 1 1 (left 1) (right 1) g.slots := by
  intro h
  have e := h 1 0 rfl (Nat.zero_lt_succ _)
  exact Nat.lt_irrefl 1 e.1.2

example : at0 (seen 1 ink true (left 1)) d ≠ at0 (seen 1 ink false (right 1)) d := by
  intro eq
  cases eq

theorem identityControl (s : Ty) (o : s.ok 0) :
    let idS : Tm := .lam s (.var 0)
    Both s [] s base base 0 1 0 1 [] (start s s idS idS) := by
  have hi : Has 0 [] (.lam s (.var 0)) (.arr s s) := .lam o (.var rfl)
  exact fromEquation o hi hi (.trans (.beta _ _ _) (.beta s (.var 0) (.var 0)))

#print axioms valid
#print axioms identityControl
end Cut17.Numbered.Shadow.Test

````
