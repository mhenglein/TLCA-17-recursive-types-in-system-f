import FrontierResearch.SystemF

/-! Finite multisets and the commutative monoids used for exact
usage. Permuting demands is harmless. Repeating one costs twice. -/
namespace F17.ExactResources


class Cost (R : Type) extends Zero R, Add R where
  addZero (a : R) : a + 0 = a
  comm (a b : R) : a + b = b + a
  assoc (a b c : R) : a + b + c = a + (b + c)

namespace Cost
variable {R S : Type} [Cost R] [Cost S]
attribute [simp] addZero
@[simp] theorem zeroAdd (x : R) : 0 + x = x := by rw [comm,addZero]
theorem rearrange (a b c d : R) : (a+b) + (c+d) = (a+c) + (b+d) := by
  rw [assoc,← assoc b c,comm b c,assoc c b,assoc]

scoped instance pair : Cost (R × S) where
  zero := (0,0)
  add x y := (x.1 + y.1,x.2 + y.2)
  addZero _ := Prod.ext (addZero _) (addZero _)
  comm _ _ := Prod.ext (comm _ _) (comm _ _)
  assoc _ _ _ := Prod.ext (assoc _ _ _) (assoc _ _ _)

end Cost
open Cost

structure Trivial where
  star : Unit := ()
instance : Cost Trivial where
  zero := ⟨()⟩
  add _ _ := ⟨()⟩
  addZero _ := rfl
  comm _ _ := rfl
  assoc _ _ _ := rfl

variable {A : Type}

def multiset (A : Type) : Setoid (List A) :=
  ⟨List.Perm,List.Perm.refl,List.Perm.symm,List.Perm.trans⟩
def Bag (A : Type) := Quotient (multiset A)
def bag (l : List A) : Bag A := Quotient.mk _ l
def single (x : A) : Bag A := bag [x]

theorem bagEq {l r : List A} : bag l = bag r ↔ l.Perm r :=
  ⟨Quotient.exact,fun p => Quotient.sound (s := multiset A) (a := l) (b := r) p⟩

theorem listRep (x : Bag A) : ∃ l, bag l = x := Quotient.exists_rep x

def joinB (x y : Bag A) : Bag A :=
  Quotient.liftOn₂ x y (fun l r => bag (l ++ r))
    (fun _ _ _ _ p q => bagEq.mpr (List.Perm.append p q))

instance : Cost (Bag A) where
  zero := bag []
  add := joinB
  addZero x := by
    obtain ⟨l,rfl⟩ := listRep x
    exact congrArg bag (List.append_nil l)
  comm x y := by
    obtain ⟨l,rfl⟩ := listRep x
    obtain ⟨r,rfl⟩ := listRep y
    exact bagEq.mpr (List.perm_append_comm (l₁ := l) (l₂ := r))
  assoc x y z := by
    obtain ⟨l,rfl⟩ := listRep x
    obtain ⟨r,rfl⟩ := listRep y
    obtain ⟨s,rfl⟩ := listRep z
    exact congrArg bag (List.append_assoc l r s)

theorem appendB (l r : List A) : bag l + bag r = bag (l ++ r) := rfl
theorem consB (x : A) (l) : single x + bag l = bag (x::l) := rfl

theorem singleEq {a b : A} (h : single a = single b) : a = b :=
  (List.cons.inj (List.perm_singleton.mp (bagEq.mp h))).1
theorem singleNe (a : A) : single a ≠ 0 := by
  intro h
  have e : [a] = [] := List.Perm.eq_nil (bagEq.mp (show bag [a] = bag [] from h))
  cases e

theorem sumZero {x y : Bag A} (h : x+y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨l,rfl⟩ := listRep x
  obtain ⟨r,rfl⟩ := listRep y
  have v : l ++ r = [] := List.Perm.eq_nil (bagEq.mp h)
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp v
  exact ⟨rfl,rfl⟩

theorem sumOne {x y : Bag A} {a} (h : x+y = single a) :
    (x = single a ∧ y = 0) ∨ (x = 0 ∧ y = single a) := by
  obtain ⟨l,rfl⟩ := listRep x
  obtain ⟨r,rfl⟩ := listRep y
  have v : l ++ r = [a] := List.perm_singleton.mp (bagEq.mp h)
  cases l with
  | nil => exact .inr ⟨rfl,congrArg bag v⟩
  | cons b l =>
    obtain ⟨rfl,u⟩ := List.cons.inj v
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp u
    exact .inl ⟨rfl,rfl⟩

end F17.ExactResources
