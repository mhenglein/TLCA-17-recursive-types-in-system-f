import FrontierResearch.MarkerChanges.Slot

/-! The number of old labels left in a bag strictly decreases. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

def total (g : A → Nat) : List A → Nat
  | [] => 0
  | a :: l => g a + total g l

theorem counts (g : A → Nat) {l r : List A} (p : List.Perm l r) : total g l = total g r := by
  induction p with
  | nil => rfl
  | cons _ _ h => rw [total,total,h]
  | swap => rw [total,total,total,total];omega
  | trans _ _ i j => exact i.trans j

def mass (g : A → Nat) (l : Bag A) := Quotient.liftOn l (total g) fun _ _ => counts g

theorem massSum (g : A → Nat) (l r) : mass g (l+r) = mass g l + mass g r := by
  obtain ⟨k,rfl⟩ := listRep l
  obtain ⟨m,rfl⟩ := listRep r
  change total g (k++m) = total g k + total g m
  induction k with
  | nil => simp [total]
  | cons a k ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

@[simp] theorem massZero (g : A → Nat) : mass g 0 = 0 := rfl
@[simp] theorem massOne (g : A → Nat) (a) : mass g (single a) = g a := rfl

theorem massLocal (l : Bag A) {g h : A → Nat}
    (p : ∀ z, MarkedObservations.member z l → g z = h z) : mass g l = mass h l := by
  obtain ⟨s,rfl⟩ := listRep l
  have q : ∀ x ∈ s, g x = h x := fun x w => p x ⟨_,rfl,w⟩
  clear p
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [← consB,massSum,massSum,massOne,massOne,q a List.mem_cons_self,
      ih (fun z w => q _ (List.mem_cons_of_mem _ w))]

def finite (D : Edit A) := ∃ m, Drops D m

theorem manyDrops {m : A → Nat} (v : Drops D m) : Drops (many D) (mass m) := by
  constructor
  rintro p _ _ ⟨a,b,l,h,rfl,rfl⟩
  rw [massSum,massSum,massOne,massOne]
  exact Nat.add_lt_add_right (v.less h) _

theorem bags (c : finite D) : finite (many D) := by
  obtain ⟨_,u⟩ := c
  exact ⟨_,manyDrops u⟩

theorem paired (c : finite D) (d : finite E) : finite (fork D E) := by
  obtain ⟨m,u⟩ := c
  obtain ⟨n,v⟩ := d
  refine ⟨fun z => m z.1 + n z.2,⟨?_⟩⟩
  rintro p x y (⟨a,b⟩|⟨a,b⟩)
  · rw [b];exact Nat.add_lt_add_right (u.less a) _
  rw [a];exact Nat.add_lt_add_left (v.less b) _

end F17.MarkerChanges
