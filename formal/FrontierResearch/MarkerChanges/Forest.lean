import FrontierResearch.MarkerChanges.Terms

/-! Traverse one raw occurrence of a type label. A token's
two slot projections commute, so either may be inspected first. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

def replace (i j : Nat) : Edit Nat := fun p a b => p = true ∧ a = i ∧ b = j

inductive Change (i j : Nat) : Bool → Node → Node → Prop where
  | here (l z) : Change i j false
      (forest.ty.code (single i+l) z) (forest.ty.code (single j+l) z)
  | poly {p u v : _} (l) : Change i j p u v →
      Change i j p (forest.ty.code l u) (forest.ty.code l v)
  | left {p u v : _} (k z) : Change i j (!p) u v →
      Change i j p (forest.tm.code (single u+k) z) (forest.tm.code (single v+k) z)
  | right {p u v : _} (k) : Change i j p u v →
      Change i j p (forest.tm.code k u) (forest.tm.code k v)

theorem termView (h : Change i j p u v) :
    (forest.tm.arg u = forest.tm.arg v ∧
      Change i j p (forest.tm.result u) (forest.tm.result v)) ∨
    (many (Change i j) (!p) (forest.tm.arg u) (forest.tm.arg v) ∧
      forest.tm.result u = forest.tm.result v) := by
  induction h with
  | here k z => exact .inl ⟨rfl,.here k (forest.tm.result z)⟩
  | poly l a ih =>
    rcases ih with ⟨r,b⟩|⟨r,b⟩
    · exact .inl ⟨r,.poly l b⟩
    exact .inr ⟨r,congrArg (forest.ty.code l) b⟩
  | left k z a _ =>
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact .inr ⟨⟨_,_,k,a,rfl,rfl⟩,rfl⟩
  | right k a _ =>
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact .inl ⟨rfl,a⟩

theorem typeView (h : Change i j p u v) :
    (forest.ty.arg u = forest.ty.arg v ∧
      Change i j p (forest.ty.result u) (forest.ty.result v)) ∨
    (many (replace i j) (!p) (forest.ty.arg u) (forest.ty.arg v) ∧
      forest.ty.result u = forest.ty.result v) := by
  induction h with
  | here k z =>
    rw [forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right]
    exact .inr ⟨⟨_,_,k,⟨rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩
  | poly l a _ =>
    rw [forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right]
    exact .inl ⟨rfl,a⟩
  | left k z a _ => exact .inl ⟨rfl,.left k (forest.ty.result z) a⟩
  | right k a ih =>
    rcases ih with ⟨r,b⟩|⟨r,b⟩
    · exact .inl ⟨r,.right k b⟩
    exact .inr ⟨r,congrArg (forest.tm.code k) b⟩

theorem tmOpens (i j) : Opens forest.tm (Change i j) (Change i j) := by
  constructor
  intro p l k u v
  constructor
  · intro a
    have b := termView a
    rwa [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right] at b
  rintro (⟨rfl,h⟩|⟨⟨_,_,w,h,rfl,rfl⟩,rfl⟩)
  · exact .right _ h
  exact .left w _ h

theorem tyOpens (i j) : Opens forest.ty (replace i j) (Change i j) := by
  constructor
  intro p l k u v
  constructor
  · intro a
    have b := typeView a
    rwa [forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right] at b
  rintro (⟨rfl,h⟩|⟨⟨_,_,w,⟨h,rfl,rfl⟩,rfl,rfl⟩,rfl⟩)
  · exact .poly _ h
  cases p
  · exact .here _ _
  contradiction

end F17.MarkerChanges
