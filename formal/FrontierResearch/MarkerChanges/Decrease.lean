import FrontierResearch.MarkerChanges.Forest

/-! Every replacement of i by another label consumes one i. -/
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

noncomputable def fold {size : A → Nat} (s : Ranked A size)
    (g : A → Nat → Nat) (n : Nat) : Nat :=
  if _h : s.s.result n < n then
    mass (fun z => g z (if _w : size z < n then fold s g (size z) else 0)) (s.s.arg n)
      + fold s g (s.s.result n)
  else 0
termination_by n

theorem unfoldAt {sz : A → Nat} (s : Ranked A sz) (g : A → Nat → Nat) (n) :
    fold s g n = mass (fun z => g z (fold s g (sz z))) (s.s.arg n) +
      fold s g (s.s.result n) := by
  rcases s.smaller n with ⟨h,l⟩|⟨h,l⟩
  · rw [fold,dif_pos h]
    apply congrArg (· + _)
    apply massLocal
    intro q d
    rw [dif_pos (l q d)]
  rw [h,l,massZero,Nat.zero_add]

theorem unfoldCode {sz : A → Nat} (s : Ranked A sz) (g : A → Nat → Nat) (l n) :
    fold s g (s.s.code l n) = mass (fun z => g z (fold s g (sz z))) l + fold s g n := by
  rw [unfoldAt,s.s.left,s.s.right]

def hit (i j : Nat) := if i = j then 1 else 0
noncomputable def countL (i : Nat) := fold ty (fun a _ => hit i a)
noncomputable def countT (i : Nat) := fold tm (fun x n => countL i x.2.1 + n)
noncomputable def count (i : Nat) (x : Node) := countL i x.2.1 + countT i x.2.2

theorem leafCount (i n) : count i (leaf n) = 0 := by
  simp only [count,leaf,countT,countL]
  have k {A : Type} {sz : A → Nat} (s : Ranked A sz) (g) : fold s g 0 = 0 := by
    rw [fold,dif_neg (Nat.not_lt_zero _)]
  rw [k,k,Nat.zero_add]

theorem countApp (i l x) :
    count i (forest.tm.code l x) = mass (count i) l + count i x := by
  change countL i x.2.1 + fold tm _ (tm.s.code l x.2.2) = _
  rw [unfoldCode]
  change countL i x.2.1 + (mass (count i) l + countT i x.2.2) = _
  rw [Nat.add_left_comm];rfl

theorem countGen (i l x) :
    count i (forest.ty.code l x) = mass (hit i) l + count i x := by
  change fold ty _ (ty.s.code l x.2.1) + countT i x.2.2 = _
  rw [unfoldCode,Nat.add_assoc];rfl

theorem consumes (e : i ≠ j) (a : Change i j p u v) : count i u = count i v + 1 := by
  induction a with
  | here k x =>
    rw [countGen,countGen,massSum,massSum,massOne,massOne,hit,hit,if_pos rfl,if_neg e]
    omega
  | poly l _ h => rw [countGen,countGen,h,Nat.add_assoc]
  | left k z _ h =>
    rw [countApp,countApp,massSum,massSum,massOne,massOne,h];omega
  | right k _ h => rw [countApp,countApp,h,Nat.add_assoc]

theorem forestWire (e : i ≠ j) : Wire forest (Change i j) (replace i j) := by
  refine ⟨tmOpens _ _,tyOpens _ _,⟨count i,⟨?_⟩⟩,⟨hit i,⟨?_⟩⟩⟩
  · intro p u v h
    rw [consumes e h];omega
  rintro p _ _ ⟨_,rfl,rfl⟩
  simp [hit,e]

theorem channel (e : i ≠ j) (t) :
    Live (Change i j) (many (Change i j)) (table forest t) :=
  entry (forestWire e) t

end F17.MarkerChanges
