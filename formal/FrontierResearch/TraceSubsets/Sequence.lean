import FrontierResearch.TraceSubsets.Watch

/-! Recursion only on earlier selected tokens. Every demand
including those on the payload is a finite multiset. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}

def first (q : SeqD) (n : Nat) := bag ((List.range n).map q)
theorem sees {x : SetD} : fits x (first q n) ↔ ∀ i, i < n → x (q i) := by
  simp [first,fitsAt]

noncomputable def give (k : Nat) (z : Node) : Node :=
  forest.ty.code (single (k+2)) (forest.tm.code 0 z)

def pairs (n : Nat) := (List.range (n+1)).flatMap (fun k =>
  ((List.range n).filter (fun i => i != k)).map (fun i => (k,i)))

theorem inPairs {k} : (k,i) ∈ pairs n ↔ k ≤ n ∧ i < n ∧ i ≠ k := by
  simp [pairs,Nat.lt_succ_iff]

noncomputable def requests (q : SeqD) (n : Nat) : Bag Node :=
  bag ((pairs n).map (fun u => give u.1 (q u.2)))

theorem requested {x : SetD} :
    fits x (requests q n) ↔ ∀ k, k ≤ n → ∀ i, i < n → i ≠ k → x (give k (q i)) := by
  rw [requests,fitsAt]
  constructor
  · intro a k l i h e
    exact a _ (List.mem_map.mpr ⟨(k,i),inPairs.mpr ⟨l,h,e⟩,rfl⟩)
  intro a z h
  obtain ⟨⟨k,i⟩,u,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,c,d⟩ := inPairs.mp u
  exact a k b i c d

noncomputable def reply (q : SeqD) (i : Nat) : Node :=
  forest.tm.code (first q (i+1)) (leaf i)

noncomputable def before (q : SeqD) : Nat → Bag Node
  | 0 => 0
  | i+1 => single (reply q i)

noncomputable def point (i : Nat) := ask forest (guarded i) (guarded i)
noncomputable def extraPoint (f : Node → Node) (q : SeqD) (i : Nat) :=
  ask forest (watch f q i) (guarded i)
noncomputable def gate (f : Node → Node) (q : SeqD) (i : Nat) : Node :=
  forest.ty.code (single 1) (forest.tm.code (bag [point i,extraPoint f q i])
    (forest.tm.code (before q i) (forest.tm.code (requests q i) (leaf i))))

noncomputable def source (f : Node → Node) (q : SeqD) (i : Nat) : Node :=
  forest.ty.code 0 (forest.tm.code (first (gate f q) (i+1)) (leaf i))

theorem firstSame (h : ∀ i, i < n → q i = r i) : first q n = first r n :=
  congrArg bag (List.map_congr_left fun i a => h i (List.mem_range.mp a))

theorem gates (h : ∀ i, i < n → q i = r i) : gate f q n = gate f r n := by
  have b : before q n = before r n := by
    cases n
    · rfl
    simp only [before,reply,firstSame h]
  have g : requests q n = requests r n := by
    apply congrArg bag
    apply List.map_congr_left
    rintro ⟨k,j⟩ p
    simp only [h j (inPairs.mp p).2.1]
  rw [gate,gate,b,g,extraPoint,extraPoint,watchSame f h]

theorem sources (h : ∀ i, i < n → q i = r i) : source f q n = source f r n := by
  have b : first (gate f q) (n+1) = first (gate f r) (n+1) :=
    firstSame fun j a => gates fun i e => h i (by omega)
  rw [source,source,b]

noncomputable def chosen (f : Node → Node) (n : Nat) : Node :=
  Nat.strongRecOn n (fun i ih => f (source f (fun j => if h : j < i then ih j h else leaf 0) i))

theorem chosenAt (f n) : chosen f n = f (source f (chosen f) n) := by
  rw [chosen,Nat.strongRecOn,WellFounded.fix_eq]
  apply congrArg f
  apply sources
  intro i e
  rw [dif_pos e]
  rfl

theorem direct (g : Select e d f) (i) :
    ExactResources.trace forest e d (source f (chosen f) i) (chosen f i) := by
  have a := g (source f (chosen f) i)
  rwa [← chosenAt f i] at a

theorem beforeAll (f) : avoidsLater f (chosen f) :=
  earlier fun j => ⟨source f (chosen f) j,chosenAt f j,rfl⟩

theorem distinct (b : Embeds 0 s t e d) (g : Select e d f) : Function.Injective (chosen f) := by
  intro i j h
  rw [chosenAt,chosenAt f j] at h
  exact congrArg Prod.fst (ExactResources.inject b g h)

end F17.TraceSubsets
