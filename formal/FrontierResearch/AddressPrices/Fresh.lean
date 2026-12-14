import FrontierResearch.AddressPrices.Diagram

/-! Choose both new terminal observations after pricing all the
ones common to the earlier tree and the proposed address. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}
open TraceRelabeling (tm ty tmSlot tySlot size bottom)
open MarkedObservations (member)

def freeFor (k u x y : Nat) (q : Node) :=
  ∀ {R : Type} [Cost R] {g v g' v' : Value Nat R},
    (∀ i, i ≠ k → i ≠ u → g i = g' i) → (∀ i, i ≠ x → i ≠ y → v i = v' i) →
    read g v q = read g' v' q

theorem fresh {k u x y n} {q : Node} (h : stableAt q n) (a : n ≤ k) (b : n ≤ u)
    (c : n ≤ x) (d : n ≤ y) : freeFor k u x y q := by
  intro R _ g v g' v' s t
  apply h
  · exact fun i z => s i (by omega) (by omega)
  exact fun i z => t i (by omega) (by omega)

theorem enough (p a : Node) :
    ∃ n, ∀ k u x y, n ≤ k → n ≤ u → n ≤ x → n ≤ y →
      freeFor k u x y p ∧ freeFor k u x y a := by
  obtain ⟨r,h⟩ := bounded p
  obtain ⟨s,t⟩ := bounded a
  refine ⟨r+s,?_⟩
  intro k u x y e f g j
  constructor
  · apply fresh h <;> omega
  apply fresh t <;> omega

variable {k u x y : Nat} {p a : Node} {e d : Tm}

def witnessed (k u x y : Nat) (p a : Node) (e d : Tm) :=
  trace forest e d (source forest k u (leaf x) (leaf y) p)
    (target forest k u (leaf x) (leaf y) p a)

theorem diagnose (j : x ≠ y) (r : freeFor k u x y p) (s : freeFor k u x y a)
    (t : witnessed k u x y p a e d) (g v : Value Nat R) (X Y : Pred R) :
    step X Y (read g v p) = relay X Y (read g v p) (read g v a) := by
  let g' : Value Nat R := fun i => if i = k ∨ i = u then unitPrice R else g i
  let v' : Value Nat R := fun i => if i = x then X else if i = y then Y else v i
  have h : (view g' v').tag k = unitPrice R := by change g' k = _; simp [g']
  have b : (view g' v').tag u = unitPrice R := by change g' u = _;simp [g']
  have m : ∀ i, i ≠ k → i ≠ u → g i = g' i := fun i a b => by simp [g',a,b]
  have n : ∀ i, i ≠ x → i ≠ y → v i = v' i := fun i a b => by simp [v',a,b]
  have u := actual (view g' v') h b t
  rw [atLeaf,atLeaf,show v' x = X by simp [v'],show v' y = Y by simp [v',Ne.symm j]] at u
  rw [r m n,s m n]
  exact u

def same (p a : Node) := ∀ (R : Type) [Cost R] (g v : Value Nat R), read g v p = read g v a

theorem necessary (j : x ≠ y) (r : freeFor k u x y p) (s : freeFor k u x y a)
    (t : witnessed k u x y p a e d) : same p a := by
  intro R _ g v
  apply recover
  apply forces (fun _ _ => ExactResources.sumZero)
  rw [← diagnose j r s t]
  exact id

end F17.AddressPrices
