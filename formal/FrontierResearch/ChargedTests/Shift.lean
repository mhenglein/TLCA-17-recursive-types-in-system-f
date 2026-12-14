import FrontierResearch.ChargedTests.Transport

/-! Translate the prices of individual tokens. The total shift
of a supply counts every occurrence with its multiplicity. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)


scoped instance intCost : Cost Int where
  addZero := Int.add_zero
  comm := Int.add_comm
  assoc := Int.add_assoc

variable {A : Type}

def moves (g : A → Int) (x y : Value A Int) :=
  ∀ p r, x p r ↔ y p (r + g p)

def reprice (g : A → Int) (x : Value A Int) : Value A Int :=
  fun p r => x p (r - g p)

theorem up (g : A → Int) (x : Value A Int) : moves g x (reprice g x) := by
  intro p r
  simp [reprice]

theorem down (g : A → Int) (y : Value A Int) :
    moves g (reprice (fun p => -g p) y) y := by
  intro p r
  simp [reprice,Int.sub_neg]

def priced (g : A → Int) : Value A Int := fun p r => r = g p

theorem exactly (g : A → Int) (k r) :
    supply (priced g) k r ↔ r = weight g k := by
  obtain ⟨l,rfl⟩ := listRep k
  induction l generalizing r with
  | nil => simp [show bag ([] : List A) = 0 from rfl]
  | cons a l ih =>
    rw [← consB,addSupply,weightSum,weightOne]
    simp [ih,priced,eq_comm]

theorem supplyMoves {g : A → Int} {x y} (e : moves g x y) (k r) :
    supply x k r ↔ supply y k (r + weight g k) := by
  obtain ⟨l,rfl⟩ := listRep k
  induction l generalizing r with
  | nil => simp [show bag ([] : List A) = 0 from rfl]
  | cons a l ih =>
    rw [← consB,weightSum,weightOne,addSupply,addSupply]
    simp only [oneSupply]
    constructor
    · rintro ⟨i,j,u,v,rfl⟩
      exact ⟨_,_,(e a i).mp u,(ih j).mp v,by omega⟩
    rintro ⟨i,j,u,v,h⟩
    refine ⟨i-g a,j-weight g (bag l),(e _ _).mpr ?_,(ih _).mpr ?_,by omega⟩
    · simpa using u
    simpa using v

theorem residual {f : A → Int} {x y} (e : moves f x y) (l)
    {z z' : Int → Prop} {b} (h : ∀ r, z r ↔ z' (r + b)) (r) :
    (∀ i, supply x l i → z (r+i)) ↔
    (∀ j, supply y l j → z' (r + (b - weight f l) + j)) := by
  constructor
  · intro v j a
    rw [show r+(b-weight f l)+j = r+(j-weight f l)+b by omega,← h]
    apply v
    exact (supplyMoves e _ _).mpr (by simpa using a)
  intro v i a
  rw [h,show r+i+b = r+(b-weight f l)+(i+weight f l) by omega]
  exact v _ ((supplyMoves e _ _).mp a)

end F17.ChargedTests
