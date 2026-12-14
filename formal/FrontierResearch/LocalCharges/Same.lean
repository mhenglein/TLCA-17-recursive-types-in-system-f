import FrontierResearch.LocalCharges.Offers

/-! A clean subtree never activates the special charge,
including inside arbitrary type assignments. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}


theorem bagSame {a d : Value Node Int}
    (f : ∀ z, member z k → ∀ i, a z i ↔ d z i) (i) :
    supply a k i ↔ supply d k i := by
  obtain ⟨l,rfl⟩ := listRep k
  have e : ∀ z ∈ l, ∀ i, a z i ↔ d z i := fun z v => f z ⟨_,rfl,v⟩
  clear f
  induction l generalizing i with
  | nil => rw [show bag ([] : List Node) = 0 from rfl,zeroSupply,zeroSupply]
  | cons x l ih =>
    have q (n) := ih n (fun z b => e z (List.mem_cons_of_mem _ b))
    simp only [← consB,addSupply,oneSupply,e _ List.mem_cons_self,q]

theorem same (g : clean t x) (h : Node → Int) (σ i) :
    interp free t σ x i ↔ interp (menu h) t σ x i := by
  induction t generalizing x σ i with
  | var => exact Iff.rfl
  | arr a b j l =>
    rw [clean] at g
    simp only [interp]
    exact forall_congr' fun _ => imp_congr (bagSame
      (fun _ v => j ((fitsMembers _ _).mp g.1 _ v) σ) _) (l g.2 _ _)
  | all b j =>
    rw [clean] at g
    by_cases u : forest.ty.arg x = 0
    · rw [atEmpty _ u,atEmpty _ u]
      exact forall_congr' fun _ => j g.2 _ _
    rw [atFree u,atPlain _ g.1 u]
    exact j g.2 _ _

open BinderPrices (occurrences atZeroRate)
open ChargedTests (bill standard)

theorem ordinary (t) (f : ChargedTests.Prices forest) :
    bill (freeRates forest) t (standard forest t) f = occurrences forest t f := by
  induction t generalizing f with
  | var => rfl
  | arr a b i j =>
    funext x
    rw [bill,standard,occurrences];simp only [i,j]
  | all b i =>
    funext x
    rw [bill,standard,occurrences]
    split
    · rw [i];rfl
    rw [i,freeRates,ChargedTests.labelZero,Int.sub_zero];rfl

noncomputable def localBill (b : Ty) (z : Node) (h : Node → Int) :=
  occurrences forest b (front h (zeros forest)) z

theorem translate (g : clean b z) (h : Node → Int) (σ i) :
    interp free b (front zero σ) z i ↔
      interp (menu h) b (front (priced h) σ) z (i + localBill b z h) := by
  rw [← same g]
  unfold localBill
  rw [← ordinary]
  apply ChargedTests.translate
  rintro (_|n) a r
  · change r = 0 ↔ r + h a = h a
    omega
  exact (show σ n a r ↔ σ n a (r+0) by rw [Int.add_zero])

end F17.LocalCharges
