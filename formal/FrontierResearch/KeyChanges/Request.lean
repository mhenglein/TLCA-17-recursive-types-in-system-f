import FrontierResearch.KeyChanges.Stable

/-! A positive raw edit reaches a negative terminal because
the edit under the source variable itself has negative sign. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test interp rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open ChargedTests (Menu freeRates market)
variable {M : Menu forest Int} {σ : Env Node Int}

open MarkerChanges (many out consFits tracked quiet totalBill)
variable {u' v' : Node} {start : Bag Node}


structure Request (s : Ty) (u u' x y : Node) : Prop where
  old : rigid forest s u
  new : rigid forest s u'
  move : Change 1 3 true u u'
  gone : count 1 u' = 0
  initial : fee (unit x) s u ≠ 0
  absent : fee (unit y) s u = 0
  key : Change 1 3 false x y
  delta : ∀ h, fee h s u' - fee h s u = h x - h y

theorem noMore (b : Request s u u' x y) {w} (h : many (Change 1 3) p (single u') w) :
    False := by
  obtain ⟨_,q,_⟩ := MarkerChanges.alone h
  have a := MarkerChanges.consumes (by decide) q
  rw [b.gone] at a
  contradiction

theorem movement (a : Request s u u' x y) : fee (unit y) s u' ≠ fee (unit y) s u := by
  have c := a.delta (unit y)
  have v := apart (by decide) a.key
  simp only [unit,if_neg v.symm,ite_true] at c
  omega

theorem firstKey (a : Request s u u' x y) : fee (unit x) s u' ≠ fee (unit x) s u := by
  have c := a.delta (unit x)
  have v := apart (by decide) a.key
  simp only [unit,if_neg v,ite_true] at c
  omega

noncomputable abbrev total (h : Node → Int) (t : Ty) := weight (fee h t)

theorem totalEq (h t) : total h t = totalBill (names h) t (standard _ _) := by
  rw [total,feeEq];rfl

def sameFee (t : Ty) (u v : Node) := ∀ h, fee h t u = fee h t v

inductive Early (t : Ty) (v : Node) : Node → Prop where
  | refl : Early t v v
  | next {u u' p : _} : Early t v u → Change 1 3 p u u' → sameFee t u u' → Early t v u'

def ancestor (t : Ty) (v z : Node) :=
  (∀ h, fee h t z = 0) ∨ (Early t v z ∧ sameFee t v z)

theorem built (a : Embeds 0 s t e d) (b : Request s u u' x y)
    (r : trace forest e d u v) (z : supply (table forest e) k 0)
    (q : table forest d u (single v+k)) :
    fits (ancestor t v) (single v+k) ∧ ∀ h, total h t (single v+k) = fee h s u := by
  have c : supply (table forest e) (single v+k) (single u) :=
    (addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr r.1,z,ExactResources.Cost.addZero _⟩
  have w : strict t (single v+k) := fun i =>
    (MarkerChanges.samePrice a q c free i).trans (b.old i)
  have p := MarkerChanges.zeroBag a.code z (MarkerChanges.separate w
    ((ChargedTests.forces a r b.old _).mpr rfl) (ChargedTests.other a.code z free)).2
  refine ⟨consFits.mpr ⟨.inr ⟨.refl,fun _ => rfl⟩,?_⟩,fun h => ?_⟩
  · apply (fitsMembers _ _).mpr
    intro q g
    left;intro h
    rw [feeEq];exact ((fitsMembers _ _).mp p q g).2 _ _
  rw [totalEq,feeEq];exact MarkerChanges.matched a q c b.old _ _ _

theorem next (o : fits (ancestor t v) k) (c : many (Change 1 3) p k l)
    (h : ∀ g, total g t k = total g t l) : fits (ancestor t v) l := by
  obtain ⟨x,y,w,j,rfl,rfl⟩ := c
  have same : sameFee t x y := by
    intro g
    have a := h g
    rw [total,weightSum,weightSum,weightOne,weightOne] at a;omega
  rw [consFits] at o ⊢
  refine ⟨?_,o.2⟩
  rcases o.1 with e|⟨e,a⟩
  · exact .inl (fun g => (same g).symm.trans (e g))
  exact .inr ⟨.next e j same,fun g => (a g).trans (same g)⟩

end F17.KeyChanges
