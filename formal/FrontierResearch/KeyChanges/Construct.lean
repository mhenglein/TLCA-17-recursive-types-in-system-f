import FrontierResearch.KeyChanges.Connect

/-! It suffices to make a visible negative variable request
whose own raw change has negative sign. -/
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

open MarkerChanges (mass countGen countApp massOne massSum massZero weightBlank)
variable {u' : Node} {i : Nat}

theorem unvisited (h : count i x ≠ 0) (n : count i u = 0) (α t) :
    cost (unit x) α t u = 0 := by
  induction t generalizing u α with
  | var i =>
    have d : x ≠ u := fun e => h (e.symm ▸ n)
    rw [cost,bill,prices]
    split
    · rfl
    exact if_neg d
  | arr a b f g =>
    have l := countApp i (forest.tm.arg u) (forest.tm.result u)
    rw [forest.tm.eta,n] at l
    rw [term,g (by omega),weightBlank (a:=count i) (fun _ o => f o _) (by omega),
      Int.sub_zero]
  | all b g =>
    have l := countGen i (forest.ty.arg u) (forest.ty.result u)
    rw [forest.ty.eta,n] at l
    rw [poly,g (by omega)]

theorem rawMove (g : Change 1 3 false x y) (a : End x y w p α t u v r) :
    Change 1 3 p u v := by
  induction a with
  | here => exact g
  | left _ _ _ j => exact .left _ _ j
  | right _ _ j => exact .right _ j
  | poly _ _ j => exact .poly _ j

theorem request (c : Change 1 3 false x y) (a : End x y w true blank t u u' r)
    (old : rigid forest t u) (new : rigid forest t u') (o : count 1 u' = 0)
    (n : count 3 u = 0) : Request t u u' x y := by
  have delta (h) : fee h t u' - fee h t u = h x - h y := difference a h
  refine ⟨old,new,rawMove c a,o,?_,?_,c,delta⟩
  · have p := MarkerChanges.consumes (by decide) c
    have l : fee (unit x) t u' = 0 := unvisited (by omega : count 1 x ≠ 0) o _ _
    have z := delta (unit x)
    intro d
    rw [l,d,unit,unit,if_pos rfl,if_neg (apart (by decide) c)] at z
    contradiction
  have p := MarkerChanges.consumes (by decide) (MarkerChanges.reverseRaw c)
  exact unvisited (by omega : count 3 y ≠ 0) n _ _

theorem needsOffer {u' v z z' : Node}
    (a : Embeds 0 s t e d) (g : Delivery s t e d u u' x y v z z' k w r)
    (m : Menu forest Int) {i : Int}
    (p : test m s u' i) (n : ¬ test m s u i) : ¬ Stable m w x y := by
  intro h
  have b := ChargedTests.transfers a.code g.encode m ((oneSupply _ _ _).mpr p)
  have c := (agree g.atKey h i).mpr b
  exact n (ChargedTests.transfers a.decode g.decode m ((addSupply _ _ _ _).mpr
    ⟨_,_,(oneSupply _ _ _).mpr c,ChargedTests.other a.code g.auxiliary m,Int.add_zero _⟩))

end F17.KeyChanges
