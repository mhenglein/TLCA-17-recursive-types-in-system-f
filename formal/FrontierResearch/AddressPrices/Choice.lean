import FrontierResearch.AddressPrices.Fresh

/-! Two different placements of the intermediate address.
These equations make no assumptions on the prices of the
new type labels. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

def layer (k u x y c : Pred R) :=
  imp k (imp (imp u (imp c x)) y)

def diagram (k u x y c a : Pred R) :=
  imp (addSet (imp c a) (imp (layer k u x y a) y)) y

theorem always (k u x y c a : Pred R) (r) :
    layer k u x y c r → diagram k u x y c a r := by
  rintro v _ ⟨i,j,g,f,rfl⟩
  have o : layer k u x y a (i+r) := by
    intro s p t z
    have h : imp u (imp c x) (i+t) := by
      intro l w
      rw [assoc]
      exact TraceRelabeling.reversed (d := i) (a := c) (b := a) g x _ (z _ w)
    have b := v _ p _ h
    rwa [← assoc,comm (r+s) i,← assoc] at b
  have b := f _ o
  rw [← assoc,comm j i,comm _ r] at b
  exact b

theorem self (c : Pred R) : imp c c 0 := fun _ v => by rwa [zeroAdd]

theorem earlier (k u x y c : Pred R) :
    layer k u x y c = diagram k u x y c c := by
  funext r
  apply propext
  refine ⟨always _ _ _ _ _ _ _,?_⟩
  intro d i a j b
  have h : imp (layer k u x y c) y (i+j) := by
    intro z f
    rw [comm,← assoc]
    exact f i a j b
  rw [assoc]
  exact d _ ⟨0,i+j,self c,h,zeroAdd _⟩

theorem later (k u x y c : Pred R) :
    layer k u x y c = diagram k u x y c (imp u x) := by
  funext r
  apply propext
  refine ⟨always _ _ _ _ _ _ _,?_⟩
  intro d i a j b
  have h : imp (layer k u x y (imp u x)) y i := by
    intro z f
    have e := f i a 0 (by rw [switch];exact self _)
    rw [addZero,comm] at e
    exact e
  have t := d _ ⟨j,i,show imp c (imp u x) j by rw [switch];exact b,h,rfl⟩
  rwa [assoc,comm i j]

theorem roll (c : Pred R) : imp (imp c c) c = c := by
  funext r
  apply propext
  constructor
  · intro h
    simpa using h _ (self _)
  intro h i a
  rw [comm]
  exact a r h

end F17.AddressPrices
