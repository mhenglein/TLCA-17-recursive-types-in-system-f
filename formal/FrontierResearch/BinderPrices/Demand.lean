import FrontierResearch.BinderPrices.Capacity

/-! Three independent labels on one concrete H(J) input.
The J child actually demands a fold step, which itself
demands the H handler. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (nextNode ask skip require start Jty)
open AddressPrices (source)
open ChargedTests (freeRates)
open TraceRelabeling (Y endAt Node forest leaf)
open MarkedObservations (member)

open ChargedTests (guarded)
open PairedTraces (atOne nilLeft)

def innerStep (w : Web) (u x) := require w (single u) (skip w (skip w (skip w x)))
def shallow (w : Web) (l u x y) :=
  require w (single l) (ask w (innerStep w u x) y)
def child (w : Web) (i l u x y) :=
  require w (single i) (ask w (ask w (shallow w l u x y) x) y)
def demand (w : Web) (k i l u x y) :=
  source w k u x y (child w i l u x y)

theorem emptyArg {p : A} : ¬ member p 0 :=
  fun h => nilLeft (fun _ _ : A => False) (single p) p h p ((atOne _ _).mpr rfl)

theorem childOK (w : Web) (i l u x y) : guarded w Jty (child w i l u x y) := by
  simp [Jty,T,RAlg,Y,a,child,shallow,innerStep,guarded,require,ask,skip,
    w.ty.left,w.ty.right,w.tm.left,w.tm.right,ExactResources.singleNe,atOne,emptyArg,Ty.liftAt]

theorem jOK : Jty.ok 0 := by simp [Jty,T,RAlg,Y,a,P,Ty.liftAt,Ty.ok]

def shallowBody := Ty.arr (.arr (.var 0) (.var 2))
  (.arr (.arr (.var 0) (.var 1)) (.arr (P (.var 0)) (.var 1)))

theorem jPrice (w : Web) (i l u x y g) :
    amount w outer (child w i l u x y) g = (together w i x y).val g := by
  simp only [amount,outer,T,RAlg,Y,a,Ty.liftAt,child,shallow,innerStep,
    occurrences,require,ask,skip,w.ty.left,w.ty.right,w.tm.left,w.tm.right,
    weightOne,weightZero]
  change g.term y - (g.term x - (0 - (0 - 0 - 0 - 0))) - g.label i = _
  simp [together]

theorem shallowPrice (w : Web) (l u x y g) :
    amount w layerBody (shallow w l u x y) g = (together w l x y).val g := by
  simp only [amount,layerBody,RAlg,Y,a,Ty.liftAt,shallow,innerStep,
    occurrences,require,ask,skip,w.ty.left,w.ty.right,w.tm.left,w.tm.right,
    weightOne,weightZero]
  change g.term y - (g.term x - 0 - 0 - 0) - g.label l = _
  simp [together]

theorem innerPrice (w : Web) (u x g) :
    amount w shallowBody (innerStep w u x) g = (bare w u).val g := by
  simp only [amount,shallowBody,innerStep,occurrences,require,skip,
    w.ty.left,w.ty.right,w.tm.left,w.tm.right,weightOne,weightZero]
  change (0 : Int) - 0 - 0 - 0 - g.label u = _
  simp [bare]

theorem childCount (r : Profile w) (i l u x y) :
    count r Jty (child w i l u x y) =
      hit r (together w i x y) + hit r (together w l x y) - hit r (bare w u) := by
  have j : mass (w.ty.arg (child w i l u x y)) = 1 := by
    rw [child,require,w.ty.left,mass,weightOne]
  have h : mass (w.ty.arg (shallow w l u x y)) = 1 := by
    rw [shallow,require,w.ty.left,mass,weightOne]
  have f : mass (w.ty.arg (innerStep w u x)) = 1 := by
    rw [innerStep,require,w.ty.left,mass,weightOne]
  have c := chosenAt r _ _ _ j (jPrice w i l u x y)
  have b := chosenAt r _ _ _ h (shallowPrice w l u x y)
  have z := chosenAt r _ _ _ f (innerPrice w u x)
  rw [count,Jty,total,show Ty.arr (.arr (T Y) Y) Y = outer from rfl,c,outer]
  rw [child,require,w.ty.right]
  simp only [total,ask,w.tm.right,w.tm.left,weightOne,Y,T]
  change _ + (0 - (0 - (selected r layerBody (shallow w l u x y) + _))) = _
  rw [b,shallow,require,w.ty.right]
  simp only [total,ask,w.tm.right,w.tm.left,weightOne,a,RAlg]
  change _ + (0 - (0 - (_ + (0 - (selected r shallowBody (innerStep w u x) + _))))) = _
  rw [z,innerStep,require,w.ty.right]
  simp only [skip,Ty.liftAt,total,w.tm.left,w.tm.right,weightZero]
  omega

end F17.BinderPrices
