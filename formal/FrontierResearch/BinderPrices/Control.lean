import FrontierResearch.BinderPrices.Three

/-! The count allows all the earlier two-request diagrams
at the initial token. -/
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


theorem ignored (r : Profile w) (t p) (k : w.ty.arg p = 0) :
    selected r t p = 0 := by
  classical
  simp [selected,k,mass]

theorem twoInputs (r : Profile w) (p q x y z) :
    count r Jty (endAt w (single (ask w p x) + single (ask w q y)) z) =
      count r (T Y) p + count r (T Y) q := by
  unfold count Jty
  rw [total,ignored _ _ _ (by rw [endAt,w.ty.left])]
  simp only [endAt,w.ty.right,total,w.tm.left,w.tm.right,weightSum,weightOne,ask]
  change 0 + (0 - ((0 - _) + (0 - _))) = _
  omega

theorem initialEither (r : Profile w) (i z) :
    count r (T Y) (start w (single i) z) = count r Jty (start w (single i) z) := by
  let p := start w (single i) z
  have h (g : Rates w) : amount w layerBody p g = amount w outer p g := by
    simp only [amount,layerBody,outer,p,start,require,skip,occurrences,w.ty.right,w.tm.left,
      w.tm.right,weightZero]
    rfl
  have o : matchesAt r layerBody p ↔ matchesAt r outer p := by simp only [matchesAt,h]
  have m : selected r layerBody p = selected r outer p := by
    classical
    simp only [selected,o]
  change total w (selected r) (.all layerBody) p = total w (selected r) (.all outer) p
  rw [total,total,m]
  simp only [layerBody,outer,p,start,require,skip,total,w.ty.right,w.tm.left,w.tm.right,weightZero]
  rfl

theorem atVariable (r : Profile w) (k u x y p) :
    count r (T Y) (source w k u x y p) =
      hit r (together w k x y) - hit r (bare w u) := by
  have j : mass (w.ty.arg (source w k u x y p)) = 1 := by
    rw [source,nextNode,require,w.ty.left,mass,weightOne]
  have f : mass (w.ty.arg (dropFirst w u x p)) = 1 := by
    rw [dropFirst,require,w.ty.left,mass,weightOne]
  have v (g) : amount w layerBody (source w k u x y p) g =
      (together w k x y).val g := by
    simp only [amount,layerBody,RAlg,Y,a,Ty.liftAt,source,nextNode,require,ask,skip,
      w.ty.right,w.ty.left,w.tm.right,w.tm.left,occurrences,weightOne,weightZero]
    change g.term y - (g.term x - 0 - 0 - (0 - 0)) - g.label k = _
    simp [together]
  have o (g) : amount w shallowBody (dropFirst w u x p) g = (bare w u).val g := by
    simp only [amount,shallowBody,dropFirst,require,ask,skip,occurrences,
      w.ty.right,w.ty.left,w.tm.right,w.tm.left,weightOne,weightZero]
    change (0 : Int) - 0 - 0 - (0 - 0) - g.label u = _
    simp [bare]
  change total w (selected r) (.all layerBody) _ = _
  rw [total,chosenAt r _ _ _ j v]
  change _ + total w (selected r) (.arr (.all shallowBody) (.var 0)) (w.ty.result
    (require w (single k) (ask w (dropFirst w u x p) y))) = _
  rw [require,w.ty.right,total,ask,w.tm.left,w.tm.right,weightOne,total,total,
    chosenAt r _ _ _ f o]
  simp only [shallowBody,dropFirst,require,ask,skip,w.ty.right,w.tm.left,w.tm.right,
    total,weightZero,weightOne]
  omega

theorem initialFields (r : Profile w) (k u x y i z a b) :
    count r (T Jty) (source w k u x y (start w (single i) z)) =
    count r Jty (TraceRelabeling.output w (single k) (single u) x y (single i) z a b) := by
  rw [addLayer r jOK,TraceRelabeling.output,twoInputs,initialEither]
  rw [← show source w k u x y a = nextNode w (single k) (single u) x y a from rfl,atVariable]
  omega

end F17.BinderPrices
