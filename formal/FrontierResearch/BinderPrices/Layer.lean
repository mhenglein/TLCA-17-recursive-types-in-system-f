import FrontierResearch.BinderPrices.Difference
import FrontierResearch.Stream.Case

/-! Each demanded layer adds a genuine joint price and
subtracts a pure type price. The child can be arbitrary. -/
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

theorem closedZero (w : Web) {t : Ty} {k} (o : t.ok k) {f : Prices w}
    (h : ∀ i, i < k → f i = atZeroRate _) :
    occurrences w t f = atZeroRate _ := by
  induction t generalizing k f with
  | var i => exact h i o
  | arr a b i j =>
    funext p
    rw [occurrences,i o.1 h,j o.2 h,
      show atZeroRate w.D = (fun _ => 0) from rfl,ChargedTests.labelZero];rfl
  | all t i =>
    have e : ∀ j, j < k+1 → front (atZeroRate _) f j = atZeroRate _ := by
      rintro (_|j) r
      · rfl
      exact h j (by omega)
    funext p
    rw [occurrences,i o e];rfl

theorem independent (w : Web) {t : Ty} (o : t.ok 0) (f : Prices w) :
    occurrences w t f = atZeroRate _ := closedZero w o (by intro i l;omega)

def together (w : Web) (k : w.L) (x y : w.D) : Profile w where
  val g := g.term y - g.term x - g.label k
  affine n f g := by simp only [mix,Int.mul_sub];omega

def bare (w : Web) (k : w.L) : Profile w where
  val g := -g.label k
  affine n f g := by simp only [mix,Int.mul_neg];omega

def dropFirst (w : Web) (u x p) :=
  require w (single u) (ask w (skip w p) (skip w (skip w x)))

def body (t : Ty) : Ty := .arr (RAlg t a) a

def inner (t : Ty) : Ty :=
  .arr (.arr a t) (.arr (.arr a (.var 1)) (.arr (P a) (.var 1)))

theorem reset {t : Ty} (o : t.ok 0) : T t = .all (body t) ∧ RAlg t a = .all (inner t) := by
  simp only [T,body,RAlg,Stream.liftClosed o]
  exact ⟨True.intro,rfl⟩

theorem rootValue (w : Web) {t : Ty} (o : t.ok 0) (k u x y p g) :
    amount w (body t) (source w k u x y p) g = (together w k x y).val g := by
  simp only [amount,body,(reset o).2,inner,source,nextNode,require,ask,skip,
    w.ty.right,w.ty.left,w.tm.right,w.tm.left,occurrences,weightOne,weightZero,
    independent w o]
  change g.term y - (g.term x - 0 - 0 - (0 - 0)) - g.label k = _
  simp [together]

theorem belowValue (w : Web) {t : Ty} (o : t.ok 0) (u x p g) :
    amount w (inner t) (dropFirst w u x p) g = (bare w u).val g := by
  simp only [amount,inner,dropFirst,require,ask,skip,w.ty.right,w.ty.left,w.tm.right,w.tm.left,
    occurrences,weightOne,weightZero,independent w o]
  change (0:Int) - 0 - 0 - (0 - 0) - g.label u = _
  simp [bare]

noncomputable def hit (r s : Profile w) : Int := by
  classical
  exact if ∀ g, r.val g = scale r * s.val g then 1 else 0

theorem chosenAt (r s : Profile w) (t p) (h : mass (w.ty.arg p) = 1)
    (e : ∀ g, amount w t p g = s.val g) :
    selected r t p = hit r s := by
  classical
  have j : matchesAt r t p ↔ ∀ g, r.val g = scale r * s.val g := by
    simp only [matchesAt,h,e,Int.one_mul]
    exact ⟨fun y g => (y g).symm,fun y g => (y g).symm⟩
  simp only [selected,hit,h,j]

theorem addLayer (r : Profile w) {t : Ty} (o : t.ok 0) (k u x y p) :
    count r (T t) (source w k u x y p) =
      hit r (together w k x y) - hit r (bare w u) + count r t p := by
  have j : mass (w.ty.arg (source w k u x y p)) = 1 := by
    rw [source,nextNode,require,w.ty.left,mass,weightOne]
  have f : mass (w.ty.arg (dropFirst w u x p)) = 1 := by
    rw [dropFirst,require,w.ty.left,mass,weightOne]
  rw [(reset o).1,count,total,chosenAt r _ _ _ j (rootValue w o _ _ _ _ _)]
  change _ + total w (selected r) (body t) (w.ty.result _) = _
  rw [body,(reset o).2]
  change _ + total w (selected r) _ (w.ty.result
    (require w (single k) (ask w (dropFirst w u x p) y))) = _
  rw [require,w.ty.right,total,ask,w.tm.left,w.tm.right,weightOne,total,
    chosenAt r _ _ _ f (belowValue w o _ _ _)]
  simp only [a,inner,dropFirst,require,ask,skip,w.ty.right,w.tm.left,w.tm.right,
    total,weightZero,weightOne]
  omega

end F17.BinderPrices
