import FrontierResearch.TraceRelabeling.Collision

/-! The cost sets for one step and its two opposite
implications. No assumptions on order or cancellation. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}
open FiniteSpecialisation.Relative (T)
open ExactResources (fits fitsOne fitsEmpty init Policy)

open ChargedTests (Menu interp test weak)

variable (m : Menu w R)

def choice (m : Menu w R) (k : Bag w.L) (C : Value w.D R → Pred R) : Pred R :=
  fun r => ∀ L P, m.permits L P → ∀ i, supply L k i → C P (r+i)

def imp (a b : Pred R) : Pred R := fun r => ∀ i, a i → b (r+i)

def action (m : Menu w R) (k u : Bag w.L) (x y : w.D) (D : Pred R) : Pred R :=
  choice m k (fun P => imp (choice m u (fun _ => imp D (P x))) (P y))

theorem priceAt (t σ k p) : interp m (.all t) σ (require w k p) =
    choice m k (fun P => interp m t (front P σ) p) := by
  funext r
  simp only [interp,require,w.ty.left,w.ty.right,choice]

theorem priceAsk (a b σ p q) : interp m (.arr a b) σ (ask w p q) =
    imp (interp m a σ p) (interp m b σ q) := by
  funext r
  simp only [interp,ask,w.tm.left,w.tm.right,oneSupply,imp]

theorem priceSkip (a b σ p) : interp m (.arr a b) σ (skip w p) = interp m b σ p := by
  funext r
  simp [interp,skip,w.tm.left,w.tm.right]

theorem stepAt (k u x y t σ p) :
    interp m (T t) σ (nextNode w k u x y p) = action m k u x y (interp m t σ p) := by
  unfold T nextNode
  simp only [priceAt,priceAsk,RAlg,priceSkip,front,weak]
  rfl

theorem initialAt (i z Y σ) :
    interp m (T Y) σ (start w i z) = test m Jty (start w i z) := by
  unfold T Jty test start
  simp only [priceAt,priceSkip]
  rfl

def extendsBy (d : R) (a b : Pred R) := ∀ r, a r → b (d+r)

theorem reversed {a b : Pred R} {d} (h : extendsBy d a b) (z : Pred R) :
    extendsBy d (imp b z) (imp a z) := by
  intro r v i u
  rw [comm d,assoc]
  exact v _ (h _ u)

theorem moved {a b : Value w.D R → Pred R} {d} (h : ∀ P, extendsBy d (a P) (b P)) (k) :
    extendsBy d (choice m k a) (choice m k b) := by
  intro r z L P v i e
  rw [assoc]
  exact h P _ (z L P v i e)

theorem positive {a b : Pred R} {d} (h : extendsBy d a b) (k u x y) :
    extendsBy d (action m k u x y a) (action m k u x y b) :=
  moved m (fun P => reversed (moved m (fun _ => reversed h (P x)) _) (P y)) _

end F17.TraceRelabeling
