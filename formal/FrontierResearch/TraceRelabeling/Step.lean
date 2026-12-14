import FrontierResearch.TraceRelabeling.Forest

/-! Use a separate label for every observation. The current test
can fail independently of the child by hiding its handler tag. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}
open FiniteSpecialisation.Relative (T)
open ExactResources (fits fitsOne fitsEmpty init Policy)


def Y := Ty.var 0
def Jty := Ty.all (.arr (.arr (T Y) Y) Y)

def skip (w : Web) (p) := w.tm.code 0 p
def ask (w : Web) (p q) := w.tm.code (single p) q
def require (w : Web) (k : Bag w.L) (p) := w.ty.code k p

def start (w : Web) (k z) := require w k (skip w z)
def nextNode (w : Web) (k u x y p) :=
  require w k (ask w (require w u (ask w (skip w p) (skip w (skip w x)))) y)

def endAt (w : Web) (l : Bag w.D) (y) := w.ty.code 0 (w.tm.code l y)

theorem mapStart (m : Link w v) (k z) :
    m.term (start w k z) = start v (flat m.label k) (m.term z) := by
  simp only [start,require,skip,m.poly,m.arrow,imageNil]

theorem mapNode (m : Link w v) (k u x y p) :
    m.term (nextNode w k u x y p) = nextNode v (flat m.label k) (flat m.label u) (m.term x) (m.term y) (m.term p) := by
  simp only [nextNode,require,ask,skip,m.poly,m.arrow,imageNil,imageOne]

theorem mapEnd (m : Link w v) (l y) :
    m.term (endAt w l y) = endAt v (image m.term l) (m.term y) := by
  rw [endAt,m.poly,flatNil,m.arrow];rfl

def atOnly (w : Web) (k : w.L) : Policy w where
  permits L P := (L = nothing _) ∨ (L = (fun i => i = k) ∧ P = nothing _)
  all _ := Or.inl rfl

theorem hidden {i k : w.L} (a : i ≠ k) (t σ z) :
    ExactResources.interp (atOnly w k) (.all t) σ (require w (single i) z) := by
  intro L P u g
  rw [require,w.ty.left,fitsOne] at g
  rcases u with rfl|⟨rfl,_⟩
  · exact False.elim g
  exact False.elim (a g)

theorem failure {k u : w.L} (b : u ≠ k) (t σ x y p) :
    ¬ ExactResources.interp (atOnly w k) (T t) σ (nextNode w (single k) (single u) x y p) := by
  intro r
  have q := r (fun i => i = k) (nothing _) (.inr ⟨rfl,rfl⟩)
    (by rw [nextNode,require,w.ty.left,fitsOne])
  rw [nextNode,require,w.ty.right,ExactResources.interp] at q
  simp only [ask,w.tm.left,w.tm.right,fitsOne] at q
  exact q (hidden b _ _ _)

end F17.TraceRelabeling
