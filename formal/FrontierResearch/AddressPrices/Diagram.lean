import FrontierResearch.AddressPrices.Lift

/-! Unroll the two arbitrary trees below their typed leaves.
Only the two new type demands are assigned cost zero. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

open TraceRelabeling (require endAt)

def unitPrice (R : Type) [Cost R] : Pred R := fun r => r = 0

theorem cheap (c : Pred R) : imp (unitPrice R) c = c := by
  funext r
  simp [imp,unitPrice]

variable (b : Reading w R)
theorem one (x : Value A R) (a : A) : supply x (single a) = x a :=
  funext fun _ => propext (oneSupply _ _ _)

theorem two (x : Value A R) (a c : A) :
    supply x (single a + single c) = addSet (x a) (x c) := by
  funext r
  rw [addSupply,one,one]
  rfl

theorem askAt (p q) : b.obs (ask w p q) = imp (b.obs p) (b.obs q) := by
  rw [ask,b.termEq,one]

theorem skipAt (p) : b.obs (skip w p) = b.obs p := by
  rw [skip,b.termEq,skipZero]

theorem labelAt {k} (g : b.tag k = unitPrice R) (p) :
    b.obs (require w (single k) p) = b.obs p := by
  rw [require,b.typeEq,one,g,cheap]

def source (w : Web) (k u : w.L) (x y p) := nextNode w (single k) (single u) x y p
def target (w : Web) (k u : w.L) (x y p a) :=
  endAt w (single (ask w p a) + single (ask w (source w k u x y a) y)) y

theorem leftAt {k u} (g : b.tag k = unitPrice R) (h : b.tag u = unitPrice R) (x y p) :
    b.obs (source w k u x y p) = step (b.obs x) (b.obs y) (b.obs p) := by
  rw [source,nextNode,labelAt _ g,askAt,labelAt _ h,askAt,skipAt,skipAt,skipAt]
  rfl

theorem rightAt {k u} (g : b.tag k = unitPrice R) (h : b.tag u = unitPrice R) (x y p a) :
    b.obs (target w k u x y p a) = relay (b.obs x) (b.obs y) (b.obs p) (b.obs a) := by
  rw [target,endAt,b.typeEq,skipZero,b.termEq,two,askAt,askAt,leftAt _ g h]
  rfl

theorem actual {e d k u x y p a} (g : b.tag k = unitPrice R) (h : b.tag u = unitPrice R)
    (v : trace w e d (source w k u x y p) (target w k u x y p a)) :
    step (b.obs x) (b.obs y) (b.obs p) = relay (b.obs x) (b.obs y) (b.obs p) (b.obs a) := by
  have l := bothWays b v
  rw [leftAt _ g h,rightAt _ g h] at l
  exact l

end F17.AddressPrices
