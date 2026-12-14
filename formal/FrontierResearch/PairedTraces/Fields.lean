import FrontierResearch.PairedTraces.Result

/-! Distinguish two channels by the position of an identity
demand. Each channel on its own preserves every relation. -/
namespace F17.PairedTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w v : Web}
open MarkedObservations (member fitsMembers wants)
open ExactResources (fits fitsOne fitsEmpty fitsAt provides provided present offer presented offerSupport
  supports presentSupports supplyOf)

open TraceRelabeling (tm ty tmSlot tySlot size bottom require)

open AddressPrices (source)

def delayed (w : Web) (p) := ask w (skip w (ask w p p)) p

def immediate (w : Web) (p) := ask w (ask w p (skip w p)) p

theorem apart (m : Link w v) (t y) : m.term (delayed w t) ≠ m.term (immediate w y) := by
  intro e
  simp only [delayed,immediate,ask,skip,m.arrow,TraceRelabeling.imageOne,
    TraceRelabeling.imageNil] at e
  have z := congrArg v.tm.arg e
  rw [v.tm.left,v.tm.left] at z
  have l := (atOne _ _).mp (Eq.mp (congrArg (member _) z) ((atOne _ _).mpr rfl))
  have r := congrArg v.tm.arg l
  rw [v.tm.left,v.tm.left] at r
  exact ExactResources.singleNe _ r.symm

variable (b : Reading w v)

theorem askEq (p q x y) :
    b.term (ask w p q) (ask v x y) ↔ (b.term p x → b.term q y) := by
  rw [ask,ask,b.arrow,onSingles]

theorem skipEq (p q) : b.term (skip w p) (skip v q) ↔ b.term p q := by
  rw [skip,skip,b.arrow]
  exact ⟨fun a => a (nilLeft _ _),fun a _ => a⟩

theorem earlierEq (p q) : b.term (delayed w p) (delayed v q) ↔ b.term p q := by
  rw [delayed,delayed,askEq,skipEq,askEq]
  exact ⟨fun a => a id,fun a _ => a⟩

theorem laterEq (p q) : b.term (immediate w p) (immediate v q) ↔ b.term p q := by
  rw [immediate,immediate,askEq,askEq,skipEq]
  exact ⟨fun a => a id,fun a _ => a⟩

theorem leftCross (y) (p) : b.term (delayed w p) (immediate v y) := by
  rw [delayed,immediate,askEq,skip,ask,ask,b.arrow]
  intro g
  have r := g (nilLeft _ _)
  rw [skip,b.arrow] at r
  exact r (nilRight _ _)

theorem rightCross (y) (p) : b.term (immediate w y) (delayed v p) := by
  rw [immediate,delayed,askEq,skip,skip,ask,ask,b.arrow]
  intro g
  have r := g (nilRight _ _)
  rw [b.arrow] at r
  exact r (nilLeft _ _)

end F17.PairedTraces
