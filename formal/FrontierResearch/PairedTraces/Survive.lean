import FrontierResearch.PairedTraces.Compare

/-! Keep all the earlier unary tests and every comparison
between instances at once, also after separate web maps. -/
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

open TraceRelabeling (agrees imageOne imageNil mapEnd mapNode imageAdd flat)
open AddressPrices (readSource askAt skipAt roll two skipZero diagram earlier)

theorem rawEq (b : AddressPrices.Reading w R) (k u x y p) :
    b.obs (AddressPrices.source w k u x y p) =
      b.obs (fields w (single k) (single u) x y p) := by
  change b.obs _ = b.obs (endAt w (single (ask w p (delayed w p)) +
    single (ask w (AddressPrices.source w k u x y (delayed w p)) (immediate w y))) (immediate w y))
  rw [readSource, endAt,b.typeEq,skipZero,b.termEq,AddressPrices.two,askAt,askAt,readSource]
  simp only [delayed,immediate,askAt,skipAt,roll]
  exact earlier _ _ _ _ _

theorem survivesFields (k u i : Nat) (x y z : Node) :
    let p := start forest (single i) z
    AddressPrices.survives (AddressPrices.source forest k u x y p)
      (fields forest (single k) (single u) x y p) := by
  intro p v m
  exact ⟨TraceRelabeling.after m _ _ _ _ _ _ (apart m _ _),
    fun _ _ b => rawEq (AddressPrices.back m b) _ _ _ _ _⟩

theorem mapFields (m : Link w v) (k u x y p) :
    m.term (fields w k u x y p) =
      fields v (flat m.label k) (flat m.label u) (m.term x) (m.term y) (m.term p) := by
  rw [fields,fields,mapEnd,imageAdd,imageOne,imageOne]
  simp only [ask,delayed,immediate,skip,m.arrow,mapNode,imageOne,imageNil]

theorem bothLinks {r s : Web} (m : Link w r) (n : Link v s) (b : Reading r s)
    (k u x y p l t i j q) :
    b.term (m.term (nextNode w k u x y p)) (n.term (nextNode v l t i j q)) ↔
    b.term (m.term (fields w k u x y p)) (n.term (fields v l t i j q)) := by
  rw [mapNode,mapNode,mapFields,mapFields]
  exact matchesFields b _ _ _ _ _ _ _ _ _ _

end F17.PairedTraces
