import FrontierResearch.PairedTraces.Block

/-! The earlier address is arbitrary. Neither the programs nor
the input below the new layer need satisfy any typing premise. -/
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

open AddressPrices (source target stored survives)

theorem anyAddress (k u i : Nat) (hu : u ≠ k) (hi : i ≠ k)
    (x p z a last : Node) (y j : Nat) (e d : Tm) :
    ¬ trace forest e d (source forest k u x (leaf y) p)
       (endAt forest (single (ask forest (start forest (single i) z) a) +
         single (ask forest (source forest k u x (leaf y) a) (leaf j))) last) := by
  let t := ask forest (require forest (single u)
    (ask forest (skip forest a) (skip forest (skip forest x)))) (leaf y)
  exact noLeaf k (i := k) (j := i) (z := t) (t := skip forest z) (b := a)
    hu x y j (two _ _ _) (Or.inr hi)

theorem repairs (k u i x y z : Nat) (h : u ≠ k) (j : i ≠ k) (e d : Tm) :
    let p := start forest (single i) (leaf z)
    let q := require forest (single u) (leaf x)
    let s := source forest k u (leaf x) (leaf y) p
    let t := target forest k u (leaf x) (leaf y) p
    survives s (t (stored forest p)) ∧ survives s (t (stored forest q)) ∧
      ∀ a, ¬ trace forest e d s (t a) := by
  intro p q s t
  exact ⟨AddressPrices.old _ _ _ _ _ _,AddressPrices.recent _ _ _ _ _ _,
    fun _ => anyAddress k u i h j (leaf x) p (leaf z) _ _ y y e d⟩

def carries (w : Web) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ (∀ p, trace w e d p (f p)) ∧
    ∀ (v : Web) (b : Reading w v) x y, trace v e d x y →
      ∀ p, b.term p x ↔ b.term (f p) y

theorem every (w : Web) {s t e d} (h : Embeds 0 s t e d) : carries w e d := by
  obtain ⟨f,k,v⟩ := ExactResources.embedding w h
  exact ⟨f,k,fun p => (v p).1,fun _ b _ _ u p => compare b (v p).1 u⟩

open FiniteSpecialisation.Relative in
theorem full (w : Web) {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    carries w e (CarrierAmplification.Full.decode t r) :=
  every w (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    carries w Joint.make Joint.decode ∧ carries w Binary.make Binary.decode :=
  ⟨every w ErasedArguments.joint,every w Binary.reader⟩

end F17.PairedTraces
