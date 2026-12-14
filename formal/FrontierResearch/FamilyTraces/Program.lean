import FrontierResearch.FamilyTraces.Parity

/-! The involution acts by precomposition with a bit flip at the specified level. An out-of-range index acts identically. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open Path
def exch (i : Nat) : Nat → Tm
  | 0 => same (U 0)
  | n+1 => turn (U n) (exch i n) (decide (i = n))

theorem involution (n i) : Embeds 0 (U n) (U n) (exch i n) (exch i n) := by
  induction n with
  | zero => exact sameIso (uo 0)
  | succ n ih => exact iso ih _

theorem applyExch (W : Web) (z) (i n) (f : Path n → Bool) :
    sends W (exch i n) (bits W z n f) (bits W z n fun p => f (turnBit i p)) := by
  induction n with
  | zero =>
    simp only [exch,bits,turnBit]
    exact sendsSame _ _ _
  | succ n ih =>
    have k := sendsTurn (ih (fun p => f (bit false p))) (ih (fun p => f (bit true p)))
      (U n) (bad W z) (decide (i = n))
    by_cases e : i = n <;> simpa only [exch,bits,turnBit,e,decide_true,decide_false,
      Bool.false_eq_true,if_true,if_false,Bool.not_true,Bool.not_false] using k

def exampleAt (W : Web) (z : W.D) (n) (i : Fin (n+1)) (b) := bits W z n (row b n i)

theorem actual (W : Web) (z) (n) (i j : Fin (n+1)) (e : i ≠ j) :
    let f := exch (if i.val = 0 then n else i.val-1) n
    trace W f f (exampleAt W z n j false) (exampleAt W z n j true) := by
  let u := if i.val = 0 then n else i.val-1
  have a := applyExch W z u n (row false n j)
  have b := applyExch W z u n (row true n j)
  have l (p : Path n) : row false n j (turnBit u p) = row true n j p := matchRow e p
  have r (p : Path n) : row true n j (turnBit u p) = row false n j p :=
    (l _).symm.trans (congrArg _ (twiceBit _ _))
  simp only [l] at a
  simp only [r] at b
  exact exactTrace a b

end F17.FamilyTraces
