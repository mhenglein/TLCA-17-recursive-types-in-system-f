import FrontierResearch.PartialSelection.Escape

/-! Below the result binder of V every universal is negative, so an empty-path observation cannot charge a negative total. -/
namespace F17.PartialSelection
open PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

open ChargedTests (Rates amount standard bill zeros)
open ExactResources (weight listRep sum)
def rates : Rates forest := ⟨fun i => if i = 1 then 1 else 0,fun _ => 0⟩

def nonnegative : Bool → Int → Prop
  | true, i => 0 ≤ i
  | false, i => i ≤ 0

theorem weightSign {B : Type} {b : Bool} {g : B → Int} (v : ∀ z, nonnegative b (g z))
    (l : Bag B) : nonnegative b (weight g l) := by
  obtain ⟨l,rfl⟩ := listRep l
  change nonnegative b (sum g l)
  induction l with
  | nil => cases b <;> exact Int.le_refl 0
  | cons a l h =>
    rw [sum]
    have q := v a
    cases b <;> simp only [nonnegative] at * <;> omega

def avoidsPositive : Bool → Ty → Prop
  | _, .var _ => True
  | b, .arr r t => avoidsPositive (!b) r ∧ avoidsPositive b t
  | b, .all t => b = false ∧ avoidsPositive false t

theorem signed {b} (h : avoidsPositive b t) (q : Node) :
    nonnegative b (amount rates t (standard forest t) q) := by
  induction t generalizing b q with
  | var i =>
    change nonnegative b 0
    cases b <;> exact Int.le_refl 0
  | arr r t g k =>
    have u := weightSign (g h.1) (forest.tm.arg q)
    have v := k h.2 (forest.tm.result q)
    unfold amount at *
    simp only [bill,standard]
    cases b <;> simp only [Bool.not_true,Bool.not_false,nonnegative] at * <;> omega
  | all t i =>
    obtain ⟨rfl,h⟩ := h
    have u := i h (forest.ty.result q)
    have v := weightSign (b := true) (g := rates.label)
      (fun j => by simp [nonnegative,rates];split <;> omega) (forest.ty.arg q)
    have a : front rates.term (zeros forest) = zeros forest := by
      funext j;cases j <;> rfl
    unfold amount at *
    simp only [bill,standard]
    change _ ≤ _
    simp only [nonnegative] at u v
    split
    · change bill _ _ _ (front rates.term (zeros forest)) _ ≤ _
      rw [a];exact u
    rw [a];omega

def alongResult : Ty → Prop
  | .var _ => True
  | .arr r t => avoidsPositive false r ∧ alongResult t
  | .all t => alongResult t

theorem nonneg {q} (v : alongResult t) (h : EmptyPath.emptyPath q)
    (u) (d : PairedTraces.Down q u) :
    0 ≤ amount rates t (standard forest t) u := by
  induction t generalizing u with
  | var _ => exact Int.le_refl 0
  | arr r t _ ih =>
    have k := weightSign (signed v.1) (forest.tm.arg u)
    have a := ih v.2 _ (.term d)
    unfold amount at *
    simp only [bill,standard]
    exact Int.sub_nonneg_of_le (Int.le_trans k a)
  | all t ih =>
    have a : front (fun _ => (0 : Int)) (zeros forest) = zeros forest := by
      funext j;cases j <;> rfl
    simp only [amount,bill,standard,if_pos (h _ d),a]
    exact ih v _ (.type d)

theorem onlyResult : alongResult carrier := by
  simp [alongResult,carrier,W,E,avoidsPositive,a,FiniteSpecialisation.Relative.b]

end F17.PartialSelection
