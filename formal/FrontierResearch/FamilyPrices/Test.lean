import FrontierResearch.FamilyTraces.Result

/-! Only one coordinate is priced. Every occurrence of a paid argument has to use the same price against the whole grid. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]

abbrev Rate (V : Web) (w : ι → Web) (R : Type) := V.D → Terms w → R → Prop

structure Menu (V : Web) (w : ι → Web) (R : Type) where
  permits : Value V.L R → Labels w → Rate V w R → Prop
  all : ∀ P, permits (noneV V.L R) (fun i => nothing (w i).L) P

def across (P : Rate V w R) (l : ∀ i, Bag (w i).D) : Value V.D R :=
  fun a c => grid (fun x => P a x c) l

omit [Cost R] in
theorem acrossOne (P : Rate V w R) (x : Terms w) (a c) :
    across P (fun i => single (x i)) a c ↔ P a x c := atSingles _ _

def test (m : Menu V w R) : Ty → (Nat → Rate V w R) → Rate V w R
  | .var i, σ => σ i
  | .arr a b, σ => fun p q r =>
      ∀ u, supply (across (test m a σ) (fun i => (w i).tm.arg (q i))) (V.tm.arg p) u →
        test m b σ (V.tm.result p) (fun i => (w i).tm.result (q i)) (r+u)
  | .all b, σ => fun p q r => ∀ L K P, m.permits L K P →
      (∀ i, fits (K i) ((w i).ty.arg (q i))) → ∀ u, supply L (V.ty.arg p) u →
      test m b (front P σ) (V.ty.result p) (fun i => (w i).ty.result (q i)) (r+u)

theorem weak (m : Menu V w R) (t k P σ) :
    test m (Ty.liftAt k t) (add k P σ) = test m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,test,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,test,f,g]
  | all b h => simp only [Ty.liftAt,test,← next,h]

theorem substTy (m : Menu V w R) (t k u σ) :
    test m (Ty.put k u t) σ = test m t (add k (test m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,test,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,test,add]
    simp [Ty.put,test,add,h,e]
  | arr a b f g => simp only [Ty.put,test,f,g]
  | all b h => simp only [Ty.put,test,h,front,weak,← next]

end F17.FamilyPrices
