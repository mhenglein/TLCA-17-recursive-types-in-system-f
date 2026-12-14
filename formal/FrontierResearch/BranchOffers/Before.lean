import FrontierResearch.BranchOffers.Offers

/-! A single predecessor below all the separate stars. An arbitrary type argument must have the indicated view on every branch. -/
namespace F17.BranchOffers
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)
variable {p q : Pair} {R : Type} [Cost R]

abbrev EnvV := Nat → View
def high (p : Pair) (σ : EnvV) : ChoiceUnions.Assignment forest := fun n => (σ n).high p
def upper (p : Pair) (t : Ty) (σ : EnvV) := interp (star p) t (high p σ)
def early (m : Nat) : Ty → EnvV → Set
  | .var i, σ => (σ i).now
  | .arr t u, σ => fun z => (∀ p, upper p (.arr t u) σ none z) ∧
      (fits (early m t σ) (forest.tm.arg z) → early m u σ (forest.tm.result z))
  | .all t, σ => fun z => (∀ p, upper p (.all t) σ none z) ∧
      ∀ L V, permit m L V → fits L (forest.ty.arg z) → early m t (front V σ) (forest.ty.result z)

def see (m : Nat) (t : Ty) (σ : EnvV) : View := ⟨early m t σ,fun p => upper p t σ⟩
def emptyV : EnvV := fun _ => select emptyR
def sees (m : Nat) (t : Ty) := early m t emptyV

theorem atStar {σ : EnvV} (o : ∀ n, Live (σ n)) (m t) : Live (see m t σ) := by
  refine ⟨fun p => later (star p) t (σ := high p σ) (fun n => (o n).1 p),?_⟩
  cases t with
  | var i => exact (o i).2
  | arr a b => exact fun p _ h => h.1 p
  | all a => exact fun p _ h => h.1 p

theorem highAdd (p) (σ : EnvV) (V k) :
    high p (add k V σ) = add k (V.high p) (high p σ) := by
  funext i
  simp only [add,high]
  split
  · rfl
  split <;> rfl

theorem upperWeak (p t k V σ) : upper p (Ty.liftAt k t) (add k V σ) = upper p t σ := by
  rw [upper,upper,highAdd,ChoiceUnions.weak]

theorem weak (m t k V σ) : early m (Ty.liftAt k t) (add k V σ) = early m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,early,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g =>
    have h (p) := upperWeak p (.arr a b) k V σ
    simp only [Ty.liftAt] at h
    simp only [Ty.liftAt,early,f,g,h]
  | all b h =>
    have u (p) := upperWeak p (.all b) k V σ
    simp only [Ty.liftAt] at u
    simp only [Ty.liftAt,early,u,← next,h]

theorem under (m t k V σ) : see m (Ty.liftAt k t) (add k V σ) = see m t σ := by
  simp only [see,weak,upperWeak]

theorem upperSub (p m t k u σ) :
    upper p (Ty.put k u t) σ = upper p t (add k (see m u σ) σ) := by
  rw [upper,upper,highAdd,ChoiceUnions.substTy]
  rfl

theorem substTy (m t k u σ) :
    early m (Ty.put k u t) σ = early m t (add k (see m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,early,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,early,add,h,see]
    simp [Ty.put,early,add,h,e]
  | arr a b f g =>
    have h (p) := upperSub p m (.arr a b) k u σ
    simp only [Ty.put] at h
    simp only [Ty.put,early,f,g,h]
  | all b h =>
    have v (p) := upperSub p m (.all b) k u σ
    simp only [Ty.put] at v
    simp only [Ty.put,early,h,v,front,under,← next]

end F17.BranchOffers
