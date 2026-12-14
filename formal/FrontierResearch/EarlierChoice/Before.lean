import FrontierResearch.ChildRequests.Result
import FrontierResearch.ChoiceUnions.Results

/-! A predecessor of the C124 star. Type choices at the predecessor must still be available on the star. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

abbrev Set := Pred Node
structure View where
  now : Set
  thenAt : Mark

def Live (V : View) := persistent V.thenAt ∧ ∀ z, V.now z → V.thenAt none z
def laterOnly : View := ⟨nothing _,fun _ _ => True⟩
def always : View := ⟨fun _ => True,fun _ _ => True⟩

def permit (L : Pred Nat) (V : View) :=
  (L = nothing _ ∧ Live V) ∨ (L = label 1 ∧ V = laterOnly) ∨ (L = label 2 ∧ V = always)

theorem permitLive {L V} (v : permit L V) : Live V := by
  rcases v with h|⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.2
  all_goals exact ⟨fun _ _ _ => trivial,fun _ _ => trivial⟩

theorem remains {L V} (p : Pair) (v : permit L V) :
    (policy p).permits L V.thenAt := by
  have h : persistent V.thenAt := (permitLive v).1
  rcases v with ⟨rfl,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (policy p).all _ h
  · exact ⟨h,.inr ⟨1,rfl,.inl trivial⟩⟩
  exact ⟨h,.inr ⟨2,rfl,.inl trivial⟩⟩

abbrev EnvV := Nat → View
def high (σ : EnvV) : ChoiceUnions.Assignment forest := fun n => (σ n).thenAt
def old (p : Pair) (t : Ty) (σ : EnvV) := ChoiceUnions.interp (policy p) t (high σ)
def early (p : Pair) : Ty → EnvV → Set
  | .var i, σ => (σ i).now
  | .arr t u, σ => fun z => old p (.arr t u) σ none z ∧
      (fits (early p t σ) (forest.tm.arg z) → early p u σ (forest.tm.result z))
  | .all t, σ => fun z => old p (.all t) σ none z ∧
      ∀ L V, permit L V → fits L (forest.ty.arg z) → early p t (front V σ) (forest.ty.result z)

def see (p : Pair) (t : Ty) (σ : EnvV) : View := ⟨early p t σ,old p t σ⟩
def emptyV : EnvV := fun _ => ⟨nothing _,fun _ _ => False⟩
def sees (p : Pair) (t : Ty) := early p t emptyV

theorem atStar {σ : EnvV} (o : ∀ n, Live (σ n)) (p : Pair) (t) : Live (see p t σ) := by
  refine ⟨later (policy p) t (σ := high σ) (fun n => (o n).1),?_⟩
  cases t with
  | var i => exact (o i).2
  | arr a b => exact fun _ h => h.1
  | all a => exact fun _ h => h.1

theorem highAdd (σ : EnvV) (V k) :
    high (add k V σ) = add k V.thenAt (high σ) := by
  funext i
  simp only [add,high]
  split <;> first | rfl | (split <;> rfl)

theorem oldWeak (p t k V σ) : old p (Ty.liftAt k t) (add k V σ) = old p t σ := by
  rw [old,old,highAdd,ChoiceUnions.weak]

theorem weak (p t k V σ) : early p (Ty.liftAt k t) (add k V σ) = early p t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,early,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g =>
    have h := oldWeak p (.arr a b) k V σ
    simp only [Ty.liftAt] at h
    simp only [Ty.liftAt,early,f,g,h]
  | all b h =>
    have u := oldWeak p (.all b) k V σ
    simp only [Ty.liftAt] at u
    simp only [Ty.liftAt,early,u,← next,h]

theorem under (p t k V σ) : see p (Ty.liftAt k t) (add k V σ) = see p t σ := by
  rw [see,see,weak,oldWeak]

theorem oldSub (p t k u σ) :
    old p (Ty.put k u t) σ = old p t (add k (see p u σ) σ) := by
  rw [old,old,highAdd,ChoiceUnions.substTy]
  rfl

theorem substTy (p t k u σ) :
    early p (Ty.put k u t) σ = early p t (add k (see p u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,early,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,early,add,see]
    simp [Ty.put,early,add,h,e]
  | arr a b f g =>
    have h := oldSub p (.arr a b) k u σ
    simp only [Ty.put] at h
    simp only [Ty.put,early,f,g,h]
  | all b h =>
    have m := oldSub p (.all b) k u σ
    simp only [Ty.put] at m
    simp only [Ty.put,early,h,m,front,under,← next]

end F17.EarlierChoice
