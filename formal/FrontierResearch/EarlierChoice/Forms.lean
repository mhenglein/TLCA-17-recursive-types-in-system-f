import FrontierResearch.EarlierChoice.Typing

/-! Arrow and universal tests in the two parts of a view. At the star, all initial answers of a new variable are forgotten. -/
namespace F17.EarlierChoice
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
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

def start (X : Mark) : View := ⟨nothing _,X⟩
def implies (X Y : View) : View :=
  ⟨fun z => arr forest X.thenAt Y.thenAt none z ∧
    (fits X.now (forest.tm.arg z) → Y.now (forest.tm.result z)),
    arr forest X.thenAt Y.thenAt⟩
def allV (p : Pair) (f : View → View) : View :=
  let h := ChoiceUnions.allT (policy p) (fun X => (f (start X)).thenAt)
  ⟨fun z => h none z ∧
    ∀ L V, permit L V → fits L (forest.ty.arg z) → (f V).now (forest.ty.result z),h⟩

theorem atom (p σ i) : see p (.var i) σ = σ i := rfl
theorem arrow (p σ t u) : see p (.arr t u) σ = implies (see p t σ) (see p u σ) := by
  rw [see,early]
  rfl

theorem poly (p σ t) : see p (.all t) σ = allV p (fun X => see p t (front X σ)) := by
  have e : old p (.all t) σ =
      ChoiceUnions.allT (policy p) (fun X => old p t (front (start X) σ)) := by
    simp only [old,front,highAdd,start,ChoiceUnions.interp]
    rfl
  rw [see,early,e]
  rfl

def payload (p : Pair) (X : View) := allV p (fun Z => implies Z X)
def handle (p : Pair) (U A : View) :=
  allV p (fun X => implies (implies X U) (implies (implies X A) (implies (payload p X) A)))
def layer (p : Pair) (U : View) := allV p (fun A => implies (handle p U A) A)
def blockV (p : Pair) (S A : View) :=
  allV p (fun X => implies (implies X S) (implies (layer p X) A))
def fold (p : Pair) (A : View) := blockV p A A
def mend (p : Pair) := allV p (fun A => implies (fold p A) A)
def church (p : Pair) := allV p (fun A => implies (implies (layer p A) A) A)

theorem atH (p t σ) : see p (T t) σ = layer p (see p t σ) := by
  unfold T RAlg P a
  simp only [poly,arrow,front,under,atom]
  rfl

theorem atM (p σ) : see p M σ = mend p := by
  change see p (.all (.arr (.all (.arr (.arr a (.var 1)) (.arr (T a) (.var 1)))) a)) σ = _
  simp only [poly,arrow,atH,a,atom,head,tail]
  rfl

theorem atJ (p σ) : see p Jty σ = church p := by
  unfold Jty
  simp only [poly,arrow,atH,TraceRelabeling.Y,atom,head]
  rfl

theorem layerHigh (p X) : (layer p X).thenAt = ChoiceUnions.layer (policy p) X.thenAt := rfl

theorem isOld (p t) : (see p t emptyV).thenAt = ChoiceUnions.test (policy p) t := rfl

theorem closed (p : Pair) {t : Ty} (o : t.ok 0) (σ : EnvV) :
    see p t σ = see p t emptyV := by
  suffices ∀ k t, Ty.ok k t → ∀ σ τ : EnvV, (∀ i, i < k → σ i = τ i) →
      see p t σ = see p t τ from this _ t o σ emptyV (by simp)
  intro k t h
  induction t generalizing k with
  | var i => exact fun _ _ e => e i h
  | arr a b f g =>
    intro σ τ e
    rw [arrow,arrow,f _ h.1 _ _ e,g _ h.2 _ _ e]
  | all b f =>
    intro σ τ e
    rw [poly,poly]
    congr 1
    funext X
    apply f _ h
    rintro (_|j) z
    · rfl
    exact e j (by omega)

end F17.EarlierChoice
