import FrontierResearch.BranchOffers.Typing

/-! Interpret the H layer, the iterator step and the package. A view's star part only uses the assignment at that star. -/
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

def start (X : Mark) : View := ⟨nothing _,fun _ => X⟩

def implies (U V : View) : View :=
  ⟨fun z => (∀ p, arr forest (U.high p) (V.high p) none z) ∧
    (fits U.now (forest.tm.arg z) → V.now (forest.tm.result z)),
    fun p => arr forest (U.high p) (V.high p)⟩

def allV (m : Nat) (f : View → View) : View :=
  let h := fun p => allT (star p) (fun X => (f (start X)).high p)
  ⟨fun z => (∀ p, h p none z) ∧
    ∀ L V, permit m L V → fits L (forest.ty.arg z) → (f V).now (forest.ty.result z),h⟩

theorem atom (m σ i) : see m (.var i) σ = σ i := rfl
theorem arrow (m σ t u) : see m (.arr t u) σ = implies (see m t σ) (see m u σ) := rfl

theorem poly (m σ t) : see m (.all t) σ = allV m (fun X => see m t (front X σ)) := by
  have e (p) : upper p (.all t) σ =
      allT (star p) (fun X => upper p t (front (start X) σ)) := by
    simp only [upper,front,highAdd,start,interp]
    rfl
  simp only [see,early,allV,e]

def payload (m) (X : View) := allV m (fun Z => implies Z X)
def handle (m) (U A : View) :=
  allV m (fun X => implies (implies X U) (implies (implies X A) (implies (payload m X) A)))
def layer (m) (U : View) := allV m (fun A => implies (handle m U A) A)
def field (m) (U Y : View) :=
  allV m (fun X => implies (implies X U) (implies (layer m X) Y))
def fold (m) (U : View) := field m U U
def pack (m) (U : View) := allV m (fun Y => implies (field m U Y) Y)
def mend (m) := allV m (fun Y => implies (fold m Y) Y)
def value (m) (s : Ty) := see m s emptyV

theorem atH (m t σ) : see m (T t) σ = layer m (see m t σ) := by
  unfold T RAlg P a
  simp only [poly,arrow,front,under,atom,head]
  rfl

theorem atIter (m σ) : see m M σ = mend m := by
  change see m (.all (.arr (.all (.arr (.arr a (.var 1)) (.arr (T a) (.var 1)))) a)) σ = _
  simp only [poly,arrow,atH,a,atom,head,tail]
  rfl

theorem frozen (m) {t : Ty} (o : t.ok 0) (σ : EnvV) :
    see m t σ = value m t := by
  suffices ∀ k t, Ty.ok k t → ∀ σ τ : EnvV, (∀ i, i < k → σ i = τ i) →
      see m t σ = see m t τ from this _ t o σ emptyV (by simp)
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

open EarlierChoice (box)

theorem atBox (m) {t : Ty} (o : t.ok 0) : value m (box t) = pack m (value m t) := by
  unfold value box EarlierChoice.block FiniteSpecialisation.Relative.b
  simp only [poly,arrow,atH,a,atom,head,tail,frozen m o]
  rfl

theorem valueHigh (m s p) : (value m s).high p = test (star p) s := rfl
theorem fieldHigh (m U Y p) : (field m U Y).high p = block p (U.high p) (Y.high p) := rfl
theorem layerHigh (m U p) : (layer m U).high p = ChoiceUnions.layer (star p) (U.high p) := rfl

end F17.BranchOffers
