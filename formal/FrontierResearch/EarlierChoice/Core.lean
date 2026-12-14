import FrontierResearch.EarlierChoice.Diagonal

/-! A persistent view of the conclusions that have countable certificates. The whole view is certified because the worlds and tokens are countable. -/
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

open ExactResources (Counts naturals counted)
open ChoiceUnions (worlds nodes combined)
variable {A : Type} {U V : Pair → Prop}

abbrev Demand := Pair → View → Prop

def stable (D : Demand) := ∀ r X, D r X → Live X

def core (D : Demand) (p : Pair) : View where
  now z := Cert p (fun r => ∀ X, D r X → X.now z)
  thenAt i z := Cert p (fun r => ∀ X, D r X → X.thenAt i z)

theorem coreLive {D} (v : stable D) (p) : Live (core D p) := by
  constructor
  · intro i j h z g
    simp only [core] at g ⊢
    exact Cert.map g (fun q k X u => (v _ _ u).1 h z (k X u))
  intro z g
  simp only [core] at g ⊢
  exact Cert.map g (fun q k X u => (v _ _ u).2 z (k X u))

theorem supported (D : Demand) (p) : Cert p (fun r => ∀ X, D r X → Incl (core D p) X) := by
  have a : Cert p (fun r => ∀ z, (core D p).now z → ∀ X, D r X → X.now z) :=
    Cert.all nodes (fun _ => Cert.guard (fun e => e))
  have b : Cert p (fun r => ∀ i z, (core D p).thenAt i z → ∀ X, D r X → X.thenAt i z) :=
    Cert.all worlds (fun _ => Cert.all nodes (fun _ => Cert.guard (fun e => e)))
  exact (a.both b).map (fun _ h X u =>
    ⟨fun z v => h.1 _ v X u, fun i _ z v => h.2 _ _ v X u⟩)

def certifies (f : Pair → View → View) :=
  ∀ (p : Pair) D (_ : stable D) (z : Node),
    (∀ r X, D r X → (f r X).now z) → (f p (core D p)).now z

def close (f : Pair → View → View) (l : Bag Node) : Demand :=
  fun r X => Live X ∧ fits (f r X).now l

theorem least {f} (u : certifies f) (p : Pair) (l : Bag Node) :
    close f l p (core (close f l) p) := by
  have v : stable (close f l) := fun _ _ e => e.1
  refine ⟨coreLive v p,(fitsMembers _ _).mpr ?_⟩
  intro z h
  exact u p _ v z (fun _ _ e => (fitsMembers _ _).mp e.2 z h)

end F17.EarlierChoice
