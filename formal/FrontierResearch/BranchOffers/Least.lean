import FrontierResearch.BranchOffers.Match

/-! For all pairs at once, select a closed answer on each star. One overlapping branch contains everything forced on every disjoint branch. -/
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

open ChoiceUnions (worlds nodes layer)

def block (p) (X Y : Mark) :=
  allT (star p) (fun Z => arr forest (arr forest Z X) (arr forest (layer (star p) Z) Y))

def accepts (p) (l : Bag Node) (c : Pred Node) (Y : Mark) :=
  persistent Y ∧ (∀ z, c z → Y none z) ∧ fits (block p Y Y none) l

variable (l : Bag Node) (c : Pred Node)

def core (p : Pair) : Mark := fun i z =>
  Cert p (fun r => ∀ Y, accepts r l c Y → Y i z)

theorem sound (p) : persistent (core l c p) := by
  intro i j h z a
  exact Cert.map a (fun _ g Y v => v.1 h z (g Y v))

theorem starts (p z) (h : c z) : core l c p none z :=
  Cert.fixed _ (fun _ _ v => v.2.1 _ h)

theorem supported (p) :
    Cert p (fun r => ∀ Y, accepts r l c Y → fromHere none (core l c p) Y) := by
  have h : Cert p (fun r => ∀ i z, core l c p i z → ∀ Y, accepts r l c Y → Y i z) :=
    Cert.all worlds (fun _ => Cert.all nodes (fun _ => Cert.guard (fun a => a)))
  exact h.map (fun _ w Y v i _ z k => w i z k Y v)

theorem closed (p) : accepts p l c (core l c p) := by
  refine ⟨sound _ _ _,starts _ _ _,(fitsMembers _ _).mpr ?_⟩
  intro z a L X v f i u b j w g
  apply Cert.map ((supported l c p).both (moreH p X))
  intro q h Y e
  have s := (fitsMembers _ _).mp e.2.2 z a L X ((join p q).left _ _ v) f
  have r := variance (w := forest) (same none X) (h.1 Y e)
  exact s _ u (included (r _ u) b) _ w (included (h.2 _ (below j)) g)

theorem minimal (p Y) (h : accepts p l c Y) : fromHere none (core l c p) Y := by
  have e : combine p p = p := by simp [combine,show (fun x => p.1 x) = p.1 from rfl]
  have k : ∀ V, Cert p V → V p := by
    rintro V ⟨s,u⟩
    simpa only [e] using u p (fun _ => rfl)
  exact k _ (supported l c p) _ h

theorem extension :
    ∃ b, ¬separate b ∧ ∀ z, (∀ p, separate p → core l c p none z) → core l c b none z := by
  obtain ⟨p,b,h,n,u⟩ := collide (U := fun p r => ∀ Y, accepts r l c Y →
    fromHere none (core l c p) Y) (supported l c)
  exact ⟨b,n,fun _ v => u _ (closed _ _ b) _ (here _) _ (v p h)⟩

end F17.BranchOffers
