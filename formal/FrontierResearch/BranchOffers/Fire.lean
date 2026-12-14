import FrontierResearch.BranchOffers.Forms

/-! Closure of a request consists of all its star tests and a local rule. Once a map passes, the later conclusions of the inner arrow already follow. -/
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

variable {m : Nat} {V X U A : View} {z : Node} {L : Pred Nat}

noncomputable def first (z : Node) := forest.tm.arg (forest.ty.result z)
noncomputable def second (z : Node) := forest.tm.arg (forest.tm.result (forest.ty.result z))
noncomputable def ret (z : Node) := forest.tm.result (forest.tm.result (forest.ty.result z))

def readyAt (m : Nat) (U X : View) (z : Node) :=
  fits (implies X U).now (first z) ∧ fits (layer m X).now (second z)

theorem fire (h : (field m U A).now z) (v : permit m L X)
    (k : fits L (forest.ty.arg z)) (w : readyAt m U X z) : A.now (ret z) :=
  ((h.2 L X v k).2 w.1).2 w.2

theorem check (h : ∀ p, block p (U.high p) (A.high p) none z)
    (u : ∀ L X, permit m L X → fits L (forest.ty.arg z) → readyAt m U X z → A.now (ret z)) :
    (field m U A).now z := by
  refine ⟨h,fun L X v k => ⟨fun p => h p L _ (remains p v) k,?_⟩⟩
  intro g
  refine ⟨?_,fun d => u L X v k ⟨g,d⟩⟩
  intro p
  exact h p L _ (remains p v) k none (here _) (included (fun _ a => a.1 p) g)

def preserves (U V : View) := ∀ p, fromHere none (U.high p) (V.high p)
def Incl (U V : View) := (∀ z, U.now z → V.now z) ∧ preserves U V

theorem sameV (V) : Incl V V := ⟨fun _ => id,fun _ => same _ _⟩

theorem mapUp (h : Incl V X) (g : Incl U A) (z) :
    (implies X U).now z → (implies V A).now z :=
  fun w => ⟨fun p => variance (w := forest) (h.2 p) (g.2 p) none (here _) _ (w.1 p),
    fun b => g.1 _ (w.2 (included h.1 b))⟩

theorem mapChange (h : Incl V X) (g : Incl U A) : Incl (implies X U) (implies V A) :=
  ⟨mapUp h g,fun p => variance (w := forest) (h.2 p) (g.2 p)⟩

theorem fitHigh {l} (h : fits V.now l) (v : Live V) (p) :
    fits (V.high p none) l := included (v.2 p) h

end F17.BranchOffers
