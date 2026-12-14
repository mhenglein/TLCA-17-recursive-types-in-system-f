import FrontierResearch.ChoiceUnions.Typing

/-! Separate the dependence of H on its argument from the
two quantified choices and the one payload test. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

def arr (w : Web) (P Q : Tree w.D) : Tree w.D :=
  fun i p => ∀ j, reaches i j → fits (P j) (w.tm.arg p) → Q j (w.tm.result p)
def allT (m : Policy w) (f : Tree w.D → Tree w.D) : Tree w.D :=
  fun i p => ∀ L P, m.permits L P → fits L (w.ty.arg p) → f P i (w.ty.result p)

def payload (m : Policy w) (X : Tree w.D) := allT m (fun Z => arr w Z X)
def handler (m : Policy w) (U A : Tree w.D) :=
  allT m (fun X => arr w (arr w X U) (arr w (arr w X A) (arr w (payload m X) A)))
def layer (m : Policy w) (U : Tree w.D) :=
  allT m (fun A => arr w (handler m U A) A)

theorem unfoldT (m : Policy w) (t σ) :
    interp m (T t) σ = layer m (interp m t σ) := by
  funext i p
  unfold T RAlg P a
  simp only [interp,front,weak]
  rfl

theorem unfoldJ (m : Policy w) :
    test m Jty = allT m (fun U => arr w (arr w (layer m U) U) U) := by
  unfold test Jty
  simp only [interp,unfoldT]
  rfl

def fromHere (i : World) (P Q : Tree A) :=
  ∀ j, reaches i j → ∀ p, P j p → Q j p

theorem same (i : World) (P : Tree A) : fromHere i P P := fun _ _ _ e => e
theorem included {P Q : Pred A} (h : ∀ x, P x → Q x) {b} (f : fits P b) : fits Q b :=
  (fitsMembers _ _).mpr fun x e => h _ ((fitsMembers _ _).mp f x e)

theorem variance {i} {P P' Q Q' : Tree w.D} (l : fromHere i P' P) (r : fromHere i Q Q') :
    fromHere i (arr w P Q) (arr w P' Q') := by
  intro j e p f k d t
  exact r k (chain e d) _ (f k d (included (l k (chain e d)) t))

theorem against (m : Policy w) {i} {U V} (l : fromHere i U V) (A) :
    fromHere i (handler m V A) (handler m U A) := by
  intro j e p v L X r t
  exact variance (variance (same i X) l) (same i _) j e _ (v L X r t)

theorem monotone (m : Policy w) {i U V} (l : fromHere i U V) :
    fromHere i (layer m U) (layer m V) := by
  intro j e p v L X r t
  exact variance (against m l X) (same i X) j e _ (v L X r t)

theorem layerLater (m : Policy w) (U) : persistent (layer m U) := by
  intro i j e p f L A o v k h
  exact f L A o v k (chain e h)

end F17.ChoiceUnions
