import FrontierResearch.EarlierChoice.Core

/-! For a Mendler step, remember the one choice that made this particular instance fire. The same choice is still available on the union. -/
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

theorem advance (p D X) : Cert p (fun r => ∀ Y, D r Y →
    Incl (implies X (core D p)) (implies X Y) ∧ Incl (layer p X) (layer r X)) :=
  ((supported D p).both (moreLayer p X)).map
    (fun _ h Y u => ⟨arrows (stay X) (h.1 Y u),h.2⟩)

theorem future (p D z) (v : ∀ r Y, D r Y → (fold r Y).now z) :
    (fold p (core D p)).thenAt none z := by
  intro L X a l i m u j n b
  simp only [core]
  apply (advance p D (start X)).map
  intro q w Y e
  have h := (v _ _ e).1 L X ((combined p q).left L X a) l
  have t := w Y e
  exact h i m (included (t.1.high i m) u) j n (included (t.2.high j (below j)) b)

theorem mendler : certifies fold := by
  intro p D _ z v
  have h := future p D z v
  refine ⟨h,?_⟩
  intro L X a l
  have g := h L X.thenAt (remains p a) l
  refine ⟨g,fun u => ⟨g none (here _) (included (fun _ t => t.1) u),?_⟩⟩
  intro b
  simp only [core]
  apply (advance p D X).map
  intro q w Y e
  have t := w Y e
  exact ((v _ _ e).2 L X a l).2 (included t.1.now u) |>.2 (included t.2.now b)

def step (p : Pair) (X : View) := implies (layer p X) X

theorem churchStep : certifies step := by
  intro p D _ z v
  have h : Cert p (fun r => ∀ Y, D r Y → Incl (layer p (core D p)) (layer r Y)) :=
    ((supported D p).both (moreLayer p (core D p))).map fun q e Y u => by
      have b := raiseH (combine p q) (e.1 Y u)
      exact ⟨fun _ a => b.now _ (e.2.now _ a),fun i r _ a => b.high i r _ (e.2.high i r _ a)⟩
  constructor
  · intro i r b
    simp only [core]
    exact h.map (fun _ w Y e => (v _ _ e).1 i r (included ((w Y e).high i r) b))
  intro b
  simp only [core]
  exact h.map (fun _ w Y e => (v _ _ e).2 (included (w Y e).now b))

end F17.EarlierChoice
