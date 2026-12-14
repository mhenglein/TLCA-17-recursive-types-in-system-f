import FrontierResearch.LimitedOffers.Transfer

/-! One fixed input through H preserves every test at an enabled label and every charged test with zero price there. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open TraceRelabeling (nextNode stepAt action imp choice)
open PairedTraces (nilLeft onSingles)
open EmptyPath (emptyPath absent never leafFalse zeroLabel emptyChoice transfers)
open ExactResources (Cost oneSupply)
open ExactResources.Cost
open scoped ChargedTests
open ChargedTests (rigid Menu)

noncomputable def sourceH (z : Node) := nextNode forest 0 (single 3) y y z

theorem absentH (z) : absent (sourceH z) := by
  unfold absent sourceH nextNode require ask
  rw [never.poly,never.arrow,onSingles,never.poly,onSingles]
  exact fun h => leafFalse (h (nilLeft _ _) (fun u => False.elim u))

theorem priceH {R : Type} [Cost R] (m : Menu forest R) (v : zeroLabel m) (t z i) :
    ChargedTests.test m (T t) (sourceH z) i ↔ ChargedTests.test m t z i := by
  unfold ChargedTests.test sourceH
  rw [stepAt,action,emptyChoice]
  constructor
  · intro h
    have k := h (fun _ => ChargedTests.test m t z) 0 (by
      intro L P a j g
      rw [v.2 _ _ a j ((oneSupply _ _ _).mp g),addZero]
      intro r u
      rwa [zeroAdd])
    rwa [addZero] at k
  intro h P j b
  obtain ⟨L,Q,e,w⟩ := v.1
  have u := b L Q e 0 ((oneSupply _ _ _).mpr w) i h
  rwa [addZero,comm] at u

theorem transparentH (m : Policy forest) (v : EmptyPath.enabled m) (t z i) :
    test m (T t) i (sourceH z) ↔ test m t i z := by
  unfold test sourceH nextNode
  rw [ChoiceUnions.unfoldT,layer,allT,require,forest.ty.left,forest.ty.right]
  let U := test m t
  have l : persistent U := later m t (ChoiceUnions.initOK forest)
  change (∀ L A, m.permits L A → fits L 0 → arr forest (handler m U A) A i _) ↔ U i z
  change (∀ L A, m.permits L A → fits L 0 → arr forest (handler m U A) A i
    (use (need 3 (use (omitArg z) (omitArg (omitArg y)))) y)) ↔ _
  simp only [useAt]
  constructor
  · intro h
    let A : Mark := fun j _ => U j z
    have b : persistent A := fun e _ => l e z
    apply h _ A (m.all _ b) (fitsEmpty _) _ (here _)
    rw [handler,allT,need,require,forest.ty.right]
    intro K X a g
    rw [useAt]
    intro j _ w
    rw [arr,omitArg,skip,forest.tm.left,forest.tm.right] at w
    intro u a _ r d _
    exact w r (chain a d) (fitsEmpty _)
  intro h L A _ _ j e u
  obtain ⟨K,X,b,d⟩ := v
  have w := u _ _ b (by rw [need,require,forest.ty.left,fitsOne]; exact d)
  rw [need,require,forest.ty.right,useAt] at w
  have g := w j (here _) (by
    rw [arr,omitArg,skip,forest.tm.right]
    exact fun k f _ => l (chain e f) _ h)
  rw [arr,omitArg,skip,forest.tm.left,forest.tm.right] at g
  have a := g j (here _) (fitsEmpty _)
  rw [arr,omitArg,skip,forest.tm.left,forest.tm.right] at a
  exact a _ (here _) (fitsEmpty _)

theorem togetherH {e r} (u : Embeds 0 (T s) s e r) :
    ∃ f : Node → Node, Function.Injective f ∧ (∀ p, trace forest e r p (f p)) ∧
      ∀ z, transfers s z (f (sourceH z)) := by
  obtain ⟨f,k,v,h,t,g⟩ := EmptyPath.carry u
  exact ⟨f,k,v,fun z => ⟨h _ (absentH z),
    fun m b i => (t _ m i).symm.trans (transparentH m b _ _ _),
    fun _ _ m b i => (g _ _ m i).symm.trans (priceH m b _ _ _)⟩⟩

theorem copyH {e r} (u : Embeds 0 (T s) s e r) : Copies s := by
  obtain ⟨f,_,_,a⟩ := togetherH u
  intro z h
  exact ⟨_,(a z).1,fun i => ((a z).2.2 _ _ EmptyPath.zeroOK i).trans (h i),(a z).2.1⟩

end F17.LimitedOffers
