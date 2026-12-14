import FrontierResearch.EarlierChoice.Observe

/-! One H observation reads a child, with an arbitrary persistent view, both now and on the star. -/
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

open ChildRequests (input row)
open ChoiceUnions (y)

noncomputable def read (t) := input forest y (single (skip forest t))

theorem oldRead (p U t) (v : persistent U) (w : U none t) :
    ChoiceUnions.layer (policy p) U none (read t) := by
  intro L Y _ _
  simp only [read,input,require,Slot.right,ask,arr,Slot.left,fitsOne]
  intro i vi h
  have a := h _ _ ((policy p).all U v) (by rw [row,require,Slot.left];exact fitsEmpty _)
  simp only [row,require,Slot.right,arr,Slot.left,fitsOne] at a
  have b := a i (here _) (by
    rw [skip,Slot.right]
    exact fun _ g _ => v (chain vi g) t w)
  simp only [skip,Slot.left,Slot.right] at b
  have c := b i (here _) (fitsEmpty _)
  exact c i (here _) (fitsEmpty _)

theorem child (p U t) (v : Live U) :
    (layer p U).now (read t) ↔ U.now t := by
  constructor
  · intro g
    apply Classical.byContradiction
    intro n
    have e : permit (nothing _) laterOnly :=
      .inl ⟨rfl,fun _ _ _ => trivial,fun _ _ => trivial⟩
    have h := g.2 _ _ e (by rw [read,input,require,Slot.left]; exact fitsEmpty _)
    rw [read,input,require,Slot.right,ask] at h
    apply h.2
    rw [Slot.left,fitsOne]
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial,?_⟩
    intro L X _ _
    rw [row,require,Slot.right]
    refine ⟨fun _ _ _ _ _ _ _ _ _ => trivial,?_⟩
    intro c
    rw [Slot.left,fitsOne] at c
    exact False.elim (n (c.2 (by rw [skip,Slot.left];exact fitsEmpty _) |>
      (fun o => by rwa [skip,Slot.right] at o)))
  intro g
  refine ⟨oldRead _ _ _ v.1 (v.2 _ g),?_⟩
  intro L Y a l
  have b := oldRead p _ _ v.1 (v.2 _ g) L Y.thenAt (remains p a) l
  rw [read,input,require,Slot.right,ask] at b ⊢
  refine ⟨b,?_⟩
  rw [Slot.left,Slot.right,fitsOne]
  intro h
  have e := h.2 _ _ (.inl ⟨rfl,v⟩) (by rw [row,require,Slot.left];exact fitsEmpty _)
  rw [row,require,Slot.right] at e
  have f := e.2 (by
    rw [Slot.left,fitsOne,skip]
    exact ⟨by rw [arr,Slot.right];exact fun _ r _ => v.1 r _ (v.2 _ g),
      by rw [Slot.right]; exact fun _ => g⟩)
  simp only [Slot.right,skip] at f
  have o := f.2 (by rw [Slot.left]; exact fitsEmpty _)
  rw [Slot.right] at o
  have k := o.2 (by rw [Slot.left];exact fitsEmpty _)
  rwa [Slot.right] at k

end F17.EarlierChoice
