import FrontierResearch.EarlierChoice.Obstruction

/-! The two extra fields in H can be ignored. The hidden type controls whether the first map tests its return here or one stage later. -/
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

open ChoiceUnions (y d need use omitArg choose atLabel useAt options)

noncomputable def door (i : Nat) (z : Node) :=
  need i (use (use d z) (omitArg (omitArg y)))

noncomputable def gate (i : Nat) (z : Node) := need 1 (use (door i z) y)

structure Key (i : Nat) (K : View) : Prop where
  first : permit (label i) K
  only : ∀ {L X}, permit L X → fits L (single i) → X = K
  free : ∀ p, options p i justY

theorem keyOne : Key 1 laterOnly :=
  ⟨.inr (.inl ⟨rfl,rfl⟩),atOne,fun _ => .inl rfl⟩

theorem keyTwo : Key 2 always := by
  refine ⟨.inr (.inr ⟨rfl,rfl⟩),?_,fun _ => .inl rfl⟩
  intro L X v h
  rw [fitsOne] at h
  rcases v with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,rfl⟩
  · exact False.elim h
  · cases h
  rfl

variable {i : Nat} {K : View}

theorem openLater (k : Key i K) (p U z) : (layer p U).thenAt none (gate i z) := by
  intro L A _ _
  change arr forest (ChoiceUnions.handler (policy p) U.thenAt A) A
    none (forest.ty.result (gate i z))
  rw [gate,need,require,Slot.right,useAt]
  intro j _ h
  have b := h _ _ (choose (fun _ _ e => e) (k.free p))
    (by rw [door,need,require,Slot.left]; exact atLabel i)
  rw [door,need,require,Slot.right,useAt] at b
  have c := b j (here _) (by
    rw [useAt]
    intro _ _ v
    change d = y at v
    cases v)
  simp only [omitArg,skip,arr,Slot.left,Slot.right] at c
  exact c j (here _) (fitsEmpty _) j (here _) (fitsEmpty _)

theorem openNow (k : Key i K) (p U z) :
    (layer p U).now (gate i z) ↔ (implies K U).now (use d z) := by
  have v : (handle p U laterOnly).now (door i z) ↔ ¬(implies K U).now (use d z) := by
    constructor
    · intro h w
      have a := h.2 _ _ k.first (by rw [door,need,require,Slot.left]; exact atLabel i)
      rw [door,need,require,Slot.right,use,ask] at a
      have g := a.2 (by rw [Slot.left,fitsOne];exact w)
      simp only [Slot.right,omitArg,skip] at g
      have b := g.2 (by rw [Slot.left];exact fitsEmpty _)
      rw [Slot.right] at b
      exact b.2 (by rw [Slot.left];exact fitsEmpty _)
    intro h
    refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial,?_⟩
    intro L X u f
    rw [door,need,require,Slot.left] at f
    rw [k.only u f,door,need,require,Slot.right,use,ask]
    refine ⟨fun _ _ _ _ _ _ _ _ _ => trivial,fun b => ?_⟩
    rw [Slot.left,fitsOne] at b
    exact False.elim (h b)
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have a := h.2 _ _ keyOne.first (by rw [gate,need,require,Slot.left];exact atLabel 1)
    rw [gate,need,require,Slot.right,use,ask] at a
    exact a.2 (by rw [Slot.left,fitsOne]; exact v.mpr n)
  intro h
  refine ⟨openLater k p U z,?_⟩
  intro L Y u l
  rw [gate,need,require,Slot.left] at l
  rw [atOne u l,gate,need,require,Slot.right,use,ask]
  refine ⟨fun _ _ _ => trivial,fun b => ?_⟩
  rw [Slot.left,fitsOne] at b
  exact False.elim (v.mp b h)

end F17.EarlierChoice
