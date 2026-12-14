import FrontierResearch.EarlierChoice.Fold

/-! The outer binder either ranges over all persistent views, has one of two fixed answers, or has no initial choice. -/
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

abbrev Clause := Pair → View → View
def result (f : Clause) (p) := allV p (fun X => implies (f p X) X)

theorem fixedEmpty {f : Clause} (u : certifies f) (p : Pair) (l : Bag Node)
    (e : ¬fits (f p laterOnly).now l) : Cert p (fun r => ¬fits (f r laterOnly).now l) := by
  let D : Demand := fun r X => X = laterOnly ∧ fits (f r X).now l
  have v : stable D := by
    rintro _ _ ⟨rfl,_⟩
    exact permitLive (L := label 1) (.inr (.inl ⟨rfl,rfl⟩))
  have g : fits (f p (core D p)).now l :=
    (fitsMembers _ _).mpr fun z h => u p D v z (fun _ _ w => (fitsMembers _ _).mp w.2 z h)
  apply Classical.byContradiction
  intro n
  have a : (core D p).now = laterOnly.now := by
    funext z
    apply propext
    refine ⟨fun h => n ?_,fun h => False.elim h⟩
    simp only [core] at h
    exact h.map fun _ t w => t laterOnly ⟨rfl,w⟩
  have b : (core D p).thenAt = laterOnly.thenAt := by
    funext i z
    apply propext
    refine ⟨fun _ => trivial,?_⟩
    intro
    simp only [core]
    apply Cert.fixed
    rintro _ _ ⟨rfl,_⟩
    trivial
  have h : core D p = laterOnly := by
    generalize core D p = x at *
    cases x
    simp only [laterOnly] at a b ⊢
    cases a; cases b; rfl
  rw [h] at g
  exact e g

theorem small {f : Clause} (u : certifies f) (p : Pair) (z)
    (laterAt : ∀ r X, (f r (start X.thenAt)).thenAt = (f r X).thenAt)
    (high : ∀ r, (result f r).thenAt none z)
    (a : (result f p).now z) : Cert p (fun r => (result f r).now z) := by
  let t := forest.ty.result z
  let l := forest.tm.arg t
  let y := forest.tm.result t
  have all : Cert p (fun r => fits (nothing _) (forest.ty.arg z) →
      ∀ X, Live X → fits (f r X).now l → X.now y) := by
    apply Cert.guard
    intro e
    have g := least u p l
    have h := (a.2 _ _ (.inl ⟨rfl,g.1⟩) e).2 g.2
    simp only [core] at h
    exact h.map fun _ w X b c => w X ⟨b,c⟩
  have one : Cert p (fun r => fits (label 1) (forest.ty.arg z) →
      ¬ fits (f r laterOnly).now l) := by
    apply Cert.guard
    intro e
    exact fixedEmpty u p _ (fun w => (a.2 _ _ (.inr (.inl ⟨rfl,rfl⟩)) e).2 w)
  apply (all.both one).map
  intro q w
  refine ⟨high _,fun L X v k => ⟨?_,?_⟩⟩
  · rw [← laterAt (combine p q) X]
    exact high (combine p q) L X.thenAt (remains _ v) k
  rcases v with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w.1 k X h
  · exact fun b => False.elim (w.2 k b)
  exact fun _ => trivial

def Simple (s : Ty) := ∀ z, (∀ r, ChoiceUnions.test (policy r) s none z) →
  ∀ p, sees p s z → Cert p (fun r => sees r s z)

theorem simpleM : Simple M := by
  intro z h p v
  have e (r) : see r M emptyV = result fold r := atM r _
  simp only [← isOld,e] at h
  have a (r) : sees r M = (result fold r).now := congrArg View.now (e r)
  simp only [a] at v ⊢
  exact small mendler p z (fun _ _ => rfl) h v

theorem simpleJ : Simple Jty := by
  intro z h p v
  have e (r) : see r Jty emptyV = result step r := atJ r _
  simp only [← isOld,e] at h
  have a (r) : sees r Jty = (result step r).now := congrArg View.now (e r)
  simp only [a] at v ⊢
  exact small churchStep p z (fun _ _ => rfl) h v

end F17.EarlierChoice
