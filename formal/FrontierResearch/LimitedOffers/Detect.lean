import FrontierResearch.LimitedOffers.Seed

/-! The H slot needs a selected tip. The map also rules out a truth already present at the root. -/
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

open ChoiceUnions (rootAt rootFalse markedY omittedAt skippedAt)

theorem atZero (a : Nat) (f u) :
    allT (menu a) f none (need 0 u) ↔ f base none u := by
  rw [readAt]
  exact ⟨fun b => b _ (offerBase a),fun b X v => (baseOnly v).symm ▸ b⟩

theorem atThree (a : Nat) (f u) :
    allT (menu a) f none (need 3 u) ↔ ∀ t, f (key t) none u := by
  rw [readAt]
  refine ⟨fun h t => h _ (.inl (.inr (.inl ⟨rfl,t,rfl⟩))),?_⟩
  rintro h X ((⟨v,_⟩|⟨_,t,rfl⟩|⟨v,_⟩)|⟨_,v,_⟩)
  · cases v
  · exact h t
  all_goals omega

noncomputable def look := need 3 (use (use d d) (omitArg (omitArg y)))
noncomputable def someTip := need 0 (use look y)
noncomputable def arm (i : Nat) (z : Node) := need i (use (use d z) (use someTip y))

theorem keyHit (X : Mark) (t) :
    arr forest (key t) X none (use d d) ↔ X (some t) d := by
  rw [useAt]
  refine ⟨fun h => h _ (below _) rfl,?_⟩
  intro h j _ e
  change j = some t at e
  exact e.symm ▸ h

theorem tipTest (a X) :
    layer (menu a) X none someTip ↔ ¬(∀ t, ¬ X (some t) d) := by
  rw [layer,someTip,atZero,base,rootFalse,handler,look,atThree]
  apply not_congr
  apply forall_congr'
  intro t
  rw [rootAt _ _ _ _ (omittedAt _ _ (omittedAt _ _ (markedY _))),keyHit]
  have p (Y : Mark) : persistent (arr forest Y base) :=
    fun e _ g _ b => g _ (chain e b)
  rw [skippedAt _ (arr forest _ (ChoiceUnions.marked fun _ => True)) _ (p _),
    skippedAt _ _ _ (markedOK _)]
  rfl

def bottom (U : Mark) (z) := ∀ w, U w z ↔ w ≠ none

theorem mapTest {U z} (v : bottom U z) (X) :
    arr forest X U none (use d z) ↔ ¬X none d := by
  rw [rootAt _ _ _ _ (fun t => (v _).mpr (by simp)),v]
  simp

theorem blocked (a : Nat) {U z} (v : bottom U z) (b : i = 1 ∨ i = 2) :
    field (menu a) U base none (arm i z) ↔ i ≠ a := by
  rw [field,arm,readAt]
  have u (X : Mark) :
      arr forest (arr forest X U) (arr forest (layer (menu a) X) base) none
        (use (use d z) (use someTip y)) ↔
      (¬X none d → ¬ ¬(∀ t, ¬ X (some t) d)) := by
    unfold base
    rw [rootAt _ _ _ _ (ChoiceUnions.atTipOf _ _ (markedY _)),mapTest v,rootFalse,tipTest]
  simp only [u]
  constructor
  · intro f e
    have h := f corner (.inr ⟨e,b,rfl⟩) (fun g => by cases g)
    exact h (fun g => g (0,false) rfl)
  rintro n X ((⟨g,_⟩|⟨g,_⟩|⟨_,rfl|rfl⟩)|⟨g,_⟩) h
  · omega
  · omega
  · exact fun f => f (fun _ y => y)
  · exact False.elim (h trivial)
  exact False.elim (n g)

end F17.LimitedOffers
