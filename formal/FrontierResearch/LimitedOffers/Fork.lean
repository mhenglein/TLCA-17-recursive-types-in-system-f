import FrontierResearch.LimitedOffers.Detect

/-! One token reads either of two offers. At M the answer predicate can itself play the part of the closed component. -/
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

open EmptyPath (fitsTwo)
open ChargedTests (guarded rigid)
open EarlierChoice (block)
open FiniteSpecialisation.Relative (b)

noncomputable def both (z) := forest.tm.code (single (arm 1 z) + single (arm 2 z)) y
noncomputable def fork (z) := need 0 (both z)

theorem atBoth (a : Nat) {U z} (v : bottom U z) :
    arr forest (field (menu a) U base) base none (both z) ↔ a = 1 ∨ a = 2 := by
  unfold both
  rw [arr,forest.tm.left,forest.tm.right]
  constructor
  · intro u
    apply Classical.byContradiction
    intro n
    have h : False := u _ (here _) ((fitsTwo _ _ _).mpr
      ⟨(blocked a v (.inl rfl)).mpr (fun h => n (.inl h.symm)),
        (blocked a v (.inr rfl)).mpr (fun h => n (.inr h.symm))⟩)
    exact h
  rintro (rfl|rfl) (_|j) _ g
  · exact False.elim ((blocked 1 v (.inl rfl)).mp ((fitsTwo _ _ _).mp g).1 rfl)
  · exact fun _ => trivial
  · exact False.elim ((blocked 2 v (.inr rfl)).mp ((fitsTwo _ _ _).mp g).2 rfl)
  exact fun _ => trivial

theorem atBox (a : Nat) (o : s.ok 0) :
    test (menu a) (box s) none (fork (seed s)) ↔ a = 1 ∨ a = 2 := by
  rw [shape _ o,pack,fork,atZero]
  exact atBoth a (seedAt a o)

theorem atM (a : Nat) :
    test (menu a) M none (fork y) ↔ a = 1 ∨ a = 2 := by
  rw [foldShape,fork,atZero]
  apply atBoth
  rintro (_|j)
  · exact iff_of_false id (fun f => f rfl)
  exact iff_of_true (fun _ => trivial) (by simp)

theorem seesEither (t z) (h : ∀ a, test (menu a) t none z ↔ a = 1 ∨ a = 2) :
    distinguishes t z :=
  ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),fun e => by have := (h _).mp e;omega⟩

theorem counter : distinguishes M (fork y) ∧ ¬ Stable M := by
  have h := seesEither M _ atM
  exact ⟨h,fun f => h.2.2 (f _ _ (here _) _ h.1)⟩

theorem forkGuarded (s) : guarded forest (box s) (fork (seed s)) := by
  simp only [guarded,box,block,fork,both,arm,need,require,look,someTip,omitArg,skip,use,ask,T,
    a,b,RAlg,forest,TraceRelabeling.tySlot.left,TraceRelabeling.tySlot.right,
    TraceRelabeling.tmSlot.left,TraceRelabeling.tmSlot.right,PairedTraces.among,or_imp,forall_and,
    PairedTraces.atOne,BinderPrices.emptyArg,Ty.liftAt,forall_eq,forall_const,implies_true,
    true_and,and_true,false_implies]
  repeat' first | exact ExactResources.singleNe _ | exact guardedSeed _ | apply And.intro

end F17.LimitedOffers
