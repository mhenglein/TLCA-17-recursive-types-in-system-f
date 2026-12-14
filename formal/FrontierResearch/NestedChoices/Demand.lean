import FrontierResearch.NestedChoices.Body

/-! Disjointness without any test of the recursive value.
An additional layer moves any value off the result path. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)

def operation (p : Pair) (U : Mark) := allT (policy p)
  (fun P => arr forest (arr forest (layer (policy p) P) (arr forest U P)) P)

theorem expand (p : Pair) (t σ) :
    interp (policy p) (F t) σ = operation p (interp (policy p) t σ) := by
  unfold F operation
  simp only [interp,weak,unfoldT]
  rfl

noncomputable def sample := need 1 (use (use input (omitArg y)) y)
noncomputable def push (z : Node) := need 0 (use (need 3 (omitArg (use z y))) y)

theorem detect (p : Pair) (U) : operation p U none sample ↔ separate p := by
  rw [operation,sample,look]
  have v (s) : arr forest (arr forest (layer (policy p) (leftChoice s))
      (arr forest U (leftChoice s))) (leftChoice s) none (use (use input (omitArg y)) y)
      ↔ ¬ p.2 s := by
    unfold leftChoice
    rw [rootFalse,rootAt _ _ _ _ (omittedAt _ _ (markedY _)),skippedAt _ _ _ (markedOK _)]
    exact Classical.not_not.trans (differs p s)
  constructor
  · exact fun h s a => (v s).mp (h _ (markedOK _) (.inr ⟨s,a,rfl⟩))
  rintro h P m (a|⟨s,o,rfl⟩)
  · rw [useAt];exact fun _ j _ => m j _ a
  exact (v s).mpr (h s o)

theorem copy (p : Pair) (U) (z) : operation p U none (push z) ↔ U none z := by
  rw [operation,push,look]
  have v : arr forest (arr forest (layer (policy p) base) (arr forest U base)) base
      none (use (need 3 (omitArg (use z y))) y) ↔ U none z := by
    change arr forest (arr forest (layer (policy p) base) (arr forest U base)) base
      none (use (omitArg (use z (need 3 y))) y) ↔ U none z
    unfold base
    rw [rootFalse,skippedAt _ _ _ (show persistent (arr forest U (marked fun _ => True))
      from fun e _ f j r => f j (chain e r)),rootAt U (marked fun _ => True) z (need 3 y) (fun _ _ => trivial)]
    exact Classical.not_not
  constructor
  · exact fun h => v.mp (h _ (markedOK _) rfl)
  intro h P _ o
  change P = base at o
  subst P
  exact v.mpr h

theorem guard (z) : PairedTraces.validAt 0 (push z) :=
  PairedTraces.guarded 0 (u := 3) (by decide) 0

def restricted (z : Node) := ∀ u, PairedTraces.Down z u → zeroOnly u

def distinguishes (t : Ty) (z : Node) :=
  ∀ p, test (policy p) t none z ↔ separate p

theorem force {t e r} (s : Embeds 0 (F t) t e r) :
    ∃ f : Node → Node, Function.Injective f ∧ (∀ x, trace forest e r x (f x)) ∧
      distinguishes t (f sample) ∧ ∀ z, restricted (f (push z)) ∧
        ∀ p, test (policy p) t none (f (push z)) ↔ test (policy p) t none z := by
  obtain ⟨f,k,v,h⟩ := every forest s
  refine ⟨f,k,v,fun p => (h _ _ _).symm.trans ?_,fun z => ⟨?_,fun p => (h _ _ _).symm.trans ?_⟩⟩
  · rw [test,expand]; exact detect p _
  · have a := PairedTraces.validTrace 0 (guard z) (v (push z))
    exact fun _ m => (PairedTraces.chosen 0 (PairedTraces.descend 0 a m)).1
  rw [test,expand]; exact copy p _ _

theorem forced {t e r} (s : Embeds 0 (F t) t e r) :
    ∃ z, restricted z ∧ distinguishes t z := by
  obtain ⟨f,_,_,v,b⟩ := force s
  exact ⟨_,(b (f sample)).1,fun p => ((b (f sample)).2 p).trans (v p)⟩

theorem full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (F t) t))
    (h : Has 0 [] r (Interaction.recursion t (F a))) (l : Algebra.Law t e r) :
    ∃ z, restricted z ∧ distinguishes t z :=
  forced (split o c h l)

end F17.NestedChoices
