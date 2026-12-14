import FrontierResearch.NestedChoices.Church

/-! H itself is excluded at Church carriers with arbitrarily
many nested H inputs. Add dummy layers above the H test. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

noncomputable def climb : Nat → Node
  | 0 => input
  | m+1 => source (climb m)

noncomputable def demand (m : Nat) := need 1 (use (use (climb m) y) y)

theorem oneLayer (p : Pair) (t σ z) (h : ready σ) :
    interp (policy p) (T t) σ none (source z) ↔ interp (policy p) t σ none z := by
  rw [unfoldT,layer,source,look]
  have v : arr forest (handler (policy p) (interp (policy p) t σ) base) base none
      (use (wrapper z) y) ↔ interp (policy p) t σ none z :=
    (rootFalse _ _ _).trans ((not_congr (wraps p _ (later (policy p) t h) z)).trans
      Classical.not_not)
  constructor
  · exact fun u => v.mp (u base (markedOK _) rfl)
  intro u X _ a
  change X = base at a
  subst X
  exact v.mpr u

theorem raised (p : Pair) (s) (m) :
    acts (repeatH (m+1) a) p (leftChoice s) none (climb m) ↔ ¬ p.2 s := by
  induction m with
  | zero =>
    unfold acts
    rw [repeatH,unfoldT]
    exact differs p s
  | succ m h =>
    unfold acts
    rw [climb,repeatH,oneLayer _ _ _ _ (more (x := leftChoice s) (initOK _) (markedOK _))]
    exact h

theorem read (p s m) :
    arr forest (arr forest (acts (repeatH (m+1) a) p (leftChoice s)) (leftChoice s))
      (leftChoice s) none (use (use (climb m) y) y) ↔ ¬ p.2 s := by
  unfold leftChoice
  rw [rootFalse,rootFalse]
  exact Classical.not_not.trans (raised p s m)

theorem detects (m : Nat) : distinguishes (church (repeatH (m+1) a)) (demand m) := by
  intro p
  change (allT (policy p) (fun P => arr forest
    (arr forest (acts (repeatH (m+1) a) p P) P) P) none (demand m)) ↔ separate p
  rw [demand,look]
  constructor
  · exact fun h s a => (read p s m).mp (h _ (markedOK _) (.inr ⟨s,a,rfl⟩))
  rintro h X k (a|⟨s,o,rfl⟩)
  · rw [useAt];exact fun _ v _ => k v _ a
  exact (read p s m).mpr (h s o)

theorem original (m : Nat) (e r) :
    let B := church (repeatH (m+1) a)
    ¬ Embeds 0 (T B) B e r := by
  intro B s
  obtain ⟨f,_,_,v⟩ := general s
  obtain ⟨k,u⟩ := v (demand m)
  let h := manyIncreasing (m+1)
  have b : manageable (inputs h) :=
    fun P _ => sufficient (sound (repeatBlock .var (m+1))) (front P (init forest))
  exact blocked _ b _ (k _ .start) fun p => (u p).trans (detects m p)

end F17.NestedChoices
