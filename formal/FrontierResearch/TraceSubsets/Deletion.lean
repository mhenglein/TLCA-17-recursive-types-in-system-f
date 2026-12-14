import FrontierResearch.TraceSubsets.Prefixes

/-! Every single deletion restores passage. Constants stay
fixed. No promise of failure on the selected set alone is made. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}
variable {B S R : Nat → Prop} {x g : SetD} {Y U : Test}

def output (e : Tm) (q : SeqD) (S : Nat → Prop) : SetD :=
  fun z => consts e z ∨ ∃ i, S i ∧ z = q i

theorem selected (e f S) : output e (chosen f) S = thin e f (entries f (chosen f) S) := by
  funext z;apply propext
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i,b,rfl⟩;exact ⟨_,⟨i,b,rfl⟩,chosenAt _ _⟩
  rintro ⟨_,⟨i,b,rfl⟩,rfl⟩;exact ⟨i,b,(chosenAt _ _).symm⟩

theorem constantFree (b : Embeds 0 s t e d) (g : Select e d f) (i) :
    ¬ consts e (chosen f i) := fun h =>
  ExactResources.singleNe _ ((ExactResources.costOnly b (direct g i) _).mp h).symm

theorem transfer (b : Embeds 0 (T t) t e d) (g : Select e d f) (m S) :
    (J m t).holds (output e (chosen f) S) ↔
      (layer m (J m t)).holds (entries f (chosen f) S) := by
  rw [selected,preserved b g,layerJ]

theorem separate (b : Embeds 0 (T t) t e d) (g : Select e d f) : clear (chosen f) all := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro _ i l
    have a : (J wide t).holds (output e (chosen f) (below (n+1))) := by
      apply (transfer b g _ _).mpr
      exact upTo (beforeAll f) (fun _ _ => trivial) (fun j k => ih j (by omega) trivial) _
    apply forbidden _ _ a i
    exact .inr ⟨n,Nat.lt_succ_self _,l.symm⟩

theorem unrestricted (b : Embeds 0 (T t) t e d) (g : Select e d f) (S) :
    (J wide t).holds (output e (chosen f) S) :=
  (transfer b g _ _).mpr (infiniteOK (beforeAll f) (fun _ _ => trivial) (distinct b g)
    (separate b g) (.inr ⟨rfl,trivial⟩) _)

theorem restricted (b : Embeds 0 (T t) t e d) (g : Select e d f) (S) :
    (J (narrow (chosen f)) t).holds (output e (chosen f) S) ↔ ∃ i, ¬ S i := by
  rw [transfer b g]
  constructor
  · intro h
    apply Classical.byContradiction
    intro k
    have y : S = all := by
      funext i;apply propext
      exact ⟨fun _ => trivial,fun _ => Classical.byContradiction (fun u => k ⟨i,u⟩)⟩
    subst S;exact losesAll (ExactResources.inject b g) _ _ h
  intro h
  have o : room (allowedX (chosen f)) := by
    intro X a
    obtain ⟨i,v⟩ := a
    refine .inr (.inl ⟨guarded i,?_,v⟩)
    rintro ⟨j,w⟩
    exact separate b g j trivial i w.symm
  exact infiniteOK (beforeAll f) o (distinct b g) (separate b g) (accepted o h _ _) _

theorem allFail (b : Embeds 0 (T t) t e d) (g : Select e d f) :
    ¬ (J (narrow (chosen f)) t).holds (output e (chosen f) all) := by
  rw [restricted b g];rintro ⟨_,h⟩;exact h trivial

theorem essential (b : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : sub x (output e (chosen f) all))
    (k : ¬ (J (narrow (chosen f)) t).holds x) : sub (family (chosen f)) x := by
  rintro z ⟨i,rfl⟩
  apply Classical.byContradiction
  intro a
  apply k
  apply (J _ _).smaller _ ((restricted b g (fun j => j ≠ i)).mpr ⟨i,fun p => p rfl⟩)
  intro y l
  rcases h y l with u|⟨j,_,rfl⟩
  · exact .inl u
  exact .inr ⟨j,fun e => a (e ▸ l),rfl⟩

end F17.TraceSubsets
