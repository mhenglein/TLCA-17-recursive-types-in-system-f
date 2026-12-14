import FrontierResearch.TraceSubsets.Menu

/-! At stage i an extra argument may be inspected once all
its possible preimages have head strictly below i. -/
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
open SimultaneousRetractions (pair)
open ExactResources (counted naturals)

theorem repeats : ∃ b : SeqD, ∀ (x : Node) (k : Nat), ∃ i, k < i ∧ b i = x := by
  obtain ⟨c,h⟩ := counted naturals (counted naturals naturals)
  classical
  let u (i : Nat) (x : Node) := ∃ n, pair n (c x) = i
  let b (i : Nat) := if e : ∃ x, u i x then e.choose else leaf 0
  refine ⟨b,fun x k => ⟨pair (k+1) (c x),by unfold pair;omega,?_⟩⟩
  have a : ∃ z, u (pair (k+1) (c x)) z := ⟨x,k+1,rfl⟩
  simp only [b,dif_pos a]
  obtain ⟨_,e⟩ := a.choose_spec
  exact h (SimultaneousRetractions.parts e).2

noncomputable def item : SeqD := repeats.choose

def ready (f : Node → Node) (q : SeqD) (i : Nat) :=
  (∀ j, item i ≠ guarded j) ∧ (∀ p, f p = item i → p.1 < i) ∧
  ∀ j, j < i → q j ≠ item i

open Classical in
noncomputable def watch (f : Node → Node) (q : SeqD) (i : Nat) : Node :=
  if ready f q i then item i else guarded i

theorem watchSame (f) (h : ∀ i, i < n → q i = r i) :
    watch f q n = watch f r n := by
  have e : ready f q n ↔ ready f r n := by
    unfold ready
    apply and_congr_right;intro _
    apply and_congr_right;intro _
    exact forall_congr' fun j => imp_congr_right fun l => by rw [h j l]
  unfold watch
  split <;> split <;> first | rfl | (rename_i a b;exact False.elim (b (e.mp a))) | (rename_i a b;exact False.elim (a (e.mpr b)))

theorem watchGuard {j} (e : watch f q i = guarded j) : i = j := by
  unfold watch at e
  split at e
  · rename_i a;exact False.elim (a.1 _ e)
  exact congrArg Prod.fst e

def avoidsLater (f : Node → Node) (q : SeqD) :=
  ∀ i j, q j = watch f q i → q j = guarded i

theorem earlier (h : ∀ j, ∃ p : Node, q j = f p ∧ p.1 = j) : avoidsLater f q := by
  intro i j e
  unfold watch at e
  split at e
  · rename_i a
    obtain ⟨p,l,v⟩ := h j
    have u := a.2.1 p (l.symm.trans e)
    exact False.elim (a.2.2 j (by omega) e)
  exact e

theorem eventually (b : Function.Injective f) {z} (g : ∀ j, z ≠ guarded j)
    (d : ¬ family q z) : ∃ i, watch f q i = z := by
  have v : ∃ k, ∀ p, f p = z → p.1 ≤ k := by
    by_cases h : ∃ p, f p = z
    · obtain ⟨p,rfl⟩ := h
      exact ⟨p.1,fun r u => by rw [b u];exact Nat.le_refl _⟩
    exact ⟨0,fun p u => False.elim (h ⟨p,u⟩)⟩
  obtain ⟨k,w⟩ := v
  obtain ⟨i,u,e⟩ := repeats.choose_spec z k
  have a : ready f q i := by
    unfold ready
    rw [show item i = z from e]
    exact ⟨g,fun p l => Nat.lt_of_le_of_lt (w p l) u,fun j _ s => d ⟨j,s.symm⟩⟩
  exact ⟨i,(if_pos a).trans e⟩

end F17.TraceSubsets
