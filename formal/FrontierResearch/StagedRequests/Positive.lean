import FrontierResearch.StagedRequests.Trial
import FrontierResearch.StagedRequests.Spine

namespace F17.StagedRequests
open Growth FiniteSpecialisation.Relative
open Diagonal (code vv)
open Tags (count)
namespace Positive

def tags (n : Ty) := Probes.supply 2 (count n)
def policy (n : Ty) : Policy := fun t q =>
  (t = letter 0 → ∃ i ∈ tags n, q.holds 0 (diag (code i))) ∧ (t ∈ tags n → options q)

variable {n i : Ty}

theorem big (v : i ∈ tags n) : 2 < Probes.width i := (Probes.fresh v).2.2
theorem separate (n) : letter 0 ∉ tags n := fun v => Nat.lt_irrefl _ (big v)
theorem enough (n) : count n < (tags n).length := by rw [tags,Probes.size]; omega
theorem available (n) : free (policy n) := by
  have tiny : vv ∉ tags n := fun v => Nat.not_lt_zero _ (big v)
  have short : I ∉ tags n := fun v => (show ¬ 2 < 1 by decide) (big v)
  simp [free,policy,tiny,short]
  all_goals simp [letter,Probes.spare,Probes.line,vv,I]

theorem fewer (v : i ∈ tags n) : free (small (policy n) i) := by
  refine ⟨fun q => ⟨(available n).1 q,?_⟩,fun q => ⟨(available n).2 q,?_⟩⟩
  · rintro rfl
    exact False.elim (Nat.not_lt_zero _ (big v))
  · rintro rfl
    exact False.elim ((show ¬ 2 < 1 by decide) (big v))

theorem select (n) : selects (policy n) (letter 0) (fun j => j ∈ tags n) :=
  ⟨fun _ h => h.1 rfl,fun j h => ⟨fun _ => ⟨j,h,Or.inr rfl⟩,fun m => False.elim (separate n m)⟩⟩

theorem pick (v : i ∈ tags n) : selects (small (policy n) i) (letter 0) (fun j => j ∈ tags n) :=
  ⟨fun _ h => (select n).1 _ h.1,fun j w => ⟨(select n).2 j w,
    fun e => False.elim (separate n (e.symm ▸ v))⟩⟩

theorem exactAt (v : i ∈ tags n) (q) : policy n i q ↔ options q :=
  ⟨fun p => p.2 v,fun p => ⟨fun e => False.elim (separate n (e ▸ v)),fun _ => p⟩⟩

variable {e d : Tm} (h : Embeds 0 (T n) n e d)
include h

theorem allowed (v : i ∈ tags n) :
    holds (small (policy n) i) n initial 0 (encode e (probe i)) := by
  apply (reflect h (fewer v) (probeClosed _)).mpr
  exact acceptsProbe
    (fun _ => ⟨⟨fun _ => ⟨i,v,trivial⟩,fun _ => .inr (.inl rfl)⟩,fun _ => .inl rfl⟩)
    (fun _ u => u.2 rfl)

theorem denied (v : i ∈ tags n) : ¬ holds (policy n) n initial 0 (encode e (probe i)) :=
  fun u => rejectsProbe (Probes.fresh v).1 ((exactAt v _).mpr (.inl rfl))
    ((reflect h (available _) (probeClosed _)).mp u)

end Positive
open Positive

theorem positive {n e d} (h : Embeds 0 (T n) n e d) : ¬ easy n := by
  intro g
  let f := fun i => encode e (probe i)
  have v : ∀ i, good (f i) := fun _ => closed _ _
  have t : holds (policy n) n initial 0 (choose e (letter 0) f) := by
    apply combine g (Probes.distinct _ _) (enough n) (fun _ u => exactAt u)
    intro i u
    exact (anyPass h (allowedLetter _) (fewer u) (pick u) v).mpr ⟨i,u,allowed h u⟩
  obtain ⟨i,u,k⟩ := (anyPass h (allowedLetter _) (available _) (select n) v).mp t
  exact denied h u k

end F17.StagedRequests
