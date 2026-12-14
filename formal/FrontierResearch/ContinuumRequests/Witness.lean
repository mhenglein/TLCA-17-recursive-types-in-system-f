import FrontierResearch.ContinuumRequests.Trial

/-! One and the same row changes the carrier's truth value on
deleting any one of a powerset's worth of relations. -/
namespace F17.ContinuumRequests
open Growth (letter allowedLetter)
open FiniteSpecialisation.Relative
open Diagonal (vv)
open Tags (bot)

def single (x : Row) : Can := ⟨fun y => y = diag bot ∨ y = x, Or.inl rfl⟩
def policy (e : Tm) : Policy := fun t q =>
  (t = letter 0 → ∃ s, q = single (encode e (trial (letter 1) s))) ∧
  (t = letter 1 → options q)

theorem available (e) : free (policy e) := by
  simp [free,policy,letter,Probes.spare,Probes.line,vv,I]
theorem fewer (e s) : free (small (policy e) (letter 1) s) := by
  simp [free,small,policy,letter,Probes.spare,Probes.line,vv,I]

theorem choices (e q) : policy e (letter 1) q ↔ options q :=
  ⟨fun h => h.2 rfl,fun h => ⟨fun v => False.elim (by have := Growth.injective v; omega),
    fun _ => h⟩⟩

theorem sensitive {n e d} (h : Embeds 0 (T n) n e d) :
    ¬ holds (policy e) n initial (encode e (query (letter 0))) ∧
    ∀ s, holds (small (policy e) (letter 1) s) n initial (encode e (query (letter 0))) := by
  constructor
  · intro t
    obtain ⟨q,v,g⟩ := (exactChoice h (allowedLetter _) (available e)).mp t
    obtain ⟨s,rfl⟩ := v.1 rfl
    have u := (reflect h (available e) (goodTrial (letter 1) s)).mp
      (g _ (closed _ _) (Or.inr rfl))
    exact fails (allowedLetter _) ((choices e _).mpr (.inr ⟨s,s,fun _ k => k,rfl⟩)) u
  · intro s
    apply (exactChoice h (allowedLetter _) (fewer e s)).mpr
    have diff : letter 0 ≠ letter 1 := fun v => by have := Growth.injective v; omega
    refine ⟨single (encode e (trial (letter 1) s)),⟨⟨fun _ => ⟨s,rfl⟩,?_
      ⟩,?_⟩,?_⟩
    · exact fun z => False.elim (diff z)
    · exact fun z => False.elim (diff z)
    rintro _ _ (rfl|rfl)
    · exact basic _ _ _
    apply (reflect h (fewer _ _) (goodTrial _ _)).mpr
    exact succeeds (fun q => (choices e q).mp) (fewer _ _)

end F17.ContinuumRequests
