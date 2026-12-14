import FrontierResearch.StagedRequests.Request

namespace F17.StagedRequests
open Growth FiniteSpecialisation.Relative
open Diagonal (code)
open Tags (bot cp)
open PositiveRequests (dispatch atCode atBot)

def one (i : Ty) : Can :=
  ⟨fun _ x => x = diag bot ∨ x = diag (code i),fun _ => .inl rfl,fun _ h => h⟩

def selects (W : Policy) (b : Ty) (s : Ty → Prop) :=
  (∀ q, W b q → ∃ i, s i ∧ q.holds 0 (diag (code i))) ∧ (∀ i, s i → W b (one i))

def table (f : Ty → Row) : Row := fun j => dispatch (fun i => f i j)
def choose (e b f) := encode e (request b (table f) (diag bot))

theorem selectAt {f i} : act (table f) (diag (code i)) = f i :=
  funext fun _ => atCode _ _

theorem anyPass {n e d b W s f m} (h : Embeds 0 (T n) n e d)
    (hb : Ty.ok 0 b) (p : free W) (a : selects W b s) (hf : ∀ i, good (f i)) :
    holds W n initial m (choose e b f) ↔ ∃ i, s i ∧ holds W n initial m (f i) := by
  have u : good (table f) := fun j => PositiveRequests.closed (fun i => hf i j)
  rw [choose,exactChoice h hb p u goodBot]
  constructor
  · rintro ⟨q,hq,j,_⟩
    obtain ⟨i,v,k⟩ := a.1 q hq
    have y := j m (Nat.le_refl _) (diag (code i)) (fun _ => cp _) (q.later (Nat.zero_le _) k)
    rw [selectAt] at y
    exact ⟨i,v,y⟩
  · rintro ⟨i,v,y⟩
    refine ⟨one i,a.2 i v,?_,?_⟩
    · rintro r l _ _ (rfl|rfl)
      · rw [show act (table f) (diag bot) = diag bot from funext fun _ => atBot _]
        exact basic _ _ _ _
      rw [selectAt]
      exact later l y
    · intro _ _ _ _ _ _ _ _ _ _ _
      rw [actBot,actBot]
      exact (one _).base _

end F17.StagedRequests
