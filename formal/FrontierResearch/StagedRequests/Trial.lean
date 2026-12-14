import FrontierResearch.StagedRequests.Selection

/-! The existing countable probe applies directly to H(T).
All term arguments of the handler can be bottom. -/
namespace F17.StagedRequests
open Pure.Model Growth FiniteSpecialisation.Relative
open Diagonal (code key hit)
open Tags (bot cp token)

variable {W : Policy} {i n : Ty} {m : Nat}

theorem acceptsProbe (a : ∀ t, W t top) (r : ∀ q, W i q → reduced q) :
    holds W (T n) initial m (probe i) := by
  intro s _ t _ q v k _ x c h
  have e : act (act (probe i) (diag (code t))) x = fun j => gather i (code t) (x j) :=
    funext fun j => inspect i t j (c j)
  rw [e]
  by_cases b : t = i
  · subst t
    rcases r _ v with rfl|⟨u,rfl⟩
    · trivial
    have z (d) : (band u).holds k (fun j => ask (x j) d) :=
      h k (Nat.le_refl _) _ (allowedLetter d) top (a _)
        k (Nat.le_refl _) _ goodBot (basic _ _ _ _)
        k (Nat.le_refl _) _ goodBot (basic _ _ _ _)
        k (Nat.le_refl _) _ goodBot (basic _ _ _ _)
    constructor
    · rintro d ⟨y,g,w⟩
      exact ⟨y,g,(z g).1 _ w⟩
    rintro d k' f ⟨_,g,w⟩
    exact (z g).2 d k' f w
  have eq : (fun j => gather i (code t) (x j)) = diag bot := by
    funext j u
    exact propext ⟨fun z => False.elim (b ((hit _ _).mp z.1)),fun y => False.elim y⟩
  rw [eq]
  exact q.base _

theorem handlerAt : holds W (RAlg (n.liftAt 0) a) (extendAt 0 full initial) m handler := by
  intro _ _ t _ _ _ _ _ x c _ _ _ y d _ k _ z h _
  have v : act (act (act (act handler (diag (code t))) x) y) z =
      fun j => reply j (code t) := funext fun j => invoke t j (c j) (d j) (h j)
  rw [v]
  exact replyPasses t k

theorem rejectsProbe (o : i.ok 0) (v : W i full) : ¬ holds W (T n) initial m (probe i) := by
  intro h
  obtain ⟨b,k⟩ := missing (h m (Nat.le_refl _) i o full v m (Nat.le_refl _)
    handler handlerClosed handlerAt)
  exact k b (Nat.le_refl _) (succeeds _ _)

end F17.StagedRequests
