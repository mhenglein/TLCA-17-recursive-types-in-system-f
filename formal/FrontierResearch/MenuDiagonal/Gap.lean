import FrontierResearch.MenuDiagonal.Least

/-! The least predicate above is literally different from every
closed type interpretation, even restricted to closed graphs. -/
namespace F17.MenuDiagonal.Raw
open Pure.Model Diagonal
open Tags (Can initial ap bot cb point cp token)
open Fibre (hi hiAp)

def z := point (token 0)
def v := point (.arr [token 0] .ground)

theorem unmarked {x : D} (u : Closed x) (b : x ≠ hi) : ap z x = bot := by
  apply Tags.miss _ _ u
  intro s
  have t := s .ground (by simp)
  exact b (funext fun a => propext ⟨fun _ => Square.greatest a,fun k => u k t⟩)

theorem legal {W : Policy} {i n : Ty} (o : i.ok 0) (m : W i Tags.tiny)
    (s : n.ok 0) : J W n z := by
  cases n with
  | var j => exact False.elim (Nat.not_lt_zero _ s)
  | arr a b =>
    intro x u p
    have k : x ≠ hi := by rintro rfl; exact rejects o m _ p
    rw [unmarked u k]
    exact basic _ _ _
  | all b =>
    intro t _ _ _
    have k : code t ≠ hi := by
      intro e
      have y : code t (key (.arr t t)) := by rw [e]; exact Square.greatest _
      have d := (hit _ _).mp y
      have a := congrArg sizeOf d
      simp at a
    rw [unmarked (show Closed (code t) from cp _) k]
    exact basic _ _ _

theorem vvHigh : ap v v = hi := by
  have t : v (token 0) := Ent.arrow (a := .arr [token 0] .ground) (b := token 0)
    (fun a h => by
      have k : a = token 0 := by simpa [dom] using h
      subst a
      exact ⟨.ground,by simp [token,dom],Square.greatest _⟩) .refl
  exact Tags.supply _ _ (cp _) (by simpa [Fits] using t)

theorem outside (W F σ) : ¬ (least W F σ).holds z := by
  have k : v ≠ hi := by
    intro e
    have g : v .ground := by rw [e]; exact Ent.refl
    obtain ⟨_,p,_⟩ := (view g).1 (token 0) (by simp [dom])
    contradiction
  let q : Can := ⟨fun x => x = bot ∨ ∃ p, Closed p ∧ x = ap C p,Or.inl rfl⟩
  intro t
  rcases t q (fun p a _ => Or.inr ⟨p,a,rfl⟩) with h|⟨p,u,h⟩
  · exact (show bot (token 0) from h ▸ (show z (token 0) from Ent.refl))
  have b := unmarked (show Closed v from cp _) k
  rw [h,make u,put,Tags.eval (putFin _) (show Closed v from cp _),vvHigh,hiAp u] at b
  exact (show bot .ground from b ▸ (show hi .ground from Ent.refl))

theorem gap {W : Policy} {i : Ty} (o : i.ok 0) (m : W i Tags.tiny) :
    Closed z ∧ (∀ n : Ty, n.ok 0 → J W n z) ∧ ∀ F σ, ¬ (least W F σ).holds z :=
  ⟨cp _,fun _ => legal o m,outside W⟩

end F17.MenuDiagonal.Raw
