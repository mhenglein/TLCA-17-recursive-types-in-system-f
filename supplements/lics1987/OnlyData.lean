import LICS1987

/- A boundary of the printed test, independent of word transfer.
   Read types as propositions to rule out CLOSED inputs for Z at any
   closed carrier admitting a closed recursor of the right type.
   No assumption about program equality enters this argument. -/
namespace Page31.Data
open F17
set_option autoImplicit false

def push (P : Prop) (ρ : Nat → Prop) : Nat → Prop
  | 0 => P
  | i+1 => ρ i

def holds : Ty → (Nat → Prop) → Prop
  | .var i, ρ => ρ i
  | .arr a b, ρ => holds a ρ → holds b ρ
  | .all a, ρ => ∀ P : Prop, holds a (push P ρ)

theorem lift (a : Ty) {ρ σ : Nat → Prop} {k : Nat}
    (h : ∀ i, σ (if i < k then i else i+1) = ρ i) :
    holds (a.liftAt k) σ = holds a ρ := by
  induction a generalizing k ρ σ with
  | var i => exact h i
  | arr _ _ f g => simp only [Ty.liftAt, holds, f h, g h]
  | all _ ih =>
    simp only [Ty.liftAt, holds]
    apply congrArg (fun f : Prop → Prop => ∀ P, f P)
    funext P
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      have t := h i
      by_cases e : i < k <;> simp [push, e] at t ⊢ <;> exact t

theorem shift (a : Ty) (ρ : Nat → Prop) (P : Prop) :
    holds (a.liftAt 0) (push P ρ) = holds a ρ := lift a (fun _ => rfl)

theorem subst (a : Ty) {ρ σ : Nat → Prop} {u : Ty} {k : Nat}
    (h : ∀ i, holds (Ty.put k u (.var i)) ρ = σ i) :
    holds (Ty.put k u a) ρ = holds a σ := by
  induction a generalizing k u ρ σ with
  | var i => exact h i
  | arr _ _ f g => simp only [Ty.put, holds, f h, g h]
  | all _ ih =>
    simp only [Ty.put, holds]
    apply congrArg (fun f : Prop → Prop => ∀ P, f P)
    funext P
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      have t := h i
      by_cases e : i < k
      · simpa [Ty.put, push, holds, e] using t
      by_cases q : i = k
      · simpa [Ty.put, push, e, q, shift] using t
      simp only [Ty.put, Nat.succ_lt_succ_iff, e, Nat.succ.injEq, q, if_false, holds,
        Nat.add_sub_cancel, show push P σ (i+1) = σ i from rfl] at t ⊢
      cases i with
      | zero => omega
      | succ i => exact t

theorem sound {m : Tm} {n : Nat} {Γ : List Ty} {a : Ty} (t : Has n Γ m a)
    (ρ : Nat → Prop) (h : ∀ b ∈ Γ, holds b ρ) : holds a ρ := by
  induction t generalizing ρ with
  | var e =>
    obtain ⟨i,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact h _ (List.getElem_mem i)
  | app _ _ f g => exact f ρ h (g ρ h)
  | lam _ _ f =>
    intro l
    apply f ρ
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact l
    · exact h _ hb
  | @inst n Γ m u b _ _ f =>
    have eq : holds (Ty.put 0 u b) ρ = holds b (push (holds u ρ) ρ) := by
      apply subst
      intro i
      cases i <;> rfl
    rw [eq]
    exact f ρ h (holds u ρ)
  | gen _ f =>
    intro P
    apply f (push P ρ)
    intro b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    rw [shift]
    exact h _ hv

-- A recursor can be used at False. Its step can feed the recursive
-- result function to q. Thus S is false, and so is Z(S).
theorem noData {s : Ty} {r p : Tm} (hr : Has 0 [] r (recType s)) :
    ¬ Has 0 [] p (body s) := by
  intro hp
  let ρ : Nat → Prop := fun _ => False
  have r' := sound hr ρ (by simp)
  have p' := sound hp ρ (by simp)
  simp only [recType, stepType, body, holds, shift, Ty.liftAt, push,
    Nat.not_lt_zero, if_false] at r' p'
  have ns : holds s ρ → False := r' False (fun _ _ recCall q => q False recCall)
  exact p' False ns

theorem controlHasNoInput {p : Tm} : ¬ Has 0 [] p (body O) :=
  noData control.2.1

#print axioms lift
#print axioms shift
#print axioms subst
#print axioms sound
#print axioms noData
#print axioms controlHasNoInput
end Page31.Data
