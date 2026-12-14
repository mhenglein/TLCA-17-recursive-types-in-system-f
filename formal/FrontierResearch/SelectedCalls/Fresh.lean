import FrontierResearch.SelectedCalls.Law

namespace F17.SelectedCalls
open Pure.Model Tags Tags.Boundary Tm

/-- At free type variables allow everything. At a universal the only type
    tag ever supplied is bottom, but the predicate may be arbitrary. -/
def unrestricted : Assignment := fun _ => ⟨fun _ => True,trivial⟩
def zero : Env := fun _ => bot
theorem validZero : Valid zero := fun _ => cb
theorem allowedZero : Allowed codes onlyZero zero := fun _ => ⟨0,rfl,rfl⟩

/-- Even an empty System F type has a nonbottom semantic test value in
    this world. No closed System F inhabitant is inferred. -/
theorem passes (t : Ty) : holds codes onlyZero t unrestricted (point (test t)) := by
  induction t with
  | var => trivial
  | arr a b _ ih =>
    intro x hx _
    rw [test,supply _ _ hx (by simp [Fits])]
    exact ih
  | all b =>
    intro i hi c
    change i = 0 at hi
    subst i
    have m : ¬ Fits (codes.get 0) [token (count b)] :=
      fun e => e (token (count b)) (by simp)
    rw [test,miss _ _ (codes.valid 0) m]
    exact basic _ _ _ _

theorem distinct (t : Ty) : point (test t) ≠ bot := by
  intro e
  have h : point (test t) (test t) := Ent.refl
  rw [e] at h
  exact h

theorem cleared {σ : Assignment} {u} (p : holds codes onlyZero Sel σ u) (t : Ty) :
    ap (ap u (tag t zero)) bot = bot := by
  have e : tag t zero = codes.get 0 := by cases t <;> rfl
  rw [e]
  exact p 0 rfl tiny bot cb (basic _ _ _ _)

/-- In x : T, p : P T and any extra context, no typed selector,
    even one built using x and p, selects x on the variable payload. -/
theorem fresh {n Γ t s} (h : Has n (t :: P t :: Γ) s Sel) :
    ¬ Conv (child s t (var 1)) (var 0) := by
  let ρ := push (point (test t)) zero
  have v : Valid ρ := validZero.pushD (cp _)
  have m : Matches codes onlyZero unrestricted (t :: P t :: Γ) ρ := by
    intro i a hi
    cases i with
    | zero => simp at hi; subst a; exact passes t
    | succ i => exact basic _ _ _ _
  have p := fundamental h (show onlyZero 0 from rfl) validZero v allowedZero m
  intro e
  exact distinct t ((sound e validZero v).symm.trans (cleared p t))

end F17.SelectedCalls
