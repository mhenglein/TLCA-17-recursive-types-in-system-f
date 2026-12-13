import FrontierResearch.Rectangles.Stable

/-! A bad site fails both tests. The statement records the local
context and actual receiving binder. No prior bound or list is part of
the condition on the program. -/
namespace F17.Rectangles
open Pure.Model Square Fibre Instances

def supported (k : Nat) (a b : Ty) :=
  (∃ j, a = .var j) ∨
  (∃ v m, stable m v ∧ a = raiseBy k v) ∨
  (∃ m, receiver m b)

def bad (k n : Nat) (Γ : List Ty) : Tm → Prop
  | .var _ => False
  | .app f x => bad k n Γ f ∨ bad k n Γ x
  | .lam a t => bad k n (a :: Γ) t
  | .inst f a => bad k n Γ f ∨ (∃ b, Has n Γ f (.all b) ∧ ¬ supported k a b)
  | .gen t => bad (k+1) (n+1) (Γ.map (Ty.liftAt 0)) t

theorem Spine.increase {m j b} (h : Spine m j b) {r} (s : m ≤ r) : Spine r j b := by
  induction h generalizing r with
  | positive a => exact .positive a
  | take _ ih =>
    cases r with
    | zero => omega
    | succ n => exact .take (ih (Nat.le_of_succ_le_succ s))
  | skip a _ ih => exact .skip a (ih s)
  | enter _ ih => exact .enter (ih s)

theorem receiver.increase {m b} (h : receiver m b) {r} (s : m ≤ r) : receiver r b :=
  h.imp_right (fun a => a.increase s)

theorem stable.increase {m t} (h : stable m t) {r} (s : m ≤ r) : stable r t := by
  induction t with
  | var => trivial
  | arr _ _ ha hb => exact ⟨ha h.1,hb h.2⟩
  | all _ ih => exact ⟨receiver.increase h.1 s,ih h.2⟩

/-- A common test works once both the number of pairs and the
collection of fixed arguments are large enough. -/
def Eventually (p : Nat → List Ty → Prop) :=
  ∃ m : Nat, ∃ us : List Ty, ∀ r vs, m ≤ r → (∀ u ∈ us, u ∈ vs) → p r vs

variable {p q : Nat → List Ty → Prop}

theorem Eventually.map (a : Eventually p) (f : ∀ m us, p m us → q m us) :
    Eventually q := by
  obtain ⟨m,us,t⟩ := a
  exact ⟨m,us,fun r vs g l => f r vs (t r vs g l)⟩

theorem Eventually.both (a : Eventually p) (b : Eventually q) :
    Eventually (fun r vs => p r vs ∧ q r vs) := by
  obtain ⟨m,us,t⟩ := a
  obtain ⟨n,vs,w⟩ := b
  refine ⟨max m n,us ++ vs,fun r xs g l => ?_⟩
  exact ⟨t _ _ (by omega) (fun _ h => l _ (List.mem_append_left _ h)),
    w _ _ (by omega) (fun _ h => l _ (List.mem_append_right _ h))⟩

theorem Eventually.witness (a : Eventually p) : ∃ m us, p m us := by
  obtain ⟨m,us,t⟩ := a
  exact ⟨m,us,t _ _ (Nat.le_refl _) (fun _ h => h)⟩

def permits (k : Nat) (a b : Ty) (m : Nat) (us : List Ty) :=
  (∃ j, a = .var j) ∨
  (∃ v ∈ us, stable m v ∧ a = raiseBy k v) ∨
  receiver m b

theorem collect {k a b} (h : supported k a b) : Eventually (permits k a b) := by
  rcases h with v | ⟨t,m,p,e⟩ | ⟨m,p⟩
  · exact ⟨0,[],fun _ _ _ _ => .inl v⟩
  · exact ⟨m,[t],fun _ _ g l => .inr (.inl ⟨t,l t (by simp),stable.increase p g,e⟩)⟩
  · exact ⟨m,[],fun _ _ g _ => .inr (.inr (receiver.increase p g))⟩

end F17.Rectangles
