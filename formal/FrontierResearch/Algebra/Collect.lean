import FrontierResearch.Algebra.Bound

/-! Extract the common finite list from the programs.
An exception is a compound instance that is not a weakened copy
of a fixed type with the single-sign property. -/
namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)

def outside (k : Nat) (a : Ty) : Prop :=
  (∀ i, a ≠ .var i) ∧ ∀ u, uniform u → a ≠ raiseBy k u

def exception (k : Nat) : Tm → Prop
  | .var _ => False
  | .app f x => exception k f ∨ exception k x
  | .lam _ b => exception k b
  | .inst f a => exception k f ∨ outside k a
  | .gen b => exception (k+1) b

theorem larger {vs us : List Ty} (s : ∀ u ∈ us, u ∈ vs) {k m} (h : uses us k m) :
    uses vs k m := by
  induction m generalizing k with
  | var => trivial
  | app _ _ hf hx => exact ⟨hf h.1,hx h.2⟩
  | lam _ _ hb => exact hb h
  | gen _ hb => exact hb h
  | inst _ _ hf =>
    refine ⟨hf h.1,?_⟩
    rcases h.2 with v|⟨u,m,p,e⟩
    · exact Or.inl v
    · exact Or.inr ⟨u,s _ m,p,e⟩

theorem collect {m k} (h : ¬ exception k m) : ∃ us, uses us k m := by
  induction m generalizing k with
  | var => exact ⟨[],trivial⟩
  | app _ _ hf hx =>
    obtain ⟨us,a⟩ := hf (fun e => h (Or.inl e))
    obtain ⟨vs,b⟩ := hx (fun e => h (Or.inr e))
    exact ⟨us ++ vs,larger (fun _ e => List.mem_append_left _ e) a,
      larger (fun _ e => List.mem_append_right _ e) b⟩
  | lam _ _ hb => exact hb h
  | gen _ hb => exact hb h
  | inst f t hf =>
    obtain ⟨us,a⟩ := hf (fun e => h (Or.inl e))
    by_cases v : ∃ i, t = Ty.var i
    · exact ⟨us,a,Or.inl v⟩
    have o : ∃ u, uniform u ∧ t = raiseBy k u := by
      apply Classical.byContradiction
      intro no
      exact h (Or.inr ⟨fun i e => v ⟨i,e⟩,fun u p e => no ⟨u,p,e⟩⟩)
    obtain ⟨u,p,e⟩ := o
    exact ⟨u :: us,larger (fun _ r => List.mem_cons_of_mem _ r) a,
      Or.inr ⟨u,by simp,p,e⟩⟩

theorem required {c d : Tm} (h : ∀ us, uses us 0 c → uses us 0 d → False) :
    exception 0 c ∨ exception 0 d := by
  by_cases a : exception 0 c
  · exact Or.inl a
  by_cases b : exception 0 d
  · exact Or.inr b
  obtain ⟨us,u⟩ := collect a
  obtain ⟨vs,v⟩ := collect b
  exact False.elim (h (us ++ vs)
    (larger (fun _ e => List.mem_append_left _ e) u)
    (larger (fun _ e => List.mem_append_right _ e) v))

theorem maps {n t c d} (h : Embeds n (P t) t c d) : exception 0 c ∨ exception 0 d :=
  required (fun _ u p => Instances.exclude u p h)

theorem programs {n t c r} (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (h : Law t c r) : exception 0 c ∨ exception 0 r :=
  required (fun _ u p => exclude hc hr u p h)

end F17.Algebra
