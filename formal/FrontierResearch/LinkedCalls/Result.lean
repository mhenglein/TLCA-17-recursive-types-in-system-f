import FrontierResearch.LinkedCalls.Failure

namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (extendAt ap cp eval cb bot initial)
open Interaction (recursion)

theorem trace {n w} (o : Ty.ok 0 n) (e : w ≠ Fibre.hi) {z k Γ m t}
    (p : Form z k Γ m t) {τ σ ρ} (h : Context n w Γ τ σ ρ)
    (miss : ¬ contains (external n) k Γ m) (no : ¬ find (live n w) k Γ m) :
    if z then holds (main n w) t σ (val m (coded τ) ρ) else ready n w τ σ ρ k Γ m t := by
  induction p generalizing τ σ ρ with
  | var g => exact good (h.matchesEnv _ _ g)
  | app p s l r =>
    exact byTerm e h p s (fun t => miss (.inr t)) (fun t => no (.inr (.inr t)))
      (l h (fun t => miss (.inl t)) (fun t => no (.inl t)))
      (r h (fun t => miss (.inr t)) (fun t => no (.inr (.inl t))))
  | inst p s l =>
    exact byType o e h p s (fun t => miss (.inr ⟨_,p.typed,t⟩))
      (l h (fun t => miss (.inl t)) no)
  | lam _ _ ih =>
    intro x c y
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) c]
    refine ih ⟨h.legal,h.agrees,h.valid.pushD c,?_,h.bounded,h.zero.push _ _⟩ miss no
    intro j t u
    cases j with
    | zero => simp at u; subst t; exact y
    | succ j => exact h.matchesEnv _ _ u
  | gen _ ih =>
    intro j ok q yes
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code j) from cp _),envEq]
    refine ih ⟨?_,?_,h.valid,?_,h.bounded.extend _,h.zero.lift⟩ miss no
    · intro x; cases x with
      | zero => exact ok
      | succ x => exact h.legal x
    · intro x; cases x with
      | zero => exact yes
      | succ x => exact h.agrees x
    · intro y t g
      rw [List.getElem?_map] at g
      obtain ⟨a,x,rfl⟩ := Option.map_eq_some_iff.mp g
      rw [weaken]
      exact h.matchesEnv _ _ x
  | input g _ => exact h.matchesEnv _ _ g
  | atom _ ih =>
    have g : ready _ _ _ _ _ _ _ _ _ := ih h miss no
    obtain ⟨d,s⟩ := g.1
    obtain ⟨i,t⟩ := available h.bounded n d
    exact s i t

theorem constructor {n a c} (o : Ty.ok 0 n) (p : Form true 0 [] c (.arr a n))
    (miss : ¬ contains (external n) 0 [] c) (no : ¬ find (live n (start n c)) 0 [] c) :
    holds (main n (start n c)) n initial (start n c) := by
  have e := Diagonal.distinct p.typed
  cases p with
  | input _ len => simp at len
  | lam _ body =>
    conv => rhs; unfold start raw; rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb]
    refine trace o e body (τ := base n) (σ := initial) (ρ := push bot Stream.Raw.empty) ?_ miss no
    refine ⟨legalBase n,fun _ u => False.elim ((differs n).2 u),Stream.Raw.valid.pushD cb,
      ?_,⟨width (other n),fun _ => Nat.le_refl _⟩,⟨0,rfl,rfl⟩⟩
    intro j t g
    cases j with
    | zero => exact basic _ _ _
    | succ j => simp at g

theorem necessary {n a c r f} (o : Ty.ok 0 n) (p : Form true 0 [] c (.arr a n))
    (z : Has 0 [] r (recursion n f)) (law : Algebra.Law n c r) :
    find (live n (start n c)) 0 [] c ∨ contains (external n) 0 [] c ∨ atSite n true r := by
  by_cases recurs : atSite n true r
  · exact .inr (.inr recurs)
  by_cases ext : contains (external n) 0 [] c
  · exact .inr (.inl ext)
  exact .inl (Classical.byContradiction fun no =>
    failure o p.typed z law recurs (constructor o p ext no))

theorem noExternal {n} (h : ∀ a, pattern n a → internal a) (m k Γ) :
    ¬ contains (external n) k Γ m := by
  induction m generalizing k Γ with
  | var => exact id
  | app _ _ p q => exact fun e => e.elim (p _ _) (q _ _)
  | lam _ _ p | gen _ p => exact p _ _
  | inst _ _ p =>
    rintro (v|⟨_,_,s,t,_⟩)
    · exact p _ _ v
    · exact t (h _ s)

theorem returning {b a c r f} (o : Ty.ok 0 (.all b)) (e : Returning.endsAt 0 b)
    (p : Form true 0 [] c (.arr a (.all b))) (z : Has 0 [] r (recursion (.all b) f))
    (law : Algebra.Law (.all b) c r) :
    find (live (.all b) (start (.all b) c)) 0 [] c ∨ atSite (.all b) true r := by
  refine Or.imp_right (fun q => q.resolve_left (noExternal ?_ _ _ _)) (necessary o p z law)
  rintro a ⟨v,τ,h,u⟩
  cases a with
  | var => exact False.elim (v ⟨_,rfl⟩)
  | arr => contradiction
  | all a => exact .inl (filledEnd h _ 1 (Nat.zero_lt_succ _) (by rwa [Ty.all.inj u]))

theorem required {n a c r f} (o : Ty.ok 0 n) (u : rigid n) (p : Form true 0 [] c (.arr a n))
    (z : Has 0 [] r (recursion n f)) (law : Algebra.Law n c r) :
    find (live n (start n c)) 0 [] c :=
  (necessary o p z law).resolve_right (fun q =>
    q.elim (noExternal (fun a g => (u a g).symm ▸ bound o) _ _ _) (impossible u r 0 []))

theorem convertible {n c r c' a f} (o : Ty.ok 0 n) (u : bare n)
    (hc : Has 0 [] c (.arr a n)) (hr : Has 0 [] r (recursion n f))
    (law : Algebra.Law n c r) (p : Form true 0 [] c' (.arr a n)) (ec : Conv c c') :
    linked n c' :=
  map (fun _ _ _ _ => live.pair)
    (required o (Diagonal.unique u) p hr (BoundArguments.change hc hr p.typed hr law ec .refl))

end F17.LinkedCalls
