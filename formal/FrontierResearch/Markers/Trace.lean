import FrontierResearch.Markers.Count

/-! Follow the choices in a single failed test. The two lists of term
arguments can differ. Their lists of type indices coincide. -/
namespace F17.Markers
open Pure.Model
open Positions (Assignment check Can insertAt bit σ call)
open Tags (ap codes count uniform World)

inductive Trace (W : World) :
    Ty → Assignment → List Nat → List D → List D → Can → Prop where
  | stop (ρ i) : Trace W (.var i) ρ [] [] [] (ρ i)
  | term {a b ρ is us vs c x y} :
      uniform true a → Closed x → Closed y → check (test W) a ρ x y →
      Trace W b ρ is us vs c → Trace W (.arr a b) ρ is (x::us) (y::vs) c
  | type {b ρ is us vs c i q} :
      includeTag W i q → Trace W b (insertAt 0 q ρ) is us vs c →
      Trace W (.all b) ρ (i::is) (codes.get i::us) (codes.get i::vs) c

variable {W : World} {t ρ is us vs c x y}

theorem Trace.routes (p : Trace W t ρ is us vs c) :
    Route t is us ∧ Route t is vs := by
  induction p with
  | stop => exact ⟨.stop _,.stop _⟩
  | term _ cx cy _ _ ih => exact ⟨.term cx ih.1,.term cy ih.2⟩
  | type _ _ ih => exact ⟨.type _ ih.1,.type _ ih.2⟩

theorem Trace.sound (p : Trace W t ρ is us vs c) (h : check (test W) t ρ x y) :
    c.rel (call x us) (call y vs) := by
  induction p generalizing x y with
  | stop => exact h
  | term _ cx cy a _ ih => exact ih (h _ _ cx cy a)
  | type a _ ih => exact ih (h _ _ a)

theorem trace (p : Shape t) (h : ¬ check (test W) t ρ x y) :
    ∃ is us vs c, Trace W t ρ is us vs c ∧ ¬ c.rel (call x us) (call y vs) := by
  induction p generalizing ρ x y with
  | var i => exact ⟨[],[],[],ρ i,.stop _ _,h⟩
  | arr _ s _ ih =>
    simp only [check,Fibre.arrow] at h
    obtain ⟨u,v,cu,cv,r,a⟩ := by
      simpa only [Classical.not_forall,not_imp] using h
    obtain ⟨is,us,vs,c,q,f⟩ := ih a
    exact ⟨_,_,_,_,.term s cu cv r q,f⟩
  | all _ ih =>
    simp only [check] at h
    obtain ⟨i,d,l,a⟩ := by
      simpa only [Classical.not_forall,not_imp] using h
    obtain ⟨is,us,vs,c,q,f⟩ := ih a
    exact ⟨_,_,_,_,.type l q,f⟩

theorem Trace.allowed (p : Trace W t ρ is us vs c) {j} (m : j+1 ∈ is) : W (j+1) := by
  induction p with
  | stop => contradiction
  | term _ _ _ _ _ ih => exact ih m
  | type e _ ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact (e.resolve_left (Nat.succ_ne_zero _)).1
    · exact ih h

theorem Trace.drop {k j} (p : Trace (all k) t ρ is us vs c) (m : j+1 ∉ is) :
    Trace (without k j) t ρ is us vs c := by
  induction p with
  | stop => exact .stop _ _
  | term s cx cy a _ ih => exact .term s cx cy ((variance _ _ _ _ _ _).1 s a) (ih m)
  | type e _ ih =>
    simp only [List.mem_cons,not_or] at m
    exact .type (e.imp_right (fun a => ⟨⟨a.1,Ne.symm m.1⟩,a.2⟩)) (ih m.2)

theorem noZero {k} (h : Complete k is) (e : is.length = k) : 0 ∉ is := by
  intro m
  have sub : List.range (k+1) ⊆ is := by
    intro i hi
    cases i with
    | zero => exact m
    | succ j => exact h j (Nat.lt_of_succ_lt_succ (List.mem_range.mp hi))
  have u := List.nodup_range.length_le_of_subset sub
  rw [List.length_range,e] at u
  exact Nat.not_succ_le_self _ u

theorem Trace.privateTest {k} (p : Trace (all k) t ρ is us vs c)
    (z : 0 ∉ is) (e : ρ = σ) :
    c = bit ∧ ∀ x y, privateOnly k t x y → bit.rel (call x us) (call y vs) := by
  induction p with
  | stop => subst_vars; exact ⟨rfl,fun _ _ h => h⟩
  | term _ cx cy a _ ih =>
    subst_vars
    obtain ⟨d,u⟩ := ih z rfl
    exact ⟨d,fun _ _ h => u _ _ (h _ _ cx cy a)⟩
  | @type b ρ is us vs c i q r _ ih =>
    simp only [List.mem_cons,not_or] at z
    obtain ⟨m,rfl⟩ := r.resolve_left (Ne.symm z.1)
    obtain ⟨d,u⟩ := ih z.2 (by rw [e,fresh])
    cases i with
    | zero => exact False.elim (z.1 rfl)
    | succ j => exact ⟨d,fun _ _ h => u _ _ (h j m)⟩

end F17.Markers
