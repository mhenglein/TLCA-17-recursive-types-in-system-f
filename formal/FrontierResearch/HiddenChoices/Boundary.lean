import FrontierResearch.HiddenChoices.Failure

namespace F17.HiddenChoices
open ContinuumRequests
open Growth (letter)
open Instances (sign)
open Diagonal (code)
open FiniteSpecialisation.Relative (T)

def admissible (d : Nat) (t : Ty) := sign false 0 t ∨ domains 0 (d+1) t

def check (p : Bool) (d : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => check (!p) d a ∧ check p d b
  | .all t => (p = false → admissible d t) ∧ check p (d+1) t

def easy : Ty → Prop
  | .var _ => True
  | .arr a b => check true 0 a ∧ easy b
  | .all b => easy b

variable {W : Policy} (w : prepared W) (o : ∀ q, W (letter 1) q ↔ atTrial q)
variable {σ τ : Assignment} {s : Palette} {d : Nat}

include w o

theorem recover {t x} (e : ¬ exceptional W σ s) (g : follows d σ τ)
    (a : admissible d t) (i) (p : ∀ q, remove W s i q → holds W t (extendAt 0 q τ) x)
    (q) (v : W i q) : holds W t (extendAt 0 q τ) x := by
  by_cases h : i = letter 1
  · subst i
    by_cases u : q = allOf s
    · subst q
      rcases a with b|b
      · apply (vary (W:=W) (d:=top) (fun _ _ => trivial) t τ 0 x).2 b
        apply p top
        refine ⟨(o _).mpr (.inl rfl),fun _ z => ?_⟩
        have k : top.holds (replyAt s handler) := trivial
        rw [z] at k
        exact k.alarm (fullAlarm s)
      apply restore w g b e
      intro u m n
      apply p
      exact ⟨(o _).mpr (.inr (.inr ⟨s,u,m,rfl⟩)),fun _ z => n (sameSet z)⟩
    exact p _ ⟨v,fun _ => u⟩
  exact p _ ⟨v,fun m => False.elim (h m)⟩

theorem move (e : ¬ exceptional W σ s) (t x) (g : follows d σ τ) :
    (check true d t → holds W t τ x → holds (remove W s) t τ x) ∧
    (check false d t → holds (remove W s) t τ x → holds W t τ x) := by
  induction t generalizing d τ x with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr _ _ p q =>
    constructor
    · exact fun a h y v u => (q _ g).1 a.2 (h y v ((p _ g).2 a.1 u))
    · exact fun a h y v u => (q _ g).2 a.2 (h y v ((p _ g).1 a.1 u))
  | all _ ih =>
    constructor
    · exact fun a h i v q u => (ih _ (follow g q)).1 a.2 (h i v q u.1)
    · intro a h i v
      apply recover w o e g (a.1 rfl)
      exact fun q u => (ih _ (follow g q)).2 a.2 (h i v q u)

theorem scarce {t x} (a : easy t) (f : ¬ holds W t σ x) :
    sparse (fun s => holds (remove W s) t σ x) := by
  induction t generalizing σ x with
  | var => exact atMostOne (fun _ _ y _ => False.elim (f y))
  | arr b t _ ih =>
    have v : ∃ y, good y ∧ holds W b σ y ∧ ¬ holds W t σ (act x y) := by
      apply Classical.byContradiction
      intro z
      exact f fun y u h => Classical.byContradiction fun j => z ⟨y,u,h,j⟩
    obtain ⟨y,u,h,j⟩ := v
    obtain ⟨p,l,lookup⟩ := union (rare W σ) (ih a.2 j)
    refine ⟨p,l,fun s r => lookup s ?_⟩
    by_cases e : exceptional W σ s
    · exact Or.inl e
    exact .inr (r y u ((move w o e b y (show follows 0 σ σ from fun _ => rfl)).1 a.1 h))
  | all t ih =>
    have v : ∃ b : Ty, b.ok 0 ∧ ∃ q, W b q ∧
        ¬ holds W t (extendAt 0 q σ) (act x (diag (code b))) := by
      apply Classical.byContradiction
      intro z
      exact f fun b k q u => Classical.byContradiction fun j => z ⟨b,k,q,u,j⟩
    obtain ⟨b,k,q,u,j⟩ := v
    have z : sparse (fun s => q = allOf s) :=
      atMostOne (fun _ _ m n => sameSet (m.symm.trans n))
    obtain ⟨p,l,lookup⟩ := union z (ih a j)
    refine ⟨p,l,fun s r => lookup s ?_⟩
    by_cases e : q = allOf s
    · exact Or.inl e
    exact .inr (r b k q ⟨u,fun _ => e⟩)

omit w o in
theorem obstruction {n e d} (a : Ty.ok 0 n) (h : Embeds 0 (T n) n e d) : ¬ easy n := by
  intro g
  obtain ⟨f,p⟩ := forced a h
  obtain ⟨s,k⟩ := outside (scarce (equipped e) (oneAt e) g f)
  exact k (p s)

end F17.HiddenChoices
