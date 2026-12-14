import FrontierResearch.ActualAnswers.Controls

namespace F17.RestrictedStep
open Tm Pure.Model Tags Tags.Boundary
open SelectedCalls (zero Sel validZero)
open SelectedAnswers (Y)
open ActualAnswers (depends input)

/-- The answer type accepts exactly the values accepted at the carrier.
    All older free type variables accept bottom alone. -/
def V (t : Ty) := interp codes onlyZero t initial
def assign (t : Ty) := extendAt 0 (V t) initial

def pulse := point (.arr [token 0] (.arr [] .ground))
def step := Algebra.step 1 Joins.identity bot
def call (r : Tm) := Algebra.useR r step bot

theorem groundAt : ap (point .ground) bot = point .ground := by
  have e : point .ground = point (.arr [] .ground) := by
    funext b; apply propext
    exact ⟨fun h => Ent.trans (Ent.arrow (a := .arr [] .ground) (b := .ground)
        (by simp [dom]) Ent.refl) h,
      fun h => Ent.trans (Ent.arrow (a := .ground) (b := .arr [] .ground)
        (by simp [dom]) Ent.refl) h⟩
  exact (congrArg (fun y => ap y bot) e).trans (supply _ _ cb (by simp [Fits]))

theorem rejects (t) : ¬ (V t).holds (point .ground) := by
  change ¬ holds codes onlyZero t initial (point .ground)
  induction t with
  | var i =>
    intro h
    change point .ground = bot at h
    have e : point .ground .ground := Ent.refl
    rw [h] at e
    exact e
  | arr a b _ ih =>
    intro h
    have e := h bot cb (basic _ _ _ _)
    rw [groundAt] at e
    exact ih e
  | all b ih =>
    intro h
    have e := h 0 rfl tiny
    rw [same,codes.zero,groundAt] at e
    exact ih e

theorem pulsePass (t σ) : holds codes onlyZero (P t) σ pulse := by
  intro i hi q
  change i = 0 at hi
  subst i
  have m : ¬ Fits (codes.get 0) [token 0] := fun e => e (token 0) (by simp)
  rw [pulse,miss _ _ (codes.valid 0) m]
  exact basic _ _ _ _

theorem hit : Square.obs pulse 1 bot = point .ground := by
  have k : Fits (codes.get 1) [token 0] := by
    intro u m
    rw [List.mem_singleton] at m
    subst u
    exact Ent.refl
  rw [Square.obs,pulse,supply _ _ (codes.valid _) k,supply _ _ cb (by simp [Fits])]

theorem erased {σ u} (pu : holds codes onlyZero Sel σ u) (t) :
    ap (ap u (tag t zero)) pulse = bot := by
  have e : tag t zero = codes.get 0 := by cases t <;> rfl
  rw [e]
  exact pu 0 rfl tiny pulse (cp _) (pulsePass _ _)

theorem stepClosed : Closed step := Algebra.stepGood _ _ Joins.ci

theorem observes {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r)
    {p} (hp : Closed p) : ap (call r) (input c p) = Square.obs p 1 bot := by
  have e : Fibre.run r bot = Fibre.run r p :=
    depends r hr.bound zero _ _ (by simp)
  rw [call,Algebra.useR,e]
  refine (Algebra.lawValue law 1 Joins.identity bot hp Joins.ci).trans ?_
  exact eval finId (closedAp (closedAp hp _) _)

theorem strict {n t c r} (hr : Has n [] r (RType t)) (law : Algebra.Law t c r) :
    ap (call r) bot = bot := by
  have z := observes hr law cb
  rw [Square.obs,apBot,apBot] at z
  funext a
  apply propext
  constructor
  · rintro ⟨us,h,k⟩
    have b : ap (call r) (input c bot) a :=
      ⟨us,h,fun u m => False.elim (k u m)⟩
    rw [z] at b
    exact b
  · intro h; exact False.elim h

theorem admitted {n t c} (hc : Has n [] c (.arr (P t) t)) :
    (V t).holds (input c pulse) :=
  closedMap hc (ρ := fun _ => pulse) (fun _ => cp _) (show onlyZero 0 from rfl)
    pulse (cp _) (pulsePass t initial)

end F17.RestrictedStep
