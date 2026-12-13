import FrontierResearch.Finite.Words

/-! Reiterate the operator P by keeping the de Bruijn index of the
answer explicit. A term argument follows each type argument. -/
namespace F17.Finite
open Pure.Model Diagonal
open Tags (Can ap cp cb bot extendAt finAp constFin)
open Joins (carrier)
open Probes (top)

def family : Nat → Nat → Ty
  | 0, j => .var j
  | d+1, j => .all (.arr (.var 0) (family d (j+1)))

def query (d) := Ty.all (.arr (family d 0) (.arr (.var 1) (.var 0)))
def body (d) := Ty.arr (query d) (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))
def N (d) := carrier (body d)

theorem familyOk (d j k) : (family d j).ok k ↔ j < k := by
  induction d generalizing j k <;> simp_all [Ty.ok,family]

theorem exposed (d j) : bare (family d j) := by
  induction d generalizing j <;> simp_all [family,bare,Ty.ok,familyOk]

theorem shape (d) : (N d).ok 0 ∧ bare (N d) := by
  simp [N,carrier,body,query,Ty.ok,bare,familyOk,exposed]

def accepts (W : Policy) (q : Can) : Nat → D → Prop
  | 0, f => q.holds f
  | d+1, f => ∀ a : Ty, a.ok 0 → ∀ p, W a p →
      ∀ x, Closed x → p.holds x → accepts W q d (ap (ap f (code a)) x)

theorem test (W d j σ f) :
    holds W (family d j) σ f ↔ accepts W (σ j) d f := by
  induction d generalizing j σ f with
  | zero => rfl
  | succ d ih =>
    exact ⟨fun h a o p b x v u => (ih _ (extendAt 0 p σ) _).mp (h a o p b x v u),
      fun h a o p b x v u => (ih _ (extendAt 0 p σ) _).mpr (h a o p b x v u)⟩

def read (x : D) : Ty → D → D
  | .arr a s, f => read x s (ap (ap f (code a)) x)
  | _, f => f

theorem readFin (x s) {f} (h : Tags.Fin f) :
    Tags.Fin (fun y => read x s (f y)) := by
  induction s generalizing f with
  | arr _ _ _ u => exact u (finAp (finAp h (constFin _)) (constFin _))
  | _ => exact h

structure Alphabet (W : Policy) (k : List Ty) : Prop where
  valid : ∀ t ∈ k, Ty.ok 0 t
  total : ∀ t ∈ k, W t top
  only : ∀ t q, W t q → t ∈ k

theorem atWord {W k q d s f} (a : Alphabet W k) (h : accepts W q d f)
    (m : s ∈ words k d) {x} (v : Closed x) : q.holds (read x s f) := by
  induction d generalizing s f with
  | zero => simp [words] at m; subst s; exact h
  | succ d ih =>
    obtain ⟨t,b,u,g,rfl⟩ := step.mp m
    rw [read]
    exact ih (s := u) (h _ (a.valid _ b) _ (a.total _ b) x v trivial) g

end F17.Finite
