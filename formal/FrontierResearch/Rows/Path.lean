import FrontierResearch.Rows.Typing

/-! A list of answer inputs. An ordinary argument has type B.
A polymorphic argument introduces a fresh Z and takes an input of type Z.
Only the latter contributes to depth. -/
namespace F17.Rows
open Pure.Model
open Diagonal (bare code)
open Joins (carrier)

inductive Path where
  | stop
  | arg (p : Path)
  | poly (p : Path)

def depth : Path → Nat
  | .stop => 0
  | .arg p => depth p
  | .poly p => depth p + 1

def most : List Path → Nat
  | [] => 0
  | p :: ps => max (depth p) (most ps)

def family : Path → Nat → Ty
  | .stop, j => .var j
  | .arg p, j => .arr (.var j) (family p j)
  | .poly p, j => .all (.arr (.var 0) (family p (j+1)))

def inputs : List Path → Ty
  | [] => .arr (.var 1) (.var 0)
  | p :: ps => .arr (family p 0) (inputs ps)

def query (l) := Ty.all (inputs l)
def body (l) := Ty.arr (query l) (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))
def N (l) := carrier (body l)

theorem familyOk (p j k) : (family p j).ok k ↔ j < k := by
  induction p generalizing j k <;> simp_all [Ty.ok,family]

theorem exposed (p j) : bare (family p j) := by
  induction p generalizing j <;> simp_all [family,bare,Ty.ok,familyOk]

theorem form (l) : (inputs l).ok 3 ∧ ¬ (inputs l).ok 1 ∧ ¬ (inputs l).ok 0 ∧ bare (inputs l) := by
  induction l <;> simp_all [inputs,Ty.ok,bare,familyOk,exposed]

theorem shape (l) : (N l).ok 0 ∧ bare (N l) := by
  obtain ⟨a,b,c,d⟩ := form l
  simp [N,carrier,body,query,Ty.ok,bare,a,b,c,d]

def accepts (W : Policy) (q : Can) : Path → Row → Prop
  | .stop, f => q.holds f
  | .arg p, f => ∀ x, good x → q.holds x → accepts W q p (act f x)
  | .poly p, f => ∀ a : Ty, a.ok 0 → ∀ r, W a r →
      ∀ x, good x → r.holds x → accepts W q p (act (act f (diag (code a))) x)

theorem test (W p j σ f) :
    holds W (family p j) σ f ↔ accepts W (σ j) p f := by
  induction p generalizing j σ f with
  | stop => rfl
  | arg p ih => exact ⟨fun h x v u => (ih _ _ _).mp (h x v u),
      fun h x v u => (ih _ _ _).mpr (h x v u)⟩
  | poly p ih =>
    exact ⟨fun h a o r b x v u => (ih _ (extendAt 0 r σ) _).mp (h a o r b x v u),
      fun h a o r b x v u => (ih _ (extendAt 0 r σ) _).mpr (h a o r b x v u)⟩

structure Alphabet (W : Policy) (k : List Ty) : Prop where
  valid : ∀ t ∈ k, Ty.ok 0 t
  total : ∀ t ∈ k, W t top
  only : ∀ t q, W t q → t ∈ k

def Included (U W : Policy) := ∀ t p, U t p → W t p

theorem fewer {U W} (h : Included U W) {p q f}
    (v : accepts W q p f) : accepts U q p f := by
  induction p generalizing f with
  | stop => exact v
  | arg p ih => exact fun x a b => ih (v x a b)
  | poly p ih => exact fun t o r w x a b => ih (v t o r (h _ _ w) x a b)

end F17.Rows
