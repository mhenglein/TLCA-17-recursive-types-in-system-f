import FrontierResearch.Growth.Comparison

namespace F17.Growth
open Pure.Model
open Diagonal (code bare)
open Joins (carrier)

def inputs : List Form → Ty
  | [] => .arr (.var 1) (.var 0)
  | p :: ps => .arr (expr p) (inputs ps)

def query (l) := Ty.all (inputs l)
def body (l) := Ty.arr (query l) (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))
def N (l) := carrier (body l)

theorem form (l) : (inputs l).ok 3 ∧ ¬ (inputs l).ok 1 ∧ ¬ (inputs l).ok 0 ∧ bare (inputs l) := by
  induction l <;> simp_all [inputs,Ty.ok,bare,exprOk,exposed]

theorem shape (l) : (N l).ok 0 ∧ bare (N l) := by
  obtain ⟨a,b,c,d⟩ := form l
  simp [N,carrier,body,query,Ty.ok,bare,a,b,c,d]

def All (q : Can) (n : Nat) : List Form → List Row → Prop
  | [], [] => True
  | p :: l, f :: fs => good f ∧ accepts q p n f ∧ All q n l fs
  | _, _ => False

def give (z : Row) : List Row → Row
  | [] => z
  | f :: fs => give (act z f) fs

theorem common {n l fs} (h : All full n l fs) :
    ∃ d, ∀ b, d ≤ b → All (band b) n l fs := by
  induction l generalizing fs with
  | nil => cases fs with
    | nil => exact ⟨0,fun _ _ => trivial⟩
    | cons => contradiction
  | cons p l ih => cases fs with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨c,u,v⟩ := h
      obtain ⟨m,g⟩ := eventually c u
      obtain ⟨r,z⟩ := ih v
      exact ⟨max m r,fun b e => ⟨c,g b (by omega),z b (by omega)⟩⟩

theorem manyTest (W l σ n z) :
    holds W (inputs l) σ n z ↔ ∀ m, n ≤ m → ∀ fs, All (σ 0) m l fs →
    ∀ x, good x → (σ 1).holds m x → (σ 0).holds m (act (give z fs) x) := by
  induction l generalizing n z with
  | nil =>
    refine ⟨?_,fun h m e => h m e [] trivial⟩
    intro h m e fs p; cases fs with
    | nil => exact h m e
    | cons => contradiction
  | cons p l ih =>
    constructor
    · intro h m e fs u; cases fs with
      | nil => contradiction
      | cons f fs =>
        obtain ⟨c,g,v⟩ := u
        exact (ih _ _).mp (h m e _ c (by rw [test];exact g)) m (Nat.le_refl _) fs v
    intro h m e f c u
    rw [test] at u
    apply (ih _ _).mpr
    intro r a fs v
    have g : accepts (σ 0) p r f := by
      rw [← test W]; apply later a; rw [test];exact u
    exact h r (Nat.le_trans e a) (f::fs) ⟨c,g,v⟩

end F17.Growth
