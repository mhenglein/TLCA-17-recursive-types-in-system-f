import FrontierResearch.NegChoices.Comparison

/-! An ordinary slot allows any simple type, or an input with
negative choices. Only the choices on the spine increase the degree. -/
namespace F17.Arrays
open Pure.Model
open Growth (Form)
open Diagonal (bare)
open Joins (carrier)

inductive Path where
  | stop
  | arg (s : Form) (p : Path)
  | neg (s : NegChoices.Domain) (p : Path)
  | poly (p : Path)

def path : Path → Rows.Path
  | .stop => .stop
  | .arg _ p => .arg (path p)
  | .neg _ p => .arg (path p)
  | .poly p => .poly (path p)

def paths (l : List Path) := l.map path
def depth (p) := Rows.depth (path p)
def most (l) := Rows.most (paths l)

def family : Path → Nat → Ty
  | .stop, j => .var j
  | .arg s p, j => .arr (expr s j) (family p j)
  | .neg s p, j => .arr (NegChoices.typeAt s.val j) (family p j)
  | .poly p, j => .all (.arr (.var 0) (family p (j+1)))

def inputs : List Path → Ty
  | [] => .arr (.var 1) (.var 0)
  | p :: ps => .arr (family p 0) (inputs ps)

def query (l) := Ty.all (inputs l)
def body (l) := Ty.arr (query l) (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))
def N (l) := carrier (body l)

theorem familyOk (p j k) : (family p j).ok k ↔ j < k := by
  induction p generalizing j k <;> simp_all [family,Ty.ok,exprOk,NegChoices.typeOk]

theorem pathBare (p j) : bare (family p j) := by
  induction p generalizing j <;> simp_all [family,bare,Ty.ok,familyOk,exposed,exprOk,
    NegChoices.typeOk,NegChoices.typeBare]

theorem form (l) : (inputs l).ok 3 ∧ ¬ (inputs l).ok 1 ∧ ¬ (inputs l).ok 0 ∧ bare (inputs l) := by
  induction l <;> simp_all [inputs,Ty.ok,bare,familyOk,pathBare]

theorem shape (l) : (N l).ok 0 ∧ bare (N l) := by
  have h := form l
  simp [N,carrier,body,query,Ty.ok,bare,h]

def passes (W : Policy) (q : Can) : Path → Stage → Row → Prop
  | .stop, n, f => q.holds n f
  | .arg s p, n, f => ∀ m, n ≤ m → ∀ x, good x → accepts q s m x → passes W q p m (act f x)
  | .neg s p, n, f => ∀ m, n ≤ m → ∀ x, good x →
      NegChoices.test W q s.val m x → passes W q p m (act f x)
  | .poly p, n, f => ∀ m, n ≤ m → ∀ a, validTag a → ∀ r, W a r →
      ∀ k, m ≤ k → ∀ x, good x → r.holds k x → passes W q p k (act (act f (markTag a)) x)

theorem interpret (W p j σ n f) :
    holds W (family p j) σ n f ↔ passes W (σ j) p n f := by
  induction p generalizing j σ n f with
  | stop => rfl
  | arg s p ih => simp only [family,holds,test,ih,passes]
  | neg s p ih => simp only [family,holds,NegChoices.semantics,ih,passes]
  | poly p ih =>
    exact ⟨fun m r e a h q v d i x c g =>
      (ih _ (extendAt 0 q σ) _ _).mp (m r e a h q v d i x c g),
      fun m r e a h q v d i x c g =>
        (ih _ (extendAt 0 q σ) _ _).mpr (m r e a h q v d i x c g)⟩

theorem laterPath {W q p n m f} (e : n ≤ m) (h : passes W q p n f) : passes W q p m f := by
  cases p with
  | stop => exact q.later e h
  | _ => exact fun j a => h j (move e a)

end F17.Arrays
