# Read the original address in the saved syntax

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Trip

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- Test only used slots, at their real positions under both binders. -/
def onFree : Tm → (Nat → Nat → Prop) → Prop
  | .var i, f => f 0 i
  | .lam _ b, f => onFree b (fun l => add (f l) True)
  | .gen b, f | .inst b _, f => onFree b f
  | .app m u, f => onFree m f ∧ onFree u (fun l => f (leaves m+l))

theorem onMap {m f g} (h : onFree m f) (e : ∀ l i, f l i → g l i) : onFree m g := by
  induction m generalizing f g with
  | var => exact e _ _ h
  | app _ _ u v => exact ⟨u h.1 e,v h.2 (fun _ _ => e _ _)⟩
  | gen _ u | inst _ _ u => exact u h e
  | lam _ _ u =>
    apply u h
    intro l i
    cases i with
    | zero => exact id
    | succ => exact e _ _

theorem onPair {m f g} (h : onFree m f) (d : onFree m g) :
    onFree m (fun i j => f i j ∧ g i j) := by
  induction m generalizing f g with
  | var => exact ⟨h,d⟩
  | app _ _ u v => exact ⟨u h.1 d.1, v h.2 d.2⟩
  | gen _ u | inst _ _ u => exact u h d
  | lam _ b u =>
    apply onMap (u (f:=fun l => add (f l) True) (g:=fun l => add (g l) True) h d)
    intro l i
    cases i with
    | zero => exact fun _ => trivial
    | succ => exact id

structure Address where
  name : Nat
  original : Nat
  decl : A
  gates : Region

/-- A separate deterministic lookup in the *input*. An index on a bound
    variable has no free address. -/
abbrev Lookup := Nat → Nat → Nat → Option Address

def upLookup (h : Lookup) : Lookup
  | 0, _, _ => none
  | i+1, a, b => h i a b

def find : Tm → (Nat → Nat) → Lookup → Nat → Nat → Option Address
  | .var i, _, h, a, j => h i a j
  | .app m n,s,h,a,j =>
    if j < mass m s then find m s h a j else find n s h (a+mass m s) (j-mass m s)
  | .lam _ b,s,h,a,j => find b (one s) (upLookup h) a j
  | .gen b,s,h,a,j | .inst b _,s,h,a,j => find b s h a j

def address : {v : FirstPass.V} → D v → Nat → Region → Nat → Option Address
  | .ref i a, .ref o, _, p, j => if j=0 then some ⟨i,o,a,p⟩ else none
  | .gate t s u _, .gate g _ x, a, p, j =>
    address x a (⟨a,g,t,s,u⟩::p) j
  | .code m _ e, .code h, a, p, j =>
    find m (fun i => sizeV (e i)) (fun i o k => address (h i) o p k) a j

theorem validRows (m : Tm) (s) (h : Lookup) (a) :
    onFree m (fun l i => ∀ u, u < s i →
      before m s l + u < mass m s ∧
      find m s h a (before m s l+u) = h i (a+before m s l) u) := by
  induction m generalizing s h a with
  | var i => simp [onFree,before,find,mass]
  | gen _ ih | inst _ _ ih => exact ih s h a
  | lam _ b ih =>
    apply onMap (ih (one s) (upLookup h) a)
    intro l i
    cases i with
    | zero => exact fun _ => trivial
    | succ i => exact id
  | app m n f g =>
    have small (v : Tm) : onFree v (fun l _ => l < leaves v) := by
      induction v with
      | var => exact Nat.lt_succ_self _
      | gen _ w | inst _ _ w => exact w
      | lam _ _ w =>
        apply onMap w
        intro l i
        cases i with
        | zero => exact fun _ => trivial
        | succ => exact id
      | app _ _ v w =>
        simp only [onFree,leaves]
        exact ⟨onMap v (fun _ _ p => by omega),onMap w (fun _ _ p => by omega)⟩
    constructor
    · apply onMap (onPair (small m) (f s h a))
      intro l i e u hu
      obtain ⟨j,k⟩ := e.2 u hu
      simp only [before,if_pos e.1,mass,find,if_pos j]
      exact ⟨by omega,k⟩
    · apply onMap (g s h (a+mass m s))
      intro l i e u hu
      obtain ⟨j,k⟩ := e u hu
      simp only [before,if_neg (show ¬leaves m+l < leaves m by omega),
         Nat.add_sub_cancel_left,mass,find]
      constructor
      · omega
      · rw [if_neg (by omega)]
        rw [Nat.add_assoc,Nat.add_sub_cancel_left,←Nat.add_assoc a]
        exact k

end Colour117
````
