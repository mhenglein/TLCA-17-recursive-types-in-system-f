# Look up the label already present at a cut leaf

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Sequence

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- What a newly split occurrence already carried on entering
    this pass. The saved declaration is indexed by its actual type. -/
structure Incoming where
  name : Nat
  display : Nat
  actual : A
  place : Place
  source : Region
  decl : Paint actual

abbrev Index := Nat → Option Incoming
abbrev Entries := Nat → Nat → Index

def nextRow (r : Entries) (l : Nat) : Nat → Index
  | 0 => fun _ => none
  | i+1 => r l i

def inspect : Tm → (Nat → Nat) → Entries → Index
  | .var i,_,h => h 0 i
  | .app m u,s,h => fun j =>
      if j < mass m s then inspect m s h j
      else inspect u s (fun l => h (leaves m+l)) (j-mass m s)
  | .lam _ b,s,h => inspect b (one s) (nextRow h)
  | .gen b,s,h | .inst b _,s,h => inspect b s h

def incoming : {v : FirstPass.V} → {d : D v} → Tape d → Index
  | .ref i a, .ref o, .ref x q u => fun j =>
      if j=0 then some ⟨i,o,a,x,q,u⟩ else none
  | .code m _ e, _, .code _ _ r =>
      inspect m (fun i => sizeV (e i)) (fun l i => incoming (r l i))
  | .gate .., _, .gate _ _ _ p => incoming p

theorem inspectRows (m : Tm) (s) (h : Entries) :
    onFree m (fun l i => ∀ u, u < s i →
      before m s l + u < mass m s ∧
      inspect m s h (before m s l+u) = h l i u) := by
  induction m generalizing s h with
  | var i => simp [onFree,before,inspect,mass]
  | gen _ ih | inst _ _ ih => exact ih s h
  | lam _ b ih =>
    apply onMap (ih (one s) (nextRow h))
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
    · apply onMap (onPair (small m) (f s h))
      intro l i e u hu
      obtain ⟨j,k⟩ := e.2 u hu
      simp only [before,if_pos e.1,mass,inspect,if_pos j]
      exact ⟨by omega,k⟩
    · apply onMap (g s (fun l => h (leaves m+l)))
      intro l i e u hu
      obtain ⟨j,k⟩ := e u hu
      simp only [before,if_neg (show ¬leaves m+l < leaves m by omega),
        Nat.add_sub_cancel_left,mass,inspect]
      constructor
      · omega
      · rw [if_neg (by omega),Nat.add_assoc,Nat.add_sub_cancel_left]
        exact k

/-- Relate a carried labelling to a fresh split of this very input. -/
def Zip (f : Index) : {v : FirstPass.V} → {d : D v} → Tape d → Tape d → Prop
  | .ref i a, .ref o, .ref x q u, .ref (.cut j) _ _ => f j = some ⟨i,o,a,x,q,u⟩
  | .ref .., .ref _, .ref _ _ _, .ref .probe _ _ => True
  | .code m _ _, _, .code _ _ r, .code _ _ t =>
      onFree m (fun l i => Zip f (r l i) (t l i))
  | .gate .., _, .gate _ _ _ x, .gate _ _ _ y => Zip f x y

def Zips (f : Index) : {l : Fs} → {b : Deck l} → Rack b → Rack b → Prop
  | _, _, .nil, .nil => True
  | _, _, .arg x y, .arg p q => Zip f x p ∧ Zips f y q
  | _, _, .inst _ y, .inst _ q | _, _, .up _ y, .up _ q |
    _, _, .down _ y, .down _ q => Zips f y q

theorem compareInput {v} {d : D v} (x : Tape d) (o q) {f : Index}
    (read : ∀ k, k < sizeV v → f (o+k) = incoming x k) :
    Zip f x (prime d o q) := by
  induction x generalizing o q with
  | ref => exact read 0 (Nat.lt_succ_self 0)
  | gate _ _ _ _ ih => exact ih _ _ read
  | @code m s e a r u p ih =>
    simp only [prime,Zip]
    apply onMap (inspectRows m (fun i => sizeV (e i)) (fun l i => incoming (p l i)))
    intro l i h
    apply ih l i
    intro k lt
    obtain ⟨bound,eq⟩ := h k lt
    rw [Nat.add_assoc,read _ bound]
    exact eq

theorem compareRoot {v} {d : D v} (x : Tape d) : Zip (incoming x) x (prime d 0 []) :=
  compareInput _ _ _ (by intro k _; rw [Nat.zero_add])

theorem compareArgs {s} (f : Index) (q) (x y : Colours s) (j d) :
    Zips f (startRack q x j d) (startRack [] y j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr _ _ _ ih => exact ⟨trivial,ih _ _ _⟩
  | all _ ih => exact ih _ _ _

end Colour117
````
