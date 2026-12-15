# Preserve each used address through substitution and gates

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Locate

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- The old declaration, original occurrence tag and exact sequence of
    cut gates are all read back independently at the specified position. -/
abbrev Check := ∀ (_i _tag : Nat) (a : A), Place → Region → Paint a → Prop

def All (f : Check) : {v : FirstPass.V} → {d : D v} → Tape d → Prop
  | .ref i a, .ref occ, .ref j p v => f i occ a j p v
  | .code m _ _, _, .code _ _ r => onFree m (fun l i => All f (r l i))
  | .gate .., _, .gate _ _ _ x => All f x

def Every (f : Check) : {l : Fs} → {d : Deck l} → Rack d → Prop
  | _, _, .nil => True
  | _, _, .arg x y => All f x ∧ Every f y
  | _, _, .inst _ y | _, _, .up _ y | _, _, .down _ y => Every f y

def LookupOK (g : Nat → Option Address) : Check
  | i, tag, a, .cut k, p, v => g k = some ⟨i,tag,a,p⟩ ∧ v = .old p a
  | _, _, _, .probe, _, _ => True

theorem fromAddress {v} (d : D v) (p a) {g : Nat → Option Address}
    (claim : ∀ k, k < sizeV v → g (a+k) = address d a p k) :
    All (LookupOK g) (prime d a p) := by
  induction d generalizing p a with
  | ref o => exact ⟨claim 0 (Nat.lt_succ_self 0),rfl⟩
  | @gate t s u x w ok z ih => exact ih _ _ claim
  | @code m s e env ih =>
    simp only [All,prime]
    apply onMap (validRows m (fun i => sizeV (e i)) (fun i b y => address (env i) b p y) a)
    intro l i e'
    apply ih i
    intro k h
    obtain ⟨b,c⟩ := e' k h
    rw [Nat.add_assoc,claim _ b]
    exact c

theorem known {v} (d : D v) : All (LookupOK (address d 0 [])) (prime d 0 []) :=
  fromAddress _ _ _ (by intro k _; rw [Nat.zero_add])

theorem allProbes {f : Check} (h : ∀ i a p v, f i i a .probe p v) {s}
    (q : Region) (u : Colours s) (j d) : Every f (startRack q u j d) := by
  induction d generalizing j s with
  | var => trivial
  | arr _ _ _ g => exact ⟨h _ _ _ _,g _ _⟩
  | all _ g => exact g _ _

theorem hopAll {v x l u} {a : D v} {b : Deck l} {c : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape c} {w : Rack d}
    (h : Hop k s t w) {f} (u : All f k) (v : Every f s) : All f t ∧ Every f w := by
  cases h with
  | fetch | gen | inst => exact ⟨u,v⟩
  | app => exact ⟨u.1,u.2,v⟩
  | @lam _ b _ _ _ _ _ _ _ _ _ env arg =>
    refine ⟨?_,v.2⟩
    simp only [All,onFree] at u ⊢
    apply onMap u
    intro l i
    cases i with
    | zero => exact fun _ => v.1
    | succ => exact id

theorem apertureAll {ev path r d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}
    (h : Aperture ev path r d left right w pos n j x y m k log)
    {f} (u : Every f x) : Every f y := by
  induction h with
  | stop _ a => cases a <;> exact u
  | arr _ _ ih => exact ⟨u.1,ih u.2⟩
  | all _ ih => exact ih u

theorem followAll {v l n m past z f j k hist} {a : D v} {b : Deck l} {c : D z} {d : Deck f}
    {p : Tape a} {q : Rack b} {x : Tape c} {y : Rack d} {log : List Entry}
    (h : Trip n m past j k hist p q x y log) {g} (u : All g p) (w : Every g q) :
    All g x ∧ Every g y := by
  induction h with
  | done => exact ⟨u,w⟩
  | step _ _ _ e _ ih =>
    obtain ⟨v,z⟩ := hopAll e u w
    exact ih v z
  | gate _ _ e _ ih => exact ih u (apertureAll e w)

end Colour117
````
