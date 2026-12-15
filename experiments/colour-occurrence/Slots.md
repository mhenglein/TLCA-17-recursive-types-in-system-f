# Compare every free written slot at the cut

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Expand

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/-- Includes names underneath every saved reception, arrow and ∀. -/
def Below (j : Nat) : A → Prop
  | .idx _ => True
  | .ext i => i < j
  | .arr a b => Below j a ∧ Below j b
  | .rx _ a | .all a => Below j a

def Quiet (keep split : Nat) : A → Prop
  | .rx i a => (i < keep → Below split a) ∧ Quiet keep split a
  | .arr a b => Quiet keep split a ∧ Quiet keep split b
  | .all a => Quiet keep split a
  | _ => True

theorem noChange {c : Scheme} (h : c.later = false) {x} (a : Below c.split x)
    (p q) : expand c p x = expand c q x := by
  induction x generalizing p q with
  | idx => rfl
  | ext i =>
    change i < c.split at a
    simp [expand,if_neg (Nat.not_le_of_lt a)]
  | rx _ _ ih => exact ih a _ _
  | arr _ _ l r => simp [expand,l a.1 p q,r a.2 p q]
  | all _ ih => simp [expand,Scheme.mark,h,ih a p q]

def Uses (i : Nat) : Ty → Prop
  | .var j => j = i
  | .arr x y => Uses i x ∨ Uses i y
  | .all b => Uses (i+1) b

theorem usedLt {d k i} (h : Ty.ok k d) (u : Uses i d) : i < k := by
  induction d generalizing i k with
  | var j => cases (show j = i from u); exact h
  | arr _ _ l r => exact Or.elim u (l h.1) (r h.2)
  | all _ ih => exact Nat.lt_of_succ_lt_succ (ih (k:=k+1) (i:=i+1) h u)

theorem incident {d i n} {w : List Nat} (h : Uses i d) (s : w[i]? = some n) :
    slotAt d w n := by
  suffices f : ∀ a k, Uses (i+k) a → slotAt.seen w n a k from f d 0 h
  intro a
  induction a with
  | var x =>
    intro k h
    change x = i+k at h
    subst x
    exact ⟨by omega,by simpa⟩
  | arr _ _ l r => exact fun k h => Or.imp (l k) (r k) h
  | all _ ih => exact fun k h => ih (k+1) h

/-- Each used endpoint differs by exactly one reception in one
    direction. Old operands are inert for a later transfer. -/
def Link (c : Scheme) {a b} (x : Paint a) (y : Paint b) :=
  ∃ i, (a = .rx i b ∨ b = .rx i a) ∧
    paint c x = K.move (c.bit i) (paint c y)

def Links (c : Scheme) {s t} (l : Colours s) (r : Colours t) (d : Ty) :=
  ∀ i, Uses i d → Link c (l i) (r i)

theorem swapLink {c a b} {x : Paint a} {y : Paint b} (h : Link c x y) : Link c y x := by
  obtain ⟨i,e,k⟩ := h
  exact ⟨i,e.symm,by rw [k,K.twice]⟩

theorem afterSend {c : Scheme} {a n r} {x : Paint a} (ev)
    (b : c.ink.bit n = c.gate r) : Link c (.rx n ev r x) x :=
  ⟨n,Or.inl rfl,by simp only [paint,Scheme.bit,Scheme.flip,b]⟩

theorem subLinks {c s t d} {l : Colours s} {u : Colours t}
    (h : Links c l u (.all d)) {a b} {p : Paint a} {q : Paint b} (v : Link c p q) :
    Links c (save l p) (save u q) d := by
  intro i o
  cases i with
  | zero => exact v
  | succ i => exact h i o

theorem slotEqual {c : Scheme} (spec : c.later = true → c.keep = 0)
    (p q : Bool) {i a} (age : i < c.keep → Below c.split a)
    {g : Bool} (side : (q ^^ g) = p)
    (ret : c.keep ≤ i → c.ink.bit i = g) :
    expand c p (.rx i a) = expand c q a := by
  by_cases u : c.keep ≤ i
  · subst p
    simp only [expand,Scheme.oldBit,if_pos u,ret u,Bool.xor_assoc,Bool.xor_self,
      Bool.xor_false]
  · have off : c.later = false := by
      cases e : c.later
      · rfl
      · have := spec e; omega
    exact noChange off (age (by omega)) _ _

theorem cutLinks {c : Scheme} (spec : c.later = true → c.keep = 0)
    {d g s t} {front : Site} {q : Region} (fr : front.tag = g)
    (ag : Aligned s t g.slots) (sc : Ty.ok g.slots.length d)
    (ql : ∀ i, Quiet c.keep c.split (s i)) (qr : ∀ i, Quiet c.keep c.split (t i))
    (agree : ∀ j, c.keep ≤ j → slotAt d g.slots j → c.ink.bit j = c.ink.gate g.birth) :
    Links c (old (s:=s) (front::q)) (old (s:=t) q) d := by
  intro i h
  let j := g.slots[i]'(usedLt sc h)
  have w : g.slots[i]? = some j := List.getElem?_eq_some_iff.mpr ⟨usedLt sc h,rfl⟩
  have rel := ag i
  rw [w] at rel
  refine ⟨j,rel,?_⟩
  change expand c (c.col (front::q)) (s i) =
    K.move (c.bit j) (expand c (c.col q) (t i))
  rw [(oldNeutral _ _ _ _).1]
  have bits := fun h' => agree j h' (incident h w)
  have lr : (c.col q ^^ c.ink.gate g.birth) = c.col (front::q) := by rw [Scheme.col,fr]
  change s i = .rx j (t i) ∨ t i = .rx j (s i) at rel
  rcases rel with a|a
  · have y := ql i
    rw [a] at y ⊢
    exact slotEqual spec _ _ y.1 lr bits
  · have y := qr i
    rw [a] at y ⊢
    exact (slotEqual spec _ _ y.1 (by rw [← lr,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]) bits).symm

end Colour117
````
