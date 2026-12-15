# Read each literal reception list from the marked operand

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import BridgeBits

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17.Numbered.Shadow

structure Cut where
  name : Nat
  choice : Nat

/-- An alias points to the actual supplied operand, even if the
    operand is a compound containing arbitrary earlier aliases. -/
def Recorded (book : List Entry) (ev : Nat) (r : Line) (item : Item) :=
  ∃ e ∈ book, e.id = ev ∧ e.line = r ∧ item ∈ e.items

def Account (b : Cut) (book : List Entry) : {a : A} → Paint a → Prop
  | _, .old _ x => Below b.name x ∧ Under b.choice x
  | _, .fresh _ i => b.name ≤ i
  | _, .rx i ev r x => b.choice ≤ i ∧ Recorded book ev r (.sent i x) ∧ Account b book x
  | _, .idx _ => True
  | _, .all _ x => Account b book x
  | _, .arr x y => Account b book x ∧ Account b book y

inductive Token where
  | bound (i : Nat)
  | later (i : Nat) (choices : List Nat)
  | inert

def Token.pass (n : Nat) : Token → Token
  | .later i w => .later i (n::w)
  | _ => .inert

def projectA (j : Nat) : A → Token
  | .idx i => .bound i
  | .ext i => if j ≤ i then .later i [] else .inert
  | .rx n a => (projectA j a).pass n
  | _ => .inert

/-- Observer on the labelling alone. Bound indices keep their index.
    An alias for an old or compound input is inert, even if some
    strictly internal argument is a fresh variable. -/
def projectLabel : {a : A} → Paint a → Token
  | _, .old _ (.idx i) | _, .idx i => .bound i
  | _, .fresh _ i => .later i []
  | _, .rx n _ _ p => (projectLabel p).pass n
  | _, _ => .inert

theorem beforeCut {x j} (h : Below j x) (q) :
    projectLabel (.old q x) = projectA j x := by
  induction x with
  | ext i =>
    change i < j at h
    rw [projectA,if_neg (Nat.not_le_of_lt h)]
    rfl
  | rx i x ih =>
    rw [projectA,← ih h]
    cases x <;> rfl
  | _ => rfl

variable {b : Cut} {book : List Entry} {a : A} {p : Paint a}

theorem projected (h : Account b book p) :
    projectLabel p = projectA b.name a := by
  induction p with
  | old => exact beforeCut h.1 _
  | fresh _ i => rw [projectA,if_pos (show b.name ≤ i from h)]; rfl
  | rx _ _ _ _ ih => exact congrArg _ (ih h.2.2)
  | _ => rfl

theorem bare {a i j} (h : full a = .ext i) (le : j ≤ i) :
    projectA j a = .later i (route a) := by
  induction a with
  | rx _ _ ih => rw [projectA,ih h]; rfl
  | ext => cases h; exact if_pos le
  | _ => cases h

theorem fromBare {a i j l} (h : projectA j a = .later i l) :
    full a = .ext i ∧ j ≤ i ∧ l = route a := by
  induction a generalizing l with
  | ext =>
    simp only [projectA] at h
    split at h
    · cases h; exact ⟨rfl,by assumption,rfl⟩
    · cases h
  | rx n a ih =>
    rw [projectA] at h
    cases e : projectA j a <;> rw [e] at h <;> cases h
    obtain ⟨f,b,r⟩ := ih e
    exact ⟨f,b,congrArg (List.cons _) r⟩
  | _ => cases h

theorem exactRoute (h : Account b book p) {i l} :
    projectLabel p = .later i l ↔ full a = .ext i ∧ b.name ≤ i ∧ l = route a := by
  rw [projected h]
  exact ⟨fromBare,fun ⟨f,e,v⟩ => v.symm ▸ bare f e⟩

/-- Erase the bit, but only after independently checking the token
    on the two original inputs. -/
def colourView (k : K) (l : List Nat) : Token :=
  match k with
  | .idx i => .bound i
  | .fresh i _ => .later i l
  | _ => .inert

theorem isFresh {c : Scheme} (p : Paint a) (h : Account b book p)
    {i l} (seen : projectLabel p = .later i l) : ∃ q, paint c p = .fresh i q := by
  induction p generalizing l with
  | old _ a => cases a <;> cases seen
  | fresh => cases seen; exact ⟨_,rfl⟩
  | rx n _ _ x ih =>
    rw [projectLabel] at seen
    cases e : projectLabel x <;> rw [e] at seen <;> cases seen
    obtain ⟨q,y⟩ := ih h.2.2 e
    rw [paint,y]
    exact ⟨_,rfl⟩
  | _ => cases seen

/-- Build the list from carried aliases only. Their unit of identity
    is the actual reception number. -/
def trail : {a : A} → Paint a → List Nat
  | _, .rx i _ _ x => i :: trail x
  | _, _ => []

theorem freshTrail {c : Scheme} {i q} (v : paint c p = .fresh i q) :
    projectLabel p = .later i (trail p) := by
  induction p generalizing q with
  | old r a =>
    have both := (oldNeutral c (c.col r) (!q) a).2
    rw [paint] at v
    rw [v] at both
    change q = !q at both
    cases q <;> cases both
  | fresh => cases v; rfl
  | rx n _ _ x ih =>
    rw [paint] at v
    cases e : paint c x <;> rw [e] at v <;> cases v
    rw [projectLabel,ih e]
    rfl
  | _ => cases v

theorem colourProjection (c : Scheme) (h : Account b book p)
    (s : K.scopeAt 0 (paint c p)) :
    colourView (paint c p) (trail p) = projectA b.name a := by
  rw [← projected h]
  cases w : paint c p with
  | fresh => exact (freshTrail w).symm
  | idx => rw [w] at s; exact False.elim (Nat.not_lt_zero _ s)
  | arr | all | old =>
    cases f : projectLabel p with
    | later =>
      obtain ⟨_,g⟩ := isFresh (c:=c) p h f
      rw [w] at g
      cases g
    | inert => rfl
    | bound =>
      have eq : ∀ {z} (x : Paint z) i, projectLabel x = .bound i → paint c x = .idx i := by
        intro z x i t
        cases x with
        | old _ z => cases z <;> cases t; rfl
        | idx => cases t; rfl
        | rx _ _ _ y =>
          rw [projectLabel] at t
          cases e : projectLabel y <;> rw [e] at t <;> cases t
        | _ => cases t
      have r := eq p _ f
      rw [w] at r
      cases r

end Colour117
````
