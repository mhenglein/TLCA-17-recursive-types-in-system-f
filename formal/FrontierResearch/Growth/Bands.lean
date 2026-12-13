import FrontierResearch.Growth.Typing

/-! The main coordinate can request number i only with a corresponding
auxiliary signal. Bound the active coordinates, leaving the concrete
choice of signals free. -/
namespace F17.Growth
open Pure.Model
open Tags (bot token ap cb closedAp)
open Rows (Below apBelow same)

def linked (x : Row) := ∀ i, x none (token i) → x (some i) .ground
def limited (b : Nat) (x : Row) := ∀ i, b ≤ i → ∀ t, ¬ x (some i) t

theorem limitUp {b c x} (e : b ≤ c) (v : limited b x) : limited c x :=
  fun i h => v i (Nat.le_trans e h)

def band (b : Nat) : Can where
  holds n x := linked x ∧ limited (n+b) x
  base _ := ⟨fun _ h => h,fun _ _ _ h => h⟩
  later e x := ⟨x.1,limitUp (Nat.add_le_add_right e _) x.2⟩

def full : Can where
  holds _ x := linked x ∧ ∃ b, limited b x
  base _ := ⟨fun _ h => h,0,fun _ _ _ h => h⟩
  later _ x := x

theorem includes {b n x} (h : (band b).holds n x) : full.holds n x := ⟨h.1,_,h.2⟩

theorem missing {n x} (h : full.holds n x) : ∃ b, ∀ i, b ≤ i → ¬ x none (token i) := by
  obtain ⟨l,b,u⟩ := h
  exact ⟨b,fun i e z => u i e _ (l i z)⟩

def union (x y : D) : D := fun t => x t ∨ y t
def add (x y : Row) : Row := fun j => union (x j) (y j)

theorem goodAdd {x y} (a : good x) (b : good y) : good (add x y) :=
  fun j _ _ e h => h.imp (a j e) (b j e)

theorem goodAct {x} (h : good x) (y) : good (act x y) := fun j => closedAp (h j) _

theorem appAdd (x y z) : act (add x y) z = add (act x z) (act y z) := by
  funext j t
  apply propext
  constructor
  · rintro ⟨l,v|v,h⟩
    · exact .inl ⟨l,v,h⟩
    · exact .inr ⟨l,v,h⟩
  rintro (⟨l,v,h⟩|⟨l,v,h⟩)
  · exact ⟨l,.inl v,h⟩
  · exact ⟨l,.inr v,h⟩

def extend (j : Slot) (x : D) : D := match j with
  | none => x
  | some _ => fun _ => ∃ t, x t

def saturate (x : Row) : Row := fun j => extend j (x j)

theorem extendClosed {x} (h : Closed x) (j) : Closed (extend j x) := by
  cases j with
  | none => exact h
  | some => exact fun _ _ _ v => v

structure Stable (q : Can) : Prop where
  sum : ∀ {n x y}, q.holds n x → q.holds n y → q.holds n (add x y)
  sat : ∀ {n x}, q.holds n x → q.holds n (saturate x)

theorem linkAdd {x y} (a : linked x) (b : linked y) : linked (add x y) :=
  fun i h => h.imp (a i) (b i)

theorem limitAdd {x y n} (a : limited n x) (b : limited n y) : limited n (add x y) :=
  fun i e t h => h.elim (a i e t) (b i e t)

theorem linkSat {x} (a : linked x) : linked (saturate x) :=
  fun i h => ⟨_,a i h⟩

theorem limitSat {n x} (a : limited n x) : limited n (saturate x) :=
  fun i e _ h => let ⟨t,b⟩ := h; a i e t b

theorem bandStable (b) : Stable (band b) :=
  ⟨fun a b => ⟨linkAdd a.1 b.1,limitAdd a.2 b.2⟩,fun a => ⟨linkSat a.1,limitSat a.2⟩⟩

theorem fullStable : Stable full := by
  constructor
  · rintro n x y ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨linkAdd a d,max b e,limitAdd (limitUp (Nat.le_max_left _ _) c)
      (limitUp (Nat.le_max_right _ _) f)⟩
  rintro n x ⟨a,b,c⟩
  exact ⟨linkSat a,b,limitSat c⟩

end F17.Growth
