import FrontierResearch.Arrays.Typing

/-! The full test permits some fixed finite number of active
coordinates per copy. A growing test also limits where they can be.
Both requirements need only hold past a finite initial segment. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (key)
open Tags (bot ap cb closedAp)
open Growth (union extend)

def linked (x : Row) := Soon (fun m =>
  (¬ x (m,none) .ground) ∧ ∀ i, x (m,none) (key i) → x (m,some i) .ground)

def off (x : Row) (m : Nat) (i : Ty) := ∀ t, ¬ x (m,some i) t
def limits (s : Lists) (x : Row) := Soon (fun m => ∀ i ∉ s m, off x m i)

theorem grow {a b x} (u : limits a x) (v : ∀ m, a m ⊆ b m) : limits b x :=
  u.imp (fun m g i h => g i (fun z => h (v m z)))

theorem vacant (s) : limits s (diag bot) := always (fun _ _ _ _ v => v)

def full : Can where
  holds _ x := linked x ∧ ∃ n : Stage, limits n.sets x
  base _ := ⟨always (fun _ => ⟨fun h => h,fun _ h => h⟩),start,vacant _⟩
  later _ h := h

theorem shift {x b} {m n : Stage} (e : n ≤ m) (h : limits (plus b n.sets) x) :
    limits (plus b m.sets) x :=
  grow h (fun j _ g => List.mem_append.mpr ((List.mem_append.mp g).imp_right fun u => e j u))

def band (b : Lists) : Can where
  holds n x := full.holds n x ∧ limits (plus b n.sets) x
  base _ := ⟨full.base _,vacant _⟩
  later e x := ⟨x.1,shift e x.2⟩

theorem invisible {b n x} (h : (band b).holds n x) :
    Soon (fun m => ∀ i ∉ plus b n.sets m, ¬ x (m,none) (key i)) :=
  (h.1.1.and h.2).imp fun _ g i a z => g.2 i a _ (g.1.2 i z)

def add (x y : Row) : Row := fun j => union (x j) (y j)
def index (j : Slot) : Growth.Slot := j.2.map (fun _ => 0)
def saturate (x : Row) : Row := fun j => extend (index j) (x j)

theorem goodAct {x} (h : good x) (y) : good (act x y) := fun j => closedAp (h j) _

theorem appAdd (x y z) : act (add x y) z = add (act x z) (act y z) := by
  funext j
  exact congrFun (Growth.appAdd (Growth.diag (x j)) (Growth.diag (y j))
    (Growth.diag (z j))) none

structure Stable (q : Can) : Prop where
  sum : ∀ {n x y}, q.holds n x → q.holds n y → q.holds n (add x y)
  sat : ∀ {n x}, q.holds n x → q.holds n (saturate x)

theorem linkAdd {x y} (a : linked x) (b : linked y) : linked (add x y) :=
  (a.and b).imp (fun _ h => ⟨fun v => v.elim h.1.1 h.2.1,fun i u => u.imp (h.1.2 i) (h.2.2 i)⟩)

theorem limitAdd {x y s} (a : limits s x) (b : limits s y) : limits s (add x y) :=
  (a.and b).imp (fun _ v i e t h => h.elim (v.1 i e t) (v.2 i e t))

theorem linkSat {x} (a : linked x) : linked (saturate x) :=
  a.imp fun _ h => ⟨h.1,fun i v => ⟨_,h.2 i v⟩⟩

theorem limitSat {s x} (a : limits s x) : limits s (saturate x) :=
  a.imp fun _ v i e _ h => let ⟨t,b⟩ := h; v i e t b

theorem fullStable : Stable full := by
  constructor
  · rintro n x y ⟨a,b,c⟩ ⟨d,e,f⟩
    exact ⟨linkAdd a d,join b e,limitAdd
      (grow c (fun _ _ z => List.mem_append_left _ z))
      (grow f (fun _ _ z => List.mem_append_right _ z))⟩
  rintro n x ⟨a,b,c⟩
  exact ⟨linkSat a,b,limitSat c⟩

theorem bandStable (b) : Stable (band b) :=
  ⟨fun a b => ⟨fullStable.sum a.1 b.1,limitAdd a.2 b.2⟩,
    fun a => ⟨fullStable.sat a.1,limitSat a.2⟩⟩

end F17.Arrays
