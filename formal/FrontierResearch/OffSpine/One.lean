import FrontierResearch.OffSpine.Branching

/-! At most one active auxiliary per copy, eventually. A binary operation
has to be strict in one of its inputs except at up to one slot per copy. -/
namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Tags (ap cp cb bot closedAp)
open Branching (binary merge)
open Rows (Below same apBelow)
open Fibre (hi)
open Ty (var)

def sparse (x : Row) := Soon fun m => ∀ i j,
  x (m,some i) ≠ bot → x (m,some j) ≠ bot → i = j
def one : Can where
  holds _ x := linked x ∧ sparse x
  base _ := ⟨always fun _ => ⟨fun v => v,fun _ v => False.elim v⟩,
    always fun _ _ _ v => False.elim (v rfl)⟩
  later _ h := h

theorem hot {x : D} {t} (h : x t) : x ≠ bot := fun e => (show bot t from e ▸ h)
theorem empty {x : D} (h : Below x bot) : x = bot :=
  funext fun t => propext ⟨h t,fun e => False.elim e⟩

def isolated (a : Letters) : Row
  | (_,none) => bot
  | (m,some i) => if i = a m then hi else bot
theorem isolatedClosed (a) : good (isolated a) := by
  rintro ⟨m,_|i⟩
  · exact cb
  simp only [isolated]; split
  · exact cp _
  exact cb
theorem isolatedPass (a n) : one.holds n (isolated a) := by
  refine ⟨always (fun _ => ⟨fun v => v,fun _ v => False.elim v⟩),always ?_⟩
  intro m i j u v
  by_cases e : i = a m
  · by_cases d : j = a m
    · exact e.trans d.symm
    exact False.elim (v (by simp [isolated,d]))
  exact False.elim (u (by simp [isolated,e]))

abbrev Bin (W : Policy) (σ : Assignment) (n : Stage) (f : Row) :=
  holds W (binary (var 0)) (extendAt 0 one σ) n f

theorem unionFails (W σ n) : ¬Bin W σ n (diag merge) := by
  intro h
  let a := fixed N
  let b := fixed (Diagonal.other N)
  obtain ⟨m,v⟩ := (h n (stay _) _ (isolatedClosed a) (isolatedPass _ _)
    n (stay _) _ (isolatedClosed b) (isolatedPass _ _)).2
  apply (Diagonal.differs N).2
  apply v m (Nat.le_refl _)
  · apply hot (t := .ground)
    change ap (ap merge _) _ _
    rw [Branching.both (isolatedClosed a _) (isolatedClosed b _)]
    right; simp only [isolated,b,fixed,if_true]; exact Ent.refl
  apply hot (t := .ground)
  change ap (ap merge _) _ _
  rw [Branching.both (isolatedClosed a _) (isolatedClosed b _)]
  left; simp only [isolated,a,fixed,if_true]; exact Ent.refl

def L (f : Row) (m : Nat) (i : Ty) := ap (ap (f (m,some i)) bot) hi ≠ bot
def R (f : Row) (m : Nat) (i : Ty) := ap (ap (f (m,some i)) hi) bot ≠ bot

theorem crossing {W σ n f} (h : Bin W σ n f) :
    Soon fun m => ∀ i j, L f m i → R f m j → i = j := by
  classical
  let bad := fun m i j => L f m i ∧ R f m j ∧ i ≠ j
  have pick (m) : ∃ i j, (∃ a b, bad m a b) → bad m i j := by
    by_cases v : ∃ a b, bad m a b
    · obtain ⟨a,b,r⟩ := v; exact ⟨a,b,fun _ => r⟩
    exact ⟨N,N,fun p => False.elim (v p)⟩
  let a := fun m => Classical.choose (pick m)
  let b := fun m => Classical.choose (Classical.choose_spec (pick m))
  apply (h n (stay _) _ (isolatedClosed b) (isolatedPass _ _)
    n (stay _) _ (isolatedClosed a) (isolatedPass _ _)).2.imp
  intro m v i j u w
  apply Classical.byContradiction
  intro e
  have d : bad m (a m) (b m) :=
    Classical.choose_spec (Classical.choose_spec (pick m)) ⟨i,j,u,w,e⟩
  have z : a m ≠ b m := d.2.2
  apply z
  apply v
  · simpa only [L,act,isolated,if_neg z,if_true] using d.1
  simpa only [R,act,isolated,if_neg (Ne.symm z),if_true] using d.2.1

def side (b : Bool) {α : Type} (x y : α) := if b then x else y
theorem strictSide {W σ n f} (h : Bin W σ n f) :
    ∃ d : Nat → Bool, ∃ a : Letters, Soon fun m => ∀ i, i ≠ a m → ∀ x y,
      side (d m) x y = bot → ap (ap (f (m,some i)) x) y = bot := by
  classical
  have p (m) : ∃ a, (∃ i, L f m i) → L f m a := by
    by_cases v : ∃ i, L f m i
    · obtain ⟨i,r⟩ := v; exact ⟨i,fun _ => r⟩
    exact ⟨N,fun u => False.elim (v u)⟩
  refine ⟨fun m => if ∃ i, L f m i then false else true,fun m => Classical.choose (p m),
    (crossing h).imp ?_⟩
  intro m g i e x y t
  by_cases v : ∃ j, L f m j
  · simp [side,v] at t
    subst y
    have u : ¬ R f m i := fun r => e (g _ _ (Classical.choose_spec (p m) v) r).symm
    have q := Classical.byContradiction (fun a => u a :
      (ap (ap (f (m,some i)) hi) bot ≠ bot) → False)
    apply empty
    exact fun k b => (show bot k from q ▸ apBelow (apBelow (same (f (m,some i)))
      (fun t _ => Square.greatest t)) (same bot) k b)
  simp [side,v] at t
  subst x
  have q : ap (ap (f (m,some i)) bot) hi = bot :=
    Classical.byContradiction fun a => v ⟨i,a⟩
  apply empty
  exact fun k b => (show bot k from q ▸ apBelow (same (ap (f (m,some i)) bot))
    (fun t _ => Square.greatest t) k b)

end F17.OffSpine.Sparse
