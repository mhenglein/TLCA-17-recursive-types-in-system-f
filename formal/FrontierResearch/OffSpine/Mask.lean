import FrontierResearch.OffSpine.One

/-! Track only the auxiliary values outside a uniformly bounded list.
The list and the chosen coordinate may move with the copy, but neither
may depend on a term argument or on the values of the letters. -/
namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Tags (ap cb bot)
open Branching (binary)
open Rows (Below same)
open Ty (var)

def Lookup (q : Can) (n : Stage) (x : Row) :=
  ∀ a, validTag a → ∀ y, good y → q.holds n (act (act x (markTag a)) y)
def EnvOK (q : Can) (n : Stage) (e : Inputs) :=
  (∀ j, Valid (e j)) ∧ ∀ i, Lookup q n (fun j => e j i)
def Legal (l : Table) := ∀ m k, (l m k).ok 0
def Live (q : Can) (n : Stage) (x : F) :=
  ∀ m, n ≤ m → ∀ e l, EnvOK q m e → Legal l → q.holds m (run x e l)
def Single (x : F) :=
  ∀ m, ∃ k, ∀ i e l r, l k = r k → x (m,some i) e l = x (m,some i) e r
def Major (x y : F) :=
  ∃ b : Stage, Soon fun m => ∀ i ∉ b.sets m, ∀ e l, Valid e →
    Below (x (m,some i) e l) (y (m,some i) e l)
structure Mask (n : Stage) (x y : F) : Prop where
  cl : closed y
  fin : smooth y
  letter : Single y
  upper : Major x y
  ok : Live one n y

def Safe (q : Can) (n : Stage) (x : F) :=
  Live q n x ∧ (q = one → ∃ y, Mask n x y)
theorem liveZero (q n) : Live q n zero := fun _ _ _ _ _ _ => q.base _
theorem safeZero' (q n) : Safe q n zero :=
  ⟨liveZero _ _,fun _ => ⟨zero,fun _ _ _ _ => cb,fun _ _ {_} _ => Tags.constFin _,
    fun _ => ⟨0,fun _ _ _ _ _ => rfl⟩,⟨start,always fun _ _ _ _ _ _ => same _⟩,liveZero _ _⟩⟩

def Answer (q : Can) : Pred where
  mem _ n x := Safe q n x
  botMem _ := safeZero' q
  mono := by
    rintro _ _ _ _ _ _ b ⟨v,y⟩
    refine ⟨fun l e => v l (move b e),fun h => ?_⟩
    obtain ⟨z,g⟩ := y h
    exact ⟨z,{g with ok := fun l e => g.ok l (move b e)}⟩

def sat (v : D) : D := fun _ => ∃ u, v u
def choose (d : Nat → Bool) (x y : F) : F
  | (_,none), _, _ => bot
  | (m,some i), e, l => sat (side (d m) (x (m,some i) e l) (y (m,some i) e l))

theorem satFin {x} (a : Tags.Fin x) : Tags.Fin (fun t => sat (x t)) := by
  rintro z _ ⟨u,h⟩
  obtain ⟨s,v,w⟩ := a z u h
  exact ⟨s,v,fun y g => ⟨u,w y g⟩⟩

theorem chooseSmooth {x y} (a : smooth x) (b : smooth y) (d) : smooth (choose d x y) := by
  rintro ⟨m,_|i⟩ l f v
  · exact Tags.constFin _
  simp only [choose,side]
  cases d m
  · exact satFin (b _ _ v)
  exact satFin (a _ _ v)

theorem chooseLetter {x y} (a : Single x) (b : Single y) (d) : Single (choose d x y) := by
  intro m
  obtain ⟨k,g⟩ := a m
  obtain ⟨j,h⟩ := b m
  refine ⟨side (d m) k j,?_⟩
  intro i e l r u
  simp only [choose,side] at *
  cases p : d m <;> simp only [p,Bool.false_eq_true,if_false,if_true] at u ⊢
  · rw [h _ _ _ _ u]
  rw [g _ _ _ _ u]

theorem satHot {x} (a : sat x ≠ bot) : x ≠ bot := by
  rintro rfl
  exact a (empty fun _ h => h.elim fun _ e => e)

theorem chooseLive {x y n} (a : Live one n x) (b : Live one n y) (d) :
    Live one n (choose d x y) := by
  intro r v e l c h
  refine ⟨always fun _ => ⟨fun t => t,fun _ t => False.elim t⟩,?_⟩
  apply ((a r v e l c h).2.and (b r v e l c h).2).imp
  intro m u i j z w
  simp only [run,choose,side] at z w
  cases p : d m <;> simp only [p,Bool.false_eq_true,if_false,if_true] at z w
  · exact u.2 i j (satHot z) (satHot w)
  exact u.1 i j (satHot z) (satHot w)

theorem force {v x : D} (h : x = bot → v = bot) : Below v (sat x) := by
  intro t u
  apply Classical.byContradiction
  intro e
  exact hot u (h (empty fun a z => False.elim (e ⟨a,z⟩)))

theorem combine {n f x y X Y W σ} (p : Bin W σ n f) (a : Mask n x X) (b : Mask n y Y) :
    ∃ z, Mask n (app (app (lift f) x) y) z := by
  obtain ⟨d,i,r⟩ := strictSide p
  refine ⟨choose d X Y,?_,chooseSmooth a.fin b.fin _,chooseLetter a.letter b.letter _,?_,
    chooseLive a.ok b.ok _⟩
  · rintro ⟨m,_|j⟩ e l _
    · exact cb
    exact fun _ _ _ u => u
  obtain ⟨s,g⟩ := a.upper
  obtain ⟨t,h⟩ := b.upper
  let u : Stage := ⟨fun m => [i m],1,fun _ => by simp⟩
  refine ⟨join (join s t) u, ((g.and h).and r).imp ?_⟩
  intro m q j v e l w
  have o : j ≠ i m := fun eq => v (List.mem_append_right _ (by simp [u,eq]))
  have A := q.1.1 j (fun z => v (List.mem_append_left _ (List.mem_append_left _ z))) e l w
  have B := q.1.2 j (fun z => v (List.mem_append_left _ (List.mem_append_right _ z))) e l w
  rw [choose]
  apply force
  intro eq
  apply q.2 j o
  unfold side at *
  cases p : d m <;> simp only [p,Bool.false_eq_true,if_false,if_true] at eq ⊢
  · rw [eq] at B; exact empty B
  rw [eq] at A; exact empty A

theorem liftBinary {q n f W σ} (p : holds W (binary (var 0)) (extendAt 0 q σ) n f)
    (U τ) : rel U (binary (var 0)) (ext 0 (Answer q) τ) (some q) n (lift f) := by
  intro w a m d x c h v b l u y g r
  have e := leaf a; subst w
  have e := leaf b; subst v
  change Safe q m x at h
  change Safe q l y at r
  change Safe q l _
  refine ⟨?_,?_⟩
  · intro k j s t i z
    exact p k (move (move d u) j) _ (fun _ => c.1 _ _ _) (h.1 k (move u j) s t i z)
      k (stay _) _ (fun _ => g.1 _ _ _) (r.1 k j s t i z)
  intro eq; subst q
  obtain ⟨X,A⟩ := h.2 rfl
  obtain ⟨Y,B⟩ := r.2 rfl
  exact combine (n := l) (W := W) (σ := σ) (fun k v => p k (move (move d u) v))
    {A with ok := fun k t => A.ok k (move u t)} B

end F17.OffSpine.Sparse
