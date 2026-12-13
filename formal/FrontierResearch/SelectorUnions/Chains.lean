import FrontierResearch.ProperSubtree.Selector

/-! Increasing sequences of token sets. No restriction is imposed on the
candidates quantified over at a free System F tag. -/
namespace F17.SelectorUnions
open Pure.Model Diagonal ProperSubtree
open ProperSubtree.Interval (Pred le)
open Height (sub)
open Tags (bot ap apBot)

abbrev K := ProperSubtree.Selector.K

def Increasing (u : Nat → D) := ∀ ⦃i j⦄, i ≤ j → sub (u i) (u j)
def limit (u : Nat → D) : D := fun a => ∃ n, u n a

structure Stable (A : Pred) : Prop where
  base : A bot
  chain : ∀ u, Increasing u → (∀ n, A (u n)) → A (limit u)

/-- One stage contains every value on the finite list that ever occurs. -/
theorem bound {u} (h : Increasing u) (l : List D) :
    ∃ n, ∀ x ∈ l, (∃ i, u i = x) → sub x (u n) := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨n,p⟩ := ih
    by_cases e : ∃ i, u i = x
    · obtain ⟨i,rfl⟩ := e
      refine ⟨max i n,?_⟩
      intro y m a
      rcases List.mem_cons.mp m with rfl|b
      · exact h (Nat.le_max_left _ _)
      exact (p y b a).trans (h (Nat.le_max_right _ _))
    refine ⟨n,?_⟩
    intro y m a
    rcases List.mem_cons.mp m with rfl|b
    · exact False.elim (e a)
    exact p y b a

theorem attained {u} (h : Increasing u) (l : List D) (s : ∀ n, u n ∈ l) :
    ∃ n, limit u = u n := by
  obtain ⟨n,p⟩ := bound h l
  refine ⟨n,?_⟩
  funext a
  apply propext
  refine ⟨?_,fun m => ⟨n,m⟩⟩
  rintro ⟨i,m⟩
  exact p _ (s i) ⟨i,rfl⟩ a m

/-- Intersect all stable supersets. A single round of taking limits
need not be assumed idempotent. -/
def close (A : Pred) (x : D) := ∀ B, Stable B → le A B → B x

theorem into (A) : le A (close A) := fun x h _ _ i => i x h

theorem stableClose (A) : Stable (close A) where
  base := fun _ h _ => h.base
  chain := fun u h p _ s i => s.chain u h (fun n => p n _ s i)

def act (f : D) (t : Ty) (x y : D) := ap (ap (ap f (code t)) x) y

theorem limitAp (u : Nat → D) (x) :
    ap (limit u) x = limit (fun i => ap (u i) x) := by
  funext a
  apply propext
  constructor
  · rintro ⟨us,⟨i,v⟩,w⟩
    exact ⟨i,us,v,w⟩
  rintro ⟨i,us,v,w⟩
  exact ⟨us,⟨i,v⟩,w⟩

theorem limitAct (u t x y) :
    act (limit u) t x y = limit (fun i => act (u i) t x y) := by
  simp only [act,limitAp]

theorem increasingAct {u} (h : Increasing u) (t x y) :
    Increasing (fun i => act (u i) t x y) :=
  fun _ _ e => (((h e).app (.refl _)).app (.refl _)).app (.refl _)

def ordinary (f : D) := ∀ t, Ty.ok 0 t → t ≠ K → ∀ x y, Closed x → Closed y →
  act f t x y = bot ∨ act f t x y = x ∨ act f t x y = y

def F (A B : Pred) (f : D) := ordinary f ∧
  ∀ x y, Closed x → Closed y → A x → A y → B (act f K x y)

theorem variance {A A' B B'} (i : le A' A) (j : le B B') : le (F A B) (F A' B') :=
  fun _ u => ⟨u.1,fun x y h k p q => j _ (u.2 x y h k (i x p) (i y q))⟩

theorem preserved (A) {B} (s : Stable B) : Stable (F A B) := by
  constructor
  · constructor
    · intro t _ _ x y _ _
      left
      simp only [act,apBot]
    intro x y _ _ _ _
    simpa only [act,apBot] using s.base
  intro u h p
  constructor
  · intro t o d x y v w
    have l (i) : act (u i) t x y ∈ [bot,x,y] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using (p i).1 t o d x y v w
    obtain ⟨n,e⟩ := attained (increasingAct h t x y) _ l
    rw [limitAct,e]
    exact (p n).1 t o d x y v w
  intro x y v w a b
  rw [limitAct]
  exact s.chain _ (increasingAct h K x y) (fun i => (p i).2 x y v w a b)

structure Pair (A B : Pred) : Prop where
  complete : Stable A
  down : le (F B A) A
  up : le B (F A B)

def L (x : D) := ∀ A B, Pair A B → A x
def U (x : D) := ∃ A B, Pair A B ∧ B x

theorem lower {A B} (p : Pair A B) : le L A := fun _ h => h A B p
theorem upper {A B} (p : Pair A B) : le B U := fun _ h => ⟨A,B,p,h⟩

theorem pair : Pair L U where
  complete := ⟨fun _ _ p => p.complete.base,
    fun u h q _ _ p => p.complete.chain u h (fun n => lower p _ (q n))⟩
  down := fun x h _ _ p => p.down x (variance (upper p) (lower p) x h)
  up := by
    rintro x ⟨A,B,p,h⟩
    exact variance (lower p) (upper p) x (p.up x h)

theorem improved : Pair (F U L) (F L U) :=
  ⟨preserved _ pair.complete,variance pair.up pair.down,variance pair.down pair.up⟩

theorem coupled (x) : (L x ↔ F U L x) ∧ (U x ↔ F L U x) :=
  ⟨⟨lower improved x,pair.down x⟩,⟨pair.up x,upper improved x⟩⟩

theorem stableU : Stable U := by
  have q : Pair L (close U) := by
    refine ⟨pair.complete,fun x z => pair.down x (variance (into U) (Interval.refl L) x z),?_⟩
    intro x z
    exact z _ (preserved L (stableClose U))
      (fun y v => variance (Interval.refl L) (into U) y (pair.up y v))
  exact ⟨upper q _ (stableClose U).base,fun u h p =>
    upper q _ ((stableClose U).chain u h (fun n => into U _ (p n)))⟩

theorem inside : le L U :=
  lower (show Pair U L from ⟨stableU,upper improved,lower improved⟩)

end F17.SelectorUnions
