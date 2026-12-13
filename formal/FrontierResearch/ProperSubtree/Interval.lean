import FrontierResearch.ProperSubtree.Law

/-! At I the bound variable occurs on both sides of an arrow.
Build lower and upper predicates simultaneously. No assumption of
monotonicity of the diagonal A ↦ F A A is made. -/
namespace F17.ProperSubtree.Interval
open Pure.Model Diagonal
open Tags (ap bot cb apBot)
open Height (sub)

abbrev Pred := D → Prop
def le (A B : Pred) := ∀ x, A x → B x

/-- All unions of subvalues in A, including the empty union. -/
def join (A : Pred) (x : D) := ∀ a, x a → ∃ y, A y ∧ sub y x ∧ y a
def stable (A : Pred) := le (join A) A

theorem single (A) : le A (join A) := fun x u _ z => ⟨x,u,.refl _,z⟩

theorem closedJoin (A) : stable (join A) := by
  intro x h a v
  obtain ⟨y,b,c,d⟩ := h a v
  obtain ⟨z,i,j,k⟩ := b a d
  exact ⟨z,i,j.trans c,k⟩

theorem liftJoin {A B} (v : le A B) (s : stable B) : le (join A) B := by
  intro x h
  apply s x
  intro a u
  obtain ⟨y,b,c,d⟩ := h a u
  exact ⟨y,v y b,c,d⟩

def act (f : D) (t : Ty) (x : D) := ap (ap f (code t)) x

/-- At a free tag all predicates containing bottom may be used. -/
def ordinary (f : D) := ∀ t, Ty.ok 0 t → t ≠ I → ∀ x, Closed x →
  act f t x = bot ∨ act f t x = x

def F (A B : Pred) (f : D) := ordinary f ∧
  ∀ x, Closed x → A x → B (act f I x)

theorem variance {A A' B B'} (i : le A' A) (j : le B B') : le (F A B) (F A' B') :=
  fun _ u => ⟨u.1,fun x h m => j _ (u.2 x h (i x m))⟩

theorem refl (P) : le P P := fun _ u => u

theorem supports {A f} (h : join A f) (t x a) (z : act f t x a) :
    ∃ g, A g ∧ sub (act g t x) (act f t x) ∧ act g t x a := by
  obtain ⟨us,⟨vs,k,l⟩,m⟩ := z
  obtain ⟨g,v,w,y⟩ := h _ k
  exact ⟨g,v,(w.app (.refl _)).app (.refl _),us,⟨vs,y,l⟩,m⟩

theorem preserved (A) {B} (s : stable B) : stable (F A B) := by
  intro f h
  constructor
  · intro t o e x c
    by_cases b : ∃ a, act f t x a
    · obtain ⟨a,v⟩ := b
      obtain ⟨g,k,y,z⟩ := supports h t x a v
      have u : act g t x = x := (k.1 t o e x c).resolve_left (fun d => (show bot a from d ▸ z))
      rw [u] at y
      right
      funext i
      apply propext
      refine ⟨fun r => ?_,y i⟩
      obtain ⟨m,p,_,w⟩ := supports h t x i r
      rcases p.1 t o e x c with d|d
      · exact False.elim (show bot i from d ▸ w)
      · exact d ▸ w
    left
    funext i
    exact propext ⟨fun r => b ⟨i,r⟩,fun r => False.elim r⟩
  intro x c u
  apply s
  intro a v
  obtain ⟨g,k,y,z⟩ := supports h I x a v
  exact ⟨_,k.2 x c u,y,z⟩

structure Pair (A B : Pred) : Prop where
  complete : stable A
  down : le (F B A) A
  up : le B (F A B)

def L (x : D) := ∀ A B, Pair A B → A x
def U (x : D) := ∃ A B, Pair A B ∧ B x

theorem lower {A B} (p : Pair A B) : le L A := fun _ h => h A B p
theorem upper {A B} (p : Pair A B) : le B U := fun _ h => ⟨A,B,p,h⟩

theorem pair : Pair L U where
  complete := fun x h _ _ p => liftJoin (lower p) p.complete x h
  down := fun x h _ _ p => p.down x (variance (upper p) (lower p) x h)
  up := by
    rintro x ⟨A,B,p,h⟩
    exact variance (lower p) (upper p) x (p.up x h)

theorem improved : Pair (F U L) (F L U) :=
  ⟨preserved _ pair.complete,variance pair.up pair.down,variance pair.down pair.up⟩

theorem stableU : stable U := by
  have q : Pair L (join U) := by
    refine ⟨pair.complete,fun x z => pair.down x (variance (single U) (refl L) x z),?_⟩
    exact liftJoin (fun x z => variance (refl L) (single U) x (pair.up x z))
      (preserved _ (closedJoin U))
  exact upper q

theorem inside : le L U :=
  lower (show Pair U L from ⟨stableU,upper improved,lower improved⟩)

theorem base : L bot := pair.complete _ (fun _ h => False.elim h)

end F17.ProperSubtree.Interval
