import FrontierResearch.SelectorUnions.Chains

/-! Two coordinates. The result type determines the number of arguments.
The tag being tested determines which coordinate checks those arguments. -/
namespace F17.MixedSelectors
open Pure.Model Diagonal
open ProperSubtree.Interval (Pred le)
open SelectorUnions (Increasing limit Stable close into stableClose attained limitAp)
open Tags (bot ap apBot)
open Height (sub)

abbrev K := SelectorUnions.K

inductive Slot where
  | one
  | two

def ty : Slot → Ty
  | .one => I
  | .two => K

theorem disjoint : I ≠ K := by decide

theorem unique {s j} (h : ty s = ty j) : s = j := by
  cases s <;> cases j <;> first | rfl | exact False.elim (disjoint h) | exact False.elim (disjoint h.symm)

def free (t : Ty) := ∀ j, t ≠ ty j

theorem atO : free vv := by intro j; cases j <;> decide

/-- For the unary selector y is unused. Taking y = x gives the exact
unary test, even though the common finite list has three entries. -/
def run : Slot → D → D → D → D
  | .one, h, x, _ => ap h x
  | .two, h, x, y => ap (ap h x) y

def act (s : Slot) (f : D) (t : Ty) := run s (ap f (code t))

theorem increasingAct {u} (h : Increasing u) (s t x y) :
    Increasing (fun i => act s (u i) t x y) := by
  intro i j e
  have m := ((h e).app (sub.refl (code t))).app (sub.refl x)
  cases s
  · exact m
  · exact m.app (.refl _)

theorem limitAct (u s t x y) :
    act s (limit u) t x y = limit (fun i => act s (u i) t x y) := by
  cases s <;> simp only [act,run,limitAp]

abbrev Family := Slot → Pred
def incl (A B : Family) := ∀ s, le (A s) (B s)
def stable (A : Family) := ∀ s, Stable (A s)
theorem same (A) : incl A A := fun _ _ h => h

def ordinary (s : Slot) (f : D) := ∀ t, Ty.ok 0 t → free t → ∀ x y, Closed x → Closed y →
  act s f t x y ∈ [bot,x,y]

def F (A B : Family) (s : Slot) (f : D) := ordinary s f ∧
  ∀ j x y, Closed x → Closed y → A j x → A j y → B j (act s f (ty j) x y)

theorem variance {A A' B B'} (i : incl A' A) (k : incl B B') : incl (F A B) (F A' B') :=
  fun _ _ u => ⟨u.1,fun j x y h l p q => k j _ (u.2 j x y h l (i j x p) (i j y q))⟩

theorem preserved (A) {B} (b : stable B) : stable (F A B) := by
  intro s
  constructor
  · constructor
    · intro t _ _ x y _ _
      cases s <;> simp [act,run]
    intro j x y _ _ _ _
    cases s <;> simpa only [act,run,apBot] using (b j).base
  intro u h p
  constructor
  · intro t o d x y v w
    obtain ⟨n,e⟩ := attained (increasingAct h s t x y) [bot,x,y] (fun i => (p i).1 t o d x y v w)
    rw [limitAct,e]
    exact (p n).1 t o d x y v w
  intro j x y v w a c
  rw [limitAct]
  exact (b j).chain _ (increasingAct h s (ty j) x y) (fun i => (p i).2 j x y v w a c)

structure Bounds (A B : Family) : Prop where
  complete : stable A
  down : incl (F B A) A
  up : incl B (F A B)

def L (s : Slot) (x : D) := ∀ A B, Bounds A B → A s x
def U (s : Slot) (x : D) := ∃ A B, Bounds A B ∧ B s x

theorem lower {A B} (p : Bounds A B) : incl L A := fun _ _ h => h A B p
theorem upper {A B} (p : Bounds A B) : incl B U := fun _ _ h => ⟨A,B,p,h⟩

theorem bounds : Bounds L U where
  complete := fun s => ⟨fun _ _ p => (p.complete s).base,
    fun u h v _ _ p => (p.complete s).chain u h (fun n => lower p s _ (v n))⟩
  down := fun s x h _ _ p => p.down s x (variance (upper p) (lower p) s x h)
  up := by
    rintro s x ⟨A,B,p,h⟩
    exact variance (lower p) (upper p) s x (p.up s x h)

theorem improved : Bounds (F U L) (F L U) :=
  ⟨preserved _ bounds.complete,variance bounds.up bounds.down,variance bounds.down bounds.up⟩

theorem coupled (s x) : (L s x ↔ F U L s x) ∧ (U s x ↔ F L U s x) :=
  ⟨⟨lower improved s x,bounds.down s x⟩,⟨bounds.up s x,upper improved s x⟩⟩

theorem stableU : stable U := by
  let C := fun s => close (U s)
  have i : incl U C := fun s => into (U s)
  have c : stable C := fun s => stableClose (U s)
  have q : Bounds L C := by
    refine ⟨bounds.complete,fun s x h => bounds.down s x (variance i (same L) s x h),?_⟩
    intro s x h
    exact h _ (preserved L c s) (fun y v => variance (same L) i s y (bounds.up s y v))
  intro s
  exact ⟨upper q s _ (c s).base,fun u h p =>
    upper q s _ ((c s).chain u h (fun n => i s _ (p n)))⟩

theorem inside : incl L U :=
  lower (show Bounds U L from ⟨stableU,upper improved,lower improved⟩)

end F17.MixedSelectors
