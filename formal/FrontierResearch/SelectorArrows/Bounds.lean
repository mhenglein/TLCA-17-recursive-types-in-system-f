import FrontierResearch.SelectorArrows.Tree

/-! At a selector the tests range over J. At an arrow the two
coordinates are determined by its domain and codomain. -/
namespace F17.SelectorArrows
open Pure.Model Diagonal
open ProperSubtree.Interval (Pred le)
open SelectorUnions (Stable close into stableClose attained limitAp)
open FiniteSelectors (act inputs incAct limitAct bottomAct)
open Tags (ap bot apBot)

abbrev Family := Tree → Pred
def incl (A B : Family) := ∀ i, le (A i) (B i)
def stable (A : Family) := ∀ i, Stable (A i)

def ordinary (J : List Tree) (s : Nat) (f : D) :=
  ∀ t, Ty.ok 0 t → free J t → ∀ xs : List D, xs.length = s → inputs Closed xs →
    act f t xs ∈ bot :: xs

def F (J : List Tree) (A B : Family) : Family
  | .atom s => fun f => ordinary J s f ∧
    ∀ j ∈ J, ∀ xs : List D, xs.length = s → inputs Closed xs → inputs (A j) xs →
      B j (act f (ty j) xs)
  | .arr a b => fun f => ∀ x, Closed x → A a x → B b (ap f x)

theorem same (A) : incl A A := fun _ _ h => h

theorem variance {J A A' B B'} (i : incl A' A) (k : incl B B') :
    incl (F J A B) (F J A' B') := by
  intro t f u
  cases t with
  | atom => exact ⟨u.1,fun j m xs l h p => k j _ (u.2 j m xs l h (fun x v => i j x (p x v)))⟩
  | arr a b => exact fun x c p => k b _ (u x c (i a x p))

theorem preserved (J A) {B} (b : stable B) : stable (F J A B) := by
  intro i
  cases i with
  | arr a d =>
    constructor
    · intro x _ _
      rw [apBot]
      exact (b d).base
    intro u h p x c z
    rw [limitAp]
    exact (b d).chain _ (fun _ _ m => (h m).app (.refl x)) (fun n => p n x c z)
  | atom s =>
    constructor
    · constructor
      · intro t o d xs l c
        simp [bottomAct]
      intro j m xs l c z
      rw [bottomAct]
      exact (b j).base
    intro u h p
    constructor
    · intro t o d xs l c
      obtain ⟨n,e⟩ := attained (incAct h t xs) (bot :: xs) (fun i => (p i).1 t o d xs l c)
      rw [limitAct,e]
      exact (p n).1 t o d xs l c
    intro j m xs l c z
    rw [limitAct]
    exact (b j).chain _ (incAct h (ty j) xs) (fun i => (p i).2 j m xs l c z)

structure Bounds (J : List Tree) (A B : Family) : Prop where
  complete : stable A
  down : incl (F J B A) A
  up : incl B (F J A B)

def L (J : List Tree) (s : Tree) (x : D) := ∀ A B, Bounds J A B → A s x
def U (J : List Tree) (s : Tree) (x : D) := ∃ A B, Bounds J A B ∧ B s x

theorem lower {J A B} (p : Bounds J A B) : incl (L J) A := fun _ _ h => h A B p
theorem upper {J A B} (p : Bounds J A B) : incl B (U J) := fun _ _ h => ⟨A,B,p,h⟩

theorem bounds (J) : Bounds J (L J) (U J) where
  complete := fun s => ⟨fun _ _ p => (p.complete s).base,
    fun u h v _ _ p => (p.complete s).chain u h (fun n => lower p s _ (v n))⟩
  down := fun s x h _ _ p => p.down s x (variance (upper p) (lower p) s x h)
  up := by
    rintro s x ⟨A,B,p,h⟩
    exact variance (lower p) (upper p) s x (p.up s x h)

theorem improved (J) : Bounds J (F J (U J) (L J)) (F J (L J) (U J)) :=
  ⟨preserved _ _ (bounds J).complete,variance (bounds J).up (bounds J).down,
    variance (bounds J).down (bounds J).up⟩

theorem coupled (J s x) :
    (L J s x ↔ F J (U J) (L J) s x) ∧ (U J s x ↔ F J (L J) (U J) s x) :=
  ⟨⟨lower (improved J) s x,(bounds J).down s x⟩,
    ⟨(bounds J).up s x,upper (improved J) s x⟩⟩

theorem stableU (J) : stable (U J) := by
  let C := fun s => close (U J s)
  have i : incl (U J) C := fun s => into (U J s)
  have c : stable C := fun s => stableClose (U J s)
  have q : Bounds J (L J) C := by
    refine ⟨(bounds J).complete,fun s x h => (bounds J).down s x (variance i (same _) s x h),?_⟩
    intro s x h
    exact h _ (preserved J (L J) c s) (fun y v => variance (same _) i s y ((bounds J).up s y v))
  intro s
  exact ⟨upper q s _ (c s).base,fun u h p =>
    upper q s _ ((c s).chain u h (fun n => i s _ (p n)))⟩

theorem inside (J) : incl (L J) (U J) :=
  lower (show Bounds J (U J) (L J) from
    ⟨stableU J,upper (improved J),lower (improved J)⟩)

end F17.SelectorArrows
