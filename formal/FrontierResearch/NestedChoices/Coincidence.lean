import FrontierResearch.NestedChoices.Gate

/-! Reindex the right set by bitwise complement. Thus the
two sets are represented by the same coding of a string. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}
open TraceRelabeling (require skip ask)
open PairedTraces (validAt oneLabel nilLeft onSingles among square)

variable {p : Pair} {U A : Mark}

def flip (s : Bits) := fun n => ¬ s n
def swap (p : Pair) : Pair := (p.1,fun s => p.2 (flip s))

theorem twice (s : Bits) : flip (flip s) = s := by
  funext i
  exact propext Classical.not_not

theorem flips (s) : rightChoice s = leftChoice (flip s) := by
  unfold rightChoice leftChoice
  apply congrArg marked
  funext i
  simp only [bit,flip]
  apply propext
  by_cases b : s i.1 <;> simp [b]

theorem firstOff (p : Pair) (L U) (z) (jz : z = 1 ∨ z = 2) (k : ¬ U none y)
    (v : ¬ query L (swap p) U none (hit z)) :
    ∃ A, options (swap p) z A ∧ ¬ A none y ∧ matchesAt U A none := by
  apply Classical.byContradiction
  intro n
  apply v
  rw [readingHit]
  intro A a o j m f
  cases j with
  | none =>
    have r : ¬ A none y := fun b => k (f.1 _ (here _) b)
    exact False.elim (n ⟨A,o,r,f⟩)
  | some t =>
    exact (readingHit _ _ _ _ _).mp (hitTip L (swap p) U t _ jz) A a o _ (here _) f


theorem forcedSame {s t : Bits} (x : matchesAt U (leftChoice s) none)
    (v : matchesAt U (leftChoice t) none) : s = t := by
  apply (forceBit _ _).mp
  intro i h
  have k := (x.2 (some i) (below _)).mp (fun _ => h)
  exact (v.2 (some i) (below _)).mpr k rfl

theorem atString {s : Bits} (p L z) (v : options (swap p) z (leftChoice s)) :
    ∀ j, query L (swap p) (leftChoice s) j (hit z) → leftChoice s j y := by
  intro j u
  exact (readingHit _ _ _ _ _).mp u _ (markedOK _) v j (here _)
    ⟨fun _ _ e => e,fun _ _ => Iff.rfl⟩

theorem coincidence (L : Fields) (p) : reader L (swap p) none observe ↔ separate p := by
  rw [observeAt]
  constructor
  · intro h s l r
    have i : options (swap p) 1 (leftChoice s) := Or.inr ⟨s,l,rfl⟩
    have j : options (swap p) 2 (leftChoice s) :=
      Or.inr ⟨flip s,show p.2 (flip (flip s)) from by rwa [twice],by rw [flips,twice]⟩
    exact h _ (markedOK _) (atString p L _ i) (atString p L _ j)
  intro h U _ a b
  apply Classical.byContradiction
  intro k
  obtain ⟨X,sx,o,u⟩ := firstOff p L U 1 (.inl rfl) k (fun t => k (a _ t))
  obtain ⟨Y,sy,q,v⟩ := firstOff p L U 2 (.inr rfl) k (fun t => k (b _ t))
  obtain ⟨s,hx,rfl⟩ := sx.resolve_left o
  obtain ⟨t,hy,rfl⟩ := sy.resolve_left q
  rw [flips] at v
  exact h s hx ((show s = flip t from forcedSame u v).symm ▸ (show p.2 (flip t) from hy))

theorem unstable {t} (h : ∀ p, test (policy (swap p)) t none observe ↔ separate p) :
    ¬ limited (fun p q => test (policy p) t none observe →
      test (policy (combine p q)) t none observe) := by
  rintro ⟨c,k⟩
  exact noRecord naturals (fun p => c (swap p)) fun p q x _ u =>
    (h _).mp (k _ _ u ((h _).mpr x))

open FiniteSpecialisation in
theorem packages (p : Pair) :
    (test (policy (swap p)) Joint.N none observe ↔ separate p) ∧
    (test (policy (swap p)) Binary.N none observe ↔ separate p) := by
  rw [jointTest,binaryTest]
  exact ⟨coincidence _ _,coincidence _ _⟩

end F17.NestedChoices
