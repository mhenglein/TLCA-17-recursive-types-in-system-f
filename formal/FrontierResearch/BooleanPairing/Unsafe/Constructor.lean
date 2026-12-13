import FrontierResearch.FiniteSelectors.Law

/-! Recheck constructor typing directly under the guarded policy.
No variance condition is placed on the negative binders of the carrier. -/
namespace F17.BooleanPairing.Unsafe
open Pure.Model Diagonal ProperSubtree
open Tags (initial cb bot)
open Interaction (recursion)

variable {s W n} (k : Ready s W n)
include k

theorem permitConstructor {w} (e : w ≠ Fibre.hi) :
    permits (add W n w) (critical n false) := by
  intro a b τ σ f l h miss p
  have base := (k.after w e).1 l (σ := σ) (fun j => (h j).1) a
  have ok := filledClosed l a 0
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    apply p _ ok
    simpa [interp,fill,holds] using h i
  by_cases d : fill τ a 0 = n
  · have safeB : safe 0 b := Classical.byContradiction fun bad =>
      miss ⟨⟨v,τ,l,d⟩,by simp,bad⟩
    rw [d] at ok ⊢
    exact meet e safeB
      (p n ok _ ⟨k.unrestricted _,fun _ => .inl (.inr rfl)⟩)
      (p n ok _ ⟨k.unrestricted _,fun _ => .inr (.inr rfl)⟩)
  exact p _ ok _ ⟨base,fun a => False.elim (d a)⟩

theorem passesConstructor {c a} (o : Ty.ok 0 n) (p : Has 0 [] c (.arr a n))
    (avoid : ¬ atSite n false c) :
    holds (add W n (start n c)) n initial (start n c) := by
  obtain ⟨q,u⟩ := k.defaultTag
  have d : add W n (start n c) (other n) q := ⟨u,fun e => False.elim ((differs n).2 e)⟩
  rw [fixed o _ initial (fun _ => q)]
  exact typing (permitConstructor k (distinct p)) p avoid (legalBase n)
    (fun _ => d) Stream.Raw.valid (by intro i a e; simp at e) bot cb (basic _ _ _)

/-- At least one actual constructor site is required. The recursor
may contain any number of proper matches. -/
theorem matchAtBottom {c r a f t m b} (o : Ty.ok 0 n)
    (y : Ty.ok 0 t) (d : t ≠ n) (free : ∀ q, W t q)
    (p : Has 0 [] c (.arr a n)) (z : Has 0 [] r (recursion n f))
    (h : Algebra.Law n c r) (pm : Has 0 [] m (.arr b n))
    (same : start n c = start n m) : atSite n false m := by
  apply Classical.byContradiction
  intro avoid
  have w := passesConstructor k o pm avoid
  rw [← same] at w
  obtain ⟨q,u⟩ := k.defaultTag
  have b : add W n (start n c) (other n) q := ⟨u,fun e => False.elim ((differs n).2 e)⟩
  have v := typed (k.complete o (distinct p) w) b z
  exact noFix (accessible o y d free w v) (ProperSubtree.equation o h t)

omit k in
theorem selectorsAtBottom {c r a f m b} (o : Ty.ok 0 n)
    (z : covers FiniteSelectors.selectors true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) (h : Algebra.Law n c r) :
    Has 0 [] m (.arr b n) → start n c = start n m → atSite n false m ∧ ¬ check true n := by
  have g := fun u => FiniteSelectors.noRule o u z p v h
  intro pm same
  refine ⟨?_,g⟩
  let J := List.range (sizeOf n)
  have fr : FiniteSelectors.free J n := by
    intro j _ e
    subst n
    exact g ((FiniteSelectors.shape j).2.2 true)
  obtain ⟨_,y,d,u⟩ := FiniteSelectors.fresh J n
  exact matchAtBottom (FiniteSelectors.ready fr (FiniteSelectors.bounded (Nat.le_refl _) z))
    o y d (FiniteSelectors.outside u) p v h pm same

omit k in
theorem selectorsNeed {c r a f} (o : Ty.ok 0 n)
    (z : covers FiniteSelectors.selectors true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) (h : Algebra.Law n c r) :
    atSite n false c ∧ ¬ check true n :=
  selectorsAtBottom o z p v h p rfl

end F17.BooleanPairing.Unsafe
