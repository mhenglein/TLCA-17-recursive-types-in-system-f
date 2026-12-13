import FrontierResearch.FiniteSelectors.Law

/-! Restricting tags is a set operation. The same arity appearing
twice does not create two different tests. -/
namespace F17.FiniteSelectors
open Pure.Model Diagonal

theorem sameBounds {J K : List Nat} (e : ∀ j, j ∈ J ↔ j ∈ K) (A B) :
    Bounds J A B ↔ Bounds K A B := by
  have r (C D) : F J C D = F K C D := by
    funext s f
    simp only [F,ordinary,free,e]
  exact ⟨fun h => ⟨h.complete,r B A ▸ h.down,r A B ▸ h.up⟩,
    fun h => ⟨h.complete,(r B A).symm ▸ h.down,(r A B).symm ▸ h.up⟩⟩

theorem samePolicy {J K : List Nat} (e : ∀ j, j ∈ J ↔ j ∈ K) :
    policy J = policy K := by
  funext t q
  change (∀ j ∈ J, t = sel j → ∀ x, q.holds x ↔ L J j x) =
    (∀ j ∈ K, t = sel j → ∀ x, q.holds x ↔ L K j x)
  simp only [L,e,sameBounds e]

theorem sameCut {J K : List Nat} (e : ∀ j, j ∈ J ↔ j ∈ K) (n) :
    cut J n = cut K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (s g t f) : mix J s g t f = mix K s g t f := by
      funext a
      simp only [mix,keyed,free,e]
    simp only [cut,ih,h]

end F17.FiniteSelectors
