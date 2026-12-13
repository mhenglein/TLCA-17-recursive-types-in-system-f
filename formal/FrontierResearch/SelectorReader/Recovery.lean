import FrontierResearch.SelectorReader.Cuts

namespace F17.SelectorReader
open Pure.Model
open Tags (Can ap bot closedAp)
open SelectorUnions (Increasing limit)

def Approx (n : Nat) := ∀ ⦃s f⦄, Closed f → U s f → L s (cut n f)

theorem inputCut {s j n x} (ih : ∀ k, k ≤ n → Approx k) (c : Closed x) (d : Clean x)
    (p : Input s (L .one) (U j) x) : Input s (U .one) (L j) (cut n x) := by
  cases s with
  | one => exact ih n (Nat.le_refl _) c p
  | read =>
    intro y e v
    cases n with
    | zero =>
      rw [zeroCut (low c d),Tags.apBot]
      exact (bounds.complete j).base
    | succ n =>
      rw [cutAp n _ e]
      have h := ih n (Nat.le_succ n)
      exact h (closedAp c _) (p _ (closedCut n e) (h e v))

theorem freeCut {s n x} (ih : ∀ k, k ≤ n → Approx k) (c : Closed x) (d : Clean x)
    {q : Can} (g : Good q.holds) (p : Input s (L .one) q.holds x) :
    Input s (U .one) q.holds (cut n x) := by
  cases s with
  | one => exact g.down (below.ofSub (smaller _ c)) p
  | read =>
    intro y e v
    cases n with
    | zero =>
      rw [zeroCut (low c d),Tags.apBot]
      exact q.base
    | succ n =>
      rw [cutAp n _ e]
      exact g.down (below.ofSub (smaller _ (closedAp c _)))
        (p _ (closedCut n e) (ih n (Nat.le_succ n) e v))

theorem approximation (n) : Approx n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s f c h
    match n with
    | 0 =>
      rw [zeroCut (low c (cleanU c h))]
      exact (bounds.complete s).base
    | 1 =>
      apply bounds.down
      constructor
      · intro t _ _ q _ x _ _ _
        rw [oneCut c h]
        exact q.base
      intro i x _ _ _
      rw [oneCut c h]
      exact (bounds.complete i).base
    | n+2 =>
      have k (j) (u : j ≤ n) : Approx j := ih j (by omega)
      apply bounds.down
      constructor
      · intro t o a q g x e d v
        have z := (bounds.up _ _ h).1 t o a q g _ (closedCut n e) (cleanCut n e d)
          (freeCut k e d g v)
        exact g.down (below.ofSub ((cutAct n f t e).trans
          (smaller n (closedAp (closedAp c _) _)))) z
      intro i x e d v
      have z := (bounds.up _ _ h).2 i _ (closedCut n e) (cleanCut n e d) (inputCut k e d v)
      exact (bounds.complete i).down (below.ofSub (cutAct n f _ e))
        (k n (Nat.le_refl _) (closedAp (closedAp c _) _) z)

theorem coincide (s) {f} (c : Closed f) : U s f ↔ L s f := by
  refine ⟨fun h => ?_,inside s f⟩
  apply bounds.complete s f
  exact fun a _ v => ⟨_,approximation (sizeOf a) c h,recover _ c a (Nat.le_refl _) v⟩

theorem fixedPoint (s f) : L s f ↔ F L L s f := by
  refine ⟨fun v => variance inside (same _) s f (lower improved _ _ v),fun v => ?_⟩
  apply bounds.down
  refine ⟨v.1,?_⟩
  intro i x c d h
  apply v.2 i x c d
  cases s with
  | one => exact (coincide i c).mp h
  | read => exact fun y p u => (coincide i (closedAp c _)).mp (h y p u)

end F17.SelectorReader
