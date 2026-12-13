import FrontierResearch.Joins.Constructor

/-! The recursor may supply the carrier literally. At a safe binder
we can also handle every proper match by intersection. -/
namespace F17.Joins
open Pure.Model Diagonal
open Probes (limit width)
open Returning (endsAt)
open Interaction (recursion)
open Tags (ap extendAt initial)

theorem excludes {u c r i w l σ y} (v : i ∈ names u c r) (e : endsAt 1 u)
    (p : holds (big u w (names u c r) l) (carrier u) σ y) : ¬ seen u i y :=
  unseen e (proper v).1 ((privateAt v _ _ _).mpr (.inl rfl)) p

theorem recursorPermits {u c r w l} (o : (carrier u).ok 0) (e : endsAt 1 u)
    (p : holds (big u w (names u c r) l) (carrier u) initial w) :
    permits (big u w (names u c r) l)
      (fun a b => limit r < width a ∨ critical (carrier u) true a b) := by
  intro a b τ σ _ h g no t
  by_cases z : ∃ k, a = Ty.var k
  · obtain ⟨k,rfl⟩ := z
    apply t _ (filledClosed h _ _)
    simpa [interp,fill,holds] using g k
  have m := miss (avoidBoth u c r).2 h z (Nat.le_of_not_lt (fun k => no (.inl k)))
  by_cases s : safe 0 b
  · obtain ⟨i,v,_⟩ := two u c r vv
    have d : w ≠ probe u l i := fun y => excludes v e p (y.symm ▸ sees u l i)
    exact meet d s (t _ (filledClosed h _ _) _
        ⟨fun _ => .inl (.inr rfl),fun k => False.elim (m k)⟩)
      (t _ (filledClosed h _ _) _
        ⟨fun _ => .inr ⟨i,v,.inr rfl⟩,fun k => False.elim (m k)⟩)
  apply t _ (filledClosed h _ _)
  refine ⟨fun y => .inl ?_,fun k => False.elim (m k)⟩
  have eq : a = carrier u :=
    Classical.byContradiction (fun d => no (.inr ⟨⟨z,τ,h,y⟩,fun _ => d,s⟩))
  subst a
  change holds _ _ σ w
  rw [fixed o _ σ initial]
  exact p

theorem recursorPasses {u c r w l f} (o : (carrier u).ok 0) (e : endsAt 1 u)
    (p : holds (big u w (names u c r) l) (carrier u) initial w)
    (z : Has 0 [] r (recursion (carrier u) f)) (m : ¬ atSite (carrier u) true r) :
    holds (big u w (names u c r) l) (recursion (carrier u) f) initial (raw (carrier u) r) :=
  typing (recursorPermits o e p) z (sites 0 [] m) (legalBase _) (fun _ => otherAt _ _ _ _ _ _)
    Stream.Raw.valid (by intro j t h; simp at h)

end F17.Joins
