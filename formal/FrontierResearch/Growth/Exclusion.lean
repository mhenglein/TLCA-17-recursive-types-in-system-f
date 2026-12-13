import FrontierResearch.Growth.Self

/-! At the hidden carrier tag either the recursive call is bounded,
or one probe forces the guard to fail for every sufficiently large
index. No uniform bound across calls is used. -/
namespace F17.Growth
open Pure.Model
open Diagonal (code key hit start closedRaw raw other differs unique)
open Tags (ap cp closedAp)
open Interaction (recursion)
open Finite (mark transport)

def answer : Can where
  holds _ x := bounded (x none)
  base _ := ⟨0,fun _ _ h => h⟩
  later _ h := h

theorem typedCall {l c r f}
    (p : holds (big l (diag (start (N l) c))) (N l) initial 0 (diag (start (N l) c)))
    (z : holds (big l (diag (start (N l) c))) (recursion (N l) f) initial 0 (diag (raw (N l) r))) :
    bounded (ap (call (N l) c r) (start (N l) c)) := by
  let n := N l
  let w := start n c
  have hw : good (diag w) := fun _ => closedAp (closedRaw n c) _
  apply z 0 (Nat.le_refl _) (other n) (differs n).1 answer (free _ _ _)
    0 (Nat.le_refl _) (diag (step n w)) (fun _ => stepClosed _ _) _
    0 (Nat.le_refl _) (diag w) hw
  · rw [weaken]; exact p
  intro m _ i _ q d a _ j hj u b _ v hv g k _ x hx _
  change bounded (ap (ap (ap (ap (step n w) (code i)) (j none)) (v none)) (x none))
  rw [runStep _ _ (show Closed (code i) from cp _) (hj none) (hv none) (hx none)]
  apply nextBound
  by_cases e : i = n
  · rcases d.1 e with y|⟨t,h,y⟩
    · obtain ⟨s,r⟩ := (show bounded (ap (v none) w) from
        g b (Nat.le_refl _) (diag w) hw (q.later (Nat.zero_le b) y))
      exact ⟨s,fun d le p => r d le p.2.2⟩
    · have m := u a (Nat.le_refl _) (probe t) (probeClosed t) (q.later (Nat.zero_le a) y)
      rw [weaken,weaken] at m
      obtain ⟨s,r⟩ := finiteSeen (fresh l h).1 ((privateAt _ _ h _).mpr (.inl rfl)) m
      exact ⟨s,fun d le p => r d le (p.2.1 t h)⟩
  exact ⟨0,fun _ _ h => e ((hit i n).mp h.1)⟩

theorem noRule {l c r a f} (p : Has 0 [] c (.arr a (N l)))
    (z : Has 0 [] r (recursion (N l) f)) : ¬ Algebra.Law (N l) c r := by
  intro h
  have o := (shape l).1
  let w := diag (start (N l) (mark (N l) c))
  have b := constructorPasses p w
  have g := typed o (available b) z
  exact unbounded o (transport o (unique (shape l).2) h) (typedCall b g)

end F17.Growth
