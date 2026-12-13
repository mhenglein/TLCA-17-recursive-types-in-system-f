import FrontierResearch.Arrays.Policy

/-! In each copy one finite test of the map back suffices.
Require accessibility only in all sufficiently large copies. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code key hit builds answer other differs raw closedRaw noFix unique)
open Joins (Observation identity)
open Tags (ap cp cb bot closedAp finAp constFin eval)
open Tags.Boundary (finId)
open Interaction (recursion)
open Finite (mark transport)

def observe (l : List Path) (m : Nat) : Observation where
  test j := ∀ i ∈ reserved, Rows.seen (paths l) i (ap j (witness l (keys l) i (m,none)))
  finite := by
    intro f p x
    exact Joins.every reserved (fun i y => Rows.seen (paths l) i
      (ap (f y) (witness l (keys l) i (m,none))))
      (fun i => finAp (finAp (finAp p (constFin (witness l (keys l) i (m,none))))
        (constFin (code i))) (constFin (Rows.handler (paths l) i none)) x .ground)

theorem success (l m) : (observe l m).test identity := by
  intro i _
  rw [identity,eval finId (witnessGood _ _ _ _)]
  exact Rows.sees (paths l) (keys l m) i

def trees : Can where
  holds _ x := Soon (fun m => answer.holds (x (m,none)))
  base _ := always fun _ => answer.base
  later _ h := h

theorem splitTest {l w t q j n} (d : big l (diag w) t q)
    (u : ∀ x, good x → q.holds n x →
      holds (big l (diag w)) (N l) initial n (act j x)) :
    q.holds n (diag w) ∨ Soon (fun m =>
      ¬ (code (t m) (key (N l)) ∧ (observe l m).test (j (m,none)))) := by
  rcases d.2.1 with rfl|⟨r,rfl⟩
  · exact .inl trivial
  by_cases e : r = N l
  · subst r
    rcases d.2.2.1 rfl with h|⟨i,v,h⟩
    · exact .inl (q.later (beginAt _) h)
    have g := u _ (witnessGood _ _ _) (q.later (beginAt _) h)
    have y := unseen (safe l v).1 ((privateAt l _ v _).mpr (.inl rfl)) g
    exact .inr (y.imp fun m h k => h (k.2 i v))
  exact .inr (always fun _ h => e ((hit _ _).mp h.1))

theorem accessible {l c r f}
    (p : holds (big l (diag (Diagonal.start (N l) c))) (N l) initial start
      (diag (Diagonal.start (N l) c)))
    (z : holds (big l (diag (Diagonal.start (N l) c))) (recursion (N l) f)
      initial start (diag (raw (N l) r))) :
    Soon (fun m => answer.holds
      (ap ((observe l m).call (N l) c r) (Diagonal.start (N l) c))) := by
  let n := N l
  let w := Diagonal.start n c
  have hw : good (diag w) := fun _ => closedAp (closedRaw n c) _
  apply z start (stay _) (fixed (other n)) (fun _ => (differs n).1) trees (free _ _ _)
    start (stay _) (fun j => (observe l j.1).step n w) (fun _ => Observation.closed _ _ _) _
    start (stay _) (diag w) hw
  · rw [weaken]; exact p
  intro k _ i _ q d a _ j hj u b ab v hv g r _ x hx _
  have test := splitTest (j := j) (n := a) d (by
    intro y c h
    have p := u a (stay _) y c h
    rw [weaken,weaken] at p
    exact p)
  change Soon fun m => answer.holds
    (ap (ap (ap (ap ((observe l m).step n w) (code (i m))) (j (m,none)))
      (v (m,none))) (x (m,none)))
  have run (m : Nat) := (observe l m).invoke n w (show Closed (code (i m)) from cp _)
    (hj (m,none)) (hv (m,none)) (hx (m,none))
  rcases test with h|h
  · have z := g b (stay _) (diag w) hw (q.later ab h)
    apply (show Soon (fun m => answer.holds (ap (v (m,none)) w)) from z).imp
    intro m h
    rw [run]
    by_cases e : code (i m) (key n) ∧ (observe l m).test (j (m,none))
    · rw [Observation.success _ e]; exact builds h
    rw [Observation.silent _ e]; exact answer.base
  apply h.imp
  intro m e
  rw [run,Observation.silent _ e]; exact answer.base

theorem noRule {l c r a f} (p : Has 0 [] c (.arr a (N l)))
    (z : Has 0 [] r (recursion (N l) f)) : ¬ Algebra.Law (N l) c r := by
  intro h
  have o := (shape l).1
  let w := diag (Diagonal.start (N l) (mark (N l) c))
  have b := constructorPasses p w
  have g := typed o (available b) z
  obtain ⟨m,v⟩ := accessible b g
  exact noFix (v m (Nat.le_refl _))
    ((observe l m).self o (transport o (unique (shape l).2) h) (success l m))

end F17.Arrays
