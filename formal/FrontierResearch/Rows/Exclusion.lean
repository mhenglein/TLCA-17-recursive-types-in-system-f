import FrontierResearch.Rows.Criterion

namespace F17.Rows
open Pure.Model Diagonal
open Tags (ap finAp constFin eval)
open Tags.Boundary (finId)
open Joins (Observation identity)
open Finite (mark transport)
open Interaction (recursion)

def observe (d : List Path) : Observation where
  test j := ∀ i ∈ reserved d, seen d i (ap j (probe d (tests d) i))
  finite := by
    intro f p x
    exact Joins.every (reserved d) (fun i y => seen d i (ap (f y) (probe d (tests d) i)))
      (fun i => finAp (finAp (finAp p (constFin (probe d (tests d) i))) (constFin (code i)))
        (constFin (handler d i none)) x .ground)

theorem passes (d) : (observe d).test identity := by
  intro i _
  rw [identity,eval finId (probeClosed _ _ _)]
  exact sees _ _ _

theorem splitTest (d w) : separates (observe d) (big d (diag w)) (N d) w := by
  intro q b j _ t h
  rcases b.2.1 rfl with v|⟨i,v,z⟩
  · exact v
  have p : big d (diag w) i palette := (privateAt _ _ v _).mpr (.inl rfl)
  exact False.elim (unseen (fresh d v).1 p (h _ (soloGood (probeClosed _ _ _)) z) (t i v))

/-- No candidate programs pass the open law, for any list of paths.
The input type of the constructor and body of recursion are arbitrary. -/
theorem noRule {d c r a f} (p : Has 0 [] c (.arr a (N d)))
    (z : Has 0 [] r (recursion (N d) f)) : ¬ Algebra.Law (N d) c r := by
  intro h
  have o := (shape d).1
  let w := start (N d) (mark (N d) c)
  have b := constructorPasses p (diag w)
  have g := typed o (available b) z
  exact criterion (observe d) o (free d (diag w) _) b g (passes d) (splitTest d w)
    (transport o (unique (shape d).2) h)

theorem previous : N [.poly .stop] = Joins.Relay.N := rfl

end F17.Rows
