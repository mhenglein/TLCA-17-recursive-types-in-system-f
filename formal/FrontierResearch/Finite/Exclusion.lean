import FrontierResearch.Finite.Policy

namespace F17.Finite
open Pure.Model Diagonal
open Tags (ap finAp constFin eval)
open Tags.Boundary (finId)
open Joins (Observation identity palette)
open Interaction (recursion)

def observe (d : Nat) : Observation where
  test j := ∀ i ∈ reserved, seen d i (ap j (probe (tests d) i))
  finite := by
    intro f p x
    exact Joins.every reserved (fun i y => seen d i (ap (f y) (probe (tests d) i)))
      (fun i => finAp (finAp (finAp p (constFin (probe (tests d) i))) (constFin (code i)))
        (constFin (handler d i)) x .ground)

theorem passes (d) : (observe d).test identity := by
  intro i _
  rw [identity,eval finId (probeClosed _ _)]
  exact sees _ _ _

theorem separates (d w) : (observe d).separates (big d w) (N d) w := by
  intro q b j _ t h
  rcases b.2.1 rfl with v|⟨i,v,z⟩
  · exact v
  have p : big d w i palette := (privateAt _ _ v _).mpr (.inl rfl)
  exact False.elim (unseen (fresh d v).1 p (h _ (probeClosed _ _) z) (t i v))

/-- No candidate programs pass the open law, at any finite depth d.
The input type of the constructor and body of recursion are arbitrary. -/
theorem noRule {d c r a f} (p : Has 0 [] c (.arr a (N d)))
    (z : Has 0 [] r (recursion (N d) f)) : ¬ Algebra.Law (N d) c r := by
  intro h
  have o := (shape d).1
  let w := start (N d) (mark (N d) c)
  have b := constructorPasses p w
  have g := typed o (available b) z
  exact (observe d).criterion o (free d w _) b g (passes d) (separates d w)
    (transport o (unique (shape d).2) h)

/-- The typed failure of Theorem 29 survives for its old test, but
even changing both programs cannot make the equation true. -/
theorem relay :
    N 1 = Joins.Relay.N ∧ Has 0 [] Joins.Relay.C (.arr (N 1) (N 1)) ∧
    Has 0 [] Joins.Relay.reader (recursion (N 1) (.var 0)) ∧
    (∀ c r, Has 0 [] c (.arr (N 1) (N 1)) → Has 0 [] r (recursion (N 1) (.var 0)) →
      ¬ Algebra.Law (N 1) c r) :=
  ⟨rfl,Joins.Relay.typed,Joins.Relay.readerHas,fun _ _ p v => noRule p v⟩

end F17.Finite
