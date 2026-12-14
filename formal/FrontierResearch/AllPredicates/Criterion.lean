import FrontierResearch.AllPredicates.Typing

namespace F17.Layered.Rows
open Pure.Model
open Tags (Can ap codes closedAp initial bot cb cp)
open Diagonal (base coded other differs code)
open Interaction (recursion)
open Stream.Raw (empty)

def separates (W : Policy) (n : Ty) (c : Tm) :=
  ∀ i d e q, W n i d e q → (∀ x, Closed x → q.holds x → holds W n initial seed init x) →
    (name d).holds (lowInput c) ∧ (∀ r, (e r).holds (lowInput c)) ∧ q.holds (input n c)

/-- The very same lower constructor result is supplied to the call.
Testing the two lower typings does not add an argument to the program. -/
theorem criterion {n : Ty} {c r f} {W : Policy} (o : n.ok 0)
    (hr : Has 0 [] r (recursion n f)) (st : stable W) (ok : ready W)
    (free : ∀ q, W (other n) 0 (.var 0) (uniform (name (.var 0))) q)
    (xl : low n seed (lowInput c)) (xh : holds W n initial seed init (input n c))
    (separate : separates W n c) : ¬ Algebra.Law n c r := by
  intro law
  have initialOK : choices W (base n) empty initial seed init :=
    fun _ => ⟨0,.var 0,rfl,rfl,free _⟩
  have rgood : holds W (recursion n f) initial seed init (raw n r) :=
    typing st ok hr (Diagonal.legalBase _) initialOK .nil ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩
      (by intro i a h; simp at h)
  have bad : (answer n r).holds (run (call n r) (lowInput c) (input n c)) := by
    refine rgood (other n) (differs _).1 0 _ _ _ (free (answer n r))
      bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) step cs ?_ (lowInput c) (closedAp (cl c) _)
      ?_ ?_ (input n c) (closedAp (closedAp (cr n c) _) _) ?_
    rotate_left
    · unfold low; rw [Tags.weaken]; exact xl
    · intro r
      unfold more insert low
      rw [Tags.weaken]
      exact xl
    · rw [weaken]; exact xh
    intro t ht i d e q h b cb' _ _ j cj jgood v cv _ _ u cu ugood x cx _ _ p cpx _
    rw [invoke (codes.valid i) (show Closed (code t) from cp _) cb' cj cv cu cx cpx]
    intro eq
    obtain ⟨et,ej,eu,_⟩ := ExactStep.fields eq
    have en : t = n := (Diagonal.hit t n).mp (et.symm ▸ (show code n (Diagonal.key n) from Ent.refl))
    subst t j u
    have sub : ∀ y, Closed y → q.holds y → holds W n initial seed init y := by
      intro z cz hz
      have a := jgood bot cb (name d).base (fun i => (e i).base) z cz hz
      rw [weaken,weaken,idAt cb cz] at a
      exact a
    obtain ⟨a,a',b'⟩ := separate _ _ _ _ h sub
    exact ugood _ (closedAp (cl c) _) a a' _ (closedAp (closedAp (cr n c) _) _) b' (equation o law)
  exact bad (equation o law)

end F17.Layered.Rows
