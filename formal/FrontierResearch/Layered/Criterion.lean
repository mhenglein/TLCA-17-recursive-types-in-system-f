import FrontierResearch.Layered.Test

namespace F17.Layered
open Pure.Model
open Tags (Can ap codes closedAp initial bot cb cp)
open Diagonal (base coded valid other differs code)
open Interaction (recursion)
open Stream.Raw (empty)

def separates (W : Policy) (n : Ty) (c : Tm) :=
  ∀ i d q, W n i d q → (∀ x, Closed x → q.holds x → holds W n initial seed x) →
    (name d).holds (lowInput c) ∧ q.holds (input n c)

theorem lowerInput {n t c} (hc : Has 0 [] c (.arr t n)) :
    low n seed (lowInput c) := by
  have p : low (.arr t n) seed (lowerRaw c) :=
    Tags.fundamental hc trivial ce ce (fun _ => ⟨0,trivial,rfl⟩) (by intro i a h; simp at h)
  exact p bot cb (Tags.basic _ _ _ _)

theorem criterion {n : Ty} {c r f} {W : Policy} (o : n.ok 0)
    (hr : Has 0 [] r (recursion n f)) (ok : ready W)
    (free : ∀ q, W (other n) 0 (.var 0) q)
    (xl : low n seed (lowInput c)) (xh : holds W n initial seed (input n c))
    (separate : separates W n c) : ¬ Algebra.Law n c r := by
  intro law
  have initialOK : choices W (base n) empty initial seed :=
    fun _ => ⟨0,.var 0,rfl,rfl,free _⟩
  have rgood : holds W (recursion n f) initial seed (raw n r) :=
    typing ok hr (Diagonal.legalBase _) ce initialOK .nil ce ce
      (by intro i a h; simp at h) (by intro i a h; simp at h)
  have bad : (answer n r).holds (run (call n r) (lowInput c) (input n c)) := by
    refine rgood (other n) (differs _).1 0 _ _ (free (answer n r))
      bot cb (Tags.basic _ _ _ _) step cs ?_ (lowInput c) (closedAp (cl c) _)
      ?_ (input n c) (closedAp (closedAp (cr n c) _) _) ?_
    rotate_left
    · unfold low; rw [Tags.weaken]; exact xl
    · rw [weaken]; exact xh
    intro t ht i d q h b cb' _ j cj jgood v cv _ u cu ugood x cx _ p cpx _
    rw [invoke (codes.valid i) (show Closed (code t) from cp _) cb' cj cv cu cx cpx]
    intro eq
    obtain ⟨et,ej,eu,_⟩ := ExactStep.fields eq
    have en : t = n := (Diagonal.hit t n).mp (et.symm ▸ (show code n (Diagonal.key n) from Ent.refl))
    subst t j u
    have sub : ∀ y, Closed y → q.holds y → holds W n initial seed y := by
      intro z cz hz
      have e := jgood bot cb (name d).base z cz hz
      rw [weaken,weaken,idAt cb cz] at e
      exact e
    obtain ⟨a,b'⟩ := separate _ _ _ h sub
    exact ugood _ (closedAp (cl c) _) a _ (closedAp (closedAp (cr n c) _) _) b' (equation o law)
  exact bad (equation o law)

end F17.Layered
