import FrontierResearch.PairLaw.Policy

namespace F17.Layered.PairLaw
open Pure.Model
open Tags (ap codes closedAp bot cb cp)
open Diagonal (base other differs code)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Stream.Raw (empty)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The sole semantic premise is membership of the actual constructor
pair. There is no extra hypothesis about permission at a compound type. -/
theorem criterion {c r f t} (hc : Has 0 [] c (.arr t N))
    (hr : Has 0 [] r (Interaction.recursion N f)) (p : Member c) :
    ¬ Algebra.Law N c r := by
  intro law
  have initialOK : choices (policy c) (base N) empty initial seed init :=
    fun _ => ⟨0,rfl,free _ _⟩
  have rgood : holds (policy c) (Interaction.recursion N f) initial seed init
      (lowerRaw r) (raw N r) :=
    typing (fun h => h.1) (readyAt p) hr (Diagonal.legalBase _) initialOK
      ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩ (by intro i a h; simp at h)
  have xl := lowerInput hc
  have bad : (answer N r).holds (run (call N r) (lowInput c) (input N c)) := by
    refine rgood (other N) (differs _).1 0 _ _ _ (free _ (upper (answer N r)))
      bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) step cs ?_
      (lowInput c) (closedAp (cl c) _) ?_ ?_ (input N c) (closedAp (closedAp (cr N c) _) _) ?_
    rotate_left
    · unfold low; rw [Tags.weaken]; exact xl
    · intro r
      unfold more insert low
      rw [Tags.weaken]
      exact xl
    · rw [weaken]; exact p
    intro t ht i d e q h b cb' _ _ j cj jgood v cv _ _ u cu ugood x cx _ _ z cz _
    rw [invoke (codes.valid i) (show Closed (code t) from cp _) cb' cj cv cu cx cz]
    intro eq
    obtain ⟨et,ej,eu,_⟩ := ExactStep.fields eq
    have en : t = N := (Diagonal.hit t N).mp (et.symm ▸ (show code N (Diagonal.key N) from Ent.refl))
    subst t j u
    rcases h.2.2 rfl with ⟨ed,ee,pass⟩ | ⟨k,probe⟩
    · subst d e
      exact ugood _ (closedAp (cl c) _) xl (fun _ => xl)
        _ (closedAp (closedAp (cr N c) _) _) pass (equation closedN law)
    · have fail := jgood bot cb d.base (fun i => (e i).base)
        _ ((CombinedCalls.trial k).closed 0) probe
      rw [weaken,weaken,idAt cb ((CombinedCalls.trial k).closed 0)] at fail
      exact outside c k _ fail
  exact bad (equation closedN law)

end F17.Layered.PairLaw
