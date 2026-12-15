# cert/Bridge.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Suffix
import Observation

namespace Cut17
open F17 F17.Stream CarrierAmplification CarrierAmplification.Continuation

/-- This is a proof obligation, not an axiom. No instance is assumed globally.
    A traversal is supplied by the checked raw equation theorem below. -/
def TraceChains : Prop :=
  ∀ {u v : Ty} {e d : Tm}, u.ok 0 → v.ok 0 →
    Has 0 [] e (.arr u v) → Has 0 [] d (.arr v u) →
    FirstPass.Recorded u FirstPass.base FirstPass.base (FirstPass.root u v e d) 0 1 0 →
    Traces u v

theorem noSplit (chains : TraceChains) {s : Ty} {e d : Tm}
    (emb : Embeds 0 (Z s) s e d) : False :=
  impossible emb.target (chains emb.source emb.target emb.code emb.decode
    (R2Head.fromRaw emb.code emb.decode emb.left)).transfer

theorem conditional (chains : TraceChains) {n : Ty} {c r : Tm}
    (o : n.ok 0) (hc : Has 0 [] c (.arr (Z n) n))
    (hr : Has 0 [] r (Interaction.recursion n (Z FiniteSpecialisation.Relative.a))) :
    ¬ Algebra.Law n c r := fun law => noSplit chains (Continuation.split o hc hr law)

#print axioms conditional
end Cut17

````
