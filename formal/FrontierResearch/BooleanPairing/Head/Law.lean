import FrontierResearch.BooleanPairing.Head.Pass

namespace F17.BooleanPairing.Head
open Unsafe.Example F17.Stream

/-- k is an arbitrary raw term under the continuation binder.
The semantic contradiction does not require typing the constructor. -/
theorem noRule (k) {r f} (hr : Has 0 [] r (Interaction.recursion T f)) :
    ¬ Algebra.Law T (shell (hole k)) r :=
  excludes (passes k _) hr

theorem noFull {k r} (hc : Has 0 [] (shell (hole k)) (.arr (F T) T))
    (hr : Has 0 [] r (.all (body T))) : ¬ law T (shell (hole k)) r := by
  intro h
  apply noRule (f := F (.var 0)) k hr
  simpa only [Algebra.Law,Algebra.foldAt,Algebra.under,law,BooleanPairing.call,
    (typeFree hr).1,(typeFree hc).1,still hc,still hr] using h

theorem separation :
    Has 0 [] emptyMap (.arr T zero) ∧
    Embeds 0 (F T) T encoder D ∧
    Pair 0 T (pack T encoder) (proj T D 1) (proj T D 0) ∧
    ∀ r, Has 0 [] r (.all (body T)) → ¬ law T encoder r :=
  ⟨empty,readerHead,pairingHead,fun _ => noFull readerHead.code⟩

end F17.BooleanPairing.Head
