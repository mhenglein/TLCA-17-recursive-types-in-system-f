import FrontierResearch.BooleanPairing.Unsafe.Spine
import FrontierResearch.BooleanPairing.Unsafe.Example
import FrontierResearch.BooleanPairing.Full

namespace F17.BooleanPairing.Unsafe.Example
open Tm Diagonal F17.Stream
open FiniteSpecialisation (a)

def shell (x : Tm) :=
  lam (F T) (gen (lam (H a) (app (var 0) (package a (app (var 3) x)))))

theorem sameStart {x} (p : Spine (var 5) x) :
    start T (shell x) = start T C := by
  unfold shell C
  rw [startLam,startLam]
  simp only [package,val]
  repeat first | (apply Tags.absEq; intro _ _) | (apply congrArg (Tags.ap _))
  rw [p.bottom (by rfl)]
  simp only [Pure.Model.push,Tags.apBot]

theorem noRule {c r input f} (hc : Has 0 [] c (.arr input T))
    (hr : Has 0 [] r (Interaction.recursion T f)) (e : start T c = start T C) :
    ¬ Algebra.Law T c r :=
  fun h => noSite (selectorsAtBottom ok covered hc hr h reader.code e).1

theorem noFull {c r} (hc : Has 0 [] c (.arr (F T) T))
    (hr : Has 0 [] r (.all (body T))) (e : start T c = start T C) : ¬ law T c r := by
  intro h
  apply noRule (f := F (.var 0)) hc hr e
  simpa only [Algebra.Law,Algebra.foldAt,Algebra.under,law,BooleanPairing.call,
    (typeFree hr).1,(typeFree hc).1,still hc,still hr] using h

theorem noSpine {x r} (p : Spine (var 5) x)
    (hc : Has 0 [] (shell x) (.arr (F T) T))
    (hr : Has 0 [] r (.all (body T))) : ¬ law T (shell x) r :=
  noFull hc hr (sameStart p)

end F17.BooleanPairing.Unsafe.Example
