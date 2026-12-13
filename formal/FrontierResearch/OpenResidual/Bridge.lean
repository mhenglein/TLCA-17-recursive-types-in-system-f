import FrontierResearch.OpenResidual.Case
import FrontierResearch.Stream.Split

/-! Specializations to the requested O and to the existing stream case rule. -/
namespace F17.OpenResidual
open Tm

theorem predAt (v : Tm) : Conv (app pred (app succ v)) v := by
  have h := predSucc.replace N v
  simpa only [Tm.put, Stream.subst predTyped, Stream.subst succTyped,
    Nat.lt_irrefl, if_false, if_true] using h

def answer (r : Ty) := inst choose r
def start (r : Ty) := app (app (app (answer r) (var 0)) (var 1)) zero
def step (r : Ty) := app (app (app (answer r) (var 0)) (var 2)) (app succ (var 1))

-- The open contexts match Stream.Case: [c,l] and [c,n,l].
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem atO : Has 0 [] (answer Stream.O) (caseTy Stream.O) ∧
    Conv (start Stream.O) (var 0) ∧ Conv (step Stream.O) (app (var 2) (var 1)) := by
  have h : Conv (step Stream.O) (app (var 2) (app pred (app succ (var 1)))) :=
    (Check.weak 48 (step Stream.O)).property
  exact ⟨Check.sound rfl, (Check.weak 32 (start Stream.O)).property,
    h.trans (.app .refl (predAt _))⟩

theorem samePosition : Stream.Case N N zero succ (answer Stream.cell) := by
  have hn : N.ok 0 := Check.ok rfl
  have h : Conv (step Stream.cell) (app (var 2) (app pred (app succ (var 1)))) :=
    (Check.weak 48 (step Stream.cell)).property
  exact ⟨hn,hn,zeroTyped,succTyped,Check.sound rfl,
    (Check.weak 32 (start Stream.cell)).property,h.trans (.app .refl (predAt _))⟩

theorem boxSplit : Embeds 0 (P (Stream.box N)) (Stream.box N)
    (Stream.code N N zero succ) (Stream.decode N N (answer Stream.cell)) :=
  Stream.split samePosition

end F17.OpenResidual
