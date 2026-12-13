import FrontierResearch.Rows.Transfer

/-! Run one argument on a word of type tags. Every ordinary
argument and every argument after a type tag is bottom. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code)
open Finite (words step)
open Tags (ap closedAp bot cb finAp constFin)

def read : Path → Ty → D → D
  | .stop, _, f => f
  | .arg p, s, f => read p s (ap f bot)
  | .poly p, .arr a s, f => read p s (ap (ap f (code a)) bot)
  | .poly _, _, _ => bot

theorem readFin (p s) {f} (h : Tags.Fin f) :
    Tags.Fin (fun y => read p s (f y)) := by
  induction p generalizing s f with
  | stop => exact h
  | arg p ih => exact ih _ (finAp h (constFin _))
  | poly p ih =>
    cases s with
    | arr a s => exact ih s (finAp (finAp h (constFin _)) (constFin _))
    | _ => exact constFin bot

theorem readClosed (p s) {f} (h : Closed f) : Closed (read p s f) := by
  induction p generalizing s f with
  | stop => exact h
  | arg p ih => exact ih _ (closedAp h _)
  | poly p ih =>
    cases s with
    | arr a s => exact ih s (closedAp (closedAp h _) _)
    | _ => exact cb

theorem reads {W k q p s f} (a : Alphabet W k) (h : accepts W q p f)
    (m : s ∈ words k (depth p)) : q.holds (fun j => read p s (f j)) := by
  induction p generalizing s f with
  | stop => exact h
  | arg p ih => exact ih (h _ (fun _ => cb) q.base) m
  | poly p ih =>
    obtain ⟨t,b,u,g,rfl⟩ := step.mp m
    exact ih (h _ (a.valid _ b) _ (a.total _ b) _ (fun _ => cb) (show top.holds (diag bot) from trivial)) g

end F17.Rows
