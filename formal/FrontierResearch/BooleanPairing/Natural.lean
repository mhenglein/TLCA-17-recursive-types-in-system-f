import FrontierResearch.Rectangles.Examples
import FrontierResearch.BooleanPairing.Transfer
namespace F17.BooleanPairing.Signal
open Pure.Model Square Orbit
open F17.Positions (big bigClosed bigAp)
open Tags (bot cb ap apBot val absD closedAp)

def Below (x y : D) := ∀ a, x a → y a
theorem arg {x y} (h : Below x y) (f : D) : Below (ap f x) (ap f y) := by
  rintro a ⟨us,t,s⟩
  exact ⟨us,t,fun u e => h _ (s u e)⟩

theorem inc (f : D) {j k} (le : j ≤ k) : Below (steps f j bot) (steps f k bot) := by
  induction j generalizing k with
  | zero => exact fun _ a => False.elim a
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => exact arg (ih (Nat.le_of_succ_le_succ le)) f

theorem more {i j} (h : i ≤ j) (v) (a : response v (partialN i) ≠ bot) :
    response v (partialN j) ≠ bot := by
  have le : Below (partialN i) (partialN j) := by
    intro u
    exact inc (hull (dom (cod u))) h (cod (cod (cod u)))
  intro e
  apply a
  funext t; apply propext
  refine ⟨?_,False.elim⟩
  rintro ⟨us,p,q⟩
  have z : response v (partialN j) t := ⟨us,arg le v _ p,q⟩
  rw [e] at z
  exact z

theorem impossible {tick} (ct : Closed tick) (un : Unique tick)
    {p l r} (q : Pair 0 T p l r) : False := by
  obtain ⟨i,a⟩ := needed ct un (firstBranch q)
  obtain ⟨j,b⟩ := needed ct un (nextBranch q)
  let k := max i j
  have x := more (Nat.le_max_left i j) _ a
  have y := more (Nat.le_max_right i j) _ b
  have d := pairTest q bases.2.2.2 (four bigClosed cb cb cb) (four cb bigClosed cb cb)
    channels.1 channels.2
  rcases test d (fun _ => goodPartial k) (partialTest splitC k) with h|h|h
  · exact x (congrFun h .a)
  · exact y (congrFun h .b)
  · exact x (congrFun h .a)

end F17.BooleanPairing.Signal

namespace F17.BooleanPairing.Signal
open F17.Stream Tm

theorem noNatural {p l r} : ¬ Pair 0 T p l r :=
  impossible Clock.tickClosed (fun h => Clock.unique h)

theorem control : Ty.ok 0 T ∧ (∃ d, Has 0 [] d (.arr T zero)) ∧
    ∀ m, ¬ Rectangles.receiver m (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) := by
  have t : Ty.ok 0 T := by simp [Church.N,zero,Ty.ok]
  exact ⟨t,⟨lam T (app (var 0) (gen (lam (.arr (.var 0) (.var 0)) (lam (.var 0) (var 0))))),
    .lam t (.app (a := Church.N) (.var rfl) (.gen (.lam (by simp [Ty.ok])
      (.lam (Nat.zero_lt_succ 0) (.var rfl)))))⟩, Rectangles.church⟩

end F17.BooleanPairing.Signal
