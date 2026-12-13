import FrontierResearch.HandlerProbes.Listen

/-! A child can be opened at dynamically chosen types at every depth.
The selected handler at each such opening ignores its new package. -/
namespace F17.FiniteSpecialisation.Joint.Active
open Diagonal Pure.Model Tm
open Tags (ap cb cp bot closedAp tiny initial eval extendAt)
open Fibre (hi)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- A is a type index. n is the child and h its outer handler.
def finish (A n : Nat) (u : Tm) := app (inst (var n) (.var A)) u
def next (A n h : Nat) (m : Tm) :=
  app (var h) (pack (.var A) (app (var 2) (app (inst (var (n+3)) a)
    (lam (Q a) (app (var 2) m)))))

inductive Path : Nat → Nat → Nat → Tm → Prop
  | stop (A n h u) : Path A n h (finish A n u)
  | again {A n h m} : Path (A+1) (n+4) (h+4) m → Path A n h (next A n h m)

def weak (x : Pure.Model.D) := ∀ i, ap x (code i) = bot ∨ ap x (code i) = force

theorem travels {A n h m} (path : Path A n h m) {l w S}
    {ξ ρ : Env} (t : Valid ξ) (r : Valid ρ)
    (d : ap (ρ n) (ξ A) = bot) (u : weak (ρ n))
    (p : holds (W l w) (H a) (extendAt 0 S initial) (ρ h)) :
    S.holds (val m ξ ρ) := by
  induction path generalizing ξ ρ with
  | stop =>
    simp only [finish,val,tag,d,Tags.apBot]
    exact S.base
  | @again A n h m _ ih =>
    rw [next,val,val]
    refine p _ (closedVal _ t r) ?_
    intro i _ Y _ f cf pf b cb' pb z cz _
    have c : Closed (code i) := cp _
    rw [pack,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) c,
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cf,
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb',
      val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cz,val,val]
    have r' : Valid (push z (push b (push f ρ))) := ((r.pushD cf).pushD cb').pushD cz
    refine pf _ (closedVal _ (t.pushD c) r') ?_
    rw [val,val,val]
    change Y.holds (ap (ap (ρ n) (code i))
      (val (lam (Q a) (app (var 2) m)) (push (code i) ξ) (push z (push b (push f ρ)))))
    rcases u i with e|e
    · rw [e,Tags.apBot]
      exact Y.base
    rw [e,run (closedVal _ (t.pushD c) r'),val,
      eval (finVal _ (Tags.fixed _) (Tags.change _)) (show Closed hi from cp _),val,val]
    have rh := r'.pushD (show Closed hi from cp _)
    exact pb _ (closedVal _ (t.pushD c) rh) (ih (t.pushD c) rh d u p)

def left (m : Tm) := gen (lam a (app (var 4) m))
def right (m : Tm) := lam (K a) (app (var 4) m)
def view (m s : Tm) := lam N (app (app (var 2) (left m)) (right s))
def block (m s : Tm) := Probes.shell (view m s)

def first := next 2 1 6 (finish 3 5 (var 10))
def last := finish 1 1 (var 6)
theorem actual : block first last = OpenQueries.ctor := rfl
theorem pathFirst : Path 2 1 6 first := .again (.stop _ _ _ _)
theorem pathLast : Path 1 1 6 last := .stop _ _ _ _

end F17.FiniteSpecialisation.Joint.Active
