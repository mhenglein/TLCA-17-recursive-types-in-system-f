import FrontierResearch.ExactStep.Cut

/-! The upper component takes the lower argument first and the upper
argument second. The lower component is Tags.val and ignores the upper. -/
namespace F17.Layered
open Pure.Model
open Tags (ap absD bot cb apBot Family fixed change constFin closedAbs closedAp finAp eval)

def run (m x y : D) := ap (ap m x) y

def val : Tm → Env → Env → Env → Env → D
  | .var i, _, _, ρ, _ => ρ i
  | .app f x, ξ, ζ, ρ, σ => run (val f ξ ζ ρ σ) (Tags.val x ζ σ) (val x ξ ζ ρ σ)
  | .inst f a, ξ, ζ, ρ, σ => run (val f ξ ζ ρ σ) (Tags.tag a ζ) (Diagonal.tag a ξ)
  | .lam _ b, ξ, ζ, ρ, σ =>
    absD (fun x => absD (fun y => val b ξ ζ (push y ρ) (push x σ)))
  | .gen b, ξ, ζ, ρ, σ =>
    absD (fun x => absD (fun y => val b (push y ξ) (push x ζ) ρ σ))

theorem fin (m : Tm) {g h r s} (a : Family g) (b : Family h) (c : Family r) (d : Family s) :
    Tags.Fin (fun X => val m (g X) (h X) (r X) (s X)) := by
  induction m generalizing g h r s with
  | var i => exact c i
  | app f x p q => exact finAp (finAp (p a b c d) (Tags.finVal _ b d)) (q a b c d)
  | inst f t p =>
    apply finAp _ (Diagonal.finTag t a)
    apply finAp (p a b c d)
    cases t with
    | var i => exact b i
    | _ => exact constFin bot
  | lam t m p =>
    exact fun x k => p a b (c.ext (hull (dom (cod k)))) (d.ext (hull (dom k))) x (cod (cod k))
  | gen m p =>
    exact fun x k => p (a.ext (hull (dom (cod k)))) (b.ext (hull (dom k))) c d x (cod (cod k))

theorem lamFin m ξ ζ ρ σ :
    Tags.Fin (fun x => absD (fun y => val m ξ ζ (push y ρ) (push x σ))) :=
  fun x k => fin m (fixed _) (fixed _) (fixed _) (change _) x (cod k)

theorem genFin m ξ ζ ρ σ :
    Tags.Fin (fun x => absD (fun y => val m (push y ξ) (push x ζ) ρ σ)) :=
  fun x k => fin m (fixed _) (change _) (fixed _) (fixed _) x (cod k)

theorem closed (m : Tm) {ξ ζ ρ σ : Env} (a : Valid ξ) (b : Valid ζ)
    (c : Valid ρ) (d : Valid σ) : Closed (val m ξ ζ ρ σ) := by
  induction m generalizing ξ ζ ρ σ with
  | var i => exact c i
  | app _ _ p _ | inst _ _ p => exact closedAp (closedAp (p a b c d) _) _
  | lam t m p =>
    exact closedAbs (lamFin _ _ _ _ _) (fun x cx =>
      closedAbs (fin _ (fixed _) (fixed _) (change _) (fixed _))
        (fun y cy => p a b (c.pushD cy) (d.pushD cx)))
  | gen m p =>
    exact closedAbs (genFin _ _ _ _ _) (fun x cx =>
      closedAbs (fin _ (change _) (fixed _) (fixed _) (fixed _))
        (fun y cy => p (a.pushD cy) (b.pushD cx) c d))

theorem lam (t m ξ ζ ρ σ) {x y} (cx : Closed x) (cy : Closed y) :
    run (val (.lam t m) ξ ζ ρ σ) x y = val m ξ ζ (push y ρ) (push x σ) := by
  rw [run,val,eval (lamFin _ _ _ _ _) cx,eval (fin _ (fixed _) (fixed _) (change _) (fixed _)) cy]

theorem gen (m ξ ζ ρ σ) {x y} (cx : Closed x) (cy : Closed y) :
    run (val (.gen m) ξ ζ ρ σ) x y = val m (push y ξ) (push x ζ) ρ σ := by
  rw [run,val,eval (genFin _ _ _ _ _) cx,eval (fin _ (change _) (fixed _) (fixed _) (fixed _)) cy]

theorem upTm (t : Tm) (k x y ξ ζ ρ σ) :
    val (t.liftAt k) ξ ζ (insert k y ρ) (insert k x σ) = val t ξ ζ ρ σ := by
  induction t generalizing k ξ ζ ρ σ with
  | var i => exact Tags.tagUp (.var i) k y ρ
  | _ => simp only [Tm.liftAt, val, ← insert_next, Tags.upTm, *]

theorem upTy (t : Tm) (k x y ξ ζ ρ σ) :
    val (t.liftTy k) (insert k y ξ) (insert k x ζ) ρ σ = val t ξ ζ ρ σ := by
  induction t generalizing k ξ ζ ρ σ with
  | var _ => rfl
  | _ => simp only [Tm.liftTy, val, ← insert_next, Tags.upTy, Tags.tagUp, Diagonal.tagUp, *]

end F17.Layered
