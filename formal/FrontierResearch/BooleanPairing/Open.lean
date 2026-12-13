import FrontierResearch.BooleanPairing.Reader

namespace F17.BooleanPairing
open Tm

def call (r : Tm) := app (inst (r.liftTy 0) (.var 0)) (var 1)

/-- Fresh result Y, context f : F T, g : alg T Y. Both programs are term closed. -/
def law (t : Ty) (c r : Tm) :=
  let u := t.liftAt 0
  Conv (app (call r) (app (c.liftTy 0) (var 0)))
    (app (app (app (inst (var 1) u) (inst ident u)) (call r)) (var 0))

private theorem drop (m : Tm) (k u) : (m.liftTy k).putTy k u = m := by
  induction m generalizing k u <;> simp_all [Tm.liftTy,Tm.putTy]

private theorem fixed {m : Tm} {k} (h : m.bound k) : m.liftAt k = m := by
  induction m generalizing k with
  | var i => simp [liftAt,show i < k from h]
  | app _ _ a b => rw [liftAt,a h.1,b h.2]
  | lam _ _ a | gen _ a | inst _ _ a => rw [liftAt,a h]

theorem fromOpen {n t c r} (h : Ty.ok n t) (hc : Has n [] c (.arr (F t) t))
    (hr : Has n [] r (.all (body t))) (e : law t c r) :
    Embeds n (F t) t c (decoder t r) := by
  apply reader h hc hr
  have spec {x y : Tm} (a : Conv x y) : Conv (x.putTy 0 (F t)) (y.putTy 0 (F t)) :=
    (Conv.betaTy _ _).symm.trans ((Conv.inst _ (.gen a)).trans (.betaTy _ _))
  unfold law call at e
  have p := spec e
  simp only [putTy,drop,Ty.cancel,ident] at p
  have q := Conv.replace (Conv.lam (F t) p) (alg t (F t)) (step t)
  have keep {m : Tm} {a} (v : Has n [] m a) (x) : put 1 x m = m :=
    untouched (k := 1) (show m.bound 1 by
      have w := v.append [t]
      exact w.bound) _
  simp [put,keep hc,keep hr,fixed (k := 0) (typed h).bound,Ty.put] at q
  have z := (Conv.beta _ _ (var 0)).symm.trans ((Conv.app q .refl).trans (Conv.beta _ _ (var 0)))
  simp [put,untouched (k := 0) hc.bound,untouched (k := 0) hr.bound,
    untouched (k := 0) (typed h).bound] at z
  exact z

end F17.BooleanPairing
