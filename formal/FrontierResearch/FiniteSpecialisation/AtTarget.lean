import FrontierResearch.FiniteSpecialisation.Relative
import FrontierResearch.FiniteSpecialisation.Separation
set_option linter.unusedSimpArgs false
namespace F17.FiniteSpecialisation.AtTarget
open Tm F17.Stream Relative

def run (u : Ty) (d : Tm) :=
  gen (lam (RAlg u a) (lam u (app (inst (app d (var 0)) a) (var 1))))
def body (u : Ty) (r : Tm) :=
  app (app (app (inst (var 0) u) (inst ident u))
    (app (inst r a) (var 0))) (var 1)
def make (u : Ty) (e r : Tm) := lam (P u) (app e (gen (lam (RAlg u a) (body u r))))
variable {u : Ty} {e d r : Tm}
theorem okP (o : u.ok 0) : (P u).ok 0 := ⟨Nat.zero_lt_succ _,Ty.up o _⟩
theorem okAlg (o : u.ok 0) : (RAlg u a).ok 1 := by
  simp [RAlg,a,P,Ty.ok,Ty.liftAt, larger (larger o),liftClosed o]
theorem rt (o : u.ok 0) (hd : Has 0 [] d (.arr u (Relative.T u))) :
    Has 0 [] (run u d) (RType u) := by
  have t : Has 1 [u,RAlg u a] (app d (var 0)) (Relative.T u) :=
    .app ((more hd).append _) (.var rfl)
  have z := Has.inst t (show a.ok 1 from Nat.zero_lt_succ _)
  simp [RAlg,P,a,Relative.a,Ty.put,Ty.liftAt,liftClosed o,putClosed (larger o)] at z
  simp only [RType,RBody,liftClosed o]
  have alg := okAlg o
  simp [run,RAlg,P,a,Relative.a,Ty.liftAt,liftClosed o] at alg ⊢
  exact .gen (.lam alg (.lam (larger o) (.app z (.var rfl))))

theorem ct (o : u.ok 0) (he : Has 0 [] e (.arr (Relative.T u) u))
    (hr : Has 0 [] r (RType u)) : Has 0 [] (make u e r) (.arr (P u) u) := by
  let Γ := [RAlg u a,P u]
  have k : Has 1 Γ (var 0) (RAlg u a) := .var rfl
  have z := Has.inst k (larger o)
  have v := Has.inst ((more hr).append Γ) (show a.ok 1 from Nat.zero_lt_succ _)
  have i : Has 1 Γ (inst ident u) (.arr u u) :=
    .inst (b := .arr a a) (.gen (.lam (Nat.zero_lt_succ _) (.var rfl))) (larger o)
  simp [RAlg,P,a,Relative.a,Ty.put,Ty.liftAt,liftClosed o,putClosed o,putClosed (larger o)] at z
  simp [RType,RBody,RAlg,P,a,Ty.put,Ty.liftAt,liftClosed o,putClosed o,putClosed (larger o)] at v
  apply Has.lam (okP o)
  apply Has.app (he.append [P u])
  apply Has.gen
  simp only [List.nil_append,List.map,liftClosed (okP o),liftClosed o]
  have alg := okAlg o
  simp [Γ,RAlg,P,a,Relative.a,Ty.liftAt,liftClosed o] at k alg z i v ⊢
  exact .lam alg (.app (.app (.app z i) (.app v k)) (.var rfl))

theorem law (o : u.ok 0) (he : Has 0 [] e (.arr (Relative.T u) u))
    (hd : Has 0 [] d (.arr u (Relative.T u)))
    (inv : Conv (app d (app e (var 0))) (var 0)) :
    Algebra.Law u (make u e (run u d)) (run u d) := by
  let r := run u d
  have hr : Has 0 [] r (RType u) := rt o hd
  have hc := ct o he hr
  let m := app (make u e r) (var 0)
  have b1 := Conv.betaTy (lam (RAlg u a) (lam u (app (inst (app d (var 0)) a) (var 1)))) a
  simp [putTy,Ty.put,(typeFree hd).2,putClosed o,putClosed (larger o),RAlg,a,P,Ty.liftAt,liftClosed o] at b1
  have b2 := Conv.beta (RAlg u a) (lam u (app (inst (app d (var 0)) a) (var 1))) (var 1)
  simp [put,liftAt,Stream.subst hd] at b2
  have b3 := Conv.beta u (app (inst (app d (var 0)) a) (var 2)) m
  simp [put,Stream.subst hd] at b3
  have b4 := Conv.beta (P u) (app e (gen (lam (RAlg u a) (body u r)))) (var 0)
  simp [put,body,Stream.subst he,Stream.subst hr,ident,liftAt,liftTy] at b4
  let q := gen (lam (RAlg u a) (body u r))
  have b5 := Conv.replace inv (Relative.T u) q
  simp [put,Stream.subst he,Stream.subst hd] at b5
  have b6 := Conv.betaTy (lam (RAlg u a) (body u r)) a
  simp [putTy,Ty.put,(typeFree hr).2,putClosed o,putClosed (larger o),RAlg,a,P,Ty.liftAt,liftClosed o,body,ident] at b6
  have b7 := Conv.beta (RAlg u a) (body u r) (var 1)
  simp [put,body,Stream.subst hr,ident] at b7
  change Algebra.Law u (make u e r) r
  simp only [Algebra.Law,Algebra.foldAt,Algebra.under,(typeFree hc).1,(typeFree hr).1,still hc,still hr,liftClosed o]
  simp [q,m,r,run,make,RAlg,P,a,Ty.liftAt,liftClosed o,body,ident] at b1 b2 b3 b4 b5 b6 b7 ⊢
  exact (Conv.app ((Conv.app b1 .refl).trans b2) .refl).trans (b3.trans
    ((Conv.app (.inst a ((Conv.app .refl b4).trans b5)) .refl).trans
      ((Conv.app b6 .refl).trans b7)))

theorem exclude (o : u.ok 0) (safe : Diagonal.check true u)
    (cover : ProperSubtree.covers FiniteSelectors.selectors true u)
    (he : Has 0 [] e (.arr (Relative.T u) u)) (hd : Has 0 [] d (.arr u (Relative.T u)))
    (inv : Conv (app d (app e (var 0))) (var 0)) : False := by
  have h := rt o hd
  exact FiniteSelectors.noRule (f := P a) o safe cover (ct o he h) h (law o he hd inv)

theorem readers (p : Bool)
    (he : Has 0 [] e (.arr (Relative.T (T p)) (T p)))
    (hd : Has 0 [] d (.arr (T p) (Relative.T (T p))))
    (inv : Conv (app d (app e (var 0))) (var 0)) : False := by
  have o : (T p).ok 0 := by
    cases p <;> simp [T,H,Q,R,FiniteSpecialisation.a,bit,sel,Ty.liftAt,Ty.ok]
  have h := rt o hd
  exact noRecursor (f := P a) p (ct o he h) h (law o he hd inv)
end F17.FiniteSpecialisation.AtTarget
