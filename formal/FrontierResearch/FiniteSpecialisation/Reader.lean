import FrontierResearch.FiniteSpecialisation.Check
namespace F17.FiniteSpecialisation
open Tm
def a := Ty.var 0
def sel (r : Ty) := Ty.arr r (.arr r r)
def bit := Ty.all (sel a)
def W (r : Ty) := Ty.arr (sel r) r
-- true = quantified reader, false = Boolean reader
def R (p : Bool) (t : Ty) : Ty :=
  if p then .all (.arr a (t.liftAt 0)) else .arr bit t
def readAt (p : Bool) (t : Tm) := if p then gen (lam a t) else lam bit t
def get (p : Bool) (t : Tm) (z : Ty) (x : Tm) :=
  app (if p then inst t z else t) x
def Q (p : Bool) (t : Ty) :=
  let r := t.liftAt 0
  Ty.all (.arr (.arr a r) (.arr (.arr r a) (.arr a (R p r))))
def H (p : Bool) (t : Ty) := Ty.arr (Q p t) t
def T (p : Bool) := Ty.all (.arr (H p a) a)
def pack (p : Bool) (t : Ty) (u : Tm) :=
  gen (lam (.arr a (t.liftAt 0)) (lam (.arr (t.liftAt 0) a) (lam a (readAt p u))))
def call (p : Bool) (q : Tm) (c : Ty) (u v b : Tm) (z : Ty) (x : Tm) :=
  get p (app (app (app (inst q c) u) v) b) z x
def j (p : Bool) := if p then 1 else 0

-- z',c,v,u,q,z,b,g,f,h,x
def up (p : Bool) :=
  let i := j p
  pack p (.var (1+i)) (app (var 8) (call p (var 4) (.var i)
    (lam (.var i) (app (var 8) (app (var 4) (var 0))))
    (lam (.var (1+2*i)) (app (var 3) (app (var 9) (var 0)))) (var 1) a (var 0)))
-- z,b,g,f,h,x
def C (p : Bool) :=
  lam (R p (T p)) (gen (lam (H p a) (app (var 0) (pack p a
    (app (var 3) (app (inst (get p (var 5) a (var 0)) (.var (j p)))
      (lam (Q p (.var (j p))) (app (var 3) (app (var 5) (up p))))))))))

def diag (r : Ty) := lam r (lam (sel r) (app (app (var 0) (var 1)) (var 1)))
def proj (r : Ty) (i : Nat) := lam (W r) (app (var 0) (lam r (lam r (var i))))
def pair := lam a (lam a (lam (sel a) (app (app (var 0) (var 2)) (var 1))))
-- z',c,v,u,p,k,z,y
def down (p : Bool) :=
  let i := j p
  let r := Ty.var (1+i)
  pack p a (app (proj r 1) (call p (var 4) (.var i)
    (lam (.var i) (app (diag r) (app (var 4) (var 0))))
    (lam (W r) (app (var 3) (app (proj r 1) (var 0)))) (var 1) a (var 0)))
def handler (p : Bool) :=
  lam (Q p (W a)) (app (app pair (app (proj a 1)
    (call p (var 0) a (diag a) (proj a 0) (app (inst (var 3) a) (var 1))
      (.var 1) (var 2)))) (app (var 1) (down p)))
def D (p : Bool) :=
  lam (T p) (readAt p (gen (lam (H p a)
    (app (proj a 1) (app (inst (var 2) (W a)) (handler p))))))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem typed (p : Bool) :
    Has 0 [] (C p) (.arr (R p (T p)) (T p)) ∧
    Has 0 [] (D p) (.arr (T p) (R p (T p))) := by
  cases p <;> constructor <;> exact Check.sound rfl

abbrev Expansion := (t : Tm) → {u : Tm // Conv u t}
def same : Expansion := fun t => ⟨t,.refl⟩
def arrowE (b : Ty) (domain rest : Expansion) : Expansion := fun t =>
  let d := domain (var 0)
  let e := rest (app (t.liftAt 0) d.val)
  ⟨lam b e.val, .trans (.lam b (.trans e.property (.app .refl d.property))) (.eta b t)⟩
def allE (rest : Expansion) : Expansion := fun t =>
  let e := rest (inst (t.liftTy 0) a)
  ⟨gen e.val, .trans (.gen e.property) (.etaTy t)⟩
def readerE (p : Bool) (rest : Expansion) :=
  if p then allE (arrowE a same rest) else arrowE bit same rest
def packageE (p : Bool) :=
  let r := Ty.var 1
  allE (arrowE (.arr a r) (arrowE a same same)
    (arrowE (.arr r a) (arrowE r same same) (arrowE a same (readerE p same))))
def fullE (p : Bool) :=
  readerE p (allE (arrowE (H p a) (arrowE (Q p a) (packageE p) same) same))
def cut (p : Bool) := app (D p) (app (C p) (var 0))
theorem recovery (p : Bool) : Conv (cut p) (var 0) := by
  apply Conv.trans _ ((fullE p (var 0)).property)
  cases p
  · exact (Check.norm 24 (cut false)).property
  · exact (Check.norm 24 (cut true)).property
end F17.FiniteSpecialisation
