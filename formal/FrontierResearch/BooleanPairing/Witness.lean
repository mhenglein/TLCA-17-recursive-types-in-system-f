import FrontierResearch.BooleanPairing.Bound
import FrontierResearch.FiniteSpecialisation.Reader

/-! Boolean specialization of #62 without the B input. This change
makes the carrier itself map to the empty type. -/
namespace F17.BooleanPairing.Witness
open Tm
open F17.FiniteSpecialisation (a W diag pair arrowE allE same)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Q (t : Ty) :=
  let r := t.liftAt 0
  Ty.all (.arr (.arr a r) (.arr (.arr r a) (F r)))
def H (t : Ty) := Ty.arr (Q t) t
def T := Ty.all (.arr (H a) a)
def package (t : Ty) (u : Tm) :=
  gen (lam (.arr a (t.liftAt 0)) (lam (.arr (t.liftAt 0) a) (lam B u)))
def call (q : Tm) (c : Ty) (u v x : Tm) := app (app (app (inst q c) u) v) x

-- z',v,u,q,z,g,f,h,x
def up :=
  package (.var 1) (app (var 6) (call (var 3) a
    (lam a (app (var 6) (app (var 3) (var 0))))
    (lam (.var 1) (app (var 2) (app (var 7) (var 0)))) (var 0)))
-- z,g,f,h,x
def C :=
  lam (F T) (gen (lam (H a) (app (var 0) (package a
    (app (var 2) (app (inst (app (var 4) (var 0)) a)
      (lam (Q a) (app (var 2) (app (var 4) up)))))))))

-- z',v,u,p,k,z,y
def down :=
  let r := Ty.var 1
  package a (app (FiniteSpecialisation.proj r 1) (call (var 3) a
    (lam a (app (diag r) (app (var 3) (var 0))))
    (lam (W r) (app (var 2) (app (FiniteSpecialisation.proj r 1) (var 0)))) (var 0)))
def handler :=
  lam (Q (W a)) (app (app pair (app (FiniteSpecialisation.proj a 1)
    (call (var 0) a (diag a) (FiniteSpecialisation.proj a 0) (var 2)))) (app (var 1) down))
def D :=
  lam T (lam B (gen (lam (H a)
    (app (FiniteSpecialisation.proj a 1) (app (inst (var 2) (W a)) handler)))))

def emptyMap := lam T (app (inst (var 0) zero)
  (lam (Q zero) (call (var 0) zero (lam zero (var 0)) (lam zero (var 0)) (bit 1))))

theorem empty : Has 0 [] emptyMap (.arr T zero) := FiniteSpecialisation.Check.sound rfl

def packageE :=
  let r := Ty.var 1
  allE (arrowE (.arr a r) (arrowE a same same)
    (arrowE (.arr r a) (arrowE r same same) (arrowE B same same)))
def fullE := arrowE B same (allE (arrowE (H a) (arrowE (Q a) packageE same) same))

theorem ok : Ty.ok 0 T := by simp [T,H,Q,a,F,B,Ty.liftAt,Ty.ok]

theorem reader : Embeds 0 (F T) T C D := by
  refine ⟨⟨okB,ok⟩,ok,FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,?_⟩
  apply Conv.trans _ (fullE (var 0)).property
  exact (FiniteSpecialisation.Check.norm 24 (app D (app C (var 0)))).property

theorem openTest (b : Tm) :
    Conv (app (app D (pack T C)) b) (choose T b (var 1) (var 0)) :=
  select reader b

def projMap (i : Nat) := BooleanPairing.proj T D i
theorem pairing : Pair 0 T (pack T C) (projMap 1) (projMap 0) :=
  toPair reader

theorem existsPair :
    ∃ t e p l r, Has 0 [] e (.arr t zero) ∧ Pair 0 t p l r :=
  ⟨T,emptyMap,_,_,_,empty,pairing⟩

end F17.BooleanPairing.Witness
