import FrontierResearch.BooleanPairing.Unsafe.Constructor
import FrontierResearch.BooleanPairing.Bound
import FrontierResearch.FiniteSpecialisation.Reader

namespace F17.BooleanPairing.Unsafe.Example
open Tm
open F17.FiniteSpecialisation (a W diag pair arrowE allE same)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def J (t : Ty) := Ty.all (.arr (.arr a (t.liftAt 0)) (.arr a (t.liftAt 0)))
def runJ (t : Ty) := gen (lam (.arr a (t.liftAt 0)) (lam a (app (var 1) (var 0))))
def Q (t : Ty) :=
  let r := t.liftAt 0
  Ty.all (.arr (.arr a r) (.arr (.arr r a) (.arr (J a) (F r))))
def H (t : Ty) := Ty.arr (Q t) t
def T := Ty.all (.arr (H a) a)
def package (t : Ty) (u : Tm) :=
  gen (lam (.arr a (t.liftAt 0)) (lam (.arr (t.liftAt 0) a) (lam (J a) (lam B u))))
def call (q : Tm) (c : Ty) (u v j x : Tm) := app (app (app (app (inst q c) u) v) j) x

-- z',j',v,u,q,z,j,g,f,h,x
def up :=
  package (.var 1) (app (var 8) (call (var 4) a
    (lam a (app (var 8) (app (var 4) (var 0))))
    (lam (.var 1) (app (var 3) (app (var 9) (var 0)))) (var 1) (var 0)))
-- z,j,g,f,h,x
def C :=
  lam (F T) (gen (lam (H a) (app (var 0) (package a
    (app (var 3) (app (inst (app (var 5) (var 0)) a)
      (lam (Q a) (app (var 3) (app (var 5) up)))))))))

-- z',j',v,u,p,k,z,y
def down :=
  let r := Ty.var 1
  package a (app (FiniteSpecialisation.proj r 1) (call (var 4) a
    (lam a (app (diag r) (app (var 4) (var 0))))
    (lam (W r) (app (var 3) (app (FiniteSpecialisation.proj r 1) (var 0)))) (var 1) (var 0)))
def handler :=
  lam (Q (W a)) (app (app pair (app (FiniteSpecialisation.proj a 1)
    (call (var 0) a (diag a) (FiniteSpecialisation.proj a 0) (runJ a) (var 2)))) (app (var 1) down))
def D :=
  lam T (lam B (gen (lam (H a)
    (app (FiniteSpecialisation.proj a 1) (app (inst (var 2) (W a)) handler)))))

def emptyMap := lam T (app (inst (var 0) zero)
  (lam (Q zero) (call (var 0) zero (lam zero (var 0)) (lam zero (var 0)) (runJ zero) (bit 1))))

theorem empty : Has 0 [] emptyMap (.arr T zero) := FiniteSpecialisation.Check.sound rfl

def packageE :=
  let r := Ty.var 1
  allE (arrowE (.arr a r) (arrowE a same same)
    (arrowE (.arr r a) (arrowE r same same) (arrowE (J a) same (arrowE B same same))))
def fullE := arrowE B same (allE (arrowE (H a) (arrowE (Q a) packageE same) same))

theorem ok : Ty.ok 0 T := by simp [T,H,Q,J,a,F,B,Ty.liftAt,Ty.ok]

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

open Diagonal
theorem outside : ¬ check true T := by
  simp [T,H,Q,J,F,B,a,Ty.liftAt,check,safe,Instances.sign]

theorem covered : ProperSubtree.covers FiniteSelectors.selectors true T := by
  simp [T,H,Q,J,F,B,a,Ty.liftAt,ProperSubtree.covers,Ty.ok,FiniteSelectors.selectors]
  exact ⟨2,rfl⟩

theorem noSite : ¬ atSite T false C := by
  simp [atSite,contains,C,package,up,call,critical,pattern,a]

end F17.BooleanPairing.Unsafe.Example
