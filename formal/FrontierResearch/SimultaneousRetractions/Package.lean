import FrontierResearch.SimultaneousRetractions.Rigidity
import FrontierResearch.FiniteSpecialisation.Joint
import FrontierResearch.ArbitraryCarrier.Cut

/-! The outer handler can supply a new answer and the maps in
both directions. There is no equation on the two supplied maps. -/
namespace F17.SimultaneousRetractions
open Tm FiniteSpecialisation
open Check (sound norm)
abbrev b := Ty.var 1
abbrev c := Ty.var 2
abbrev d := Ty.var 3

def V (u : Ty) :=
  let y := u.liftAt 0
  Ty.all (.arr (.arr a y) (.arr (.arr y a) a))

def K (u : Ty) :=
  let y := u.liftAt 0
  Ty.all (.arr (.arr a (V y)) (.arr (.arr a y) (.arr (P a) y)))

def N := Ty.all (.arr (K a) a)

def applyK (k : Tm) (X : Ty) (t r p : Tm) := app (app (app (inst k X) t) r) p
def applyV (v : Tm) (X : Ty) (f g : Tm) := app (app (inst v X) f) g

-- l,u,v,p,r,t,g,f,x,k. Type context Y,X,B,A.
def forward := gen (lam (.arr a d) (lam (.arr d a)
  (applyV (app (var 5) (var 2)) a
    (lam a (app (var 7) (app (var 2) (var 0))))
    (lam c (app (var 1) (app (var 8) (var 0)))))))

-- p,r,t,g,f,x,k. Type context X,B,A.
def transport := gen (lam (.arr a (V b)) (lam (.arr a b) (lam (P a)
  (app (var 3) (applyK (var 6) a (lam a forward)
    (lam a (app (var 5) (app (var 2) (var 0)))) (var 0))))))

-- g,f,x,k. Type context B,A.
def lift := lam N (gen (lam (.arr a b) (lam (.arr b a)
  (app (inst (var 2) a) transport))))

-- Family takes an explicit k. In adapter the context is p,u,j,k,h with types X,A.
def family := lam (K a) lift
def adapter := gen (lam (.arr a N) (lam (.arr a b) (lam (P a)
  (applyK (var 3) a
    (lam a (app (app (family.liftTy 0) (var 4)) (app (var 3) (var 0)))) (var 1) (var 0)))))

def encoder := lam (Relative.T N) (gen (lam (K a) (app (inst (var 1) a) adapter)))
def make := lam (P N) (gen (lam (K a) (applyK (var 0) N lift
  (lam N (app (inst (var 0) a) (var 1))) (var 1))))
def ignore := gen (lam (.arr a (V b)) (lam (.arr a b) (lam (P a)
  (app (app (inst (var 4) a) (var 1)) (var 0)))))
def iter := gen (lam (Joint.K a) (lam N (app (inst (var 0) a) ignore)))

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem ok : N.ok 0 := Check.ok rfl
theorem typeLift : Has 1 [K a] lift (.arr N (V a)) := sound rfl
theorem typeE : Has 0 [] encoder (.arr (Relative.T N) N) := sound rfl
theorem typeC : Has 0 [] make (.arr (P N) N) := sound rfl
theorem typeI : Has 0 [] iter (ArbitraryCarrier.iterator N (P a)) := sound rfl

theorem law : ArbitraryCarrier.iterLaw N make iter := by
  apply Conv.trans (norm 32 _).property
  apply Conv.symm
  apply (norm 32 _).property

-- l,u,v,p,r,t,k,z,n. Type context C,X,A,Z.
def down := gen (lam (.arr a c) (lam (.arr c a)
  (applyV (app (var 5) (var 2)) a
    (lam a (app (diag c) (app (var 2) (var 0))))
    (lam (W c) (app (var 1) (app (proj c 0) (var 0)))))))

-- p,r,t,k,z,n. Type context X,A,Z.
def fork := gen (lam (.arr a (V (W b))) (lam (.arr a (W b)) (lam (P a)
  (app (app (FiniteSpecialisation.pair.liftTy 0)
    (applyV (app (var 2) (app (inst (var 0) c) (var 4))) b (diag b) (proj b 0)))
    (applyK (var 3) a (lam a down)
      (lam a (app (proj b 0) (app (var 2) (var 0)))) (var 0))))))

def decode := lam N (gen (lam a (gen (lam (K a)
  (app (proj a 1) (app (inst (var 2) (W a)) fork))))))

theorem typeD : Has 0 [] decode (.arr N (P N)) := sound rfl

def expV := allE (arrowE (.arr a c) (arrowE a same same)
  (arrowE (.arr c a) (arrowE c same same) same))
def expK := allE (arrowE (.arr a (V b)) (arrowE a same expV)
  (arrowE (.arr a b) (arrowE a same same) (arrowE (P a) same same)))
def expand := readerE true (allE (arrowE (K a) expK same))

theorem recovers : Conv (app decode (app make (var 0))) (var 0) := by
  apply Conv.trans _ ((expand (var 0)).property)
  apply (norm 40 _).property

end F17.SimultaneousRetractions
