import FrontierResearch.FiniteSpecialisation.Reader
import FrontierResearch.Diagonal.Carrier
namespace F17.FiniteSpecialisation.Joint
open Tm
def P := R true
def K (b : Ty) :=
  let t := b.liftAt 0
  Ty.all (.arr (.arr a t) (.arr (P a) t))
def L (b : Ty) := Ty.arr (P b) (.arr (.arr (K b) b) b)
def Q (t : Ty) :=
  let r := t.liftAt 0
  Ty.all (.arr (.arr a r) (.arr (.arr r a) (.arr (L a) r)))
def H (t : Ty) := Ty.arr (Q t) t
def N := Ty.all (.arr (H a) a)
def pack (t : Ty) (u : Tm) :=
  gen (lam (.arr a (t.liftAt 0)) (lam (.arr (t.liftAt 0) a) (lam (L a) u)))
def call (q : Tm) (c : Ty) (u v l : Tm) := app (app (app (inst q c) u) v) l
-- l',v,u,q,z,l,g,f,h,x. Types C,Z,B,A.
def upQ := pack (.var 2) (app (var 7) (call (var 3) a
    (lam a (app (var 7) (app (var 3) (var 0))))
    (lam (.var 2) (app (var 2) (app (var 8) (var 0)))) (var 0)))
-- l,g,f,h,x
def keep := gen (lam a (app (inst (app (inst (var 5) a) (var 0)) (.var 1))
      (lam (Q (.var 1)) (app (var 3) (app (var 5) upQ)))))
def iterateField := lam (K a) (app (app (inst (var 0) N)
    (lam N (app (var 3) (app (inst (var 0) (.var 1)) (var 5))))) (var 5))
def make := lam (P N) (gen (lam (H a) (app (var 0) (pack a
    (app (var 2) (app (app (var 0) keep) iterateField))))))
-- l',v,u,p,k,z,y
def downQ :=
  let r := Ty.var 1
  pack a (app (proj r 1) (call (var 3) a
    (lam a (app (diag r) (app (var 3) (var 0))))
    (lam (W r) (app (var 2) (app (proj r 1) (var 0)))) (var 0)))
def pick := lam (P a) (lam (.arr (K a) a) (app (inst (var 1) (.var 1)) (var 4)))
def handlerD :=
  lam (Q (W a)) (app (app pair (app (proj a 1)
    (call (var 0) a (diag a) (proj a 0) pick))) (app (var 1) downQ))
def decode :=
  lam N (gen (lam a (gen (lam (H a)
    (app (proj a 1) (app (inst (var 2) (W a)) handlerD))))))
def identA := lam a (var 0)
-- q,n,k
def handlerI := lam (Q a) (call (var 0) a identA identA
  (lam (P a) (lam (.arr (K a) a) (app (var 0) (var 4)))))
def runI := gen (lam (K a) (lam N (app (inst (var 0) a) handlerI)))

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
theorem types : Has 0 [] make (.arr (P N) N) ∧ Has 0 [] decode (.arr N (P N)) ∧
    Has 0 [] runI (.all (.arr (K a) (.arr N a))) :=
  ⟨Check.sound rfl, Check.sound rfl, Check.sound rfl⟩
theorem unsafeCarrier : Diagonal.bare N ∧ ¬ Diagonal.check true N := by
  simp [N,H,Q,L,K,P,R,a,Ty.liftAt,Ty.ok,Diagonal.bare,Diagonal.check,Diagonal.safe,Instances.sign]
def expQ :=
  let r := Ty.var 1
  allE (arrowE (.arr a r) (arrowE a same same)
    (arrowE (.arr r a) (arrowE r same same) (arrowE (L a) same same)))
def expandN :=
  readerE true (allE (arrowE (H a) (arrowE (Q a) expQ same) same))
def testD := app decode (app make (var 0))
theorem split : Conv testD (var 0) := by
  apply Conv.trans _ ((expandN (var 0)).property)
  exact (Check.norm 32 testD).property

def foldI := app (inst runI a) (var 1)
def lhs := app foldI (app make (var 0))
def rhs := app (app (inst (var 1) N) foldI) (var 0)
theorem iterateLaw : Conv lhs rhs := by
  apply Conv.trans (Check.norm 32 lhs).property
  exact (Check.norm 32 rhs).property.symm
end F17.FiniteSpecialisation.Joint
