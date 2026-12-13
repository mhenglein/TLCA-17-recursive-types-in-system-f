import FrontierResearch.Packing.Encode

namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

/-- Under B,b,s the new entry feeds B and b to its argument. -/
def gift (r) := lam (P r) (app (inst (var 0) (.var 0)) (var 2))
def args (r) := push r (gift r) (var 0)
def dummy (r) := lam N (F17.E r)

def dec (r : Ty) : Nat → Tm
  | 0 => lam (storeTy r) (app (var 0) (dummy r))
  | m+1 => lam (storeTy r) (gen (lam (.var 0)
    (app (dec r m) (lam (line r) (app (var 2) (args r))))))

variable {r : Ty} (v : Ty.ok 0 r)
include v

theorem dummyHas : Has 0 [] (dummy r) (line r) :=
  .lam nOk ((Etyped v).append _)

theorem argsHas : Has 1 [line r,.var 0,storeTy r] (args r) (line r) := by
  have x : Has 1 [P r,line r,.var 0,storeTy r] (var 0) (P r) := .var rfl
  exact .app (.app ((more (pushHas v)).append _) (.lam (larger (Pok v))
    (.app (instP x (.var 0) (Nat.zero_lt_succ _)) (.var rfl)))) (.var rfl)

theorem decHas (m) : Has 0 [] (dec r m) (.arr (storeTy r) (word r m)) := by
  induction m with
  | zero => exact .lam (storeOk v) (.app (.var rfl) ((dummyHas v).append _))
  | succ m h =>
    apply Has.lam (storeOk v)
    apply Has.gen
    simp only [List.map,liftClosed (storeOk v),liftClosed (wordOk v m)]
    exact .lam (Nat.zero_lt_succ _) (.app ((more h).append _)
      (.lam (larger (lineOk v)) (.app (.var rfl) (argsHas v))))

theorem delivered (m) :
    Conv (app (gift r) (reply r m (var 2) (args r)))
      (send r m (app (inst (var 2) (.var 0)) (var 1)) (tailOf r (args r))) := by
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  have restore : (((args r).liftTy 0).liftAt 0).putTy 0 (.var 0) = (args r).liftAt 0 := by
    rw [← apart,dropTy]
  simp [restore,send,useAt,up,tailOf,Tm.putTy,Tm.put,Tm.liftAt,Tm.liftTy,
    (typeFree (encHas v m)).2,(typeFree (shiftHas v)).2,subst (encHas v m),subst (shiftHas v)]
  exact .refl

theorem expose (m) :
    Conv (app (dec r (m+1)) (app (enc r (m+1)) (var 0)))
      (gen (lam (.var 0) (app (dec r m)
        (lam (line r) (send r (m+1) (var 2) (args r)))))) := by
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst (decHas v m),args,push,gift,subst (pushHas v),Tm.liftTy,
    (typeFree (encHas v (m+1))).1,Tm.liftAt,still (encHas v (m+1)),send]
  exact .refl

end F17.Packing
