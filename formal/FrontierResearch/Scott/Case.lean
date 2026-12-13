import FrontierResearch.Scott.Rule
import FrontierResearch.Stream.Raw

/-! From an open retraction at G to the two equations at E.
This implication uses no recursive call. -/
namespace F17.Scott
open F17.Stream Tm

def inZero (n : Ty) := gen (lam (.var 0) (lam (.arr n (.var 0)) (var 1)))
def inSucc (n : Ty) := lam n (gen (lam (.var 0) (lam (.arr n (.var 0))
  (app (var 0) (var 2)))))

def zero (n c) := app c (inZero n)
def succ (n c) := comp n c (inSucc n)
def choose (n d) := lam cell (lam (seq n) (lam n
  (app (app (inst (app d (var 0)) cell) (var 2)) (var 1))))

theorem zeroTyped {n} (h : Ty.ok 0 n) : Has 0 [] (inZero n) (G n) := by
  have v : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have w : Ty.ok 1 (.arr n (.var 0)) := ⟨larger h,v⟩
  simp only [G,body,liftClosed h]
  exact .gen (.lam v (.lam w (.var rfl)))

theorem succTyped {n} (h : Ty.ok 0 n) : Has 0 [] (inSucc n) (.arr n (G n)) := by
  have v : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have w : Ty.ok 1 (.arr n (.var 0)) := ⟨larger h,v⟩
  simp only [G,body,liftClosed h]
  exact .lam h (.gen (.lam v (.lam w (.app (a := n) (.var rfl)
    (.var (by simp [liftClosed h]))))))

theorem useG {Γ t n a} (h : Has 0 Γ t (G n)) (v : Ty.ok 0 a) :
    Has 0 Γ (inst t a) (.arr a (.arr (.arr n a) a)) := by
  rw [← instanceG]
  exact .inst h v

theorem cancelLift (x : Tm) (i : Nat) (u : Tm) :
    Tm.put i u (x.liftAt i) = x := by
  induction x generalizing i u with
  | var j =>
    by_cases h : j < i
    · simp [Tm.liftAt,Tm.put,h]
    · have a : ¬ j+1 < i := by omega
      have b : j+1 ≠ i := by omega
      simp [Tm.liftAt,Tm.put,h,a,b]
  | app _ _ f t => simp [Tm.liftAt,Tm.put,f,t]
  | lam _ _ t | inst _ _ t | gen _ t => simp [Tm.liftAt,Tm.put,t]

theorem onZero (n a x y) :
    Conv (app (app (inst (inZero n) a) x) y) x := by
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.putTy,Tm.put,cancelLift]
  exact .refl

theorem onSucc (n a x y) (i : Nat) :
    Conv (app (app (inst (app (inSucc n) (var i)) a) x) y) (app y (var i)) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,Tm.liftAt,Tm.liftTy]
  exact .refl

variable {n c d} (u : Embeds 0 (G n) n c d)
include u

theorem zeroHas : Has 0 [] (zero n c) n := .app u.code (zeroTyped u.target)
theorem succHas : Has 0 [] (succ n c) (.arr n n) :=
  compTyped u.target u.code (succTyped u.target)

theorem cancelSucc (t) : Conv (app d (app (succ n c) t)) (app (inSucc n) t) :=
  (Conv.app .refl (compApply u.code.bound (succTyped u.target).bound t)).trans (u.atTerm _)

theorem chooseTyped : Has 0 [] (choose n d) (selector n n) := by
  have w : Has 0 [n,seq n,cell] (app d (var 0)) (G n) :=
    .app (u.decode.append _) (.var rfl)
  have r : Ty.ok 0 (seq n) := ⟨u.target,okCell⟩
  exact .lam okCell (.lam r (.lam u.target
    (.app (.app (useG w okCell) (.var rfl)) (.var rfl))))

theorem chooseAt (t : Tm) (i : Nat) :
    Conv (app (app (app (choose n d) (var 0)) (var i)) t)
      (app (app (inst (app d t) cell) (var 0)) (var i)) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst u.decode,Tm.liftAt]
  exact .refl

theorem casesAtE : Case n n (zero n c) (succ n c) (choose n d) := by
  refine ⟨u.target,u.target,zeroHas u,succHas u,chooseTyped u,?_,?_⟩
  · apply Conv.trans (chooseAt u _ _)
    exact (Conv.app (Conv.app (Conv.inst _ (u.atTerm _)) .refl) .refl).trans
      (onZero n _ _ _)
  · apply Conv.trans (chooseAt u _ _)
    exact (Conv.app (Conv.app (Conv.inst _ (cancelSucc u _)) .refl) .refl).trans
      (onSucc n _ _ _ _)

end F17.Scott
