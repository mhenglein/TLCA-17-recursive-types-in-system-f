import FrontierResearch.Tower.Action

/-! Ordinary System F pairs at closed types. No pair eta. -/
namespace F17.Tower
open Tm F17.Stream F17.Packing

def pairTy (a b : Ty) := Ty.all (.arr (.arr a (.arr b (.var 0))) (.var 0))
def make (a b : Ty) :=
  lam a (lam b (gen (lam (.arr a (.arr b (.var 0))) (app (app (var 0) (var 2)) (var 1)))))
def mk (a b x y) := app (app (make a b) x) y
def fst (a b) := lam (pairTy a b) (app (inst (var 0) a) (lam a (lam b (var 1))))
def snd (a b) := lam (pairTy a b) (app (inst (var 0) b) (lam a (lam b (var 0))))

variable {a b : Ty} (u : Ty.ok 0 a) (v : Ty.ok 0 b)
include u v

theorem pairOk : Ty.ok 0 (pairTy a b) :=
  ⟨⟨larger u,larger v,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

theorem makeHas : Has 0 [] (make a b) (.arr a (.arr b (pairTy a b))) := by
  have z : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  apply Has.lam u
  apply Has.lam v
  apply Has.gen
  simp only [List.map,liftClosed u,liftClosed v]
  exact .lam ⟨larger u,larger v,z⟩
    (.app (a := b) (.app (a := a) (.var rfl) (.var rfl)) (.var rfl))

theorem instancePair {x} (w : Ty.ok 0 x) : Has 0 [pairTy a b] (inst (var 0) x)
    (.arr (.arr a (.arr b x)) x) := by
  have e := Has.inst (Has.var (a := pairTy a b) (Γ := [pairTy a b]) (i := 0) rfl) w
  simpa [Ty.put,putClosed u,putClosed v] using e

theorem fstHas : Has 0 [] (fst a b) (.arr (pairTy a b) a) :=
  .lam (pairOk u v) (.app (instancePair u v u) (.lam u (.lam v (.var rfl))))

theorem sndHas : Has 0 [] (snd a b) (.arr (pairTy a b) b) :=
  .lam (pairOk u v) (.app (instancePair u v v) (.lam u (.lam v (.var rfl))))

omit u v in
theorem applyPair (a b x y w k) :
    Conv (app (inst (mk a b x y) w) k) (app (app k x) y) := by
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.app (Conv.beta _ _ _) .refl)) .refl)
  apply Conv.trans (Conv.app (Conv.inst _ (Conv.beta _ _ _)) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy]
  simp [← apart]
  exact .refl

omit u v in
theorem leftPair (a b x y) : Conv (app (fst a b) (mk a b x y)) x := by
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (applyPair a b x y a (lam a (lam b (var 1))))
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put]
  exact .refl

omit u v in
theorem rightPair (a b x y) : Conv (app (snd a b) (mk a b x y)) y := by
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (applyPair a b x y b (lam a (lam b (var 0))))
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  exact Conv.beta _ _ _

end F17.Tower
