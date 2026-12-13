import FrontierResearch.Interaction.Exclude

/-! Recursion at M gives an observation by ignoring the map back.
Its response still uses k[N], with the proposed N as hidden type. -/
namespace F17.Interaction
open Tm F17.Scott F17.Stream

def h (n) :=
  gen (lam (.arr (.var 0) n) (lam (.arr (.var 0) M) (lam Hidden.g
    (gen (lam (Hidden.step Hidden.g)
      (app (app (inst (var 0) (.var 1))
        (lam (.var 1) (app (inst (app (var 3) (var 0)) (.var 0)) (var 1)))) (var 1)))))))

def observe (n r) := app (inst r M) (h n)
def round (n c r) := comp n (read n c) (observe n r)

theorem hHas {n} (u : Ty.ok 0 n) : Has 0 [] (h n) (alg n M) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have b : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have x : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  simp only [alg,liftClosed u,liftClosed okM]
  apply Has.gen
  apply Has.lam (show Ty.ok 1 (.arr (.var 0) n) from ⟨a,larger u⟩)
  apply Has.lam (show Ty.ok 1 (.arr (.var 0) M) from ⟨a,larger okM⟩)
  apply Has.lam Hidden.gOk
  apply Has.gen
  apply Has.lam (larger (Hidden.stepOk Hidden.gOk))
  let Γ := [Hidden.step Hidden.g,Hidden.g.liftAt 0,(Ty.arr (.var 0) M).liftAt 0,
            (Ty.arr (.var 0) n).liftAt 0]
  have k : Has 2 Γ (var 0) (Hidden.step Hidden.g) := .var rfl
  have t := Has.inst k x
  simp only [Ty.put] at t
  apply Has.app (a := G (.var 1))
  · apply Has.app t
    have f : Has 2 (.var 1 :: Γ) (app (var 3) (var 0)) M :=
      .app (a := .var 1) (.var (by simp [Γ,Ty.liftAt,liftClosed okM])) (.var rfl)
    have q := Has.inst f b
    simp [MIterator.body,MIterator.step,MIterator.stepBody,Ty.put,Ty.liftAt,
      putClosed Hidden.gOk] at q
    exact .lam x (.app q (.var rfl))
  · exact .var rfl

variable {n c r} (v : Rule n c r)
include v

theorem obsHas : Has 0 [] (observe n r) (.arr n M) := by
  have e := Has.inst v.recursor okM
  rw [specialize] at e
  exact .app e (hHas v.good)

theorem roundHas : Has 0 [] (round n c r) (.arr n n) :=
  compTyped v.good (readHas v.good v.code) (obsHas v)

def returnAt (n o) :=
  gen (lam (Hidden.step Hidden.g) (app (app (inst (var 0) n)
    (lam n (app (inst (app o (var 0)) (.var 0)) (var 1)))) (var 1)))

theorem obsAt :
    Conv (app (observe n r) (app c (var 0))) (returnAt n (observe n r)) := by
  apply Conv.trans (specializeAt v (hHas v.good))
  change Conv (app (app (app (inst (h n) n) (inst ident n)) (observe n r)) (var 0)) _
  apply Conv.trans (Conv.app (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [putTy,put,Ty.put,liftAt,liftTy,returnAt,
    (typeFree (obsHas v)).1,still (obsHas v),subst (obsHas v),
    liftClosed v.good]
  exact .refl

end F17.Interaction
