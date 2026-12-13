import FrontierResearch.Interaction.Rule

/-! Read a usual Mendler iterator by mapping the recursive function
over G, then applying the proposed constructor. -/
namespace F17.Interaction
open Tm F17.Stream F17.Scott F17.Tower F17.Tower.Option

abbrev M := Hidden.M Hidden.g
theorem okM : M.ok 0 := Hidden.good Hidden.gOk

def step (n : Ty) := Ty.all (.arr (.arr (.var 0) n) (.arr Hidden.g n))
def algebra (n c) := gen (lam (.arr (.var 0) n) (lam Hidden.g
  (app c (app (lift mapG (.var 0) n (var 1)) (var 0)))))
def read (n c) := lam M (app (inst (var 0) n) (algebra n c))

theorem use {m Γ n} (a : Has 0 Γ m M) (u : Ty.ok 0 n) :
    Has 0 Γ (inst m n) (.arr (step n) n) := by
  have h := Has.inst a u
  simp [MIterator.body,MIterator.step,MIterator.stepBody,
    Ty.put,Ty.liftAt,liftClosed u,putClosed Hidden.gOk] at h
  exact h

variable {n c} (u : Ty.ok 0 n) (h : Has 0 [] c (.arr (G n) n))
include u h

theorem algHas : Has 0 [] (algebra n c) (step n) := by
  have v : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
  have t := Tower.Option.typed v (larger u)
  exact .gen (.lam ⟨v,larger u⟩ (.lam Hidden.gOk (.app ((more h).append _)
    (.app (.app (t.append _) (.var rfl)) (.var rfl)))))

theorem readHas : Has 0 [] (read n c) (.arr M n) :=
  .lam okM (.app (use (.var rfl) u) ((algHas u h).append [M]))

theorem readAt (m) : Conv (app (read n c) m) (app (inst m n) (algebra n c)) := by
  apply Conv.trans (Conv.beta _ _ _)
  simp [put,subst (algHas u h)]
  exact .refl

theorem applyAlg {a : Ty} (f p : Tm) :
    Conv (app (app (inst (algebra n c) a) f) p) (app c (app (lift mapG a n f) p)) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [lift,putTy,put,Ty.put,putClosed u,(typeFree h).2,subst h,(typeFree poly).2,
    subst poly,Packing.dropTm]
  exact .refl

end F17.Interaction
