import FrontierResearch.Tower.Rules

/-! The seed requires maps both ways but no equation. Keep the rebuilt
value and the last layer together in the state of one fold. -/
namespace F17.Tower
open Tm F17.Stream

structure Seed (F : Action) where
  ty : Ty
  good : ty.ok 0
  up : Tm
  down : Tm
  start : Has 0 [] up (.arr ty (F.obj ty))
  finish : Has 0 [] down (alg F ty)

namespace Seed
variable {F : Action} (s : Seed F)

def whole := U F s.ty
def outer := F.obj s.whole
def both := pairTy s.whole s.outer
def first := fst s.whole s.outer
def second := snd s.whole s.outer
def project := F.map s.both s.whole s.first
def init := lam s.ty (Tower.mk s.whole s.outer
  (app (leaf F s.ty) (var 0))
  (app (F.map s.ty s.whole (leaf F s.ty)) (app s.up (var 0))))
def step := lam (F.obj s.both) (Tower.mk s.whole s.outer
  (app (node F s.ty) (app s.project (var 0))) (app s.project (var 0)))
def view := fold F s.ty s.both s.init s.step
def rebuild := comp s.whole s.first s.view
def out := comp s.whole s.second s.view

theorem valid : s.whole.ok 0 := okU F s.good
theorem nextOk : s.outer.ok 0 := F.good s.valid
theorem bothOk : s.both.ok 0 := pairOk s.valid s.nextOk
theorem firstHas : Has 0 [] s.first (.arr s.both s.whole) := fstHas s.valid s.nextOk
theorem secondHas : Has 0 [] s.second (.arr s.both s.outer) := sndHas s.valid s.nextOk
theorem projectHas : Has 0 [] s.project (.arr (F.obj s.both) s.outer) :=
  F.mapped s.bothOk s.valid s.firstHas

theorem initHas : Has 0 [] s.init (.arr s.ty s.both) := by
  have h := leafHas F s.good
  exact .lam s.good (.app (.app ((makeHas s.valid s.nextOk).append _)
    (.app (h.append _) (.var rfl))) (.app ((F.mapped s.good s.valid h).append _)
      (.app (s.start.append _) (.var rfl))))

theorem stepHas : Has 0 [] s.step (alg F s.both) := by
  have h : Has 0 [F.obj s.both] (app s.project (var 0)) s.outer :=
    .app (s.projectHas.append _) (.var rfl)
  exact .lam (F.good s.bothOk) (.app (.app ((makeHas s.valid s.nextOk).append _)
    (.app ((nodeHas F s.good).append _) h)) h)

theorem viewHas : Has 0 [] s.view (.arr s.whole s.both) :=
  foldHas F s.good s.bothOk s.initHas s.stepHas
theorem rebuildHas : Has 0 [] s.rebuild (.arr s.whole s.whole) :=
  compTyped s.valid s.firstHas s.viewHas
theorem outHas : Has 0 [] s.out (.arr s.whole s.outer) :=
  compTyped s.valid s.secondHas s.viewHas

end Seed
end F17.Tower
