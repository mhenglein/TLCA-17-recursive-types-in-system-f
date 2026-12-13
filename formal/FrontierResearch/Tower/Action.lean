import FrontierResearch.Packing.Word
import FrontierResearch.Scott.Rule

/-! A type operation with a uniform, closed action on arrows. All
equations below are syntactic conversions at closed object types. -/
namespace F17.Tower
open Tm F17.Stream

def unitFn (a : Ty) := lam a (var 0)

def lift (m : Tm) (a b : Ty) (f : Tm) :=
  app (inst (inst m a) b) f

structure Action where
  obj : Ty → Ty
  term : Tm
  good : ∀ {n a}, Ty.ok n a → Ty.ok n (obj a)
  replace : ∀ a, Ty.put 0 a (obj (.var 0)) = obj a
  closed : ∃ t, Has 0 [] term t
  typed : ∀ {n a b}, Ty.ok n a → Ty.ok n b →
    Has n [] (inst (inst term a) b) (.arr (.arr a b) (.arr (obj a) (obj b)))
  identity : ∀ {a}, Ty.ok 0 a → ∀ x,
    Conv (app (lift term a a (unitFn a)) x) x
  compose : ∀ {a b c f g}, Ty.ok 0 a → Ty.ok 0 b → Ty.ok 0 c →
    Has 0 [] f (.arr a b) → Has 0 [] g (.arr b c) → ∀ x,
    Conv (app (lift term b c g) (app (lift term a b f) x))
      (app (lift term a c (comp a g f)) x)

theorem idHas {a} (h : Ty.ok 0 a) : Has 0 [] (unitFn a) (.arr a a) :=
  .lam h (.var rfl)

theorem ext {a b f g} (p : Has 0 [] f (.arr a b)) (q : Has 0 [] g (.arr a b))
    (e : Conv (app f (var 0)) (app g (var 0))) : Conv f g := by
  apply Conv.trans (Conv.eta a f).symm
  apply Conv.trans _ (Conv.eta a g)
  rw [still p,still q]
  exact .lam _ e

namespace Action
variable (F : Action)

def map := lift F.term

theorem mapped {a b f} (u : Ty.ok 0 a) (v : Ty.ok 0 b) (h : Has 0 [] f (.arr a b)) :
    Has 0 [] (F.map a b f) (.arr (F.obj a) (F.obj b)) :=
  .app (F.typed u v) h

/-- Two consecutive maps act as one whenever the underlying triangle
commutes by conversion. This uses only composition and eta. -/
theorem triangle {a b c f g h} (u : Ty.ok 0 a) (v : Ty.ok 0 b) (w : Ty.ok 0 c)
    (p : Has 0 [] f (.arr a b)) (q : Has 0 [] g (.arr b c)) (r : Has 0 [] h (.arr a c))
    (e : Conv (app g (app f (var 0))) (app h (var 0))) (x) :
    Conv (app (F.map b c g) (app (F.map a b f) x)) (app (F.map a c h) x) := by
  have s := ext (compTyped u q p) r ((compApply q.bound p.bound _).trans e)
  exact (F.compose u v w p q x).trans (.app (.app .refl s) .refl)

theorem split {n m c d} (e : Embeds 0 n m c d) (x) :
    Conv (app (F.map m n d) (app (F.map n m c) x)) x := by
  apply Conv.trans _ (F.identity e.source x)
  exact F.triangle e.source e.target e.source e.code e.decode (idHas e.source)
    (Conv.trans e.left (Conv.beta n (var 0) (var 0)).symm) x

end Action
end F17.Tower
