import FrontierResearch.HLevels.Boundary

/-! Pack two independent M terms into one payload. Each first map
supplies a child, and one second map runs the remaining call. -/
namespace F17.HLevels
open Tm F17.Stream Tower
open FiniteSpecialisation.Relative (a T)
open FiniteSpecialisation.Check (sound norm)
open LimitChoices.Iteration (M wrap typed ok)
open Layered.IteratorH (toEmpty)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def offer (s x r : Tm) :=
  app (app (app (inst s I) (lam I x)) (lam I r)) (gen (lam a ident))

-- Under the handler s, the context is s, terminal, right, left.
def bundle := lam M (lam M (lam O (gen (lam (RAlg M a)
  (offer (var 0) (var 4)
    (offer (var 1) (var 4) (inst (var 3) a)))))))

def two (x y z) := app (app (app bundle x) y) z

def both := pairTy M M
def choose := app (inst (var 0) I) ident
def gather := gen (lam (.arr a M) (lam (.arr a both) (lam (P a)
  (Tower.mk M M (app (var 2) choose)
    (app (Tower.fst M M) (app (var 1) choose))))))
def select (proj) := lam body (app proj (app (inst (var 0) both) gather))
def pickL := select (Tower.fst M M)
def pickR := select (Tower.snd M M)

theorem bundleHas : Has 0 [] bundle (.arr M (.arr M (.arr O body))) := sound rfl
theorem pickLHas : Has 0 [] pickL (.arr body M) := sound rfl
theorem pickRHas : Has 0 [] pickR (.arr body M) := sound rfl

theorem transportTwo :
    Conv (mapped (two (var 2) (var 1) (var 0)))
      (two (app rebuild (var 2)) (app rebuild (var 1)) (var 0)) := by
  apply Conv.trans (norm 13 _).property
  apply Conv.trans _ (norm 13 _).property.symm
  exact .refl

theorem leftTwo : Conv (app pickL (two (var 2) (var 1) (var 0))) (var 2) :=
  (norm 3 _).property
theorem rightTwo : Conv (app pickR (two (var 2) (var 1) (var 0))) (var 1) :=
  (norm 3 _).property

def pack (x y) := two x y (app toEmpty y)
def joinM (x y) := app wrap (pack x y)

theorem toEmptyHas : Has 0 [] toEmpty (.arr M O) := Layered.IteratorH.controls.2.2.2.2.1

theorem packHas {Γ x y} (p : Has 0 Γ x M) (q : Has 0 Γ y M) : Has 0 Γ (pack x y) body :=
  .app (.app (.app (bundleHas.append Γ) p) q) (.app (toEmptyHas.append Γ) q)

theorem joinHas {Γ x y} (p : Has 0 Γ x M) (q : Has 0 Γ y M) : Has 0 Γ (joinM x y) M :=
  .app (typed.append Γ) (packHas p q)

theorem mappedTwo (x y z : Tm) :
    Conv (mapped (two x y z)) (two (app rebuild x) (app rebuild y) z) := by
  have h := (((transportTwo.replace O ((z.liftAt 0).liftAt 0)).replace M
    (y.liftAt 0)).replace M x)
  simpa [mapped,two,Tm.put,Stream.subst mapHas,Stream.subst rebuildHas,
    Stream.subst bundleHas] using h

theorem projections (x y z : Tm) :
    Conv (app pickL (two x y z)) x ∧ Conv (app pickR (two x y z)) y := by
  constructor
  · have h := (((leftTwo.replace O ((z.liftAt 0).liftAt 0)).replace M
      (y.liftAt 0)).replace M x)
    simpa [two,Tm.put,Stream.subst pickLHas,Stream.subst bundleHas] using h
  · have h := (((rightTwo.replace O ((z.liftAt 0).liftAt 0)).replace M
      (y.liftAt 0)).replace M x)
    simpa [two,Tm.put,Stream.subst pickRHas,Stream.subst bundleHas] using h

def kept (x : Tm) := Conv (app rebuild x) x

theorem pairStable {x y} (p : kept x) (q : kept y) :
    Conv (mapped (pack x y)) (pack x y) :=
  (mappedTwo x y (app toEmpty y)).trans (.app (.app (.app .refl p) q) .refl)

theorem joinStable {x y} (p : kept x) (q : kept y) : kept (joinM x y) :=
  (rebuilt _).trans (.app .refl (pairStable p q))

theorem readJoin {x y} (p : kept x) (q : kept y) :
    Conv (app out (joinM x y)) (pack x y) :=
  (extracted _).trans (pairStable p q)

def left := comp M pickL out
def right := comp M pickR out
theorem leftHas : Has 0 [] left (.arr M M) := compTyped ok pickLHas outHas
theorem rightHas : Has 0 [] right (.arr M M) := compTyped ok pickRHas outHas

theorem projectJoin {x y} (p : kept x) (q : kept y) :
    Conv (app left (joinM x y)) x ∧ Conv (app right (joinM x y)) y :=
  ⟨(compApply pickLHas.bound outHas.bound _).trans
     ((Conv.app .refl (readJoin p q)).trans (projections x y _).1),
   (compApply pickRHas.bound outHas.bound _).trans
     ((Conv.app .refl (readJoin p q)).trans (projections x y _).2)⟩

end F17.HLevels
