import FrontierResearch.LayerRecovery.Action

/-! In the C028 iterator, the very first decoder does not need
to know how deeply the first map has been embedded. -/
namespace F17.LayerRecovery
open Tm F17.Stream Tower
open FiniteSpecialisation.Relative (T a)

theorem recover {F : Action} (s : Seed F) {x f}
    (o : Ty.ok 0 x) (p : Has 0 [] f (.arr x s.whole))
    (h : Conv (app s.rebuild (app f (var 0))) (app f (var 0))) (t) :
    Conv (app s.out (app (node F s.ty) (app (F.map x s.whole f) t)))
      (app (F.map x s.whole f) t) :=
  (s.outNode _).trans (F.triangle o s.valid s.valid p s.rebuildHas p h t)

theorem layers {F : Action} (s : Seed F) (m : Nat) (t) :
    Conv (app s.out (app (node F s.ty) (app (F.map (s.layer m) s.whole (s.code m)) t)))
      (app (F.map (s.layer m) s.whole (s.code m)) t) := by
  obtain ⟨e,h⟩ := s.simultaneous m
  exact recover s e.source e.code h t

def erase := lam (T O) (app (inst (var 0) O)
  (gen (lam (.arr a O) (lam (.arr a O)
    (lam (P a) (app (var 2) (app (inst (var 0) I) ident)))))))

def seed : Seed action where
  ty := O
  good := emptyOk
  up := absurdFn (T O)
  down := erase
  start := absurdHas (good emptyOk)
  finish := FiniteSpecialisation.Check.sound rfl

abbrev N := seed.whole
abbrev make := node action O
abbrev read := seed.out
abbrev rebuild := seed.rebuild

theorem makeHas : Has 0 [] make (.arr (T N) N) := nodeHas action emptyOk
theorem readHas : Has 0 [] read (.arr N (T N)) := seed.outHas
theorem rebuildHas : Has 0 [] rebuild (.arr N N) := seed.rebuildHas

def stage (m : Nat) := action.map (seed.layer m) N (seed.code m)

theorem stages (m : Nat) :
    Has 0 [] (stage m) (.arr (T (seed.layer m)) (T N)) ∧
    Conv (app read (app make (app (stage m) (var 0)))) (app (stage m) (var 0)) :=
  ⟨action.mapped (seed.allLayers m).source seed.valid (seed.allLayers m).code,
    layers seed m _⟩

end F17.LayerRecovery
