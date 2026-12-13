import FrontierResearch.Tower.Branch

namespace F17.Tower
open Tm F17.Stream Pure.Model
open Tags (bot cb ap absD eval)
open Positions (big bigClosed)

/-- A fold at the pair type loses an arbitrary input, for every action. -/
theorem notIdentity {F} (s : Seed F) :
    ¬ Conv (app s.rebuild (var 0)) (var 0) := by
  let k := absD (fun x => x)
  have ck : Closed k := Tags.closedAbs Tags.Boundary.finId (fun _ h => h)
  have a (u) (c : Closed u) : ap k u = u := eval Tags.Boundary.finId c
  intro h
  have p : Conv (app s.rebuild (var 0)) (app
      (inst (app (app (inst (var 0) s.both) s.init) s.step) s.whole)
      (lam s.whole (lam s.outer (var 1)))) := by
    apply Conv.trans (compApply s.firstHas.bound s.viewHas.bound _)
    apply Conv.trans (Conv.app .refl (runFold s.initHas s.stepHas _))
    exact Conv.beta _ _ _
  have q := Tags.sound (p.symm.trans h) Raw.valid (Raw.valid.pushD ck)
  change ap (ap (ap (ap (ap k bot) _) _) _) _ = k at q
  rw [a _ cb,Tags.apBot,Tags.apBot,Tags.apBot,Tags.apBot] at q
  have e := a _ bigClosed
  rw [← q,Tags.apBot] at e
  exact show bot .ground from e.symm ▸ (show big .ground from trivial)

namespace Option
open F17.Scott
theorem ii : Has 0 [] ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))

/-- Even the constant return map suffices. -/
def exampleSeed : Seed action where
  ty := I
  good := Example.okI
  up := inSucc I
  down := lam (G I) ident
  start := succTyped Example.okI
  finish := .lam (goodG Example.okI) (ii.append _)

theorem notSplit : ¬ LeftInv exampleSeed.down exampleSeed.up := by
  intro h
  have e : Conv ident (var 0) :=
    (Conv.beta (G I) ident (app exampleSeed.up (var 0))).symm.trans h
  have a := Tags.sound e Raw.valid (Raw.valid.pushD markerClosed)
  have b := Tags.sound e Raw.valid (Raw.valid.pushD cb)
  rw [Raw.ignore ii] at a b
  exact markerLive (a.symm.trans b)

def depth : Ty → Nat
  | .var _ => 0
  | .arr a b => max (depth a + 1) (depth b)
  | .all b => depth b

theorem deeper {a} (v : Ty.ok 0 a) : depth (G a) = depth a + 2 := by
  simp [G,Scott.body,liftClosed v,depth]

theorem exampleDepth (m) : depth (exampleSeed.layer m) = 1 + 2*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change depth (G (exampleSeed.layer m)) = _
    rw [deeper (exampleSeed.allLayers m).source,ih]
    omega

theorem occupied (m) : ∃ x, Has 0 [] x (exampleSeed.layer m) ∧
    Has 0 [] (app (exampleSeed.code m) x) exampleSeed.whole := by
  have h : ∃ x, Has 0 [] x (exampleSeed.layer m) := by
    cases m with
    | zero => exact ⟨ident,ii⟩
    | succ m => exact ⟨_,zeroTyped (exampleSeed.allLayers m).source⟩
  obtain ⟨x,p⟩ := h
  exact ⟨x,p,.app (exampleSeed.allLayers m).code p⟩

end Option
end F17.Tower
