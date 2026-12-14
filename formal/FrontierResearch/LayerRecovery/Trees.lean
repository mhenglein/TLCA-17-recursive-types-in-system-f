import FrontierResearch.LayerRecovery.Semantic

/-! The first map may have a different tree below each closed
argument. The inductive closure requires no common finite height. -/
namespace F17.LayerRecovery
open Tm Pure.Model Diagonal
open Tags (ap absD bot cb closedAp apBot initial)
open CarrierAmplification (request closedRequest menu fits)

theorem empty : fixed bot := by
  have v : Conv (app rebuild (var 0))
      (app seed.first (app (app (inst (var 0) seed.both) seed.init) seed.step)) :=
    (compApply seed.firstHas.bound seed.viewHas.bound _).trans
      (.app .refl (Tower.runFold seed.initHas seed.stepHas _))
  have e := sound v (valid (base I)) (Stream.Raw.valid.pushD cb)
  rw [val,term rebuildHas,val,val,val,val,val,val,show push bot Stream.Raw.empty 0 = bot from rfl,
    apBot,apBot,apBot] at e
  have k := term seed.firstHas bot
  rw [k] at e
  apply Eq.trans e
  change ap (val (lam _ _) _ _) bot = bot
  rw [appLam _ _ _ _ cb,val,val,val,val,show push bot Stream.Raw.empty 0 = bot from rfl,apBot,apBot]

inductive Tree : D → Prop
  | bottom : Tree bot
  | level (m : Nat) (v : D) : Closed v → Tree (ap (raw I (seed.code m)) v)
  | node (b : Ty) (j p : D) : Closed j → Closed p →
      (∀ x, Closed x → Tree (ap j x)) → Tree (ap (raw I make) (request b j p))

theorem unchanged {y : D} (g : Tree y) : fixed y := by
  induction g with
  | bottom => exact empty
  | level _ _ c => exact encoded c
  | node b j p cj cp _ ih =>
    unfold fixed
    rw [rebuilt (closedRequest _ _ _),preserved b cj cp ih]

theorem recoverTree {j p : D} (b) (cj : Closed j) (cp : Closed p)
    (g : ∀ x, Closed x → Tree (ap j x)) :
    ap (raw I read) (ap (raw I make) (request b j p)) = request b j p :=
  (recovered (closedRequest _ _ _)).trans (preserved b cj cp fun x c => unchanged (g x c))

theorem choice {b j p W} (o : Ty.ok 0 b) (a : menu W make read) (cj : Closed j) (cp : Closed p)
    (g : ∀ x, Closed x → Tree (ap j x)) :
    holds W N initial (ap (raw I make) (request b j p)) ↔ fits W N b j p := by
  rw [← CarrierAmplification.access o a cj cp]
  have r := closedRequest b j p
  constructor
  · intro v
    have s := CarrierAmplification.program a (fun _ u => u.2.2.2) readHas _
      (closedAp (closedRaw _ _) _) v
    rwa [recoverTree b cj cp g] at s
  exact CarrierAmplification.program a (fun _ u => u.2.2.1) makeHas _ r

end F17.LayerRecovery
