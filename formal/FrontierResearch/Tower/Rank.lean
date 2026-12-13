import FrontierResearch.Tower.Layers

namespace F17.Tower
open Tm F17.Stream

variable (F : Action)

theorem emptyOk : O.ok 0 := Nat.zero_lt_succ _

def absurdFn (t : Ty) := lam O (inst (var 0) t)
theorem absurdHas {t} (u : Ty.ok 0 t) : Has 0 [] (absurdFn t) (.arr O t) :=
  .lam emptyOk (.inst (b := .var 0) (.var rfl) u)

/-- Take R = U F O. Use node to go down. To go up, fold with
absurd leaves and map node on branches. No equations enter this choice. -/
def initial : Seed F where
  ty := U F O
  good := okU F emptyOk
  up := fold F O (F.obj (U F O)) (absurdFn (F.obj (U F O)))
    (F.map (F.obj (U F O)) (U F O) (node F O))
  down := node F O
  start := by
    have u := okU F emptyOk
    have v := F.good u
    exact foldHas F emptyOk v (absurdHas v) (F.mapped v u (nodeHas F emptyOk))
  finish := nodeHas F emptyOk

def MonotoneRank (r : Ty → Nat) :=
  ∀ {a b c d}, Embeds 0 a b c d → r a ≤ r b

/-- Even an uncomputable natural rank with no syntax constraints fails. -/
theorem noRank (r : Ty → Nat) (h : MonotoneRank r) :
    ¬ ∀ a, Ty.ok 0 a → r a < r (F.obj a) := by
  intro step
  let s := initial F
  have grows (m : Nat) : m ≤ r (s.layer m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      exact Nat.le_trans (Nat.succ_le_succ ih) (step _ (s.allLayers m).source)
  exact Nat.not_succ_le_self _ (Nat.le_trans (grows (r s.whole+1)) (h (s.allLayers _)))

end F17.Tower
