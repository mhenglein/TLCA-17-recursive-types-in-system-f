import FrontierResearch.HLevels.Fold

/-! The empty leaf is encoded by a constant H payload. At each depth
the same operation decodes the top, and the rest descends by H. -/
namespace F17.HLevels
open Tm F17.Stream Tower
open FiniteSpecialisation.Relative (a T)
open FiniteSpecialisation.Check (sound norm)
open LimitChoices.Iteration (M wrap typed ok)
open LayerRecovery (action seed)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def constant := lam O (gen (lam (RAlg M a) (inst (var 1) a)))

def runner := gen (lam (.arr a M) (lam (.arr a (.var 1))
  (lam (P a) (app (var 1) (app (inst (var 0) I) ident)))))
def inspect := lam body (gen (app (inst (var 0) a) runner))

theorem constHas : Has 0 [] constant (.arr O body) := sound rfl
theorem inspectHas : Has 0 [] inspect (.arr body O) := sound rfl

theorem stable : Conv (mapped (app constant (var 0))) (app constant (var 0)) := by
  apply Conv.trans (norm 6 _).property
  apply Conv.trans _ (norm 6 _).property.symm
  exact .refl

theorem inspectConst : Conv (app inspect (app constant (var 0))) (var 0) := by
  apply Conv.trans (norm 6 _).property
  exact Conv.etaTy (var 0)

abbrev layer := seed.layer

def store : Nat → Tm
  | 0 => comp O wrap constant
  | n+1 => comp (layer (n+1)) wrap (action.map (layer n) M (store n))

def load : Nat → Tm
  | 0 => comp M inspect out
  | n+1 => comp M (action.map M (layer n) (load n)) out

def stableAt (e : Tm) := Conv (app rebuild (app e (var 0))) (app e (var 0))

theorem higher {x e d} (u : Embeds 0 x M e d) (h : stableAt e) :
    Embeds 0 (T x) M (comp (T x) wrap (action.map x M e))
      (comp M (action.map M x d) out) := by
  have p := action.mapped u.source ok u.code
  have q := action.mapped ok u.source u.decode
  refine ⟨action.good u.source,ok,compTyped (action.good u.source) typed p,
    compTyped ok q outHas,?_⟩
  have c := compApply (a := T x) typed.bound p.bound (var 0)
  have k := action.triangle u.source ok ok u.code rebuildHas u.code h (var 0)
  apply Conv.trans (compApply q.bound outHas.bound _)
  apply Conv.trans (Conv.app .refl ((Conv.app .refl c).trans (extracted _)))
  exact (Conv.app .refl k).trans (action.split u _)

theorem levels (n) :
    Embeds 0 (layer n) M (store n) (load n) ∧ stableAt (store n) := by
  induction n with
  | zero =>
    have k := compApply (a := O) typed.bound constHas.bound (var 0)
    refine ⟨⟨seed.good,ok,compTyped seed.good typed constHas,
      compTyped ok inspectHas outHas,?_⟩,?_⟩
    · apply Conv.trans (compApply inspectHas.bound outHas.bound _)
      apply Conv.trans _ inspectConst
      exact .app .refl (((Conv.app .refl k).trans (extracted _)).trans stable)
    · apply Conv.trans (Conv.app .refl k)
      exact (rebuilt _).trans ((Conv.app .refl stable).trans k.symm)
  | succ n ih =>
    obtain ⟨e,h⟩ := ih
    have c := action.mapped e.source ok e.code
    have k := compApply (a := layer (n+1)) typed.bound c.bound (var 0)
    have t := action.triangle e.source ok ok e.code rebuildHas e.code h (var 0)
    refine ⟨higher e h,?_⟩
    apply Conv.trans (Conv.app .refl k)
    exact (rebuilt _).trans ((Conv.app .refl t).trans k.symm)

def lifted (n) := action.map (layer n) M (store n)

theorem recover (n) (t) :
    Conv (app out (app wrap (app (lifted n) t))) (app (lifted n) t) := by
  obtain ⟨u,h⟩ := levels n
  exact (extracted _).trans (action.triangle u.source ok ok u.code rebuildHas u.code h t)

theorem liftedSplit (n) :
    Embeds 0 (T (layer n)) body (lifted n) (action.map M (layer n) (load n)) := by
  have k := (levels n).1
  exact ⟨action.good k.source,shape,action.mapped k.source ok k.code,
    action.mapped ok k.source k.decode,action.split k _⟩

end F17.HLevels
