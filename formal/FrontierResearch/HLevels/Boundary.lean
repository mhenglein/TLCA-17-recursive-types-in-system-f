import FrontierResearch.HLevels.Levels

/-! Each level embeds strictly into M. No stage on which rebuilding
acts as identity can contain a copy of M with a typed decoder. -/
namespace F17.HLevels
open Tm F17.Stream
open FiniteSpecialisation.Relative (T)
open LimitChoices.Iteration (M wrap typed ok)
open LayerRecovery (action)
open Layered.IteratorH (through noSplit)

theorem gap {x e d i j} (u : Embeds 0 (T x) M e d) :
    ¬ Embeds 0 M x i j := by
  intro v
  have h : Embeds 0 body (T x) (action.map M x i) (action.map x M j) :=
    ⟨shape,action.good v.target,action.mapped ok v.target v.code,
      action.mapped v.target ok v.decode,action.split v _⟩
  exact noSplit (through h u)

theorem strict (n) {i j} : ¬ Embeds 0 M (layer n) i j :=
  gap (x := layer n) (levels (n+1)).1

theorem cannotCover {x e d i j} (u : Embeds 0 x M e d) (h : stableAt e) :
    ¬ Embeds 0 M x i j :=
  gap (higher u h)

/-- A wrapper before rebuilding and a decoder after it cannot even
recover a variable of M. Otherwise lift both maps through H. -/
theorem noFactor {f g} (p : Has 0 [] f (.arr M M)) (q : Has 0 [] g (.arr M M)) :
    ¬ Conv (app g (app rebuild (app f (var 0)))) (var 0) := by
  intro h
  have left := action.mapped ok ok p
  have right := action.mapped ok ok q
  have v : Embeds 0 M M (comp M rebuild f) g :=
    ⟨ok,ok,compTyped ok rebuildHas p,q,
      (Conv.app .refl (compApply rebuildHas.bound p.bound _)).trans h⟩
  refine noSplit (e := comp body wrap (action.map M M f))
    (d := comp M (action.map M M g) out)
    ⟨shape,ok,compTyped shape typed left,compTyped ok right outHas,?_⟩
  apply Conv.trans (compApply right.bound outHas.bound _)
  apply Conv.trans (Conv.app .refl
    ((Conv.app .refl (compApply typed.bound left.bound _)).trans (extracted _)))
  exact (Conv.app .refl (action.compose ok ok ok p rebuildHas _)).trans (action.split v _)

theorem noSection {f} (p : Has 0 [] f (.arr M M)) :
    ¬ LeftInv rebuild f :=
  fun h => noFactor p (Tower.idHas ok) ((Conv.beta _ _ _).trans h)

theorem changed : ¬ Conv (app rebuild (var 0)) (var 0) :=
  fun h => noSection (Tower.idHas ok) ((Conv.app .refl (Conv.beta _ _ _)).trans h)

end F17.HLevels
