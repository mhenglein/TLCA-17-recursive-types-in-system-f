import FrontierResearch.Tower.Laws

/-! The same U works for all m. Decoding depends on m. -/
namespace F17.Tower.Seed
open Tm F17.Stream

variable {F : Action} (s : Seed F)

def layer : Nat → Ty
  | 0 => s.ty
  | m+1 => F.obj (layer m)

def code : Nat → Tm
  | 0 => leaf F s.ty
  | m+1 => comp (s.layer (m+1)) (node F s.ty) (F.map (s.layer m) s.whole (code m))

def decode : Nat → Tm
  | 0 => fold F s.ty s.ty (unitFn s.ty) s.down
  | m+1 => comp s.whole (F.map s.whole (s.layer m) (decode m)) s.out

/-- The first component decodes the current level. The second provides
exactly the triangle needed to lift that computation through F. -/
theorem simultaneous (m : Nat) :
    Embeds 0 (s.layer m) s.whole (s.code m) (s.decode m) ∧
    Conv (app s.rebuild (app (s.code m) (var 0))) (app (s.code m) (var 0)) := by
  induction m with
  | zero =>
    have i := idHas s.good
    refine ⟨⟨s.good,s.valid,leafHas F s.good,foldHas F s.good s.good i s.finish,?_⟩,
      s.rebuildLeaf _⟩
    exact (atLeaf i s.finish _).trans (Conv.beta s.ty (var 0) (var 0))
  | succ m ih =>
    obtain ⟨e,h⟩ := ih
    have r := nodeHas F s.good
    have c := F.mapped e.source s.valid e.code
    have d := F.mapped s.valid e.source e.decode
    have k := compApply (a := s.layer (m+1)) r.bound c.bound (var 0)
    have t := F.triangle e.source s.valid s.valid e.code s.rebuildHas e.code h (var 0)
    refine ⟨⟨F.good e.source,s.valid,compTyped (F.good e.source) r c,
      compTyped s.valid d s.outHas,?_⟩,?_⟩
    · apply Conv.trans (compApply d.bound s.outHas.bound _)
      apply Conv.trans (Conv.app .refl ((Conv.app .refl k).trans (s.outNode _)))
      exact (Conv.app .refl t).trans (F.split e _)
    · apply Conv.trans (Conv.app .refl k)
      exact (s.rebuildNode _).trans ((Conv.app .refl t).trans k.symm)

theorem allLayers (m : Nat) :
    Embeds 0 (s.layer m) s.whole (s.code m) (s.decode m) :=
  (s.simultaneous m).1

end F17.Tower.Seed
