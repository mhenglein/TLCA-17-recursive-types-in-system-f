import FrontierResearch.TraceRelabeling.Step

/-! A request at the final address can force the answer
independently of every other demand in the bag. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}
open FiniteSpecialisation.Relative (T)
open ExactResources (fits fitsOne fitsEmpty init Policy)


def shell (t : Ty) := Ty.all (.arr (.arr (.all t) Y) Y)

theorem pays {k i : w.L} (b : i ≠ k) (t σ l y z) :
    ExactResources.interp (atOnly w k) (shell t) σ
      (endAt w (single (ask w (require w (single i) z) y) + l) y) := by
  intro L P _ _
  rw [endAt,w.ty.right]
  intro h
  rw [w.tm.left] at h
  have u : ExactResources.interp (atOnly w k) (.arr (.all t) Y) (front P σ)
      (ask w (require w (single i) z) y) := by
    obtain ⟨r,rfl⟩ := listRep l
    exact (ExactResources.fitsAt _ _).mp h _ List.mem_cons_self
  rw [ask,ExactResources.interp] at u
  simp only [w.tm.left,w.tm.right,fitsOne] at u
  rw [w.tm.right]
  exact u (hidden b _ _ _)

theorem separate {s t e d k u i x y p z a l b}
    (h : Embeds 0 (T s) (shell t) e d)
    (o : trace w e d (nextNode w (single k) (single u) x y p)
      (endAt w (single (ask w (require w (single i) z) a) + l) b))
    (m : Link w v) {k' u' i'} (r : m.label k = single k') (g : m.label u = single u')
    (j : m.label i = single i') (n : u' ≠ k') (differ : i' ≠ k') :
    m.term a ≠ m.term b := by
  intro eq
  have f := maps m o
  rw [mapNode,flatOne,r,flatOne,g,mapEnd,imageAdd,imageOne,ask,m.arrow,imageOne,
    require,m.poly,flatOne,j,eq] at f
  have z := (ExactResources.admits h f (atOnly v k')).mpr
    (pays differ t _ _ (m.term b) (m.term z))
  exact failure n s _ _ _ _ z

theorem different {s t e d k u i x y p z a l b}
    (h : Embeds 0 (T s) (shell t) e d)
    (o : trace forest e d (nextNode forest (single k) (single u) x y p)
      (endAt forest (single (ask forest (require forest (single i) z) a) + l) b))
    (n : u ≠ k) (diff : i ≠ k) :
    (map (fun _ => 0) single).term a ≠ (map (fun _ => 0) single).term b :=
  separate h o (map _ single) (k' := k) (u' := u) (i' := i) rfl rfl rfl n diff

end F17.TraceRelabeling
