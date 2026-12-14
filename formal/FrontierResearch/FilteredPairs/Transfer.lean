import FrontierResearch.FilteredPairs.Lift

namespace F17.Layered.PairLaw.Filtered
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Cofinal (total)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem operation {c j i σ π δ μ p x y} (hc : Has 0 [] c (.arr (P N) N))
    (h : PairLaw.holds (policy c) (FiniteSpecialisation.Joint.L a) σ (add p π) δ x y) :
    holds c j (FiniteSpecialisation.Joint.L a) σ (add p π) δ
      (add (lifted j i p) μ) (add p π) x y := by
  intro u cu pu eu _ _ v cv uv r cr pr er _ _ s cs rs
  refine h u cu pu eu v cv (readerBack hc uv) r cr pr er s cs ?_
  intro k ck pk ek l cl kl
  apply rs k ck pk ek _ (Refine.iter pk) l cl (iter hc kl)
  unfold lifted
  split
  · intro t _ X f cf pf q cq pq
    trivial
  exact pk

theorem lowerOperation {j i π μ p x}
    (h : low (FiniteSpecialisation.Joint.L a) (add p π) x) :
    low (FiniteSpecialisation.Joint.L a) (add (lifted j i p) μ) x ∧
    Refine.holds 0 (FiniteSpecialisation.Joint.L a) (add (lifted j i p) μ) (add p π) x := by
  unfold lifted
  split
  · exact ⟨by intro r _ _ s _ _; trivial,Refine.operation h⟩
  exact ⟨h,fun r cr hr _ s cs hs _ => h r cr hr s cs hs⟩

/-- When the fresh tag is hit the original row tests every input.
The output at the fixed atom A still uses the primary predicate. -/
theorem toOld {c t i p e q} {j : Nat} {A : Can} {α : Column} {f : D}
    (h : policy c t i p e q) (same : α (j+1) = A)
    (pf : ∀ z, Closed z → p.holds z → A.holds (ap f z))
    (ef : ∀ r z, Closed z → (e r).holds z → (α r).holds (ap f z)) :
    ∀ z, Closed z → (lifted j i p).holds z → A.holds (ap f z) := by
  unfold lifted
  split
  · next hit =>
    rcases h.2.1 with zero|⟨k,eq,_,_,col,_⟩
    · omega
    have ek : k = j := by omega
    subst k
    intro z cz _
    rw [← same]
    exact ef (j+1) z cz (by rw [col,exceptional,if_pos rfl]; trivial)
  exact pf

theorem handler {c j σ π δ A} {α : Column} {x y} (hc : Has 0 [] c (.arr (P N) N))
    (same : α (j+1) = A)
    (h : PairLaw.holds (policy c) (H a) σ (add A π) (more α δ) x y) :
    holds c j (H a) σ (add A π) (more α δ) (add A π) (add A π) x y := by
  intro v cv pv ev _ _ w cw vw
  refine h v cv pv ev w cw ?_
  intro t ot i p e q perm f cf pf ef g cg fg u cu pu eu z cz uz l cl pl el m cm lm
  have back := toOld (f := f) perm same pf ef
  have op := lowerOperation (j := j) (i := i) (μ := add A π) pl
  exact vw t ot i p e _ _ q (liftChoice hc j perm)
    f cf pf ef back (fun z cz pz _ => back z cz pz) g cg (fun z cz pz ez _ _ => fg z cz pz ez)
    u cu pu eu (fun v cv pv => relax (pu v cv pv)) (fun v cv pv _ => pu v cv pv)
      z cz (fun v cv pv ev _ _ => uz v cv pv ev)
    l cl pl el op.1 op.2 m cm (operation hc lm)

end F17.Layered.PairLaw.Filtered
