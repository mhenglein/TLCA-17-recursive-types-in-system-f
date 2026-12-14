import FrontierResearch.BinderPrices.Demand

/-! The two-return construction fails at the demanding child,
even allowing arbitrary replacements of both H inputs. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (nextNode ask skip require start Jty)
open AddressPrices (source)
open ChargedTests (freeRates)
open TraceRelabeling (Y endAt Node forest leaf)
open MarkedObservations (member)

theorem hitNonnegative (r s : Profile w) : 0 ≤ hit r s := by
  unfold hit;split <;> decide

theorem demandCount {u k i l j : w.L} (m : j ∈ [k,i,l]) {x y} (o : x ≠ y) :
    0 < count (together w j x y) (T Jty) (demand w k i l u x y) := by
  rw [demand,addLayer _ jOK,childCount,miss w j u o]
  have b := hitNonnegative (together w j x y) (together w k x y)
  have c := hitNonnegative (together w j x y) (together w i x y)
  have d := hitNonnegative (together w j x y) (together w l x y)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> rw [selfHit] <;> omega

theorem three {k i l u : w.L} (d : [k,i,l].Nodup) {x y} (n : x ≠ y)
    {c f q} (s : Embeds 0 (T Jty) Jty c f)
    (b : trace w c f (demand w k i l u x y) q) : 3 ≤ (locations w q).length := by
  apply lower u q _ d
  intro j m
  refine ⟨x,y,n,(locate _ _ _).1 ?_⟩
  have a := basic (childOK w i l u x y) jOK
  rw [← preserve s b (step a k u x y)]
  exact demandCount m n

theorem room (w : Web) (p r a b z) :
    (locations w (endAt w (single (ask w p a) + single (ask w r b)) z)).length = 2 := by
  classical
  have h (x y : w.D) : (members (w.tm.arg (ask w x y))).length = 1 := by
    rw [ask,w.tm.left]
    exact (ExactResources.bagEq.mp (show bag (members (single x)) = bag [x] from
      represents _)).length_eq
  have t := ExactResources.bagEq.mp (show bag (members
    (single (ask w p a) + single (ask w r b))) = bag [ask w p a,ask w r b] from represents _)
  simp only [locations,endAt,headSites,inputs,w.ty.left,w.ty.right,w.tm.left,if_true,
    List.length_append,List.length_nil,List.length_map]
  rw [(t.flatMap_right (fun u => members (w.tm.arg u))).length_eq]
  simp [h]

theorem excluded {k i l u : w.L} (d : [k,i,l].Nodup) {x y} (n : x ≠ y)
    {c f} (s : Embeds 0 (T Jty) Jty c f) (p r a b z) :
    ¬ trace w c f (demand w k i l u x y)
      (endAt w (single (ask w p a) + single (ask w r b)) z) := by
  intro t
  have h := three d n s t
  rw [room] at h
  omega

end F17.BinderPrices
