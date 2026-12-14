import FrontierResearch.AddressPrices.Pullback

/-! Canonical readings on the concrete forest also commute
with pullback, including at fixed empty slots. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}
open TraceRelabeling (tm ty tmSlot tySlot size bottom)
open MarkedObservations (member)

open TraceRelabeling (Hom)
variable (f : Hom R S) (k : covers f) (g v : Value Nat S)

include k in
theorem typeLift (j h : Nat) :
    typeAt (pull f g) (pull f v h) j = (fun r => typeAt g (v h) j (f.act r)) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : ty.s.result j < j
    · rw [typeRead,typeRead g,ih _ e,liftImp f k]
    rw [typeAt,dif_neg e,typeAt,dif_neg e]
    rfl

include k in
theorem treeLift (n h j) : tree (pull f g) (pull f v) n h j =
    (fun r => tree g v n h j (f.act r)) := by
  induction n using Nat.strongRecOn generalizing h j with
  | ind n ih =>
    rcases tm.smaller n with ⟨a,b⟩|⟨_,e⟩
    · have x : supply (read (pull f g) (pull f v)) (tm.s.arg n) =
          supply (pull f (read g v)) (tm.s.arg n) := by
        apply sameSupply
        exact fun q d => ih (size q) (b _ d) _ _
      rw [treeRead,treeRead g,x,ih _ a,liftImp f k]
    rw [tree,dif_neg (by omega),tree,dif_neg (by omega)]
    exact typeLift f k g v j h

include k in
theorem readLift (p : Node) :
    read (pull f g) (pull f v) p = (fun r => read g v p (f.act r)) :=
  treeLift f k g v _ _ _

theorem recover {p q : Node} {g v : Value Nat R}
    (h : read (pull (reduce R) g) (pull (reduce R) v) p =
      read (pull (reduce R) g) (pull (reduce R) v) q) : read g v p = read g v q := by
  rw [readLift _ (onto R),readLift _ (onto R)] at h
  funext r
  obtain ⟨a,rfl⟩ := onto R r
  exact congrFun h a

end F17.AddressPrices
