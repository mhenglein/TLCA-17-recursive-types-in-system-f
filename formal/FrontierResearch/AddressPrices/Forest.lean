import FrontierResearch.AddressPrices.Spine

/-! Every assignment to primitive names and type labels gives a
simultaneous reading. It need not be an interpretation of a type. -/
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

variable (g v : Value Nat R)

noncomputable def tree (n h j : Nat) : Pred R :=
  if _o : tm.s.result n < n then
    imp (supply (fun q =>
        if _l : size q < n then tree (size q) q.1 q.2.1 else (fun _ => False)) (tm.s.arg n))
      (tree (tm.s.result n) h j)
  else typeAt g (v h) j
termination_by n

noncomputable def read (q : Node) : Pred R := tree g v q.2.2 q.1 q.2.1

theorem treeRead (n h j) : tree g v n h j =
    imp (supply (read g v) (tm.s.arg n)) (tree g v (tm.s.result n) h j) := by
  rcases tm.smaller n with ⟨a,b⟩|⟨l,r⟩
  · rw [tree,dif_pos a]
    apply congrArg (fun u => imp u _)
    apply sameSupply
    intro q e
    rw [dif_pos (b q e)]
    rfl
  rw [l,r,skipZero]

theorem termCode (l p) : read g v (tmSlot.code l p) =
    imp (supply (read g v) l) (read g v p) := by
  change tree g v (tm.s.code l p.2.2) p.1 p.2.1 = _
  rw [treeRead,tm.s.left,tm.s.right];rfl

theorem treeCode (l h j n) :
    tree g v n h (ty.s.code l j) = imp (supply g l) (tree g v n h j) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : tm.s.result n < n
    · rw [treeRead g v n h (ty.s.code l j),treeRead g v n h j,ih _ a,switch]
    rw [tree,dif_neg a,tree,dif_neg a,typeCode]

noncomputable def view : Reading forest R where
  tag := g
  obs := read g v
  termEq := termCode g v
  typeEq _ _ := treeCode g v _ _ _ _

theorem atLeaf (n) : (view g v).obs (leaf n) = v n := by
  change tree g v 0 n 0 = _
  rw [tree,dif_neg (Nat.not_lt_zero _),initial]

end F17.AddressPrices
