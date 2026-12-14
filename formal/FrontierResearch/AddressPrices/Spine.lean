import FrontierResearch.AddressPrices.Meaning

/-! Read the remaining type demands at a token. Term demands
will be processed independently by the other spine. -/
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

theorem skipZero (x : Value A R) (p : Pred R) : imp (supply x 0) p = p := by
  funext r
  simp [imp]

theorem switch (x y z : Pred R) : imp x (imp y z) = imp y (imp x z) := by
  funext r
  apply propext
  constructor <;> intro h i a j b <;> rw [assoc,comm i j,← assoc] <;> exact h _ b _ a

theorem sameSupply (l : Bag A) {x y : Value A R}
    (h : ∀ p, member p l → x p = y p) : supply x l = supply y l := by
  obtain ⟨k,rfl⟩ := listRep l
  have a : ∀ p ∈ k, x p = y p := fun p e => h p ⟨_,rfl,e⟩
  clear h
  induction k with
  | nil => rfl
  | cons p k ih =>
    have b := ih (fun _ e => a _ (List.mem_cons_of_mem _ e))
    funext r
    rw [← consB,addSupply,addSupply]
    simp only [oneSupply,a _ List.mem_cons_self,b]

variable (g : Value Nat R)
noncomputable def typeAt (v : Pred R) (n : Nat) : Pred R :=
  if _h : ty.s.result n < n then
    imp (supply g (ty.s.arg n)) (typeAt v (ty.s.result n))
  else v
termination_by n

theorem initial (v : Pred R) : typeAt g v 0 = v := by
  rw [typeAt,dif_neg (Nat.not_lt_zero _)]

theorem typeRead (v : Pred R) (n) :
    typeAt g v n = imp (supply g (ty.s.arg n)) (typeAt g v (ty.s.result n)) := by
  rcases ty.smaller n with a|⟨l,r⟩
  · rw [typeAt,dif_pos a.1]
  rw [l,r,skipZero]

theorem typeCode (v : Pred R) (l n) :
    typeAt g v (ty.s.code l n) = imp (supply g l) (typeAt g v n) := by
  rw [typeRead,ty.s.left,ty.s.right]

end F17.AddressPrices
