import FrontierResearch.TraceRelabeling.Ranked

/-! Rebuild an indexed spine with replacements allowed to
depend recursively on the indices of its demands. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open ExactResources (Counts counted bags naturals makeSlot move unmoved shiftedPair)
open SimultaneousRetractions (pair parts)
open MarkedObservations (member)


variable {size : A → Nat}

theorem flatRespects (k : Bag A) {f g : A → Bag B}
    (v : ∀ q, member q k → f q = g q) : flat f k = flat g k := by
  obtain ⟨l,rfl⟩ := listRep k
  have h : ∀ x ∈ l, f x = g x := fun x k => v _ ⟨_,rfl,k⟩
  clear v
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [← consB,flatAdd,flatAdd,flatOne,flatOne,h _ List.mem_cons_self,
      ih (fun _ k => h _ (List.mem_cons_of_mem _ k))]

noncomputable def rebuild (z : Ranked A size) (g : A → Nat → Bag A) (n : Nat) : Nat :=
  if _h : z.s.result n < n then
    z.s.code (flat (fun q => g q (if _a : size q < n then rebuild z g (size q) else 0)) (z.s.arg n))
      (rebuild z g (z.s.result n))
  else n
termination_by n

theorem base (z : Ranked A size) (g : A → Nat → Bag A) : rebuild z g 0 = 0 := by
  rw [rebuild,dif_neg (Nat.not_lt_zero _)]

theorem build (z : Ranked A size) (g : A → Nat → Bag A) (n) :
    rebuild z g n =
      z.s.code (flat (fun q => g q (rebuild z g (size q))) (z.s.arg n))
        (rebuild z g (z.s.result n)) := by
  rcases z.smaller n with ⟨h,l⟩|⟨a,b⟩
  · rw [rebuild,dif_pos h]
    apply congrArg (fun k => z.s.code k _)
    apply flatRespects
    intro q d
    rw [dif_pos (l q d)]
  have t : rebuild z g n = n := by
    rw [rebuild,dif_neg (by omega)]
  rw [a,flatNil,b,t]
  symm
  simpa only [a,b] using z.s.eta n

theorem buildCode (z : Ranked A size) (g : A → Nat → Bag A) (l n) :
    rebuild z g (z.s.code l n) =
      z.s.code (flat (fun q => g q (rebuild z g (size q))) l) (rebuild z g n) := by
  rw [build,z.s.left,z.s.right]

end F17.TraceRelabeling
