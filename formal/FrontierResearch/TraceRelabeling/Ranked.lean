import FrontierResearch.TraceRelabeling.Uniform

/-! Index bags and a tail with an index strictly larger than
all arguments and the tail, except for fixed empty slots. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open ExactResources (Counts counted bags naturals makeSlot move unmoved shiftedPair)
open SimultaneousRetractions (pair parts)
open MarkedObservations (member)


structure Ranked (A : Type) (size : A → Nat) where
  s : Slot A Nat
  smaller : ∀ n, (s.result n < n ∧ ∀ x, member x (s.arg n) → size x < n) ∨
    (s.arg n = 0 ∧ s.result n = n)

theorem boundedList (size : A → Nat) (l : List A) : ∃ n, ∀ x ∈ l, size x ≤ n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l h =>
    obtain ⟨n,t⟩ := h
    refine ⟨n + size a,?_⟩
    intro x v
    rcases List.mem_cons.mp v with rfl|u
    · omega
    have := t x u
    omega

theorem boundedBag (size : A → Nat) (l : Bag A) : ∃ n, ∀ x, member x l → size x ≤ n := by
  obtain ⟨s,rfl⟩ := listRep l
  obtain ⟨n,h⟩ := boundedList size s
  refine ⟨n,?_⟩
  rintro x ⟨t,e,v⟩
  exact h x ((bagEq.mp e).mem_iff.mp v)

theorem large (x y : Nat) : x ≤ pair x y ∧ y ≤ pair x y := by
  unfold SimultaneousRetractions.pair
  by_cases k : 0 < x+y
  · have a := Nat.mul_le_mul_left (x+y) (show 1 ≤ x+y from k)
    rw [Nat.mul_one] at a
    omega
  omega

theorem hasRanked (size : A → Nat) (c : Counts A) : Nonempty (Ranked A size) := by
  obtain ⟨index,inj⟩ := counted (bags c) naturals
  let f (u : Bag A × Nat) :=
    pair (index u) (pair u.2 (Classical.choose (boundedBag size u.1))) + 1
  have o : Function.Injective f := fun x y h => inj (parts (Nat.succ.inj h)).1
  let z := makeSlot f o
  refine ⟨z,?_⟩
  intro n
  let u := (z.arg n,z.result n)
  have a : move f u = n := z.eta n
  by_cases v : shiftedPair f u
  · have h : f u = n := (show move f u = f u from if_pos v).symm.trans a
    have l := (large (index u) (pair u.2 (Classical.choose (boundedBag size u.1)))).2
    have k := large u.2 (Classical.choose (boundedBag size u.1))
    unfold f at h
    left
    constructor
    · change u.2 < n
      omega
    intro x r
    have e := Classical.choose_spec (boundedBag size u.1) x r
    omega
  right
  exact ⟨congrArg Prod.fst (unmoved v),(show move f u = u.2 from if_neg v).symm.trans a⟩

theorem bottom {size : A → Nat} (z : Ranked A size) :
    z.s.arg 0 = 0 ∧ z.s.result 0 = 0 :=
  (z.smaller 0).resolve_left (fun h => Nat.not_lt_zero _ h.1)

end F17.TraceRelabeling
