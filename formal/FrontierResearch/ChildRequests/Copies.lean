import FrontierResearch.FamilyPrices.Result

/-! Detecting a homogeneous multiset and separating one occurrence from two. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

def copies (a : A) : Nat → Bag A
  | 0 => 0
  | n+1 => single a + copies a n

theorem asList (a : A) (n : Nat) : copies a n = bag (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,ih,List.replicate_succ,ExactResources.consB]

theorem plus (a : A) (m n) : copies a m + copies a n = copies a (m+n) := by
  induction m with
  | zero => simp [copies]
  | succ m h => rw [Nat.succ_add,copies,copies,assoc,h]

theorem number {a : A} {m n} (e : copies a m = copies a n) : m = n := by
  rw [asList,asList] at e
  simpa using (ExactResources.bagEq.mp e).length_eq

theorem summand {a : A} {l b : Bag A} {k} (e : l+b = copies a k) :
    ∃ i j, l = copies a i ∧ b = copies a j ∧ k = i+j := by
  obtain ⟨t,rfl⟩ := listRep l
  obtain ⟨s,rfl⟩ := listRep b
  have all (v) (h : v ∈ t++s) : v = a := by
    have j := ExactResources.bagEq.mp (show bag (t++s) = bag (List.replicate k a)
      from e.trans (asList a k))
    exact (List.mem_replicate.mp (j.mem_iff.mp h)).2
  have sub (x : List A) (p : ∀ y ∈ x, y ∈ t++s) : bag x = copies a x.length := by
    induction x with
    | nil => rfl
    | cons y x ih =>
      have v := all y (p y List.mem_cons_self)
      subst y
      rw [List.length_cons,copies,← ExactResources.consB,ih fun z g => p z (List.mem_cons_of_mem _ g)]
  have u := sub t fun _ h => List.mem_append_left _ h
  have v := sub s fun _ h => List.mem_append_right _ h
  rw [u,v,plus] at e
  exact ⟨_,_,u,v,(number e).symm⟩

theorem one {a b : A} {m} (e : single a = copies b m) : a = b ∧ m = 1 := by
  have u : bag [a] = bag (List.replicate m b) := e.trans (asList _ _)
  have k : m = 1 := by simpa using (ExactResources.bagEq.mp u).length_eq.symm
  subst m
  simp only [copies,addZero] at e
  exact ⟨ExactResources.singleEq e,rfl⟩

theorem vanish {a : A} {n} (h : (0 : Bag A) = copies a n) : n = 0 :=
  (number (m := 0) h).symm

structure Marks (A : Type) where
  main : A
  little : A
  big : A

def change (g : Marks A) (k) :=
  copies g.main (k-2) + (single g.little + single g.big)

theorem join (g : Marks A) {m} (u : 2 ≤ m) (n) :
    change g m + copies g.main n = change g (m+n) := by
  unfold change
  rw [assoc,comm (single _ + single _),← assoc,plus,
      show m-2+n = m+n-2 by omega]

theorem different {g : Marks A} (u : g.little ≠ g.main) (k) :
    change g k ≠ copies g.main k := by
  intro h
  obtain ⟨_,_,_,o,_⟩ := summand h
  obtain ⟨_,_,j,_,_⟩ := summand o
  exact u (one j).1

end F17.ChildRequests
