import FrontierResearch.ChildRequests.Input

/-! One invocation can use arguments computed from earlier invocations. The marked input is allowed any fixed cost, which survives all surrounding binders. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm

def tagAt (a : A) (c : R) : Value A R := fun b u => b = a ∧ u = c

omit [Cost R] in
theorem raised (a : A) (c : R) : liftV B (tagAt a c) = tagAt a (c,0) := by
  funext z u
  rcases u with ⟨u,v⟩
  simp only [tagAt,liftV,Prod.mk.injEq,and_assoc]

theorem top (J : Slot A B) (x : Value A R) (z c) :
    ap J (tagAt (J.code 0 z) c) x = tagAt z c := by
  funext b r
  apply propext
  constructor
  · rintro ⟨l,_,u,⟨e,rfl⟩,v,rfl⟩
    have j := congrArg J.arg e
    have o := congrArg J.result e
    simp only [Slot.left,Slot.right] at j o
    rw [j,zeroSupply] at v
    exact ⟨o,v ▸ addZero _⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨_,_,0,⟨rfl,rfl⟩,rfl,addZero _⟩

theorem look (W : Web) (x : Value W.L R) (v : Value W.D R) (c z b t r) :
    ap W.tm (ap W.ty (tagAt (input W z b) c) x) v t r ↔
      t = z ∧ ∃ j, v (row W z b) j ∧ c + j = r := by
  rw [input,require,top]
  constructor
  · rintro ⟨l,_,u,⟨e,rfl⟩,h,rfl⟩
    have j := congrArg W.tm.arg e
    have o := congrArg W.tm.result e
    simp only [ask,Slot.left,Slot.right] at j o
    rw [j,oneSupply] at h
    exact ⟨o,_,h,rfl⟩
  rintro ⟨rfl,_,h,rfl⟩
  exact ⟨_,_,_,⟨rfl,rfl⟩,(oneSupply _ _ _).mpr h,rfl⟩

variable {s : Mode}

structure Pair (W : Web) (t : Trial W s) (k i : Nat) (r : R) (ρ σ : Env W.D R) : Prop where
  left : ρ i = tagAt (t.first k) r
  right : σ i = tagAt (t.second k) r
  other : ∀ j, j ≠ i → Below (ρ j) (σ j)

variable {t : Trial W s} {k i : Nat} {r : R} {ρ σ : Env W.D R}

theorem Pair.under (h : Pair W t k i r ρ σ) :
    Pair W t k (i+1) (r,0) (push ρ) (push σ) := by
  constructor
  · change liftV W.D (ρ i) = _
    rw [h.left,raised]
  · change liftV W.D (σ i) = _
    rw [h.right,raised]
  rintro (_|j) u
  · exact fun _ _ => id
  exact up (h.other j (by omega))

omit [Cost R] in
theorem Pair.types (h : Pair W t k i r ρ σ) :
    Pair W t k i (r,0) (shift W.L ρ) (shift W.L σ) := by
  constructor
  · change liftV W.L (ρ i) = _
    rw [h.left,raised]
  · change liftV W.L (σ i) = _
    rw [h.right,raised]
  exact fun j u => up (h.other j u)

theorem move (v : Pair W t k i r ρ σ) (ξ : Env W.L R)
    (a b u) (l : List (Parameter s)) (n : l.length < k)
    (h : Below (cap W (push ξ) (shift W.L ρ) s u l) (cap W (push ξ) (shift W.L σ) s u l)) :
    Below (val W (call s i a b u l) ξ ρ) (val W (call s i a b u l) ξ σ) := by
  intro z w
  simp only [call,val,v.left,v.right,Trial.first,Trial.second,look]
  rintro ⟨e,j,g,rfl⟩
  simp only [row,atHandler] at g
  have p := limit W (push ξ) (shift W.L ρ) u l t.letter t.child
  refine ⟨e,j,?_,rfl⟩
  rw [row,atHandler]
  exact h _ _ (p _ _ _ g n).2

end F17.ChildRequests
