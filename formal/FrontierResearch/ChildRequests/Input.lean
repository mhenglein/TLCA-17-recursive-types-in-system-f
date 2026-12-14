import FrontierResearch.ChildRequests.Handler

/-! Two H tokens with the same children except for the division of requests. For a split, the traced output for the first input cannot also take the second. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm

def point (R : Type) [Cost R] (x : A) : Value A R := fun b r => x = b ∧ r = 0

theorem project (J : Slot A B) (x : Value A R) (l z b r) :
    ap J (point R (J.code l z)) x b r ↔ z = b ∧ supply x l r := by
  constructor
  · rintro ⟨j,_,c,⟨e,rfl⟩,h,rfl⟩
    have k := congrArg J.arg e
    have o := congrArg J.result e
    simp only [Slot.left,Slot.right] at o k
    rw [zeroAdd,k]
    exact ⟨o,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨_,0,r,⟨rfl,rfl⟩,h,zeroAdd _⟩

def row (W : Web) (z : W.D) (b : Bag W.D) :=
  require W 0 (W.tm.code b (skip W (skip W z)))

def input (W : Web) (z : W.D) (b : Bag W.D) := require W 0 (ask W (row W z b) z)

theorem unique {z : W.D} {b c} (h : input W z b = input W z c) : b = c := by
  let get (t) := W.tm.arg (W.ty.result t)
  have o := congrArg get h
  simp only [get,input,ask,require,Slot.left,Slot.right] at o
  have w := congrArg get (ExactResources.singleEq o)
  simpa only [get,row,require,Slot.left,Slot.right] using w

structure Trial (W : Web) (s : Mode) where
  letter : Letter W s
  child : W.D
  reply : W.D

variable {s : Mode}

def Trial.key (t : Trial W s) := marks W (slot W s) t.letter t.child
def Trial.first (t : Trial W s) (k : Nat) := input W t.reply (copies t.key.main k)
def Trial.second (t : Trial W s) (k : Nat) := input W t.reply (change t.key k)

theorem Trial.diff (t : Trial W s) (k) : t.second k ≠ t.first k :=
  fun e => different (separate _ _ _ _) _ (unique e)

theorem against {a b e d} (h : Embeds 0 a b e d) (t : Trial W s) (k) {q}
    (v : trace W e d (t.first k) q) : ¬table W e q (single (t.second k)) := by
  intro z
  exact t.diff k (ExactResources.singleEq ((ExactResources.costOnly h v _).mp z))

theorem necessary {a b e d} (h : Embeds 0 a b e d) (t : Trial W s) (k) :
    ∃ q, trace W e d (t.first k) q ∧ ¬table W e q (single (t.second k)) := by
  obtain ⟨q,v⟩ := ExactResources.existsTrace W h (t.first k)
  exact ⟨q,v,against h t k v⟩

end F17.ChildRequests
