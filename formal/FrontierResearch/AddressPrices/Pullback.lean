import FrontierResearch.AddressPrices.Support

/-! Pull back a reading along a surjection on prices. A supply
need not lift to a prescribed cost. A residual does lift exactly. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

open TraceRelabeling (Hom)
variable (f : Hom R S)

def pull (f : Hom R S) (v : Value A S) : Value A R := fun q r => v q (f.act r)

theorem takePrice (v : Value A S) {l r} (h : supply (pull f v) l r) :
    supply v l (f.act r) := by
  have p : TraceRelabeling.Sends id f (pull f v) v := fun _ _ => id
  have a := TraceRelabeling.suppliesOne p h
  obtain ⟨t,rfl⟩ := listRep l
  rwa [TraceRelabeling.imageList,List.map_id] at a

def covers (f : Hom R S) := ∀ s, ∃ r, f.act r = s

theorem liftPrice (k : covers f) (v : Value A S) {l s} (h : supply v l s) :
    ∃ r, supply (pull f v) l r ∧ f.act r = s := by
  obtain ⟨u,rfl⟩ := listRep l
  induction u generalizing s with
  | nil =>
    exact ⟨0,rfl,f.empty.trans (show s = 0 from h).symm⟩
  | cons a u ih =>
    obtain ⟨i,j,b,c,rfl⟩ := (show gather v (a::u) s from h)
    obtain ⟨r,rfl⟩ := k i
    obtain ⟨t,d,rfl⟩ := ih c
    exact ⟨r+t,show gather _ _ _ from ⟨r,t,b,d,rfl⟩,f.sum _ _⟩

theorem liftImp (k : covers f) (v : Value A S) (l : Bag A) (p : Pred S) :
    (fun r => imp (supply v l) p (f.act r)) =
      imp (supply (pull f v) l) (fun r => p (f.act r)) := by
  funext r
  apply propext
  constructor
  · intro h i a
    change p (f.act (r+i))
    rw [f.sum]
    exact h _ (takePrice f v a)
  intro h i a
  obtain ⟨j,t,rfl⟩ := liftPrice f k v a
  rw [← f.sum]
  exact h _ t

def liftView (k : covers f) (a : Reading w S) : Reading w R where
  tag := pull f a.tag
  obs := pull f a.obs
  termEq l p := by unfold pull;rw [a.termEq];exact liftImp f k _ _ _
  typeEq l p := by unfold pull;rw [a.typeEq];exact liftImp f k _ _ _

def sumCost : List R → R
  | [] => 0
  | x::l => x + sumCost l

theorem sumPerm {l r : List R} (h : List.Perm l r) : sumCost l = sumCost r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [sumCost,sumCost,ih]
  | swap =>
    rename_i x y l
    rw [sumCost,sumCost,sumCost,sumCost,← assoc,← assoc,comm y x]
  | trans _ _ h k => exact h.trans k

def foldCost (l : Bag R) : R := Quotient.liftOn l sumCost (fun _ _ p => sumPerm p)
def reduce (R : Type) [Cost R] : Hom (Bag R) R where
  act := foldCost
  empty := rfl
  sum x y := by
    obtain ⟨l,rfl⟩ := listRep x
    obtain ⟨r,rfl⟩ := listRep y
    change sumCost (l++r) = sumCost l + sumCost r
    induction l with
    | nil => simp [sumCost]
    | cons a l ih => rw [List.cons_append,sumCost,sumCost,ih,assoc]

theorem onto (R : Type) [Cost R] : covers (reduce R) := fun r => ⟨single r,addZero _⟩

end F17.AddressPrices
