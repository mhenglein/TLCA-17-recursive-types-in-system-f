import FrontierResearch.FamilyPrices.Exceptions

/-! A table for any map over H. Each occurrence of the variable pays a specified contribution to the cost. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode endAt Jty Hom)
open FiniteSpecialisation.Relative (T)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
namespace Fold

abbrev Event (W : Web) := W.D → W.D → Bag W.D → Prop

inductive Many (W : Web) (P : Event W) : Bag W.D → Bag W.D → Bag W.D → Prop where
  | nil : Many W P 0 0 0
  | cons {a b r i j k} : P a b r → Many W P i j k →
      Many W P (single a + i) (single b + j) (r+k)

inductive D (W : Web) (P : Event W) : Event W where
  | move {i j k} (z) : Many W P i j k → D W P (W.tm.code j z) (W.tm.code i z) k

inductive C (W : Web) (P : Event W) : Event W where
  | move {a b k} (l) : P a b k → C W P (W.tm.code l a) (W.tm.code l b) k

inductive B (W : Web) (P : Event W) : Event W where
  | move {a b k} (l) : P a b k → B W P (W.ty.code l a) (W.ty.code l b) k

def H (W : Web) (P : Event W) := B W (D W (B W (D W (C W P))))

def dom (s u : Ty) (f : Nat → Tm) (i : Nat) :=
  lam s (lam u (app (var 1) (app (f (i+2)) (var 0))))
def cod (s u : Ty) (f : Nat → Tm) (i : Nat) :=
  lam s (lam u (app (f (i+2)) (app (var 1) (var 0))))
def poly (s : Ty) (f : Nat → Tm) (i : Nat) :=
  lam s (gen (app (f (i+1)) (inst (var 0) (.var 0))))

def fires (W : Web) (P : Event W) (u : Hom (Bag W.D) R) (F : Value W.D R) :=
  ∀ a b k, P a b k → F (ask W a b) (u.act k)

def carries (W : Web) (P Q : Event W) (f : Nat → Tm) :=
  ∀ (R : Type) [Cost R] (u : Hom (Bag W.D) R) (ξ : Env W.L R) (ρ : Env W.D R) i,
    fires W P u (ρ i) → fires W Q u (val W (f i) ξ ρ)

def up {X : Type} [Cost X] (Y : Type) (u : Hom X R) : Hom X (R × Bag Y) where
  act x := (u.act x,0)
  empty := Prod.ext u.empty rfl
  sum a b := Prod.ext (u.sum a b) (addZero _).symm

variable {P Q : Event W} {f : Nat → Tm} {u : Hom (Bag W.D) R}
    {F : Value W.D R}

theorem carryVar (W : Web) (P : Event W) : carries W P P var :=
  fun _ _ _ _ _ _ h => h

theorem higher (v : fires W P u F) (Y : Type) :
    fires W P (up Y u) (liftV Y F) := fun _ _ _ h => ⟨v _ _ _ h,rfl⟩

theorem mapped {i j k : Bag W.D} (h : Many W P i j k)
    {G : Value W.D ((R × Bag W.D) × Bag W.D)}
    (v : fires W P (up W.D (up W.D u)) G) :
    supply (ap W.tm G (fresh W.D (R × Bag W.D))) j ((u.act k,0),i) := by
  induction h with
  | nil =>
    rw [u.empty]
    rfl
  | @cons a b r i j k x y ih =>
    rw [addSupply,u.sum]
    refine ⟨((u.act r,0),single a),((u.act k,0),i),?_,ih,
      Prod.ext (Prod.ext rfl (addZero _)) rfl⟩
    rw [oneSupply]
    exact makes (p := a) (i := ((u.act r,0),0)) (j := (0,single a))
      (v _ _ _ x) rfl (Prod.ext (addZero _) (zeroAdd _))

theorem carryD (h : carries W P Q f) (s l) : carries W P (D W Q) (dom s l f) := by
  intro R _ u ξ ρ i v a b k e
  cases e with
  | @move x y k z g =>
    rw [dom,val,ask,unroll,val,unroll,val,val,val,val]
    have m := h _ (up W.D (up W.D u)) (shift W.D (shift W.D ξ)) (push (push ρ))
      (i+2) (higher (higher v _) _)
    exact ⟨y,((0,single (W.tm.code y z)),0),((u.act k,0),x),⟨rfl,rfl⟩,mapped g m,
      Prod.ext (Prod.ext (zeroAdd _) (addZero _)) (zeroAdd _)⟩

end Fold

end F17.FamilyPrices
