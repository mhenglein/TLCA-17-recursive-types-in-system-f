import FrontierResearch.TraceRelabeling.Fold

/-! The term and type spines have separate indices. Primitive
names may be identified independently of every type demand. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open ExactResources (Counts counted bags naturals makeSlot move unmoved shiftedPair)
open SimultaneousRetractions (pair parts)
open MarkedObservations (member)


abbrev Node := Nat × Nat × Nat
def size (q : Node) := q.2.2
noncomputable def tm : Ranked Node size :=
  Classical.choice (hasRanked size (counted naturals (counted naturals naturals)))
noncomputable def ty : Ranked Nat id :=
  Classical.choice (hasRanked id naturals)

noncomputable def tmSlot : Slot Node Node where
  code l p := (p.1,p.2.1,tm.s.code l p.2.2)
  arg p := tm.s.arg p.2.2
  result p := (p.1,p.2.1,tm.s.result p.2.2)
  left _ _ := tm.s.left _ _
  right _ _ := Prod.ext rfl (Prod.ext rfl (tm.s.right _ _))
  eta _ := Prod.ext rfl (Prod.ext rfl (tm.s.eta _))

noncomputable def tySlot : Slot Nat Node where
  code l p := (p.1,ty.s.code l p.2.1,p.2.2)
  arg p := ty.s.arg p.2.1
  result p := (p.1,ty.s.result p.2.1,p.2.2)
  left _ _ := ty.s.left _ _
  right _ _ := Prod.ext rfl (Prod.ext (ty.s.right _ _) rfl)
  eta _ := Prod.ext rfl (Prod.ext (ty.s.eta _) rfl)

noncomputable abbrev forest : Web := ⟨Node,Nat,tmSlot,tySlot⟩
def leaf (h : Nat) : Node := (h,0,0)

noncomputable abbrev heads : MarkedObservations.Heads where
  w := forest
  name := Prod.fst
  stamp := 0
  onto i := ⟨leaf i,rfl⟩
  arr _ := rfl
  gen _ := rfl

variable (h : Nat → Nat) (g : Nat → Bag Nat)

noncomputable def names (n : Nat) := rebuild ty (fun a _ => g a) n
noncomputable def children (q : Node) (n : Nat) : Bag Node :=
  single (h q.1,names g q.2.1,n)
noncomputable def replace (q : Node) : Node :=
  (h q.1,names g q.2.1,rebuild tm (children h g) q.2.2)

noncomputable def map : Link forest forest where
  term := replace h g
  label := g
  arrow l q := by
    change (_,_,rebuild tm (children h g) (tm.s.code l q.2.2)) =
      (_,_,tm.s.code (image (replace h g) l) (rebuild tm (children h g) q.2.2))
    rw [buildCode]
    rfl
  poly l q := by
    change (_,names g (ty.s.code l q.2.1),_) =
      (_,ty.s.code (flat g l) (names g q.2.1),_)
    unfold names
    rw [buildCode]
    rfl

theorem replaceLeaf (i) : (map h g).term (leaf i) = leaf (h i) := by
  change (h i,rebuild ty (fun a _ => g a) 0,rebuild tm (children h g) 0) = _
  rw [base,base]
  rfl

end F17.TraceRelabeling
