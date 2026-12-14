import FrontierResearch.AddressPrices.Forest

/-! Both the price of the old observation and the proposed
address have finite support in the two primitive assignments. -/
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

def agree {B : Type} (n : Nat) (u v : Nat → B) := ∀ i, i < n → u i = v i

theorem sub {n l : Nat} {u v : Nat → B} (h : agree n u v) (a : l ≤ n) : agree l u v :=
  fun i o => h i (by omega)

def stableAt (q : Node) (n : Nat) :=
  ∀ {R : Type} [Cost R] {g v g' v' : Value Nat R},
    agree n g g' → agree n v v' → read g v q = read g' v' q

def fixedAt (h j n : Nat) :=
  ∀ {R : Type} [Cost R] {g v g' v' : Value Nat R},
    agree n g g' → agree n v v' → typeAt g (v h) j = typeAt g' (v' h) j

theorem typeBound (h j : Nat) : ∃ n, fixedAt h j n := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases u : ty.s.result j < j
    · obtain ⟨l,t⟩ := ih _ u
      obtain ⟨n,b⟩ := TraceRelabeling.boundedBag id (ty.s.arg j)
      refine ⟨l+n+1,?_⟩
      intro R _ g v g' v' x y
      rw [typeRead,typeRead g',t (sub x (by omega)) (sub y (by omega))]
      have a := sameSupply (ty.s.arg j) (x := g) (y := g') (fun q d =>
        x q (by have : q ≤ n := b _ d;omega))
      rw [a]
    refine ⟨h+1,?_⟩
    intro R _ g v g' v' _ y
    rw [typeAt,dif_neg u,typeAt,dif_neg u,y _ (by omega)]

theorem common (l : List Node) (h : ∀ q ∈ l, ∃ n, stableAt q n) :
    ∃ n, ∀ q ∈ l, stableAt q n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,t⟩ := h a List.mem_cons_self
    obtain ⟨m,g⟩ := ih (fun _ u => h _ (List.mem_cons_of_mem _ u))
    refine ⟨n+m,?_⟩
    intro q u R _ r v r' v' x y
    rcases List.mem_cons.mp u with rfl|f
    · exact t (sub x (by omega)) (sub y (by omega))
    exact g q f (sub x (by omega)) (sub y (by omega))

theorem treeBound (n h j : Nat) : ∃ l, stableAt (h,j,n) l := by
  induction n using Nat.strongRecOn generalizing h j with
  | ind n ih =>
    rcases tm.smaller n with ⟨u,k⟩|⟨_,b⟩
    · obtain ⟨r,t⟩ := ih _ u h j
      obtain ⟨l,e⟩ := listRep (tm.s.arg n)
      have d (q : Node) (w : q ∈ l) : ∃ s, stableAt q s :=
        ih (size q) (k q ⟨l,e,w⟩) q.1 q.2.1
      obtain ⟨s,g⟩ := common l d
      refine ⟨r+s,?_⟩
      intro R _ f v f' v' x y
      have a : supply (read f v) (tm.s.arg n) = supply (read f' v') (tm.s.arg n) := by
        apply sameSupply
        rintro p ⟨m,z,b⟩
        exact g p ((bagEq.mp (z.trans e.symm)).mem_iff.mp b)
          (sub x (by omega)) (sub y (by omega))
      have c : tree f v (tm.s.result n) h j = tree f' v' (tm.s.result n) h j :=
        t (sub x (by omega)) (sub y (by omega))
      change tree f v n h j = tree f' v' n h j
      rw [treeRead,treeRead f',a,c]
    obtain ⟨l,o⟩ := typeBound h j
    refine ⟨l,?_⟩
    intro R _ g v g' v' x y
    change tree g v n h j = tree g' v' n h j
    rw [tree,dif_neg (by omega),tree,dif_neg (by omega)]
    exact o x y

theorem bounded (p : Node) : ∃ n, stableAt p n := treeBound p.2.2 p.1 p.2.1

end F17.AddressPrices
