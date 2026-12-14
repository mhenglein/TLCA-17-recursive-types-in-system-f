import FrontierResearch.TraceSubsets.Reject

/-! At address k the payload omits q k. A hidden argument
may belong to any one such deletion or to a trial which the
first map is not testing. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}
variable {B S R : Nat → Prop} {x g : SetD} {Y U : Test}

def slice (q : SeqD) (B : Nat → Prop) (k : Nat) : SetD :=
  fun z => ∃ i, B i ∧ i ≠ k ∧ z = q i

noncomputable def choice (q : SeqD) (B S : Nat → Prop) : Test where
  holds x := (∃ k, sub x (slice q B k)) ∨ ∃ i, ¬ S i ∧ sub x (probe i)
  empty := .inl ⟨0,fun _ b => False.elim b⟩
  smaller e h := by
    rcases h with ⟨k,a⟩|⟨i,b,a⟩
    · exact .inl ⟨k,fun z c => a _ (e z c)⟩
    exact .inr ⟨i,b,fun z c => a _ (e z c)⟩

def room (m : Test → Prop) := ∀ X : Test, (∃ i, X.holds (probe i)) → m X

theorem accepted (u : room m) (a : ∃ i, ¬ S i) (q B) :
    (menu m).permits M (choice q B S) := by
  obtain ⟨i,b⟩ := a
  exact .inr ⟨rfl,u _ ⟨i,.inr ⟨i,b,fun _ e => e⟩⟩⟩

noncomputable def map1 (f : Node → Node) (q : SeqD) (S : Nat → Prop) : SetD := fun z => ∃ i, S i ∧ (z = point i ∨ z = extraPoint f q i)
noncomputable def map2 (q : SeqD) (R : Nat → Prop) : SetD :=
  fun z => ∃ i, R i ∧ z = reply q i
noncomputable def parts (q : SeqD) (B : Nat → Prop) : SetD :=
  fun z => ∃ k i, B i ∧ i ≠ k ∧ z = give k (q i)

def clear (q : SeqD) (B : Nat → Prop) := ∀ j, B j → ∀ i, q j ≠ guarded i

theorem firstOK (aa : avoidsLater f q) (c : clear q B) (U S) :
    (arr (choice q B S) U).holds (map1 f q S) := by
  intro x h
  apply U.smaller _ U.empty
  rintro z ⟨l,⟨i,u,b⟩,a⟩
  have r : x (guarded i) ∨ x (watch f q i) := by
    rcases b with b|b
    · rw [(codeEq forest.tm b).1,fitsOne] at a;exact .inl a
    rw [(codeEq forest.tm b).1,fitsOne] at a;exact .inr a
  rcases h with ⟨k,e⟩|⟨j,d,e⟩
  · rcases r with r|r
    · obtain ⟨j,v,_,w⟩ := e _ r
      exact c j v i w.symm
    obtain ⟨j,v,_,w⟩ := e _ r
    exact c j v i (aa i j w.symm)
  have l : i = j := by
    rcases r with r|r
    · exact congrArg Prod.fst (show guarded i = guarded j from e _ r)
    exact watchGuard (e _ r)
  exact d (l ▸ u)

theorem partsOK (m S) :
    (payload (menu m) (choice q B S)).holds (parts q B) := by
  intro L X a x _
  by_cases h : ∃ i, L (i+2)
  · obtain ⟨k,h⟩ := h
    left;refine ⟨k,?_⟩
    rintro z ⟨b,⟨d,⟨l,i,w,u,g⟩,r⟩,_⟩
    obtain ⟨v,e⟩ := codeEq forest.ty g
    rw [v,fitsOne] at r
    have j := incompatible a h r
    exact ⟨i,w,j.symm ▸ u,(codeEq forest.tm e).2⟩
  apply (choice q B S).smaller _ (choice _ _ _).empty
  rintro z ⟨b,⟨d,⟨l,i,_,_,g⟩,r⟩,_⟩
  rw [(codeEq forest.ty g).1,fitsOne] at r
  exact h ⟨l,r⟩

theorem supplied {p : Nat} (a : ∀ j, j < p → B j) : fits (parts q B) (requests q p) :=
  requested.mpr fun k _ j d r => ⟨k,j,a j d,r,rfl⟩

theorem answers {z} (h : call (map2 q R) x z) :
    ∃ i, R i ∧ z = leaf i ∧ ∀ j, j ≤ i → x (q j) := by
  obtain ⟨k,⟨i,u,b⟩,a⟩ := h
  obtain ⟨c,r⟩ := codeEq forest.tm b
  rw [c,sees] at a
  exact ⟨i,u,r,fun j l => a _ (Nat.lt_succ_of_le l)⟩

theorem atGate (a : g (gate f q i)) (b : S i)
    (c : ∀ j, j+1 = i → R j) (d : ∀ j, j < i → B j) :
    out g M (map1 f q S) (map2 q R) (parts q B) (leaf i) := by
  refine ⟨_,⟨_,⟨_,⟨single 1,a,(fitsOne _ _).mpr rfl⟩,(fitsAt _ _).mpr (List.forall_mem_cons.mpr
    ⟨⟨i,b,.inl rfl⟩,List.forall_mem_cons.mpr ⟨⟨i,b,.inr rfl⟩,by simp⟩⟩)⟩,?_⟩,
    supplied d⟩
  cases i
  · exact fitsEmpty _
  exact (fitsOne _ _).mpr ⟨_,c _ rfl,rfl⟩

end F17.TraceSubsets
