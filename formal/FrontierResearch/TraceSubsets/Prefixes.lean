import FrontierResearch.TraceSubsets.Maps

/-! Obtain finite prefixes of answers directly from handler
typing. Then each individual argument of the second map needs
only such a prefix, with no uniform bound on all arguments. -/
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

def below (n : Nat) : Nat → Prop := fun i => i < n
def all : Nat → Prop := fun _ => True
noncomputable def enough (f : Node → Node) (q : SeqD) (g : SetD) (i) := ∀ j, j ≤ i → g (gate f q j)
noncomputable def initial (f : Node → Node) (q : SeqD) (g : SetD) (n : Nat) : SetD :=
  fun z => ∃ i, i < n ∧ enough f q g i ∧ z = leaf i

theorem finiteOK (aa : avoidsLater f q) (u : room m) (h : (handler (menu m) U Y).holds g)
    (c : ∀ j, j+1 < n → ∀ i, q j ≠ guarded i) :
    Y.holds (initial f q g n) := by
  induction n with
  | zero =>
    apply Y.smaller _ Y.empty
    rintro z ⟨i,b,_⟩;exact Nat.not_lt_zero _ b
  | succ n ih =>
    have a : clear q (below n) := fun j d => c j (Nat.succ_lt_succ d)
    have b := ih (fun j e => c j (by omega))
    let R := fun i => i < n ∧ enough f q g i
    have r : (arr (choice q (below n) (below (n+1))) Y).holds (map2 q R) := by
      intro x _
      apply Y.smaller _ b
      intro z t
      obtain ⟨i,⟨l,d⟩,e,_⟩ := answers t
      exact ⟨i,l,d,e⟩
    have k := accepted (S:=below (n+1)) u ⟨n+1,Nat.lt_irrefl _⟩ q (below n)
    apply Y.smaller _ (h _ _ k _ (firstOK aa a _ _) _ r _ (partsOK _ _))
    rintro z ⟨i,l,d,rfl⟩
    exact atGate (d _ (Nat.le_refl _)) l
      (fun j e => ⟨by omega,fun k v => d k (by omega)⟩) (fun j e => by unfold below;omega)

theorem missesOne (b : Function.Injective q) (c : clear q all)
    (h : (choice q all S).holds x) : ∃ i, ¬ x (q i) := by
  rcases h with ⟨i,g⟩|⟨i,_,g⟩
  · refine ⟨i,fun e => ?_⟩
    obtain ⟨j,_,d,a⟩ := g _ e
    exact d (b a.symm)
  exact ⟨0,fun e => c _ trivial i (g _ e)⟩

theorem infiniteOK (aa : avoidsLater f q) (u : room m) (b : Function.Injective q) (c : clear q all)
    (a : (menu m).permits M (choice q all S)) (U) :
    (layer (menu m) U).holds (entries f q S) := by
  intro L Y _ g h
  have r : (arr (choice q all S) Y).holds (map2 q (enough f q g)) := by
    intro x t
    obtain ⟨k,l⟩ := missesOne b c t
    apply Y.smaller _ (finiteOK (n:=k) (q:=q) aa u h (fun j _ => c j trivial))
    intro z y
    obtain ⟨i,d,e,s⟩ := answers y
    exact ⟨i,Nat.lt_of_not_le (fun w => l (s k w)),d,e⟩
  apply Y.smaller _ (h _ _ a _ (firstOK aa c _ _) _ r _ (partsOK _ _))
  intro z l
  obtain ⟨i,t,rfl,d⟩ := entryOut.mp l
  exact atGate (d _ (Nat.le_refl _)) t
    (fun j e k v => d k (by omega)) (fun _ _ => trivial)

theorem upTo (aa : avoidsLater f q) (u : room m) (c : ∀ j, j+1 < n → ∀ i, q j ≠ guarded i) (U) :
    (layer (menu m) U).holds (entries f q (below n)) := by
  intro L Y _ g h
  apply Y.smaller _ (finiteOK aa u h c)
  intro z l
  obtain ⟨i,t,rfl,d⟩ := entryOut.mp l
  exact ⟨i,t,d,rfl⟩

end F17.TraceSubsets
