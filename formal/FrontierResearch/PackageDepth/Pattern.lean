import FrontierResearch.PackageDepth.Iterate

/-! Both the initial construction and every successor use the same test at four consecutive labels. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {m k : Nat} {i j : Pt A} {U B X Y : Tab A} {L : Labels} {z : Node}

structure Pattern (A : Frame) where
  I : Type
  tag : Nat
  good : I → Prop
  hit : ∃ b, good b
  region : (I → Prop) → V A
  atPoint : I → A.W
  localAt : ∀ C b z, region C (atPoint b) z ↔ C b
  higher : ∀ {C i z}, region C i z → ∃ b, C b ∧ A.le (atPoint b) i
  closed : ∀ {i}, A.le i A.root → i = A.root
  allLater : ∀ {i}, i ≠ A.root → ∀ z, region (fun _ => True) i z
  persists : ∀ C, live A.le (region C)
  initial : ∀ C z, ¬region C A.root z
  outer : ∀ m, A.permits m A.root (label (tag+3)) (region (fun _ => True))
  forced : ∀ {m L X}, A.permits m A.root L X → fits L (single (tag+3)) →
    X = region (fun _ => True)
  test : ∀ m b, A.permits m A.root (label (tag+2)) (region (fun c => c = b))
  singleOnly : ∀ {m L X}, A.permits m A.root L X → fits L (single (tag+2)) →
    ∃ b, X = region (fun c => c = b)
  extra : ∀ k, k < 3 → ∀ {m i}, i ≠ A.root →
    A.permits m i (label (tag+k)) (constT _ False)
  supply : ∀ k, k ≤ 1 → A.permits (4+k) A.root (label (tag+k)) (region good)
  base : ∀ k, k ≤ 1 → ∀ {m L X}, A.permits m A.root L X → fits L (single (tag+k)) →
    ∃ C, X = region C ∧ ((∀ b, C b → good b) → (∃ b, C b) → m = 4+k)

theorem seen (k) (h : allows A m L X) (v : fits L (single k)) : options A m k X := by
  rw [fitsOne] at v
  rcases h with ⟨rfl,_⟩|⟨j,rfl,t⟩
  · exact False.elim v
  exact (show k = j from v).symm ▸ t

def pattern (A : Frame) : Pattern (step A) where
  I := Side
  tag := A.fresh
  good := chosen
  hit := ⟨some true,by simp [chosen]⟩
  region := select A
  atPoint b := some (b,A.root)
  localAt _ _ _ := Iff.rfl
  higher := by
    rintro C (_|⟨b,i⟩) z w
    · exact False.elim w
    exact ⟨b,w,rfl,A.first i⟩
  closed := by rintro (_|⟨b,i⟩) e; rfl; cases e
  allLater := by rintro (_|⟨b,i⟩) h _; exact False.elim (h rfl); trivial
  persists := selectOK A
  initial _ _ := id
  outer m := oldAt m (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
  forced := by
    intro m L X v f
    have u := A.large
    rcases seen (A.fresh+3) (A := A) (m := m) v f with
      (⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨_,h⟩|⟨k,_⟩)|⟨k,_⟩
    all_goals first | exact h | (unfold slot at k;omega) | (unfold changeAt at k;omega) | omega
  test m b := oldAt m (.inr (.inr (.inl ⟨rfl,b,rfl⟩)))
  singleOnly := by
    intro m L X v f
    have u := A.large
    rcases seen (A.fresh+2) (A := A) (m := m) v f with
      (⟨k,_⟩|⟨k,_⟩|⟨_,h⟩|⟨k,_⟩|⟨k,_⟩)|⟨k,_⟩
    all_goals first | exact h | (unfold slot at k;omega) | (unfold changeAt at k;omega) | omega
  extra := by
    rintro k _ m (_|⟨b,i⟩) h
    · exact False.elim (h rfl)
    exact ⟨fun _ _ _ _ => id,A.later (A.extra _ _ (by omega) False) (A.first i)⟩
  supply := by
    intro k h
    exact .inr ⟨A.fresh+k,rfl,.inr ⟨by unfold changeAt;omega,rfl⟩⟩
  base := by
    intro k h m L X v f
    have u := A.large
    rcases seen (A.fresh+k) (A := A) (m := m) v f with
      (⟨g,_⟩|⟨_,rfl|rfl⟩|⟨g,_⟩|⟨g,_⟩|⟨g,_⟩)|⟨b,rfl⟩
    · omega
    · exact ⟨nilR,rfl,fun _ ⟨_,w⟩ => False.elim w⟩
    · exact ⟨both,rfl,fun a _ => False.elim (a none trivial rfl)⟩
    · omega
    · omega
    · omega
    exact ⟨chosen,rfl,by unfold changeAt at b;omega⟩

end F17.PackageDepth
