import FrontierResearch.KeyChanges.Recolor

/-! Doubling preserves the free test even under open
assignments. The opaque variables keep their raw slots. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test interp rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open TraceRelabeling (Ranked rebuild build ty tm children size map flat flatAdd flatOne
  flatNil image imageAdd imageOne imageNil)
open MarkerChanges (fold unfoldAt countL countT hit mass massSum massOne massZero
  countApp countGen dummy gate root)
open ChildChoices (copy rename)
variable {i : Nat}

open FiniteSpecialisation.Relative (T)
open ChargedTests (price freeRates)


theorem noMass {A : Type} (f : A → Nat) (l : Bag A) (h : mass f l = 0) :
    ∀ q, member q l → f q = 0 := by
  intro q u
  obtain ⟨k,rfl,p⟩ := u
  induction k with
  | nil => contradiction
  | cons x k j =>
    rw [← consB,massSum,massOne] at h
    rcases List.mem_cons.mp p with rfl|m
    · omega
    exact j m (by omega)

theorem zeroAt (t) (a : ∀ n, i ≠ 2*n) (h : count i x = 0) : count i (copy t x) = 0 := by
  unfold copy
  induction t generalizing x with
  | var => exact h
  | arr a b p q =>
    have e := countApp i (forest.tm.arg x) (forest.tm.result x)
    rw [forest.tm.eta,h] at e
    rw [rename,countApp,q (by omega),Nat.add_zero]
    apply imageZero
    exact fun _ v => p (noMass (count i) (forest.tm.arg x) (by omega) _ v)
  | all b g =>
    have e := countGen i (forest.ty.arg x) (forest.ty.result x)
    rw [forest.ty.eta,h] at e
    rw [rename,countGen,g (by omega),Nat.add_zero]
    exact imageZero _ (fun q _ => by rw [hit,if_neg (a q)])

theorem clean (t x) : LocalCharges.clean t (copy t x) := by
  unfold copy
  induction t generalizing x with
  | var => trivial
  | arr a b p q =>
    rw [rename,LocalCharges.clean,forest.tm.left,forest.tm.right,ChildChoices.copies]
    exact ⟨(fitsMembers _ _).mpr (fun _ _ => p _),q _⟩
  | all b g =>
    rw [rename,LocalCharges.clean,forest.ty.left,forest.ty.right,LocalCharges.clear,
      ChildChoices.copies]
    exact ⟨(fitsMembers _ _).mpr (fun _ _ => by omega),g _⟩

theorem sameSupply {f : Node → Node} {P : Value Node Int} (l : Bag Node)
    (c : ∀ x i, P (f x) i ↔ P x i) (i) : supply P (image f l) i ↔ supply P l i := by
  obtain ⟨u,rfl⟩ := listRep l
  induction u generalizing i with
  | nil => rfl
  | cons a l j =>
    rw [← consB,imageAdd,imageOne]
    simp only [addSupply,oneSupply,c,j]

theorem keep (t x σ i) : interp free t σ (copy t x) i ↔ interp free t σ x i := by
  unfold copy
  induction t generalizing x σ i with
  | var => rfl
  | arr a b p q =>
    simp only [interp]
    rw [rename,forest.tm.left,forest.tm.right]
    exact forall_congr' fun j => imp_congr (sameSupply _ (fun x => p x σ) j) (q _ _ _)
  | all b g =>
    rw [rename]
    by_cases h : forest.ty.arg x = 0
    · rw [LocalCharges.atEmpty _ (by rw [forest.ty.left,h,imageNil]),
        LocalCharges.atEmpty _ h,forest.ty.right]
      exact forall_congr' (fun _ => g _ _ _)
    have w : image (fun n => 2*n) (forest.ty.arg x) ≠ 0 := by
      intro a
      have e := ChildChoices.twice (g:=fun n : Nat => 2*n) (h:=fun n : Nat => n/2)
        (fun n => by change 2*n/2 = n;omega) (forest.ty.arg x)
      rw [a,imageNil] at e
      exact h e.symm
    rw [LocalCharges.atFree (by rwa [forest.ty.left]),LocalCharges.atFree h,forest.ty.right]
    exact g _ _ _

structure Pivot (t : Ty) (e d : Tm) (v : Node) : Prop where
  traceAt : trace forest e d (dummy 5) v
  price : rigid forest t (copy t v)
  old : count 1 (copy t v) = 0
  new : count 3 (copy t v) = 0

theorem pivot (a : Embeds 0 (T t) t e d) : ∃ v, Pivot t e d v := by
  obtain ⟨v,r⟩ := ExactResources.existsTrace forest a (dummy 5)
  have g := TraceRelabeling.maps solid r
  rw [sameDummy] at g
  have p := ChargedTests.forces a g (MarkerChanges.dummyPrice _ _)
  exact ⟨_,g,fun i => (keep _ _ _ _).trans (p i),
    zeroAt _ (fun n => by omega) (noColor (by decide) v),
    zeroAt _ (fun n => by omega) (noColor (by decide) v)⟩

end F17.KeyChanges
