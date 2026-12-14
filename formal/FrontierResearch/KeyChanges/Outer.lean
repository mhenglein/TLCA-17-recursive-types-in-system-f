import FrontierResearch.KeyChanges.Choice

/-! The background can be as small as the prescribed set
with its special token removed, or fixed for all sets. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open SuccessorStep (SetD SetL Test Assign Policy J base arr allT sub call atType needs interp)
open MarkerChanges (Diff plus contra result choiceAt)
variable {m : Policy} {U R : Test} {σ : Assign} {X Y : SetD}

open MarkerChanges (root answer dummy gate leafDistinct)
open FiniteSpecialisation.Relative (T)
open ChildChoices (copy up low plain plainLow typeCopy applyCopy pull point below)
open ProperArguments (room Rows several offers keyEq)
open TraceSubsets (Select thin)
variable {f : Node → Node} {i : Nat} {B : Rows}

open SuccessorStep (layerJ handler payload codeEq)
open ProperArguments (matrix)
open ChildChoices (first imageAt)
open ExactResources (nothing)


open LocalCharges (tag)
variable {P : SetD} {G : SetD → Prop}

variable {K : SetD}

noncomputable def aux (t : Ty) (i : Node) := cell t (tag i) i (answer i) 0
noncomputable def bg (t : Ty) (v : Node) (K : SetD) : SetD :=
  fun z => ∃ i, i ≠ v ∧ K i ∧ z = root (aux t i) (answer i)

noncomputable def requests (t : Ty) (v : Node) (K : SetD) (x : Node) :=
  plus (fun z => ∃ i, i ≠ v ∧ K i ∧ z = aux t i) (cell t x v (leaf 0) (single 3))

theorem returns {L g} :
    call (atType (plus (bg t v K) (source t v x)) L) g z ↔
      (∃ i, i ≠ v ∧ K i ∧ z = answer i ∧ g (aux t i)) ∨
      z = leaf 0 ∧ g (cell t x v (leaf 0) (single 3)) := by
  constructor
  · rintro ⟨k,⟨l,(⟨i,n,w,h⟩|h),_⟩,a⟩
    · obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
      exact .inl ⟨i,n,w,u,(fitsOne _ _).mp a⟩
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact .inr ⟨u,(fitsOne _ _).mp a⟩
  rintro (⟨i,n,w,rfl,a⟩|⟨rfl,a⟩)
  · exact ⟨_,⟨0,.inl ⟨i,n,w,rfl⟩,fitsEmpty _⟩,(fitsOne _ _).mpr a⟩
  exact ⟨_,⟨0,.inr rfl,fitsEmpty _⟩,(fitsOne _ _).mpr a⟩

theorem output {L g r p} :
    SuccessorStep.out (requests t v K x) L g r p z →
      (∃ i, z = answer i ∧ g (point t (tag i) i)) ∨
      z = leaf 0 ∧ L 3 ∧ g (point t x v) := by
  rintro ⟨b,⟨c,⟨d,⟨k,(⟨i,_,_,h⟩|h),e⟩,a⟩,_⟩,_⟩
  · obtain ⟨rfl,h₁⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact .inl ⟨i,(codeEq forest.tm (codeEq forest.tm h₁).2).2,(fitsOne _ _).mp a⟩
  obtain ⟨rfl,h₁⟩ := codeEq forest.ty h
  obtain ⟨rfl,h₂⟩ := codeEq forest.tm h₁
  exact .inr ⟨(codeEq forest.tm (codeEq forest.tm h₂).2).2,
    (fitsOne _ _).mp e,(fitsOne _ _).mp a⟩

theorem present (h : Valid U v P G) : P v := by
  apply Classical.byContradiction
  exact fun n => h.bad (h.missing _ (fun _ k => k) n)

noncomputable def image (v x : Node) (K S : SetD) : SetD :=
  fun z => z = v ∧ S x ∨ z ≠ v ∧ K z ∧ S (tag z)

def sound (U O : Test) (v x : Node) (K : SetD) :=
  ∀ S, O.holds S → U.holds (image v x K S)

theorem checkOld (o : (J (outer m R) (T t)).holds (plus (bg t v K) (source t v x))) :
    sound (J m t) R v x K := by
  intro S a₁
  apply Classical.byContradiction
  intro bad
  let a := outer m R
  let missing : Test := {
    holds := fun Y => Y (leaf 0) → ¬ ∀ i, i ≠ v → K i → Y (answer i)
    empty := fun h => False.elim h
    smaller := fun e h p q => h (e _ p) (fun i n w => e _ (q i n w)) }
  rw [layerJ] at o
  have c : (handler a (J a t) missing).holds (requests t v K x) := by
    intro L X u j hj r _ p _ q b
    have l : L 3 ∧ j (point t x v) := by
      rcases output q with ⟨i,e,_⟩|⟨_,w⟩
      · exact False.elim (leafDistinct _ e.symm)
      exact w
    have eq := u.2 l.1
    subst X
    apply bad
    apply (independent m 3 (fun X => X = R) t base _ (fun _ => by omega)).mp
    apply (J _ _).smaller _ (hj _ a₁)
    rintro _ ⟨i,⟨rfl,a₂⟩|⟨e,w,a₂⟩,rfl⟩
    · exact ⟨_,l.2,(fitsOne _ _).mpr a₂⟩
    rcases output (b i e w) with ⟨y,f,k⟩|⟨f,_⟩
    · have same : i = y := ChildChoices.inject (Nat.succ.inj (congrArg Prod.fst f))
      subst y
      exact ⟨_,k,(fitsOne _ _).mpr a₂⟩
    exact False.elim (leafDistinct i f)
  exact o _ _ (a.all missing) _ c (returns.mpr (.inr ⟨rfl,.inr rfl⟩))
    (fun i n w => returns.mpr (.inl ⟨i,n,w,rfl,.inl ⟨i,n,w,rfl⟩⟩))


noncomputable def sending (v x : Node) (K : SetD) : ChildChoices.Matrix :=
  fun i z => z = v ∧ i = x ∨ z ≠ v ∧ K z ∧ i = tag z

theorem checkNew (h : sound (J m t) R v x K) :
    (J (outer m R) (T t)).holds (plus (bg t v K) (source t v x)) := by
  let a := outer m R
  rw [layerJ]
  intro L Y _ g h₁
  have j : (arr R (J a t)).holds (first t (sending v x K)) := by
    intro S r
    rw [imageAt]
    apply (independent m 3 (fun X => X = R) t base _ (fun _ => by omega)).mpr
    apply (J m t).smaller _ (h _ r)
    rintro z ⟨_,p,⟨e,rfl⟩|⟨e,u,rfl⟩⟩
    · exact .inl ⟨e,p⟩
    exact .inr ⟨e,u,p⟩
  have q : a.permits (SuccessorStep.one 3) R :=
    granted m (K:=fun X => X = R) rfl (fun _ => by omega)
  apply Y.smaller _ (h₁ _ _ q _ j _ (arr _ _).empty _ (payload _ _).empty)
  intro z u
  rcases returns.mp u with ⟨i,n,s,rfl,w⟩|⟨rfl,w⟩
  · exact ⟨0,⟨0,⟨_,⟨0,w,fitsEmpty _⟩,
      (fitsOne _ _).mpr ⟨_,i,.inr ⟨n,s,rfl⟩,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩
  exact ⟨0,⟨0,⟨_,⟨_,w,(fitsOne _ _).mpr rfl⟩,
    (fitsOne _ _).mpr ⟨_,v,.inl ⟨rfl,rfl⟩,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩

theorem rejects (h : Valid (J m t) v P G) (s : sub P K) :
    ¬ (J (outer m (offer v P G h.down)) (T t)).holds (plus (bg t v K) (old t v)) := by
  intro p
  apply h.bad
  apply (J _ _).smaller _ (checkOld p _ (firstAllowed h.down (present h)))
  intro z b
  by_cases e : z = v
  · exact .inl ⟨e,.inl rfl⟩
  exact .inr ⟨e,s _ b,.inr ⟨z,e,b,rfl⟩⟩

theorem accepts (h : Valid (J m t) v P G) (K) :
    (J (outer m (offer v P G h.down)) (T t)).holds (plus (bg t v K) (new t v)) := by
  apply checkNew
  intro S r
  apply (J m t).smaller _ (safe h r)
  rintro i (q|⟨e,_,a⟩)
  · exact .inl q
  exact .inr ⟨e,a⟩

end F17.KeyChanges
