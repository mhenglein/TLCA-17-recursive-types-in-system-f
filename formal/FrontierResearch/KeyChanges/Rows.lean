import FrontierResearch.KeyChanges.Data

/-! One rigid token supplies the sole marker needed for
the disjunction. No row has to be reserved. -/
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



theorem together (t m B) :
    (J (mid m) (T t)).holds (inputs t B) ↔ ∃ i, (J m t).holds (B i) := by
  rw [layerJ]
  let missing : Test := {
    holds := fun Y => Y (leaf 0) → ¬ ∀ i v, B i v → Y (answer (index i v))
    empty := fun h => False.elim h
    smaller := fun e h p q => h (e _ p) (fun i v a => e _ (q i v a)) }
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have f : (handler (mid m) (J (mid m) t) missing).holds (gates t B) := by
      intro L X a j hj r _ p _ u v
      have l : L 5 := by
        rcases delivered u with ⟨_,_,e,_⟩|⟨_,e⟩
        · exact False.elim (leafDistinct _ e.symm)
        exact e
      obtain ⟨i,rfl⟩ := a.2 l
      refine n ⟨i,?_⟩
      apply (independent m 5 offers t base _ (fun _ => by omega)).mp
      apply (J _ _).smaller _ (hj (room i) (fun _ k => k))
      rintro z ⟨q,b,rfl⟩
      rcases delivered (v i q b) with ⟨k,y,e,g⟩|⟨e,_⟩
      · have same : index i q = index k y := ChildChoices.inject (Nat.succ.inj (congrArg Prod.fst e))
        obtain ⟨rfl,rfl⟩ := keyEq same
        exact ⟨_,g,(fitsOne _ _).mpr rfl⟩
      exact False.elim (leafDistinct _ e)
    exact h _ _ ((mid m).all missing) _ f (returnedAll.mpr (.inr ⟨rfl,.inr rfl⟩))
      (fun i v p => returnedAll.mpr (.inl (returned.mpr ⟨i,v,p,rfl,.inl ⟨i,v,p,rfl⟩⟩)))
  rintro ⟨i,q⟩ L Y _ g h
  have j : (arr (below (room i)) (J (mid m) t)).holds (first t (matrix B)) := by
    intro S r
    rw [imageAt]
    apply (independent m 5 offers t base _ (fun _ => by omega)).mpr
    apply (J m t).smaller _ q
    rintro w ⟨u,v,k,b,rfl⟩
    have e : k = i := r _ v
    rwa [← e]
  have a : (mid m).permits (SuccessorStep.one 5) (below (room i)) :=
    granted m (K:=offers) ⟨i,rfl⟩ (fun _ => by omega)
  apply Y.smaller _ (h _ _ a _ j _ (arr _ _).empty _ (payload _ _).empty)
  intro z u
  rcases returnedAll.mp u with e|⟨rfl,w⟩
  · obtain ⟨k,v,c,rfl,w⟩ := returned.mp e
    exact ⟨0,⟨0,⟨_,⟨0,w,fitsEmpty _⟩,
      (fitsOne _ _).mpr ⟨_,v,⟨k,c,rfl⟩,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩
  exact ⟨0,⟨0,⟨0,⟨_,w,(fitsOne _ _).mpr rfl⟩,fitsEmpty _⟩,fitsEmpty _⟩,fitsEmpty _⟩

noncomputable def pack (t e f v B) := plus (thin e f (rows t B)) v

theorem packed (a : Embeds 0 (T t) t e d) (g : Select e d f) (p : Pivot t e d v) (m B) :
    (J (mid m) t).holds (pack t e f v B) ↔ ∃ i, (J m t).holds (B i) := by
  rw [← together]
  constructor
  · intro h
    apply (J _ _).smaller _ (SuccessorStep.program a.decode (mid m) _ h)
    rintro z (c|rfl)
    · exact TraceSubsets.monotone (fun _ q => Or.inl q) _ _ (TraceSubsets.recover g _ _ c)
    obtain ⟨k,r,l⟩ := p.traceAt.2
    exact (TraceSubsets.called _ _ _).mpr ⟨_,r,MarkerChanges.consFits.mpr ⟨.inr rfl,
      ExactResources.suppliesZero (fun _ v => .inl (.inl v)) l⟩⟩
  intro h
  apply (J _ _).smaller _ (SuccessorStep.program a.code (mid m) _ h)
  rintro z (c|rfl)
  · exact TraceSubsets.monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.inside g _ _ c)
  exact (TraceSubsets.called _ _ _).mpr ⟨_,p.traceAt.1,(fitsOne _ _).mpr (.inr rfl)⟩

end F17.KeyChanges
