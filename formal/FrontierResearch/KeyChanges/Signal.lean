import FrontierResearch.KeyChanges.Outer

/-! Transfer the old failure and new success. At the one fixed
terminal the offer must accept the old set and refuse the new. -/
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

open SuccessorStep (program)
open TraceSubsets (monotone called)
open MarkerChanges (consFits)
variable {u' v' z' : Node}

theorem signal (a : Embeds 0 s t e d) (g : Select e d f)
    (b : Delivery s t e d u u' x y v z v' k w r)
    (q : Diff true (J m s) X u u') :
    Diff true (J m t) (thin e f X) z v' := by
  simp only [Diff,if_true] at *
  constructor
  · intro h
    apply q.1
    apply (J m s).smaller _ (program a.decode m _ h)
    rintro w (c|rfl)
    · exact monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.recover g X _ c)
    exact (called _ _ _).mpr ⟨_,b.decode,consFits.mpr ⟨.inr rfl,
      ExactResources.suppliesZero (fun _ v => .inl (.inl v)) b.auxiliary⟩⟩
  apply (J m t).smaller _ (program a.code m _ q.2)
  rintro w (c|rfl)
  · exact monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.inside g X _ c)
  exact (called _ _ _).mpr ⟨_,b.encode,(fitsOne _ _).mpr (.inr rfl)⟩


abbrev Arrival (m : Policy) (O : Test) (t : Ty) (e : Tm) (g : Node → Node) (v z z' : Node)
    (w : Bag Nat) (r : List Bool) (K Y : SetD) :=
  Use (outer m O) (key 1) (key 3) w Y O true blank t z z' r (thin e g (bg t v K)) base

theorem terminal (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (c : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r)
    (g : Select e d f) (h : Valid (J m t) v P G) (s : sub P K) :
    ∃ Y, Arrival m (offer v P G h.down) t e f v z z' w r K Y ∧
      Diff false (offer v P G h.down) Y (key 1) (key 3) ∧ ¬ Y (key 3) ∧
      sub (bothKeys v (plus Y (key 1))) P ∧ ¬ G (bothKeys v (plus Y (key 1))) := by
  have u := signal (m:=outer m (offer v P G h.down)) (X:=bg t v K) a g c
    (by simp only [Diff,if_true];exact ⟨rejects h s,accepts h K⟩)
  obtain ⟨Y,R,b,l⟩ := route (m:=outer m (offer v P G h.down)) (σ:=base) c.atKey u
  obtain ⟨L,i,j⟩ := allowed b (fun _ e => False.elim (nonempty c.atKey e.symm))
  obtain rfl := memberOf (forced o a p c) (nonempty c.atKey) i j
  exact ⟨Y,b,l,decisive l⟩

end F17.KeyChanges
