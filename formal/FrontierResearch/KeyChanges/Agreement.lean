import FrontierResearch.KeyChanges.Controls

/-! At a key-insensitive offer the one-sided entries suffice
for exact answers at *both* endpoints in the same context. -/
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

open ProperArguments (allBad minimal)
variable {g : Node → Node}

def treatsAlike (R : Test) :=
  ∀ S, R.holds (plus S (key 1)) ↔ R.holds (plus S (key 3))

theorem replace (h : treatsAlike R) (b : sound U R v (key 1) K) :
    sound U R v (key 3) K := by
  intro S a
  by_cases p : S (key 3)
  · have q : R.holds (plus S (key 3)) :=
      R.smaller (by rintro _ (c|rfl);exact c;exact p) a
    apply U.smaller _ (b _ ((h S).mpr q))
    rintro _ (⟨d,_⟩|⟨d,g,o⟩)
    · exact .inl ⟨d,.inr rfl⟩
    exact .inr ⟨d,g,.inl o⟩
  apply U.smaller _ (b _ a)
  rintro _ (⟨_,e⟩|d)
  · exact False.elim (p e)
  exact .inr d

noncomputable def stage (t e f v K z) := plus (thin e f (bg t v K)) z

theorem readBack (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (c : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r)
    (s : Select e d f) (m K) (h : treatsAlike R) :
    let U := J (outer m R) t
    let b := sound (J m t) R v (key 1) K
    (U.holds (stage t e f v K z) ↔ b) ∧ (U.holds (stage t e f v K z') ↔ b) := by
  let M := outer m R
  let X := thin e f (bg t v K)
  have i : (J M t).holds (plus X z) → sound (J m t) R v (key 1) K := by
    intro l
    apply checkOld
    apply (J M _).smaller _ (program a.decode M _ l)
    rintro y (d|rfl)
    · exact monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.recover s _ _ d)
    exact (called _ _ _).mpr ⟨_,c.decode,consFits.mpr ⟨.inr rfl,
      ExactResources.suppliesZero (fun _ v => .inl (.inl v)) c.auxiliary⟩⟩
  have j : sound (J m t) R v (key 1) K → (J M t).holds (plus X z') := by
    intro l
    apply (J M t).smaller _ (program a.code M _ (checkNew (replace h l)))
    rintro y (d|rfl)
    · exact monotone (fun _ r => Or.inl r) _ _ (TraceSubsets.inside s _ _ d)
    exact (called _ _ _).mpr ⟨_,c.encode,(fitsOne _ _).mpr (.inr rfl)⟩
  have u : (J M t).holds (plus X z') → (J M t).holds (plus X z) := by
    intro l
    apply Classical.byContradiction
    intro n
    obtain ⟨Y,Q,b,r⟩ := route (m:=M) (σ:=base) (X:=X) c.atKey (by
      simp only [Diff,if_true];exact ⟨n,l⟩)
    obtain ⟨L,i,j⟩ := allowed b (fun _ e => False.elim (nonempty c.atKey e.symm))
    have g := memberOf (forced o a p c) (nonempty c.atKey) i j
    subst Q
    exact r.2 ((h _).mp r.1)
  exact ⟨⟨i,fun b => u (j b)⟩,⟨fun l => i (u l),j⟩⟩

def totalTest : Test where
  holds _ := True
  empty := trivial
  smaller _ _ := trivial

theorem fullRange (U : Test) (v K) : sound U totalTest v (key 1) K ↔ U.holds (plus K v) := by
  constructor
  · intro h
    apply U.smaller _ (h (fun _ => True) trivial)
    rintro z g
    by_cases a : z = v
    · exact .inl ⟨a,trivial⟩
    exact .inr ⟨a,g.resolve_right a,trivial⟩
  intro h S _
  apply U.smaller _ h
  rintro z (⟨d,_⟩|⟨_,p,_⟩)
  · exact .inr d
  exact .inl p

theorem readAll (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (c : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r)
    (g₁ : Select e d g) (s : Select e d f) (m B) :
    let U := J (outer (mid m) totalTest) t
    let K := thin e f (rows t B)
    let b := ∃ i, (J m t).holds (B i)
    (U.holds (stage t e g v K z) ↔ b) ∧ (U.holds (stage t e g v K z') ↔ b) := by
  have l := readBack o a p c g₁ (mid m) (thin e f (rows t B)) (R:=totalTest) (fun _ => Iff.rfl)
  have r := (fullRange (J (mid m) t) v (thin e f (rows t B))).trans (packed a s p m B)
  exact ⟨l.1.trans r,l.2.trans r⟩

end F17.KeyChanges
