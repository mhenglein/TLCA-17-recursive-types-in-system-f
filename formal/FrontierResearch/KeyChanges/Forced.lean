import FrontierResearch.KeyChanges.Source

/-! Vary prices just at the gate. An unchanged charged
terminal would contradict the two one-sided entries. -/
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
open ChargedTests (price freeRates market)

open LocalCharges (tag menu)
open TraceRelabeling (priceAt priceAsk priceSkip imp choice)
open MarkerChanges (leafCount)
open ExactResources.Cost (addZero)
open BinderPrices (inner)
variable {u' v' : Node}

open LocalCharges (localBill forwards backwards)
open MarkerChanges (Place)


noncomputable def inside (t v x) :=
  ask forest (ask forest x (copy t v)) (skip forest (skip forest (leaf 0)))
noncomputable def plainSource (t v x) := root (cell t x v (leaf 0) (single 1)) (leaf 0)

theorem location (o : t.ok 0) (v x) :
    Place (inner t) 0 (inside t v x) true (T t)
      (plainSource t v x) (source t v x) [true,false] := by
  rw [(BinderPrices.reset o).1,BinderPrices.body,(BinderPrices.reset o).2]
  unfold plainSource source root cell ask require
  rw [← addZero (single (forest.ty.code _ _)),← addZero (single (forest.ty.code (single 3) _))]
  apply Place.poly
  apply Place.left
  rw [← addZero (single 1),← addZero (single 3)]
  exact .here

theorem openAt (o : t.ok 0) (v x) : LocalCharges.clean (T t) (plainSource t v x) := by
  rw [(BinderPrices.reset o).1,BinderPrices.body,(BinderPrices.reset o).2]
  unfold plainSource root cell require ask skip inner
  rw [LocalCharges.clean,forest.ty.left,forest.ty.right,LocalCharges.clean,forest.tm.left,
    forest.tm.right,fitsOne,LocalCharges.clean,forest.ty.left,forest.ty.right,
    LocalCharges.clean,forest.tm.left,forest.tm.right,fitsOne,LocalCharges.clean,
    forest.tm.left,forest.tm.right,fitsOne,LocalCharges.clean,forest.tm.left,forest.tm.right,
    LocalCharges.clean,forest.tm.left,forest.tm.right]
  exact ⟨fitsEmpty _,⟨(fitsOne _ _).mpr (by decide : (1:Nat) ≠ 3),⟨trivial,clean _ _⟩,
    fitsEmpty _,fitsEmpty _,trivial⟩,trivial⟩

theorem charged (o : t.ok 0) (v x h) : localBill (inner t) (inside t v x) h = h x := by
  unfold localBill inner inside ask skip
  rw [BinderPrices.occurrences,forest.tm.left,forest.tm.right,weightOne,
    BinderPrices.occurrences,forest.tm.left,forest.tm.right,weightZero,
    BinderPrices.occurrences,forest.tm.left,forest.tm.right,weightZero,
    BinderPrices.occurrences,BinderPrices.occurrences,forest.tm.left,forest.tm.right,
    BinderPrices.independent forest o,weightOne]
  change (0 : Int) - 0 - 0 - (0 - h x) = _
  omega

theorem priceKey (o : t.ok 0) (g : Pivot t e d v) (x h i) :
    test (menu h) (T t) (source t v x) i ↔ i = -h x := by
  have a := location o v x
  have n := openAt o v x
  have f (j) : test free (T t) (plainSource t v x) j ↔ j = 0 :=
    (MarkerChanges.preserved (LocalCharges.visible a) _ _).trans (inputPrice g.price x j)
  constructor
  · intro l
    have p := (f _).mp (forwards a n (fun _ => rfl) _ l)
    rw [charged o] at p;omega
  rintro rfl
  have p := backwards a n h 0 ((f 0).mpr rfl)
  rwa [charged o,Int.zero_add] at p

theorem forced {z' : Node} (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Pivot t e d v)
    (c : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r) :
    fits (fun n => n = 3) w := by
  let h := unit (key 3)
  have j : test (menu h) (T t) (new t v) (-1) :=
    (priceKey o g (key 3) h _).mpr (by simp [h,unit])
  have l : ¬ test (menu h) (T t) (old t v) (-1) := by
    rw [old,priceKey o g]
    simp [h,unit,(apart (by decide) keyChange).symm]
  apply Classical.byContradiction;intro n
  apply needsOffer a c _ j l
  rintro L P (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) i u
  · exact False.elim (ChargedTests.noEmpty _ (nonempty c.atKey) _ u)
  · exact fun _ => Iff.rfl
  exact False.elim (n ((LocalCharges.useOffer _ _ _).mp u).1)

end F17.KeyChanges
