import FrontierResearch.KeyChanges.Copy

/-! Keep the gate marker at 3 and change a label underneath
the key. Only the old raw name must disappear. -/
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


noncomputable def key (i : Nat) := forest.ty.code (single i) (leaf 0)
noncomputable def cell (t : Ty) (x y z : Node) (l : Bag Nat) :=
  require forest l (ask forest (ask forest x (copy t y)) (skip forest (skip forest z)))
noncomputable def source (t v x) := root (cell t x v (leaf 0) (single 3)) (leaf 0)
noncomputable abbrev old (t v) := source t v (key 1)
noncomputable abbrev new (t v) := source t v (key 3)

theorem keyChange : Change 1 3 false (key 1) (key 3) := by
  have h := Change.here (i:=1) (j:=3) 0 (leaf 0)
  rwa [addZero,addZero] at h

theorem position (o : t.ok 0) (v) :
    End (key 1) (key 3) (single 3) true blank (T t) (old t v) (new t v)
      [true,false,true,false,false] := by
  rw [(BinderPrices.reset o).1,BinderPrices.body,(BinderPrices.reset o).2]
  unfold old new source cell root ask require inner
  apply End.poly
  rw [← addZero (single (forest.ty.code _ _)),← addZero (single (forest.ty.code _ (forest.tm.code
    (single (forest.tm.code (single (key 3)) _)) _)))]
  apply End.left
  apply End.poly
  rw [← addZero (single (forest.tm.code _ _)),← addZero (single (forest.tm.code (single (key 3)) _))]
  apply End.left
  rw [← addZero (single (key 1)),← addZero (single (key 3))]
  apply End.left
  exact .here rfl (ExactResources.singleNe _)

theorem inputPrice (h : rigid forest t (copy t y)) (x) :
    rigid forest (T t) (source t y x) := by
  let m := market (freeRates forest)
  have fmt : source t y x = require forest 0 (ask forest
      (require forest (single 3) (ask forest (ask forest x (copy t y))
        (skip forest (skip forest (leaf 0))))) (leaf 0)) := rfl
  intro r
  rw [fmt]
  unfold ChargedTests.test T RAlg
  have w (X P : Value Node Int) :
      ChargedTests.interp (market (freeRates forest)) ((t.liftAt 0).liftAt 0)
        (front X (front P (ExactResources.empty Node Int))) =
        ChargedTests.test (market (freeRates forest)) t :=
    (ChargedTests.weak _ _ _ _ _).trans (ChargedTests.weak _ _ _ _ _)
  simp only [priceAt,priceAsk,priceSkip,w]
  rw [EmptyPath.emptyChoice]
  change (∀ P : Value Node Int, ∀ j, choice m (single 3)
    (fun X => imp (imp (X x) (ChargedTests.test m t (copy t y))) (P (leaf 0))) j →
    P (leaf 0) (r+j)) ↔ _
  have fixedAt (P : Value Node Int) (j) :
      choice m (single 3)
        (fun X => imp (imp (X x) (ChargedTests.test m t (copy t y))) (P (leaf 0))) j ↔
        P (leaf 0) j := by
    have cost : ∀ k, ChargedTests.test m t (copy t y) k ↔ k = 0 := h
    constructor
    · intro v
      have f := v _ _ (.inr ⟨rfl,rfl⟩) 0 ((ExactResources.oneSupply _ _ _).mpr rfl)
      simp only [Int.add_zero] at f
      simpa using f 0 (fun i (e : i = 0) => (cost _).mpr (by omega))
    rintro a L X (rfl|⟨rfl,rfl⟩) k u
    · exact False.elim ((ExactResources.oneSupply _ _ _).mp u)
    rw [ExactResources.oneSupply] at u
    have r : k = 0 := u
    intro l e
    have p := (cost _).mp (e 0 rfl)
    rwa [r,show l = 0 by omega,Int.add_zero,Int.add_zero]
  simp only [fixedAt]
  constructor
  · intro v;simpa using v (fun _ i => i = 0) 0 rfl
  rintro rfl P j p;simpa
theorem absent (h : count 1 (copy t v) = 0) : count 1 (new t v) = 0 := by
  unfold new source root cell key require ask skip
  rw [countGen,massZero,countApp,massOne,countGen,massOne,countApp,massOne,countApp,
    massOne,countGen,massOne,leafCount,h,countApp,massZero,countApp,massZero,leafCount]
  rfl

theorem feeAt (o : t.ok 0) (h : Node → Int) (x v) :
    fee h (T t) (source t v x) = cost h (front (single 3) (front 0 blank)) t (copy t v) - h x := by
  rw [(BinderPrices.reset o).1,BinderPrices.body,(BinderPrices.reset o).2]
  unfold fee inner source root cell ask skip require
  rw [poly,forest.ty.left,forest.ty.right,term,forest.tm.left,forest.tm.right,weightOne,
    poly,forest.ty.left,forest.ty.right,term,forest.tm.left,forest.tm.right,weightOne,
    term,forest.tm.left,forest.tm.right,weightZero,term,forest.tm.left,forest.tm.right,
    weightZero,term,forest.tm.left,forest.tm.right,weightOne]
  have x₀ : prices h (front (single 3) (front 0 blank)) 0 = h := by
    unfold prices;rw [if_neg (show front (single 3) (front 0 blank) 0 ≠ 0 from ExactResources.singleNe _)]
  have x₁ : prices h (front (single 3) (front 0 blank)) 1 = fun _ => 0 := by
    unfold prices;rw [if_pos (show front (single 3) (front 0 blank) 1 = 0 from rfl)]
  have x₂ : prices h (front 0 blank) 0 = fun _ => 0 := by
    unfold prices;rw [if_pos (show front 0 blank 0 = 0 from rfl)]
  have g (σ i z) : cost h σ (.var i) z = prices h σ i z := rfl
  unfold FiniteSpecialisation.Relative.a
  rw [g,g,g,x₀,x₁,x₂];omega

theorem challenge (o : t.ok 0) (h : Pivot t e d v) :
    Request (T t) (old t v) (new t v) (key 1) (key 3) := by
  have l := position o v
  refine ⟨inputPrice h.price _,inputPrice h.price _,rawMove keyChange l,absent h.old,
    ?_,?_,keyChange,fun _ => difference l _⟩
  · rw [old,feeAt o,unvisited (x:=key 1) (by
      rw [key,countGen,massOne,leafCount];decide) h.old,unit,if_pos rfl]
    decide
  rw [old,feeAt o,unvisited (x:=key 3) (by
    rw [key,countGen,massOne,leafCount];decide) h.new,unit,if_neg (apart (by decide) keyChange).symm]
  rfl

end F17.KeyChanges
