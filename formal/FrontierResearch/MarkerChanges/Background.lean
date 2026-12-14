import FrontierResearch.MarkerChanges.Switch

/-! Independent of the policy, the unchanged rows ask for
the entire diagonal. They use no markers. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

open ExactResources (weight weightOne weightZero weightSum)
open scoped ChargedTests
open ChargedTests (rigid price Rates Plan standard amount bill freeRates market test)
variable {s t : Ty} {e d : Tm} {u' v' : Node} {k l : Bag Node}

variable {start : Bag Node}

open ExactResources (fits fitsOne fitsEmpty fitsAt sumZero sumOne)
open ChargedTests (transfers other equalBill)
open ChildChoices (sumFits)

open SuccessorStep (Policy Test SetD SetL Assign sub J call atType base codeEq trial
  allT arr layer layerJ handler payload needs trim trimmed)
open FiniteSpecialisation.Relative (T a)
open ChildChoices (copy up low plain plainLow noMark typeCopy applyCopy pull outside
  stamp point pushSet rename)
variable {m : Policy} {U X : Test} {σ : Assign} {x y : SetD}

open TraceRelabeling (priceAt priceAsk priceSkip imp choice)
open EmptyPath (emptyChoice)
open SuccessorStep (interp closed program)


def plus {A : Type} (x : A → Prop) (v : A) := fun z => x z ∨ z = v

def env (m : Policy) (U : Test) : Policy where
  permits A X := m.permits (low A) X ∧ ((A 1 ∨ A 3) → low A = nothing _ ∧
    (outside U X ∨ (¬ A 1 ∧ X = U)))
  all X := ⟨m.all X,fun h => False.elim (h.elim id id)⟩

theorem independent (m U t σ x) :
    (interp (env m U) t σ).holds (up t x) ↔ (interp m t σ).holds x := by
  induction t generalizing σ x with
  | var i =>
    have h : up (.var i) x = x := by
      funext z;simp [up,pushSet,copy,rename]
    rw [h,interp,interp]
  | arr a b i j =>
    rw [interp,interp]
    constructor
    · intro h u g
      have v := h _ ((i σ _).mpr g)
      rw [applyCopy,pull] at v
      exact (j σ _).mp v
    intro h y g
    rw [applyCopy,j]
    have v : sub (up a (fun z => y (copy a z))) y := by
      rintro _ ⟨z,p,rfl⟩
      exact p
    exact h _ ((i _ _).mp ((interp _ _ _).smaller v g))
  | all a i =>
    rw [interp,interp]
    constructor
    · intro h L X g
      have a : (env m U).permits (plain L) X :=
        ⟨by rwa [plainLow],by rintro (⟨i,_,h⟩|⟨i,_,h⟩) <;> omega⟩
      have w := h _ _ a
      rw [typeCopy,plainLow] at w
      exact (i _ _).mp w
    intro h L X g
    rw [typeCopy,i]
    exact h _ _ g.1


noncomputable def answer (z : Node) := leaf (stamp z+1)
noncomputable def row (t : Ty) (z : Node) := require forest 0
  (ask forest (point t z z) (skip forest (skip forest (answer z))))
noncomputable def background (t : Ty) : SetD := fun x => ∃ z, x = root (row t z) (answer z)
noncomputable def query (t : Ty) (i : Nat) : SetD := plus (background t) (dummy i)
noncomputable def handlerSet (t : Ty) (i : Nat) : SetD :=
  plus (fun x => ∃ z, x = row t z) (gate i)

def miss : Test where
  holds Y := Y (leaf 0) → ¬ ∀ z, Y (answer z)
  empty := fun h => False.elim h
  smaller e h p q := h (e _ p) (fun x => e _ (q x))

theorem returns {L g} :
    call (atType (query t i) L) g z ↔
      (∃ w, z = answer w ∧ g (row t w)) ∨ z = leaf 0 ∧ g (gate i) := by
  constructor
  · rintro ⟨k,⟨l,(⟨w,h⟩|h),_⟩,v⟩
    · obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
      exact .inl ⟨w,u,(fitsOne _ _).mp v⟩
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact .inr ⟨u,(fitsOne _ _).mp v⟩
  rintro (⟨w,rfl,v⟩|⟨rfl,v⟩)
  · exact ⟨_,⟨0,.inl ⟨w,rfl⟩,fitsEmpty _⟩,(fitsOne _ _).mpr v⟩
  exact ⟨_,⟨0,.inr rfl,fitsEmpty _⟩,(fitsOne _ _).mpr v⟩

theorem output {L g r p} :
    SuccessorStep.out (handlerSet t i) L g r p z →
      (∃ w, z = answer w ∧ g (point t w w)) ∨ z = leaf 0 ∧ L i := by
  rintro ⟨b,⟨c,⟨d,⟨k,(⟨w,h⟩|h),e⟩,v⟩,_⟩,_⟩
  · obtain ⟨rfl,h1⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact .inl ⟨w,(codeEq forest.tm (codeEq forest.tm h1).2).2,(fitsOne _ _).mp v⟩
  obtain ⟨rfl,h1⟩ := codeEq forest.ty h
  exact .inr ⟨(codeEq forest.tm (codeEq forest.tm (codeEq forest.tm h1).2).2).2,
    (fitsOne _ _).mp e⟩


theorem leafDistinct (w) : answer w ≠ leaf 0 := by
  intro h
  have : stamp w + 1 = 0 := congrArg Prod.fst h
  omega

theorem rejects (m t) :
    ¬ (J (env m (J m t)) (T t)).holds (query t 1) := by
  let a := env m (J m t)
  rw [layerJ]
  intro h
  have c : (handler a (J a t) miss).holds (handlerSet t 1) := by
    intro L X q g hj r _ p _ u v
    have mark : L 1 := by
      rcases output u with ⟨w,b,_⟩|⟨_,b⟩
      · exact False.elim (leafDistinct w b.symm)
      exact b
    have o : outside (J m t) X :=
      (q.2 (.inl mark)).2.resolve_right (fun z => z.1 mark)
    obtain ⟨S,n,b⟩ := o
    apply n
    apply (independent m (J m t) t base _).mp
    apply (J _ _).smaller _ (hj _ b)
    rintro z ⟨i,w,rfl⟩
    rcases output (v i) with ⟨y,e,l⟩|⟨e,_⟩
    · have same : i = y := ChildChoices.inject (Nat.succ.inj (congrArg Prod.fst e))
      subst y
      exact ⟨_,l,(fitsOne _ _).mpr w⟩
    exact False.elim (leafDistinct i e)
  exact h _ _ (a.all miss) _ c (returns.mpr (.inr ⟨rfl,.inr rfl⟩))
    (fun i => returns.mpr (.inl ⟨i,rfl,.inl ⟨i,rfl⟩⟩))

theorem accepts (m t) :
    (J (env m (J m t)) (T t)).holds (query t 3) := by
  let a := env m (J m t)
  rw [layerJ]
  intro L Y _ g h
  have j : (arr (J m t) (J a t)).holds (ChildChoices.first t ChildChoices.diag) := by
    intro S r
    rw [ChildChoices.imageAt]
    apply (independent m (J m t) t base _).mpr
    apply (J m t).smaller _ r
    rintro _ ⟨i,d,e⟩
    cases e;exact d
  have l : low (SuccessorStep.one 3) = nothing _ := by
    funext i;apply propext
    change 2*i = 3 ↔ False
    exact iff_false_intro (by omega)
  have q : a.permits (SuccessorStep.one 3) (J m t) :=
    ⟨by rw [l];exact m.all _,fun _ => ⟨l,.inr ⟨by change (1:Nat) ≠ 3;decide,rfl⟩⟩⟩
  apply Y.smaller _ (h _ _ q _ j _ (arr _ _).empty _ (payload _ _).empty)
  intro z u
  rcases returns.mp u with ⟨i,rfl,w⟩|⟨rfl,w⟩
  · exact ⟨0,⟨0,⟨_,⟨0,w,fitsEmpty _⟩,
      (fitsOne _ _).mpr ⟨i,i,rfl,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩
  exact ⟨0,⟨0,⟨0,⟨_,w,(fitsOne _ _).mpr rfl⟩,fitsEmpty _⟩,fitsEmpty _⟩,fitsEmpty _⟩

end F17.MarkerChanges
