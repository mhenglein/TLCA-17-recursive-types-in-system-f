import FrontierResearch.NestedChoices.Demand

/-! A countable family of answers can be packed into one bit
string. The new record may depend on the fixed free predicates. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

def limited (h : Pair → Pair → Prop) :=
  ∃ c : Pair → Bits, ∀ p q, c p = c q → h p q

theorem bundle {I : Type} (u : Counts I) (f : Pair → I → Prop) :
    limited (fun p q => f p = f q) := by
  obtain ⟨g,k⟩ := u
  let c : Pair → Bits := fun p i => ∃ j, g j = i ∧ f p j
  refine ⟨c,fun p q e => ?_⟩
  funext a
  have r (z) : c z (g a) ↔ f z a := by
    refine ⟨?_,fun t => ⟨a,rfl,t⟩⟩
    rintro ⟨b,h,l⟩
    rwa [← k h]
  exact propext ((r p).symm.trans ((iff_of_eq (congrFun e _)).trans (r q)))

theorem both {f g} (u : limited f) (v : limited g) :
    limited (fun p q => f p q ∧ g p q) := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,k⟩ := v
  let c (p : Pair) (i : Nat × Nat) := if i.1 = 0 then a p i.2 else b p i.2
  obtain ⟨w,r⟩ := bundle (counted naturals naturals) c
  refine ⟨w, fun p q e => ⟨h _ _ ?_,k _ _ ?_⟩⟩
  · exact funext fun j => congrFun (r p q e) (0,j)
  exact funext fun j => congrFun (r p q e) (1,j)

theorem allCodes {I : Type} (u : Counts I) {h : I → Pair → Pair → Prop}
    (v : ∀ i, limited (h i)) : limited (fun p q => ∀ i, h i p q) := by
  let c (i) := Classical.choose (v i)
  obtain ⟨w,r⟩ := bundle (counted u naturals) (fun p i => c i.1 p i.2)
  exact ⟨w,fun p q e i => Classical.choose_spec (v i) p q
    (funext fun j => congrFun (r p q e) (i,j))⟩

theorem observed (f : Pair → Mark) : limited (fun p q => f p = f q) := by
  obtain ⟨w,r⟩ := bundle (counted worlds nodes) (fun p i => f p i.1 i.2)
  exact ⟨w,fun p q e => funext fun i => funext fun x => congrFun (r p q e) (i,x)⟩

def into (d : Bool) (U V : Mark) : Prop :=
  if d then fromHere none U V else fromHere none V U

def stable (f : Pair → Mark) := limited (fun p q => fromHere none (f p) (f (combine p q)))

theorem cannot {t z} (h : distinguishes t z)
    (a : stable (fun p => test (policy p) t)) : False := by
  obtain ⟨c,b⟩ := a
  exact noRecord naturals c fun p q x _ e =>
    (h _).mp (b p q e _ (here _) _ ((h p).mpr x))

end F17.NestedChoices
