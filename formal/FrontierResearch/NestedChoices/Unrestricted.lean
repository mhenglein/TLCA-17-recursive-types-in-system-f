import FrontierResearch.NestedChoices.Grammar

/-! In the intersection argument the choice of least predicate
depends on a world and a finite list. For each of these, use
a record for the entire input family at that predicate. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

abbrev Inputs := Family Pair forest
variable (f : Inputs)

def manageable := ∀ P, persistent P → stable (fun p => f.act p P)

theorem fixed (a : manageable f) (P) (o : persistent P) (z) :
    limited (fun p q => consumes f p z P → consumes f (combine p q) z P) := by
  obtain ⟨c,v⟩ := a P o
  refine ⟨c,fun p q e b => (reading f _ z _).mpr ?_⟩
  intro i k
  apply (reading f p z P).mp b i
  exact fun j h m g w => k j h m g (included (v p q e j (below j)) w)

theorem moves (a : manageable f) (z) :
    limited (fun p q => accepts f z p → accepts f z (combine p q)) := by
  let r (i : RecordIndex Node) (p q : Pair) :=
    let P := least f z i.1 i.2.1
    fromHere none (f.act p P) (f.act (combine p q) P)
  have u (i : RecordIndex Node) : limited (r i) := a _ (minimum f z i.1 i.2.1).1
  obtain ⟨c,v⟩ := allCodes (records nodes) u
  refine ⟨c,fun p q e b P o => (reading f _ z _).mpr ?_⟩
  intro i h
  let l := selected forest z i P
  let Q := least f z i l
  have j : Candidates f z i l Q := minimum f z i l
  have k : Candidates f z i l P := selectOk f o h
  have sub : fromHere i Q P := fun _ _ _ t => t P k
  apply sub i (here _)
  apply (reading f p z Q).mp (b Q j.1) i
  intro w g
  by_cases m : w = i
  · subst w
    intro x d b
    have sub' : fromHere none (f.act p Q) (f.act (combine p q) Q) := v p q e (i,l,x)
    have t : triggers f (combine p q) Q i x := included (sub' i (below _)) b
    have d' := h i (here _) x d (rises f (combine p q) sub t)
    exact j.2.1 x (chosen d d')
  exact j.2.2 w g m p

def outer (p) := allT (policy p) fun P =>
  arr forest (arr forest (f.act p P) P) P

theorem freeChoice (t : Node) (h : forest.ty.arg t = 0) (m) :
    outer f m none t ↔ accepts f (forest.ty.result t) m := by
  constructor
  · intro u P a
    exact u _ _ ((policy m).all P a) (by rw [h];exact fitsEmpty _)
  exact fun a _ _ o _ => a _ ((policy m).legal o)

theorem fixedChoice (t : Node) (z : zeroOnly t) (h : forest.ty.arg t ≠ 0) (m) :
    outer f m none t ↔ consumes f m (forest.ty.result t) base := by
  constructor
  · intro u
    exact u _ _ (choose (i := 0) (markedOK _) rfl) ((fitsMembers _ _).mpr z)
  intro u L P a e
  obtain ⟨x,v⟩ := hasItem h
  have j := coversLabel x a ((fitsMembers _ _).mp e _ v)
  rw [z _ v] at j
  change P = base at j
  subst P
  exact u

theorem blocked (a : manageable f) (z : Node) (o : zeroOnly z)
    (v : ∀ p, outer f p none z ↔ separate p) : False := by
  by_cases h : forest.ty.arg z = 0
  · have k (p) := (freeChoice f z h p).symm.trans (v p)
    obtain ⟨c,w⟩ := moves f a (forest.ty.result z)
    exact noRecord naturals c fun p q u _ e => (k _).mp (w p q e ((k _).mpr u))
  have k (p) := (fixedChoice f z o h p).symm.trans (v p)
  obtain ⟨c,w⟩ := fixed f a base (markedOK _) (forest.ty.result z)
  exact noRecord naturals c fun p q u _ e => (k _).mp (w p q e ((k _).mpr u))

end F17.NestedChoices
