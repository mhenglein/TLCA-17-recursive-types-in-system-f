import FrontierResearch.ChoiceUnions.Menu

/-! At both varying labels, top covers every simultaneous
argument bag. A predicate true at the root on y can reproduce
the leaf behavior of each additional string. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

variable {p q : Pair}

theorem optionsMerge (p q i P) :
    options (combine p q) i P ↔ options p i P ∨ options q i P := by
  match i with
  | 0 | 3 | _ + 4 => simp [options]
  | 1 | 2 =>
    simp only [options,combine]
    constructor
    · rintro (h|⟨s,a|b,rfl⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨s,a,rfl⟩)
      exact .inr (.inr ⟨s,b,rfl⟩)
    rintro ((h|⟨s,a,rfl⟩)|(h|⟨s,b,rfl⟩))
    · exact .inl h
    · exact .inr ⟨s,.inl a,rfl⟩
    · exact .inl h
    exact .inr ⟨s,.inr b,rfl⟩

theorem policyMerge (p q L P) : (policy (combine p q)).permits L P ↔
    (policy p).permits L P ∨ (policy q).permits L P := by
  constructor
  · rintro ⟨u,e|⟨i,rfl,h⟩⟩
    · exact .inl ⟨u,.inl e⟩
    rcases (optionsMerge _ _ _ _).mp h with m|m
    · exact .inl (choose u m)
    exact .inr (choose u m)
  rintro (⟨u,e|⟨i,rfl,h⟩⟩|⟨u,e|⟨i,rfl,h⟩⟩)
  · exact ⟨u,.inl e⟩
  · exact choose u ((optionsMerge _ _ _ _).mpr (.inl h))
  · exact ⟨u,.inl e⟩
  exact choose u ((optionsMerge _ _ _ _).mpr (.inr h))

theorem constantAt {i P} (k : ¬ (i = 1 ∨ i = 2)) (a : options p i P) : options q i P := by
  match i with
  | 0 | 3 | _ + 4 => exact a
  | 1 | 2 => simp at k

theorem dominates (p q) : covers (policy p) (policy q) := by
  rintro L P ⟨u,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨P,(policy p).all _ u,fun _ _ e => e⟩
  by_cases e : i = 1 ∨ i = 2
  · refine ⟨fun _ _ => True,choose (fun _ _ _ => trivial) ?_,fun _ _ _ => trivial⟩
    rcases e with rfl|rfl <;> exact Or.inl trivial
  exact ⟨P,choose u (constantAt e h),fun _ _ e => e⟩

theorem combined (p q) : Combines (policy p) (policy q) (policy (combine p q)) :=
  ⟨fun _ _ v => (policyMerge _ _ _ _).mpr (.inl v),
    fun _ _ v => (policyMerge _ _ _ _).mpr (.inr v),
    fun _ _ => (policyMerge _ _ _ _).mp,dominates _ _,dominates _ _⟩

def substitute (P : Mark) : Mark
  | none, z => z = y
  | some t, z => P (some t) z

theorem substituteOK {P : Mark} (h : ∀ t, P (some t) y) : persistent (substitute P) := by
  intro i j u x e
  rcases u with rfl|rfl
  · change x = y at e
    subst x
    cases j with
    | none => exact rfl
    | some t => exact h t
  exact e

theorem reflectsAll (p q) : reflects (policy p) (policy q) := by
  rintro L P ⟨u,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨P,(policy p).all _ u,fun _ => rfl⟩
  by_cases e : i = 1 ∨ i = 2
  · have t : ∀ j, P (some j) y := by
      rcases e with rfl|rfl <;> simp only [options] at h <;>
        rcases h with h|⟨s,_,rfl⟩
      · exact fun _ => u (below _) _ h
      · exact fun _ j => by cases j
      · exact fun _ => u (below _) _ h
      exact fun _ j => by cases j
    refine ⟨substitute P,choose (substituteOK t) ?_,fun _ => rfl⟩
    rcases e with rfl|rfl <;> exact Or.inl rfl
  exact ⟨P,choose u (constantAt e h),fun _ => rfl⟩

def family : Family Pair forest where
  act p := layer (policy p)
  positive p := monotone (policy p)
  agree p q P t x := (laterSame (reflectsAll p q) (reflectsAll q p) P t x).mp

theorem joinAll (p q) : joins family p q (combine p q) :=
  fun _ _ _ => merge (combined p q) _ _ _

end F17.ChoiceUnions
