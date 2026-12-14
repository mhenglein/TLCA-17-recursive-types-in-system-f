import FrontierResearch.ChoiceUnions.Records

/-! All partitions of the bit strings cannot be separated
by records indexed by a countable set. -/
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

open ExactResources (Counts naturals counted listInj codeList)

abbrev Bits := Nat → Prop
abbrev Group := Bits → Prop
abbrev Pair := Group × Group

def cut (f : Group) : Pair := (f,fun s => ¬ f s)
def combine (p q : Pair) : Pair :=
  (fun s => p.1 s ∨ q.1 s,fun s => p.2 s ∨ q.2 s)
def separate (p : Pair) := ∀ s, p.1 s → p.2 s → False

theorem clean (f : Group) : separate (cut f) := fun _ a b => b a

theorem overlap {f g} (h : separate (combine (cut f) (cut g))) : f = g := by
  funext s
  exact propext ⟨fun l => Classical.byContradiction
    (fun n => h s (Or.inl l) (Or.inr n)),fun r => Classical.byContradiction
    (fun n => h s (Or.inr r) (Or.inl n))⟩

theorem noCode (g : Group → Bits) (h : Function.Injective g) : False := by
  let d : Group := fun s => ∃ f, g f = s ∧ ¬ f s
  have v : ¬ d (g d) := by
    rintro ⟨f,e,r⟩
    have u := h e
    subst f
    exact r ⟨d,rfl,r⟩
  exact v ⟨d,rfl,v⟩

theorem noRecord (c : Counts A) (f : Pair → A → Prop)
    (h : ∀ p q, separate p → separate q → f p = f q → separate (combine p q)) : False := by
  obtain ⟨g,b⟩ := c
  let code : Group → Bits := fun r n => ∃ a, g a = n ∧ f (cut r) a
  apply noCode code
  intro r s e
  apply overlap
  apply h _ _ (clean _) (clean _)
  funext a
  have w (t) : code t (g a) ↔ f (cut t) a := by
    refine ⟨?_,fun k => ⟨a,rfl,k⟩⟩
    rintro ⟨x,i,j⟩
    rwa [← b i]
  exact propext ((w r).symm.trans ((iff_of_eq (congrFun e _)).trans (w s)))

theorem worlds : Counts World := by
  obtain ⟨g,k⟩ := counted naturals (show Counts Bool from
    ⟨Bool.toNat,by intro i j;cases i <;> cases j <;> simp⟩)
  refine ⟨fun i => match i with | none => 0 | some v => g v + 1,?_⟩
  intro i j
  cases i <;> cases j <;> simp [k.eq_iff]

theorem records (a : Counts A) : Counts (RecordIndex A) := by
  have v : Counts (List A) := by
    obtain ⟨f,i⟩ := a
    exact ⟨codeList f,listInj i⟩
  exact counted worlds (counted v a)

theorem nodes : Counts forest.D := counted naturals (counted naturals naturals)

end F17.ChoiceUnions
