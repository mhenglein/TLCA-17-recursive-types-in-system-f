import FrontierResearch.FiniteExceptions.Closure

/-! The two genuinely mixed inputs pass the finite-exception
bound. It is closed under repeated independent folds too. -/
namespace F17.FiniteExceptions
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W sign signed Prefix)
open PairedTraces (nilLeft onSingles Down)

variable {t u : Ty} {n : Nat} {v : Bool} {z : Node} {σ : Assignment forest}
open EmptyPath (signal top copy)


theorem jointSafe : safe 0 true FiniteSpecialisation.Joint.N :=
  foldSafe (includeBlock NestedChoices.jointBlock)

theorem binarySafe : safe 0 true FiniteSpecialisation.Binary.N :=
  foldSafe (includeBlock NestedChoices.binaryBlock)

open FiniteSpecialisation in
theorem packages (e r) :
    ¬ Embeds 0 (G Joint.N) Joint.N e r ∧ ¬ Embeds 0 (G Binary.N) Binary.N e r :=
  ⟨excluded jointSafe _ _,excluded binarySafe _ _⟩

open FiniteSpecialisation in
theorem controls :
    Embeds 0 (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    Embeds 0 (Binary.F Binary.N) Binary.N Binary.make Binary.decode ∧
    Conv Joint.lhs Joint.rhs ∧ Conv Binary.lhs Binary.rhs ∧
    (∀ e r, ¬ Embeds 0 (G Joint.N) Joint.N e r ∧ ¬ Embeds 0 (G Binary.N) Binary.N e r) :=
  ⟨ErasedArguments.joint,Binary.reader,Joint.iterateLaw,Binary.iterateLaw,packages⟩

theorem wrap (a : safe 0 true t) : safe 0 true (W t) :=
  foldSafe (reset (weaken a))

def wraps : Nat → Ty → Ty
  | 0,u => u
  | k+1,u => W (wraps k u)

theorem repeated (a : safe 0 true t) (k) : safe 0 true (wraps k t) := by
  induction k with
  | zero => exact a
  | succ k ih => exact wrap ih

theorem jSafe : safe 0 true Jty :=
  foldSafe (includeBlock (NestedChoices.hBlock (.var (k := 0))))

theorem towers (m n : Nat) (e r) :
    let B := wraps n (NestedChoices.church (NestedChoices.repeatH m a))
    ¬ Embeds 0 (G B) B e r :=
  excluded (repeated (foldSafe (includeBlock (NestedChoices.repeatBlock (.var (k := 0)) m))) n) e r

theorem sharp (t) : notices (G t) probe ∧ Reach 0 true (G t) probe :=
  ⟨fun s => missed s t,locate (noBound (fun s => missed s t))⟩

end F17.FiniteExceptions
