import FrontierResearch.FiniteExceptions.Locate

/-! The finite-exception test admits nested mixed inputs at
fixed parameters. No monotonicity in the fold variable enters. -/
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


theorem varSafe (n v i) : safe n v (.var i) := variableOK n v i

theorem arrSafe (a : safe n (!v) u) (b : safe n v t) : safe n v (.arr u t) :=
  fun _ _ => arrowOK (fun _ _ => a _ _) (b _ _)

theorem negSafe (a : safe (n+1) false t) : safe n false (.all t) :=
  fun _ _ => negative (a _ _)

theorem posSafe (a : safe 0 true t) : safe 0 true (.all t) :=
  fun _ _ => positive (fun _ => a _ _)

theorem uniformPos (h : sign v 0 t) (a : safe (n+1) true t) : safe n true (.all t) := by
  intro σ z
  apply Classical.byContradiction
  intro e
  have k := mixed (ownCut (a σ _) e).2
  cases v
  · exact k.2 h
  exact k.1 h

theorem weaken (a : safe n v t) : safe (n+1) v (t.liftAt 0) := by
  intro σ z
  obtain ⟨b,h⟩ := a σ z
  refine ⟨b,fun s o τ r e => ?_⟩
  cases r with
  | more _ g =>
    rw [front,weak,weak]
    exact h s o _ g (fun i => e (i+1))

theorem reset (a : safe 1 v t) : safe 0 v t := by
  intro σ z
  let τ := fun j => σ (j+1)
  obtain ⟨b,h⟩ := a τ z
  refine ⟨b,fun s o _ r e => ?_⟩
  cases r
  have g : front (σ 0) τ = σ := by funext k;cases k <;> rfl
  exact h s o _ (g ▸ (Prefix.more (σ 0) (.nil (σ := τ)))) e

theorem skips (k v t) : sign v k (Ty.liftAt k t) := by
  induction t generalizing k v with
  | var i =>
    simp only [Ty.liftAt]
    split <;> intro a <;> omega
  | arr _ _ ih jh => exact ⟨ih _ _,jh _ _⟩
  | all _ ih => exact ih _ _

theorem reader (a : safe n true t) : safe n true (P t) :=
  uniformPos (v := false) ⟨fun _ => rfl,skips _ _ _⟩ (arrSafe (varSafe _ _ _) (weaken a))

theorem includeBlock (h : NestedChoices.Block n v t) : safe n v t := by
  induction h with
  | var => exact varSafe _ _ _
  | arr _ _ a b => exact arrSafe a b
  | neg _ a => exact negSafe a
  | pos _ a => exact posSafe (reset a)
  | reader _ a => exact reader a
  | lift _ a => exact weaken a

theorem excluded (h : safe 0 true t) (e r) : ¬ Embeds 0 (G t) t e r := by
  intro a
  obtain ⟨z,_,b⟩ := force a
  exact noBound b (h _ _)

theorem foldSafe (a : safe 0 true t) : safe 0 true (NestedChoices.church t) :=
  posSafe (arrSafe (arrSafe a (varSafe _ _ _)) (varSafe _ _ _))

theorem church (h : NestedChoices.Block 0 true t) (e r) :
    ¬ Embeds 0 (G (NestedChoices.church t)) (NestedChoices.church t) e r :=
  excluded (foldSafe (includeBlock h)) e r

end F17.FiniteExceptions
