import FrontierResearch.NestedChoices.Unrestricted

/-! A Church carrier for any positive input must already
have an input too strong for the record at some fixed Y. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

def church (u : Ty) := Ty.all (.arr (.arr u a) a)

def sign (d : Bool) (k : Nat) : Ty → Prop
  | .var i => i = k → d = true
  | .arr u v => sign (!d) k u ∧ sign d k v
  | .all u => sign d (k+1) u

def dir (d : Bool) (i) (U V : Mark) :=
  if d then fromHere i U V else fromHere i V U

open SwappedModels (add next) in
theorem signed (m : Policy forest) (σ : Assignment forest) {P Q} {i}
    (v : fromHere i P Q) (h : sign d n t) :
    dir d i (interp m t (add n P σ)) (interp m t (add n Q σ)) := by
  induction t generalizing n d σ with
  | var j =>
    by_cases e : j = n
    · subst j
      have a := h rfl
      subst d
      simpa [interp,add,dir] using v
    simp only [interp,add,e,if_false]
    cases d <;> exact same _ _
  | arr u t f g =>
    cases d <;> exact variance (w := forest) (f σ h.1) (g σ h.2)
  | all u f =>
    have k (U P) : front U (add n P σ) = add (n+1) P (front U σ) := (next _ _ _ _).symm
    cases d <;> intro j e z a L R b x <;> rw [k] <;>
      exact f _ h j e _ (by rw [← k];exact a L R b x)

def acts (t : Ty) (p : Pair) (P : Mark) := interp (policy p) t (front P (init forest))

def increasing (t : Ty) := ∀ p {i P Q}, fromHere i P Q →
    fromHere i (acts t p P) (acts t p Q)

theorem increases (h : sign true 0 t) : increasing t :=
  fun p _ _ _ v => signed (policy p) _ v h

def inputs {t} (h : increasing t) : Inputs where
  act := acts t
  positive := h
  agree p q P j x :=
    (atTip (reflectsAll p q) (reflectsAll q p) t j (σ := front P (init forest))
      (τ := front P (init forest)) (fun _ => rfl) x).mp

theorem fails {e r} (h : increasing t) (s : Embeds 0 (F (church t)) (church t) e r) :
    ∃ P, persistent P ∧ ¬ stable (fun p => acts t p P) := by
  obtain ⟨z,o,v⟩ := forced s
  apply Classical.byContradiction
  intro u
  have l : manageable (inputs h) :=
    fun P k => Classical.byContradiction (fun a => u ⟨P,k,a⟩)
  exact blocked _ l z (o z .start) v

theorem churchBlock {e r} (h : increasing t) (b : Block 0 true t) :
    ¬ Embeds 0 (F (church t)) (church t) e r := by
  intro s
  obtain ⟨P,_,a⟩ := fails h s
  exact a (sufficient (sound b) _)

theorem manyIncreasing (m : Nat) : increasing (repeatH m a) := by
  induction m with
  | zero => exact fun _ _ _ _ h => h
  | succ m ih =>
    intro p i P Q u
    unfold acts
    rw [repeatH,unfoldT,unfoldT]
    exact monotone _ (ih p u)

theorem towers (m : Nat) (e r) :
    ¬ Embeds 0 (F (church (repeatH m a))) (church (repeatH m a)) e r :=
  churchBlock (manyIncreasing m) (repeatBlock .var m)

end F17.NestedChoices
