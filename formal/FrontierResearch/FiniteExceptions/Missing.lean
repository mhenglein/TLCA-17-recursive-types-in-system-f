import FrontierResearch.FiniteExceptions.Menu

/-! One map at d checks that the two signals select the
same tip. The handler has an existential choice of signal. -/
namespace F17.FiniteExceptions
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W)
open PairedTraces (nilLeft onSingles Down)

variable {t : Ty} {w : Web}

open EmptyPath (signal spot top copy)

def hold (s : Offers) (U : Mark) := allT (menu s) fun A =>
  arr forest (arr forest U A) A

def stepAt (s : Offers) (R A : Mark) := allT (menu s) fun U =>
  arr forest (arr forest U R)
    (arr forest (arr forest U A) (arr forest (hold s U) A))

def request (s : Offers) (R : Mark) := allT (menu s) fun A => arr forest (stepAt s R A) A

theorem expand (s t σ) :
    interp (menu s) (G t) σ = request s (interp (menu s) t σ) := by
  unfold G stepBody W request stepAt hold
  simp only [interp,weak,front]
  rfl

noncomputable def payloadAt := need 2 (use (use d d) y)
noncomputable def selectAt := need 1 (omitArg (omitArg (use payloadAt y)))
noncomputable def probe := need 0 (use selectAt y)

theorem sameIndex (i j) :
    arr forest (signal i false) (signal j false) none (use d d) ↔ i = j := by
  rw [useAt]
  constructor
  · intro h
    have b := h (some (i,false)) (below _) (fun _ => rfl) rfl
    exact (Prod.mk.inj b).1
  rintro rfl _ _ a
  exact a

theorem absent (s i) : hold s (signal i false) none payloadAt ↔ ¬ s i := by
  rw [hold,payloadAt,readAt]
  constructor
  · intro h b
    have v := h _ (markedOK _) (.inr (.inr (.inr ⟨i,b,rfl⟩)))
    exact (rootFalse _ _ _).mp v ((sameIndex i i).mpr rfl)
  intro h P u a
  simp only [available] at a
  rcases a with rfl|rfl|⟨j,rfl⟩|⟨j,b,rfl⟩
  · rw [useAt];exact fun _ _ _ => trivial
  · apply (rootFalse _ _ _).mpr
    rw [useAt]
    exact fun k => k (some (i,false)) (below _) (fun _ => rfl) rfl
  · rw [useAt];exact fun _ e _ => u e _ rfl
  apply (rootFalse _ _ _).mpr
  intro k
  exact h ((sameIndex i j).mp k ▸ b)

theorem allHere (s R) : stepAt s R base none selectAt ↔ ∀ i, s i := by
  rw [stepAt,selectAt,readAt]
  have a (i) :
      arr forest (arr forest (signal i false) R)
        (arr forest (arr forest (signal i false) base)
          (arr forest (hold s (signal i false)) base))
        none (omitArg (omitArg (use payloadAt y))) ↔ s i := by
    rw [skippedAt _ _ _ (fun e _ f j r => f j (chain e r)),
      skippedAt _ _ _ (fun e _ f j r => f j (chain e r)),base,rootFalse,absent]
    exact Classical.not_not
  constructor
  · exact fun h i => (a i).mp (h _ (markedOK _) ⟨i,rfl⟩)
  rintro h P _ ⟨i,rfl⟩
  exact (a i).mpr (h i)

theorem missed (s t) : test (menu s) (G t) none probe ↔ ¬ ∀ i, s i := by
  rw [test,expand,request,probe,readAt]
  constructor
  · intro h
    exact fun g => (rootFalse _ _ _).mp (h _ (markedOK _) rfl) ((allHere _ _).mpr g)
  intro h A _ a
  change A = base at a
  subst A
  exact (rootFalse _ _ _).mpr (fun g => h ((allHere _ _).mp g))

def notices (t : Ty) (z : Node) := ∀ s, test (menu s) t none z ↔ ¬ ∀ i, s i

theorem force {e r} (h : Embeds 0 (G t) t e r) :
    ∃ z, trace forest e r probe z ∧ notices t z := by
  obtain ⟨z,v⟩ := ExactResources.existsTrace forest h probe
  exact ⟨z,v,fun s => (through h v (menu s) none).symm.trans (missed s t)⟩

end F17.FiniteExceptions
