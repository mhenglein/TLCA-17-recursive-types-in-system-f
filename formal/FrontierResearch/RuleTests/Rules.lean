import FrontierResearch.RuleTests.Messages

namespace F17.RuleTests
open Pure.Model Diagonal
open Tags (Can ap bot cb cp initial)
open CarrierAmplification (request copy copyClosed copyAt exceptAt invoke free)
open FiniteSpecialisation.Relative (T)

def payload (b g s) := request b (act g) (copy (header s))

def allOf (N P : SetD) := ∀ x, Closed x → N x → P x
def step (R : Table) (P L : SetD) (s : D) :=
  ∃ N E, R s N E ∧ allOf N L ∧ allOf E P

def stable (R : Table) (P L : SetD) := allOf (step R P L) L
def least (R : Table) (P : SetD) (s : D) := ∀ L, stable R P L → L s

theorem introduce {R P} : stable R P (least R P) := by
  rintro s h ⟨N,E,r,c,e⟩ L u
  exact u _ h ⟨N,E,r,fun x k v => c x k v L u,e⟩

theorem unfoldLeast {R P s} (h : Closed s) :
    least R P s ↔ step R P (least R P) s := by
  refine ⟨fun a => a _ ?_,fun v => introduce _ h v⟩
  rintro u _ ⟨N,E,r,c,e⟩
  exact ⟨N,E,r,fun x k v => introduce _ k (c x k v),e⟩

variable {b : Ty} {W : Policy} {R : Table} {g s : D}

theorem shape (o : b.ok 0) (m : encodes W b R) (u : ∀ q, W vv q)
    (a : Closed g) (h : Closed s) (n σ) :
    holds W (T n) σ (payload b g s) ↔
    step R (holds W n σ) (fun x => holds W n σ (ap g x)) s := by
  let j := act g
  let p := copy (header s)
  have cj := actClosed g
  have cp' := copyClosed (headerClosed h)
  constructor
  · intro t
    apply Classical.byContradiction
    intro no
    have caught : (exceptAt b j p).holds
        (ap (ap (payload b g s) (code vv)) ExactStep.step) := by
      apply t _ validVV _ (u _) _ ExactStep.closedStep
      intro i _ q w f cf hf v cv _ x cx hx
      rw [ExactStep.run (show Closed (code i) from cp _) cf cv cx]
      intro eq
      obtain ⟨e,rfl,_,rfl⟩ := ExactStep.fields eq
      have same := PredicateChoices.inject e
      subst i
      obtain ⟨l,N,E,r,rfl⟩ := (m _).mp w
      have k := hx vv validVV Tags.tiny (u _) bot cb rfl
      change (message l N E).holds (ap (ap (copy (header s)) (code vv)) bot) at k
      rw [copyAt _ _ cb] at k
      have y := keyEq k
      subst l
      apply no
      refine ⟨N,E,r,?_,?_⟩
      · intro x hx d
        have z := hf _ (childClosed x) (.inr (.inr (.inl ⟨x,hx,d,rfl⟩)))
        rw [weaken,weaken] at z
        unfold j at z
        rwa [onChild a] at z
      · intro x hx d
        have z := hf _ (valueClosed hx) (.inr (.inr (.inr ⟨x,hx,d,rfl⟩)))
        rw [weaken,weaken] at z
        unfold j at z
        rwa [onValue a hx] at z
    rw [payload,CarrierAmplification.run _ _ _ _ ExactStep.closedStep,invoke,ExactStep.run
      (show Closed (code b) from cp _) cj cb cp'] at caught
    exact caught rfl
  rintro ⟨N,E,r,c,e⟩ i _ q _ y cy hy
  rw [payload,CarrierAmplification.run _ _ _ _ cy]
  refine hy b o _ ((m _).mpr ⟨s,N,E,r,rfl⟩) _ cj ?_ bot cb ?_ _ cp' ?_
  · intro x _ d
    rw [weaken,weaken]
    rcases d with rfl|rfl|⟨t,ct,nt,rfl⟩|⟨v,cv,ev,rfl⟩
    · rw [onBot]; exact basic _ _ _
    · rw [onHeader _ h]; exact basic _ _ _
    · rw [onChild a]; exact c _ ct nt
    · rw [onValue a cv]; exact e _ cv ev
  · intro x _ _
    rw [Tags.apBot]; exact q.base
  · intro l _ z _ v cv _
    rw [copyAt _ _ cv]
    exact .inr (.inl rfl)

end F17.RuleTests
