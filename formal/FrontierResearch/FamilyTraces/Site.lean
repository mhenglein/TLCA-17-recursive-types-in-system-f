import FrontierResearch.FamilyTraces.Walk

/-! Adding a single new test can cause rejection only through a positive quantifier. Every coordinate there must use its label. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

def extra (m : Menu w) (L : Labels w) (P : Test w) : Menu w where
  permits K Q := m.permits K Q ∨ (K = L ∧ Q = P)
  all Q := .inl (m.all Q)

def openAtEmpty (m : Menu w) (L : Labels w) :=
  ∀ K P j, K j = nothing _ → (∀ i x, K i x → L i x) → m.permits K P

def active (w : ι → Web) (L : Labels w) (p : Terms w) :=
  ∀ i, (w i).ty.arg (p i) ≠ 0 ∧ fits (L i) ((w i).ty.arg (p i))

inductive Site (w : ι → Web) (L : Labels w) (C : Ty → Terms w → Prop) :
    Bool → Ty → Terms w → Prop where
  | found {t p} : active w L p → C t (types w p) → Site w L C true (.all t) p
  | arg {p q b a c} : picks w p q → Site w L C (!b) a q → Site w L C b (.arr a c) p
  | ret {p b a c} : Site w L C b c (terms w p) → Site w L C b (.arr a c) p
  | body {p b t} : Site w L C b t (types w p) → Site w L C b (.all t) p

theorem locate (m : Menu w) (L : Labels w) (free : openAtEmpty m L) (P : Test w)
    (C : Ty → Terms w → Prop)
    (critical : ∀ a σ z, (∀ Q, m.permits L Q → test m a (front Q σ) z) →
      ¬test m a (front P σ) z → C a z)
    (t : Ty) (σ) (p : Terms w) (b : Bool)
    (h : change b (test m t σ p) (test (extra m L P) t σ p)) : Site w L C b t p := by
  induction t generalizing b σ p with
  | var i => cases b <;> exact False.elim (h.2 h.1)
  | arr a c f g =>
    rcases arrowChange (w := w) (p := test m a σ) (q := test (extra m L P) a σ)
      (z := p) (u := test m c σ (terms w p))
      (v := test (extra m L P) c σ (terms w p)) h with k|⟨q,r,k⟩
    · exact .ret (g _ _ _ k)
    exact .arg r (f _ _ _ k)
  | all t f =>
    apply Classical.byContradiction
    intro no
    cases b with
    | false =>
      apply h.2
      intro K Q k r
      apply Classical.byContradiction
      intro d
      exact no (.body (f (front Q σ) (types w p) false ⟨h.1 K Q (.inl k) r,d⟩))
    | true =>
      apply h.2
      intro K Q k r
      apply Classical.byContradiction
      intro d
      by_cases g : test m t (front Q σ) (types w p)
      · exact no (.body (f _ _ true ⟨g,d⟩))
      rcases k with u|⟨rfl,rfl⟩
      · exact g (h.1 K Q u r)
      apply no
      refine .found (fun i => ⟨?_,r i⟩) (critical t σ _ (fun R u => h.1 K R u r) g)
      intro z
      let J : Labels w := fun j x => j ≠ i ∧ K j x
      have ji : J i = nothing _ := funext fun _ => propext ⟨fun a => a.1 rfl,False.elim⟩
      apply g
      apply h.1 J Q (free J Q i ji (fun _ _ a => a.2))
      intro j
      by_cases y : j = i
      · subst j
        rw [z]
        exact fitsEmpty _
      exact (fitsMembers _ _).mpr fun _ e => ⟨y,(fitsMembers _ _).mp (r j) _ e⟩

end F17.FamilyTraces
