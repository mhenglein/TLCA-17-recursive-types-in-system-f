import FrontierResearch.FiniteExceptions.Bounds

/-! A positive universal below a varying prefix either
passes the problem inward, or its own guard makes the cut.
In the latter case it separates single signals with every
predicate in the environment persistent. -/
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


def isolated (t : Ty) (z : Node) (τ : Assignment forest) (i : Nat) :=
  ¬ interp (menu whole) t (front (signal i false) τ) none (forest.ty.result z) ∧
  ∀ P, persistent P → available (omitOne i) 2 P →
    interp (menu whole) t (front P τ) none (forest.ty.result z)

def isolates (n : Nat) (t : Ty) (σ : Assignment forest) (z : Node) :=
  ∀ b, ∃ i, b ≤ i ∧ ∃ τ, Prefix σ n τ ∧ ready τ ∧ isolated t z τ i

def guardedAt (z : Node) := forest.ty.arg z ≠ 0 ∧ fits (label 2) (forest.ty.arg z)

theorem ownCut (h : bounded (n+1) true t σ (forest.ty.result z))
    (a : ¬ bounded n true (.all t) σ z) : guardedAt z ∧ isolates n t σ z := by
  obtain ⟨b,f⟩ := h
  have g (k) : guardedAt z ∧
      ∃ i, k ≤ i ∧ ∃ τ, Prefix σ n τ ∧ ready τ ∧ isolated t z τ i := by
    have y : ¬ (∀ s, near (max b k) s → ∀ τ, Prefix σ n τ → ready τ →
        interp (menu s) (.all t) τ none z → interp (menu whole) (.all t) τ none z) :=
      fun v => a ⟨_,v⟩
    obtain ⟨s,m⟩ := Classical.not_forall.mp y
    obtain ⟨⟨i,l,rfl⟩,e⟩ := Classical.not_imp.mp m
    obtain ⟨τ,r⟩ := Classical.not_forall.mp e
    obtain ⟨x,r⟩ := Classical.not_imp.mp r
    obtain ⟨u,r⟩ := Classical.not_imp.mp r
    obtain ⟨ok,bad⟩ := Classical.not_imp.mp r
    have holds (L P) (o : (menu (omitOne i)).permits L P) (g : fits L (forest.ty.arg z)) :
        interp (menu whole) t (front P τ) none (forest.ty.result z) :=
      f _ ⟨i,by omega,rfl⟩ _ (.more P x) (more u o.1) (ok L P o g)
    unfold interp at bad
    obtain ⟨L,p⟩ := Classical.not_forall.mp bad
    obtain ⟨P,p⟩ := Classical.not_forall.mp p
    obtain ⟨v,p⟩ := Classical.not_imp.mp p
    obtain ⟨d,reject⟩ := Classical.not_imp.mp p
    have lost : ¬ (menu (omitOne i)).permits L P := fun o => reject (holds _ _ o d)
    have nz : forest.ty.arg z ≠ 0 := by
      intro r
      exact reject (holds _ P ((menu _).all _ v.1) (by rw [r];exact fitsEmpty _))
    rcases v with ⟨v,rfl|⟨j,rfl,w⟩⟩
    · exact False.elim (lost ((menu _).all _ v))
    match j with
    | 0 | 1 | _+3 => exact False.elim (lost (chosen v w))
    | 2 =>
      simp only [available] at w
      rcases w with w|w|w|⟨j,_,rfl⟩
      · exact False.elim (lost (chosen v (.inl w)))
      · exact False.elim (lost (chosen v (.inr (.inl w))))
      · exact False.elim (lost (chosen v (.inr (.inr (.inl w)))))
      have eq : j = i := Classical.byContradiction fun a =>
        lost (chosen v (.inr (.inr (.inr ⟨j,a,rfl⟩))))
      subst j
      exact ⟨⟨nz,d⟩,i,by omega,τ,x,u,reject,fun P o h => holds _ P (chosen o h) d⟩
  exact ⟨(g 0).1,fun k => (g k).2⟩

theorem depends (h : isolates n t σ z) : n ≠ 0 := by
  rintro rfl
  obtain ⟨i,_,_,w,_,a,_⟩ := h 0
  cases w
  obtain ⟨j,l,_,v,_,_,b⟩ := h (i+1)
  cases v
  exact a (b _ (markedOK _) (.inr (.inr (.inr ⟨i,Nat.ne_of_lt l,rfl⟩))))

end F17.FiniteExceptions
