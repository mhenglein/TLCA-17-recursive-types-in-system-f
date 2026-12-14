import FrontierResearch.FiniteExceptions.Visits

/-! At least one of the varying assignments is used at an
argument actually visited at the separating binder. -/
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

variable {τ : Assignment forest}

theorem visitedOnly (m : Policy forest)
    (h : ∀ x i v, Visit x i v t z → σ i = τ i) (j) :
    interp m t σ j z ↔ interp m t τ j z := by
  induction t generalizing z j σ τ with
  | var i => rw [interp,interp,h z i true (.var i)]
  | arr a t ih jh =>
    have u (i p) (b : member p (forest.tm.arg z)) :
        interp m a σ i p ↔ interp m a τ i p := by
      apply ih
      intro x k v w
      exact h x k (!v) (.left b (by simpa using w))
    have e (i) : fits (interp m a σ i) (forest.tm.arg z) ↔
        fits (interp m a τ i) (forest.tm.arg z) := by
      rw [fitsMembers,fitsMembers]
      exact ⟨fun g p b => (u i p b).mp (g p b),fun g p b => (u i p b).mpr (g p b)⟩
    have f (i) := jh (z := forest.tm.result z) (σ := σ) (τ := τ)
      (fun x k v a => h x k v (.right a)) i
    simp only [interp,e,f]
  | all t ih =>
    have f (P) : interp m t (front P σ) j (forest.ty.result z) ↔
        interp m t (front P τ) j (forest.ty.result z) := by
      apply ih
      rintro x (_|k) v a
      · exact rfl
      exact h x k v (.poly a)
    simp only [interp,f]

theorem afterPrefix (a : Prefix σ n τ) (k) : τ (k+n) = σ k := by
  induction a with
  | nil => rfl
  | more _ _ ih => exact ih

theorem earlier (h : isolates n t σ z) :
    ∃ i, i < n ∧ ∃ x v, Visit x (i+1) v t (forest.ty.result z) := by
  obtain ⟨i,_,τ,u,_,a,_⟩ := h 0
  obtain ⟨j,l,ρ,g,_,_,b⟩ := h (i+1)
  have k := b (signal i false) (markedOK _) (.inr (.inr (.inr ⟨i,Nat.ne_of_lt l,rfl⟩)))
  apply Classical.byContradiction
  intro e
  apply a
  apply (visitedOnly (menu whole) _ none).mp k
  rintro x (_|r) v w
  · exact rfl
  by_cases f : r < n
  · exact False.elim (e ⟨r,f,x,v,w⟩)
  have q : ρ r = τ r := by
    have t : r = (r-n)+n := by omega
    rw [t,afterPrefix g,afterPrefix u]
  exact q

end F17.FiniteExceptions
