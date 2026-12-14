import FrontierResearch.FiniteObservations.Witness

/-! At least one member of any singleton certificate tracks the
requested token exactly on every input row, even with arbitrary
other components. The rest of the certificate can be necessary. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)


def avoid (p : Tok) : D := fun q => ¬ Ent q p
theorem closedAvoid (p) : Closed (avoid p) :=
  fun _ _ e v h => v (e.trans h)

def allBut (n : Nat) (p : Tok) : Row := fill (fun _ => total.label) n (avoid p)
theorem validAllBut (n p) : valid (allBut n p) :=
  fillValid (fun _ => total.closed) _ (closedAvoid p)

theorem lowerAction {x y} {n} (h : same n x y) (e) : same n (action e x) (action e y) :=
  SwappedModels.actSame (fun _ _ => rfl) h

theorem cannot {s t e d n p qs} (l : Embeds 0 s t e d) (f : cert e d n [p] qs) :
    ¬ reads n qs (action e (allBut n p)) := by
  let y := action e (input n [p])
  let z := action e (allBut n p)
  intro h
  have a := f.2 (z n) h p (by simp)
  have r : same n (input n [p]) zero := by
    intro i k; simp [input,fill,Nat.ne_of_lt k]
  have b : same (n+1) (fill y n (z n)) (fun i => if i < n then action e zero i else z i) := by
    intro i k
    by_cases v : i = n
    · subst i; simp [fill]
    have j : i < n := by omega
    simpa [fill,v,j,y] using lowerAction r e i j
  have v := lowerAction b d n (Nat.lt_succ_self _)
  change action d (fill y n (z n)) n p at a
  rw [v] at a
  have g : ∀ i, below (if i < n then action e zero i else z i) (z i) := by
    intro i
    split
    · exact monotone (x := zero) (y := allBut n p) (fun _ _ h => False.elim h) _ _
    exact fun _ k => k
  have u := monotone g d n p a
  unfold z at u
  rw [cancel l (validAllBut _ _)] at u
  simp only [allBut,fill,if_pos] at u
  exact u Ent.refl

def copies (e : Tm) (n : Nat) (p q : Tok) :=
  ∀ x, valid x → (action e x n q ↔ x n p)

theorem copyOne {s t e d n p qs} (l : Embeds 0 s t e d) (f : cert e d n [p] qs) :
    ∃ q ∈ qs, copies e n p q := by
  have r : ∃ q ∈ qs, ¬ action e (allBut n p) n q := by
    apply Classical.byContradiction
    intro no
    exact cannot l f (fun q m => Classical.byContradiction (fun k => no ⟨q,m,k⟩))
  obtain ⟨q,m,b⟩ := r
  refine ⟨q,m,fun x c => ⟨fun h => ?_,fun k => ?_⟩⟩
  · apply Classical.byContradiction
    intro miss
    apply b
    refine monotone ?_ e n q h
    intro i a u
    by_cases eq : i = n
    · subst i
      simp only [allBut,fill,if_pos]
      exact fun w => miss (c _ w u)
    simp only [allBut,fill,if_neg eq];trivial
  refine monotone ?_ e n q (f.1 q m)
  intro i
  by_cases eq : i = n
  · subst i
    simp only [input,fill,if_pos]
    exact hullBelow (c _) (by simpa [Fits] using k)
  simp only [input,fill,if_neg eq]
  exact fun _ z => False.elim z

theorem exactly {s t e d} (l : Embeds 0 s t e d) (n p) :
    ∃ qs, cert e d n [p] qs ∧ (∃ q ∈ qs, copies e n p q) ∧
      ∀ {ι : Type} (W : Plan ι), admits n W s [p] ↔ admits n W t qs := by
  obtain ⟨qs,h⟩ := existsCert l n [p]
  exact ⟨qs,h,copyOne l h,fun W => iffAt l.code l.decode h W⟩

end F17.FiniteObservations
