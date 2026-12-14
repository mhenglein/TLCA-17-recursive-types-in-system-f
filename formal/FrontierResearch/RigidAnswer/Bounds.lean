import FrontierResearch.RigidAnswer.Boundary

/-! Simultaneous bounds for closed components. A type is evaluated on
tokens. At listed tags use the trial bound, elsewhere try all graph bounds.
The trial bound need not be monotone in any of the listed components. -/
namespace F17.RigidAnswer.Bounds
open Pure.Model Diagonal
open Tags (Can bot cb cp ap closedAp)

abbrev Trial := Ty → D
def pick (L : List Ty) (B : Trial) (i : Ty) (Z : D) := if i ∈ L then B i else Z

def read (L : List Ty) (B : Trial) : Ty → Env → D
  | .var j, ξ => ξ j
  | .arr a b, ξ => fun u => Fits (read L B a ξ) (dom u) → read L B b ξ (cod u)
  | .all b, ξ => fun u => ∀ i, Ty.ok 0 i → Fits (code i) (dom u) →
      ∀ Z, Closed Z → read L B b (push (pick L B i Z) ξ) (cod u)

def update (L : List Ty) (B : Trial) : Trial := fun i => read L B i (fun _ => bot)
def approx (L : List Ty) : Nat → Trial
  | 0 => fun _ => bot
  | k+1 => update L (approx L k)

theorem good {B : Trial} (h : ∀ t, Closed (B t)) (L t) {ξ} (v : Valid ξ) :
    Closed (read L B t ξ) := by
  induction t generalizing ξ with
  | var i => exact v i
  | arr a b l r =>
    intro u w e f s
    exact r v (view e).2 (f (fun _ m => extend (l v) s ((view e).1 _ m)))
  | all b ih =>
    intro u w e f i o s Z c
    have y : Closed (pick L B i Z) := by unfold pick; split <;> first | exact h i | exact c
    exact ih (v.pushD y) (view e).2
      (f i o (fun _ m => extend (show Closed (code i) from cp _) s ((view e).1 _ m)) Z c)

theorem ground (L B t) {ξ : Env} (v : ∀ j, ¬ ξ j .ground) : ¬ read L B t ξ .ground := by
  induction t generalizing ξ with
  | var i => exact v i
  | arr a b _ ih => exact fun h => ih v (h (by simp [Fits,dom]))
  | all b ih =>
    obtain ⟨i,o,d⟩ := ProperSubtree.spare L
    intro h
    have y := h i o (by simp [Fits,dom]) bot cb
    rw [pick,if_neg d] at y
    exact ih (ξ := push bot ξ) (by intro j; cases j with
      | zero => exact fun a => a
      | succ j => exact v j) y

theorem valid (L n i) : Closed (approx L n i) := by
  induction n generalizing i with
  | zero => exact cb
  | succ n ih => exact good ih L i (fun _ => cb)

theorem low (L n i) : ¬ approx L n i .ground := by
  cases n with
  | zero => exact fun h => h
  | succ n => exact ground L (approx L n) i (ξ := fun _ => bot) (fun _ h => h)

theorem sizeCod (u) : sizeOf (cod u) ≤ sizeOf u := by
  cases u <;> simp [cod] <;> omega

/-- Changing the trial only affects larger observations. Ground
returns to itself, so the two trials must already agree there. -/
def close (n : Nat) (x y : D) :=
  ∀ u, u = .ground ∨ sizeOf u < n → (x u ↔ y u)

theorem closeRead {n : Nat} {B C : Trial} (w : ∀ i, close n (B i) (C i)) (L t)
    {ξ η : Env} {k : Nat} (h : k ≤ n+1) (e : ∀ j, close k (ξ j) (η j)) :
    close k (read L B t ξ) (read L C t η) := by
  induction t generalizing ξ η k with
  | var i => exact e i
  | arr a b l r =>
    intro u m
    have p : Fits (read L B a ξ) (dom u) ↔ Fits (read L C a η) (dom u) := by
      refine forall_congr' fun v => forall_congr' fun z => l h e v (.inr ?_)
      rcases m with rfl|h
      · cases z
      exact Nat.lt_trans (Church.smaller z) h
    exact imp_congr p (r h e _ (m.imp (by rintro rfl; rfl) (Nat.lt_of_le_of_lt (sizeCod u))))
  | all b ih =>
    intro u m
    have s : cod u = .ground ∨ sizeOf (cod u) < n := by
      cases u with
      | ground => exact .inl rfl
      | arr us a =>
        simp [cod] at m ⊢
        right; omega
    -- At this occurrence of the new variable we have one fewer token layer.
    rw [read,read]
    refine forall_congr' fun i => forall_congr' fun o => forall_congr' fun y =>
      forall_congr' fun Z => forall_congr' fun c => ?_
    have v : ∀ j, close (min n k) (push (pick L B i Z) ξ j) (push (pick L C i Z) η j) := by
      intro j a d
      cases j with
      | zero =>
        simp only [push,pick]
        split
        · exact w i a (d.imp_right (fun a => Nat.lt_of_lt_of_le a (Nat.min_le_left _ _)))
        exact Iff.rfl
      | succ j => exact e j a (d.imp_right (fun a => Nat.lt_of_lt_of_le a (Nat.min_le_right _ _)))
    apply ih (Nat.le_trans (Nat.min_le_right _ _) h) v
    rcases s with r|r
    · exact .inl r
    rcases m with rfl|m
    · exact .inl rfl
    exact .inr (Nat.lt_min.mpr ⟨r,Nat.lt_of_le_of_lt (sizeCod u) m⟩)

theorem stable (L k) {n m : Nat} (p : k ≤ n) (q : k ≤ m) (i) :
    close k (approx L n i) (approx L m i) := by
  induction k generalizing n m i with
  | zero =>
    intro a v
    have e := v.resolve_right (Nat.not_lt_zero _)
    subst a
    exact iff_of_false (low _ _ _) (low _ _ _)
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        exact closeRead (ih (Nat.le_of_succ_le_succ p) (Nat.le_of_succ_le_succ q)) L i
          (Nat.le_refl _) (ξ := fun _ => bot) (η := fun _ => bot) (fun _ _ _ => Iff.rfl)

def bound (L : List Ty) : Trial := fun i u => approx L (sizeOf u+1) i u

theorem agrees (L k i) : close k (bound L i) (approx L k i) := by
  intro u h
  rcases h with rfl|h
  · exact iff_of_false (low _ _ _) (low _ _ _)
  exact stable L (sizeOf u+1) (Nat.le_refl _) h i u (.inr (Nat.lt_succ_self _))

theorem closed (L i) : Closed (bound L i) := by
  intro u v e p
  let n := max (sizeOf u) (sizeOf v) + 1
  exact (agrees L n i v (.inr (Nat.lt_succ_of_le (Nat.le_max_right _ _)))).mpr
    (valid L n i e ((agrees L n i u (.inr (Nat.lt_succ_of_le (Nat.le_max_left _ _)))).mp p))

theorem equation (L) : bound L = update L (bound L) := by
  funext i u
  apply propext
  exact (closeRead (agrees L (sizeOf u)) L i (Nat.le_refl _)
    (ξ := fun _ => bot) (η := fun _ => bot) (fun _ _ _ => Iff.rfl) u (.inr (Nat.lt_succ_self _))).symm

end F17.RigidAnswer.Bounds
