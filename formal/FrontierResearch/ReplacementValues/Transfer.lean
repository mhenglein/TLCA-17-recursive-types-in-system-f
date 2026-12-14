import FrontierResearch.ReplacementValues.Operator

/-! Passing at an inactive coordinate suffices. Admissibility only
uses types and heights at which the inductive argument can arrive. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)

open FiniteSpecialisation.Relative (T)

variable (P : Rule) (w : Window)

theorem interval (u r i) {x} (cx : Closed x) (l : on w r i) (b : i ≤ w.span) :
    trans P w u r i x = x := by
  induction u generalizing i r x with
  | var j => rw [trans,if_pos l]
  | all a h =>
    let f := fill zero i x
    have c : valid f := fillValid vz _ cx
    have h₀ : f i = x := by simp [f,fill]
    have z := applyExt i (goodChange P w (.all a) r c) c (fun y v => by
      change feed (i+1) (trans _ _ _ _ _ _) y = _
      rw [applyAll _ _ v _ _ _ _ l,h _ _ (feedClosed (c _) _ _) l b]; rfl)
    simpa only [change,h₀] using z
  | arr a u h g =>
    let f := fill zero i x
    have c : valid f := fillValid vz _ cx
    have h₀ : f i = x := by simp [f,fill]
    have z := applyExt i (goodChange P w (.arr a u) r c) c (fun y v => by
      change feed (i+1) (trans _ _ _ _ _ _) y = _
      rw [applyArr _ _ v _ _ _ _ _ l,g _ _ (feedClosed (c _) _ _) l b]
      apply feedEq
      intro j d
      have a' : on w (r+1) j := by
        unfold on at l ⊢
        rw [Nat.mul_add,Nat.mul_one]; omega
      exact h _ _ (v j) a' (by omega))
    simpa only [change,h₀] using z

def admissible (W : Plans) (m n : Nat) : Prop :=
  ∀ u r i, m*(r + depth u) < n → ¬ on (full m n) r i → ∀ b σ x, Closed x →
    top i (W.levels i b) u σ x →
    top i (W.levels i (!b)) u (exchange σ) (P.atGap u r i x)

theorem transfers {W m n} (aP : admissible P W m n) (u r i) {f} (c : Closed f)
    (d : m*(r + depth u) < n) {b σ}
    (t : top i (W.levels i b) u σ f) :
    top i (W.levels i (!b)) u (exchange σ) (trans P (full m n) u r i f) := by
  induction u generalizing r i f b σ with
  | var j =>
    rw [trans]
    split
    · exact t
    exact aP _ _ _ d (by assumption) _ _ _ c t
  | all u h =>
    by_cases l : on (full m n) r i
    · intro x C cx choice
      rw [applyAll _ _ cx _ _ _ _ l]
      cases i with
      | zero =>
        simp only [on,full,Nat.zero_add] at l
        rw [Nat.mul_add] at d; omega
      | succ i =>
        have q := t x (swap C) cx (by simpa using choices W choice)
        have v := h _ _ (feedClosed c _ _) d q
        rwa [exchangeFront,swapSwap] at v
    rw [dormant _ _ _ _ _ _ l]
    exact aP _ _ _ d l _ _ _ c t
  | arr a u left right =>
    by_cases l : on (full m n) r i
    · rw [depth] at d
      have da := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m
        (Nat.add_le_add_left (Nat.le_max_left (depth a+1) (depth u)) r)) d
      have du := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m
        (Nat.add_le_add_left (Nat.le_max_right (depth a+1) (depth u)) r)) d
      intro x cx px
      rw [applyArr _ _ cx _ _ _ _ _ l]
      apply right _ _ (feedClosed c _ _) du
      apply t _ (goodChange P _ _ _ cx)
      intro v hv
      obtain ⟨j,s,eq⟩ := paths W i b v hv
      have y := px (flip v) (by rw [flipLen]; exact hv)
      simp only [build,flipLen,eq] at y
      have z := left (r+1) _ (cx _)
        (by rw [show r+1+depth a = r+(depth a+1) by omega]; exact da) y
      rw [Bool.not_not,exchangeView,reversible,← s] at z
      exact z
    rw [dormant _ _ _ _ _ _ l]
    exact aP _ _ _ d l _ _ _ c t

def replaceTop (m n : Nat) (u : Ty) (x : Row) :=
  fill x n (trans P (full m n) u 0 n (x n))

theorem forces {t e d m n} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (.arr t (T t))) (l : m * depth t < n+1)
    (aP : admissible P (pairedTest t e d) m (n+1)) :
    remaining t e d n (recover d n (replaceTop P m (n+1) t (coded e n))) = bot := by
  have u := transfers P aP t 0 (n+1) (vc e n _) (by simpa using l)
    (b := true) (σ := init) (bright o c h (n+1))
  exact ErasedArguments.dark o c h (n+1) _ (closed P _ _ _ _ (vc e n _)) u

end F17.ReplacementValues
