import FrontierResearch.ErasedArguments.Menus

/-! The same experiment must distinguish a single change at the top,
even though every shorter local interpretation sees the identity. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open Tags (Can codes)
open FiniteSpecialisation.Relative (T a)

variable {t : Ty} {e d : Tm}

theorem atCarrier (c : Has 0 [] e (.arr (T t) t)) (n W) {x} (v : valid x)
    (p : pass n W (T t) init x) : pass n W t init (mapTerm e x) :=
  applyAt (typed c clean (clean.ext v) (allowedInit _ _) (by intro i a l; simp at l)) v p

/-- The unaltered part of the encoder row works in every lower plan. -/
theorem belowCode (c : Has 0 [] e (.arr (T t) t)) {n i} (l : i ≤ n) (W) :
    pass i W t init (coded e n) := by
  apply atCarrier c _ _ (vi n)
  apply changeBelow (allZero _ _ _ _)
  intro j hj
  simp [input,fill,show j ≠ n+1 by omega]

theorem plug (c : Has 0 [] e (.arr (T t) t)) {n W z} (h : J (n+1) W t z) :
    pass (n+1) W t init (fill (coded e n) (n+1) z) := by
  apply together
  · simpa [fill] using h
  intro b
  exact changeBelow (belowCode c (Nat.le_refl _) _) (fun i l => by
    simp [fill,show i ≠ n+1 by omega])

theorem dark (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (.arr t (T t))) (n) :
    ∀ z, Closed z → J n (plans t e d n false) t z → checkAt t e d n z = bot := by
  induction n with
  | zero =>
    intro z _ hz
    exact initDark o (by intro i l; omega) hz
  | succ n ih =>
    intro z cz hz
    let W := plans t e d (n+1) false
    have dec : pass (n+1) W (.arr t (T t)) init (fixedD d n) :=
      typed h clean (clean.ext (vi n)) (allowedInit _ _) (by intro i a l; simp at l)
    have v := root (applyAt dec (fillValid (vc _ _) _ cz) (plug c hz))
    have q := v _ _ (litValid _) (yes _ _) _ (vk n) (admits ih)
    change response e d n z = bot ∨ remaining t e d n (response e d n z) = bot at q
    change remaining t e d n (response e d n z) = bot
    rcases q with q|q
    · rw [remaining,q,attemptBot]
      exact ih _ cb (Can.base _)
    exact q

theorem bright (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (.arr t (T t))) (n) :
    J n (plans t e d n true) t (value t e n) := by
  induction n with
  | zero => exact (bitAt o _).mpr rfl
  | succ n ih =>
    exact root (x := coded e n) (atCarrier c _ _ (vi n)
      (isolated (lights (dark o c h n _ cb (Can.base _)) ih)))

/-- No equation is assumed for this direction. -/
theorem after (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] d (.arr t (T t))) {m n} (l : m * depth t < n+1) :
    checkAt t e d (n+1) (alter (full m (n+1)) t (coded e n) (n+1)) = bot :=
  dark o c h _ _ (runValid clean (argsGood _) _ _ _ _ _)
    (shift (pairedTest t e d) (vc e n) l true (bright o c h _))

theorem idemRow (n r) : same n r r := fun _ _ => rfl

theorem actual (m n t e d) :
    checkAt t e d (n+1) (alter (full m (n+1)) t (coded e n) (n+1)) =
    remaining t e d n (recover d n (alter (full m (n+1)) t (coded e n))) := by
  let x := alter (full m (n+1)) t (coded e n)
  have s : same (n+2) (fill (coded e n) (n+1) (x (n+1))) x := by
    intro i hi
    unfold fill
    split
    · subst i; rfl
    exact (unaltered m (n+1) t (vc e n) i (by omega)).symm
  exact congrArg (remaining t e d n)
    (actSame (actSame (actSame (idemRow _ (fixedD d n)) s) (idemRow _ (lit (n+1)))) (idemRow _ (fixedK n))
      (n+1) (Nat.lt_succ_self _))

theorem contrast (s : Embeds 0 (T t) t e d) {m n} (l : m * depth t < n+1) :
    remaining t e d n (recover d n (coded e n)) = codes.get 1 ∧
    remaining t e d n (recover d n (alter (full m (n+1)) t (coded e n))) = bot := by
  refine ⟨?_,(actual m n t e d).symm.trans (after s.target s.code s.decode l)⟩
  rw [rawResponse s,remaining,fixedResult,unchanged s]

end F17.ErasedArguments
