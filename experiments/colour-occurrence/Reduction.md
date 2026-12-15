# Preserve the coloured typing through both reductions and terminal turns

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Checking

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

theorem localStep {v x l u} {a : D v} {b : Deck l} {e : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape e} {w : Rack d}
    (h : Hop k s t w) {c y z} (g : Checked c k y) (p : Carries c s y z) :
    ∃ y', Checked c t y' ∧ Carries c w y' z := by
  cases h with
  | fetch =>
    cases g with
    | code typed _ env =>
      cases typed with
      | var atI => exact ⟨_,env 0 _ _ atI,p⟩
  | app =>
    cases g with
    | code typed valid env =>
      cases typed with
      | app l r => exact ⟨_,.code l valid env,.arg (.code r valid (fun _ => env _)) p⟩
  | lam =>
    cases g with
    | code typed valid env =>
      cases typed with
      | lam _ body =>
        cases p with
        | arg a rest =>
          refine ⟨_,.code body valid ?_,rest⟩
          intro l i b e
          cases i with
          | zero =>
            have v := Option.some.inj e
            subst b
            exact a
          | succ j => exact env l j _ e
  | @inst _ a _ _ _ _ _ q u =>
    cases g with
    | code typed v env =>
      cases typed with
      | inst t _ =>
        refine ⟨_,.code t v env,.inst ?_ ?_ ?_⟩
        · rw [taggedRead]; exact K.well v.1 _ _ _
        · rw [taggedRead]; exact v.allowed a
        · unfold instAt at p
          rw [K.instRead] at p
          rw [taggedRead,K.openRead v.1]
          exact p
  | @gen b _ _ _ _ _ _ q u _ w =>
    cases g with
    | code typed v env =>
      cases typed with
      | gen body =>
        cases p with
        | inst ok right rest =>
          refine ⟨_,.code body (v.save ok right) ?_,?_⟩
          · intro l i t atI
            rw [List.getElem?_map] at atI
            obtain ⟨a,y,rfl⟩ := Option.map_eq_some_iff.mp atI
            unfold instAt K.at0
            rw [paintsSave,K.liftRead]
            exact env l i a y
          · unfold instAt K.at0
            rw [paintsSave]
            rw [K.openRead v.1] at rest
            exact rest

theorem unRx {a : A} {i} : a ≠ .rx i a := by
  intro e
  have h := congrArg sizeOf e
  simp at h

theorem different {c a b} {x : Paint a} {y : Paint b} (h : Link c x y) : a ≠ b := by
  intro e
  subst b
  obtain ⟨_,e,_⟩ := h
  exact e.elim unRx unRx

theorem uniqueRx {c i a} {x : Paint (.rx i a)} {y : Paint a} (h : Link c x y) :
    paint c x = K.move (c.bit i) (paint c y) := by
  obtain ⟨j,r|r,e⟩ := h
  · cases r; exact e
  · have h := congrArg sizeOf r
    simp at h
    omega

theorem turnStep {l u r} {z : Deck l} {b : Deck u} {p : Rack z} {q : Rack b}
    {c a t w} {x : Paint a} {y : Paint t}
    (e : Ending (_a:=a) (_b:=t) z b) (f : Finish r p q) (l : Link c x y)
    (h : Carries c p (paint c y) w) : Carries c q (paint c x) w := by
  cases e with
  | keep => exact False.elim (different l rfl)
  | down =>
    cases f
    exact .down (by rw [uniqueRx l,K.twice]; exact h)
  | cancel =>
    cases f
    cases h with
    | down h => rw [uniqueRx (swapLink l),K.twice] at h; exact h
  | up =>
    cases f
    exact .up (by rw [uniqueRx (swapLink l)] at h; exact h)

end Colour117
````
