import FrontierResearch.Scott.Case
import FrontierResearch.Positions.Relation

/-! Use decoding at the position type itself. This produces a left
inverse of the successor that respects every binary typing test. -/
namespace F17.Scott
open Tm F17.Stream Pure.Model
open Tags (ap closedAp closedVal bot cb)

def pred (n c d) := lam n (app (app (inst (app d (var 0)) n) (zero n c)) (lam n (var 0)))

/-- The other embedding needs only a closed default z:N. Its maps
are independent of any proposed c or d. -/
def project (n z) := lam (G n) (app (app (inst (var 0) n) z) (lam n (var 0)))

theorem reverse {n z} (o : Ty.ok 0 n) (a : Has 0 [] z n) :
    Embeds 0 n (G n) (inSucc n) (project n z) := by
  have v : Has 0 [G n] (var 0) (G n) := .var rfl
  refine ⟨o,goodG o,succTyped o,.lam (goodG o) (.app
    (.app (useG v o) (a.append _)) (.lam o (.var rfl))),?_⟩
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst a]
  apply Conv.trans (onSucc n _ _ _ _)
  exact Conv.beta _ _ _

variable {n c d} (u : Embeds 0 (G n) n c d)
include u

theorem predTyped : Has 0 [] (pred n c d) (.arr n n) := by
  have w : Has 0 [n] (app d (var 0)) (G n) := .app (u.decode.append _) (.var rfl)
  exact .lam u.target (.app (.app (useG w u.target) ((zeroHas u).append _))
    (.lam u.target (.var rfl)))

theorem predAt (x) :
    Conv (app (pred n c d) x)
      (app (app (inst (app d x) n) (zero n c)) (lam n (var 0))) := by
  apply Conv.trans (Conv.beta _ _ _)
  simp only [Tm.put,subst u.decode,subst (zeroHas u)]
  exact .refl

theorem atZero : Conv (app (pred n c d) (zero n c)) (zero n c) := by
  apply Conv.trans (predAt u _)
  exact (Conv.app (Conv.app (Conv.inst _ (u.atTerm _)) .refl) .refl).trans (onZero n _ _ _)

theorem retract : Embeds 0 n n (succ n c) (pred n c d) := by
  refine ⟨u.target,u.target,succHas u,predTyped u,?_⟩
  apply Conv.trans (predAt u _)
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (cancelSucc u _)) .refl) .refl)
  apply Conv.trans (onSucc n _ _ _ _)
  exact Conv.beta _ _ _

/-- Zero is outside the image even on arbitrary raw inputs. -/
theorem misses (t) : ¬ Conv (app (succ n c) t) (zero n c) := by
  intro h
  have e : ap (Raw.value (succ n c)) (Raw.value t) = Raw.value (zero n c) :=
    Tags.sound h Raw.valid Raw.valid
  apply Raw.separate (casesAtE u)
  rw [← e]
  exact fun _ ⟨l,m,k⟩ => ⟨l,m,fun a t => False.elim (k a t)⟩

theorem proper : ¬ LeftInv (succ n c) (pred n c d) :=
  fun h => misses u _ ((show Embeds 0 n n (pred n c d) (succ n c) from
    ⟨u.target,u.target,predTyped u,succHas u,h⟩).atTerm (zero n c))

theorem cancel {x} (v : Closed x) :
    ap (Raw.value (pred n c d)) (ap (Raw.value (succ n c)) x) = x := by
  have h := Tags.sound (retract u).left Raw.valid (Raw.valid.pushD v)
  simp only [Tags.val,Raw.ignore (predTyped u),Raw.ignore (succHas u)] at h
  exact h

theorem reflect {ι : Type} (p : Positions.Policy ι) {x y} (a : Closed x) (b : Closed y) :
    Positions.check p n Positions.σ (ap (Raw.value (succ n c)) x)
      (ap (Raw.value (succ n c)) y) ↔ Positions.check p n Positions.σ x y := by
  constructor
  · intro h
    have v : Closed (Raw.value (succ n c)) := closedVal _ Raw.valid Raw.valid
    have w := Positions.run (predTyped u) p _ _ (closedAp v x) (closedAp v y) h
    rw [cancel u a,cancel u b] at w
    exact w
  · exact Positions.run (succHas u) p x y a b

end F17.Scott
