import FrontierResearch.SystemF

namespace F17
open Tm

theorem Has.append {n Γ t a} (h : Has n Γ t a) (Δ : List Ty) :
    Has n (Γ ++ Δ) t a := by
  induction h generalizing Δ with
  | var h =>
    apply Has.var
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).choose, h]
  | app _ _ hf hx => exact .app (hf Δ) (hx Δ)
  | lam h _ hb => exact .lam h (hb Δ)
  | inst _ h hf => exact .inst (hf Δ) h
  | gen _ hb => apply Has.gen; rw [List.map_append]; exact hb _

def P (t : Ty) := Ty.all (.arr (.var 0) (t.liftAt 0))
def I := Ty.all (.arr (.var 0) (.var 0))
def ident := gen (lam (.var 0) (var 0))
def K (t : Ty) := lam t (gen (lam (.var 0) (var 1)))
def E (t : Ty) := lam (P t) (app (inst (var 0) I) ident)
def comp (a : Ty) (g f : Tm) := lam a (app g (app f (var 0)))

theorem Ty.up {t : Ty} {n : Nat} (h : t.ok n) (k : Nat) : (t.liftAt k).ok (n+1) := by
  induction t generalizing n k with
  | var i => simp only [Ty.ok] at h; simp only [liftAt, Ty.ok]; split <;> omega
  | arr a b ha hb => exact ⟨ha h.1 k, hb h.2 k⟩
  | all b hb => exact hb (n := n+1) h (k+1)

theorem Pok {n t} (h : Ty.ok n t) : (P t).ok n := ⟨Nat.zero_lt_succ n, Ty.up h 0⟩

theorem Ktyped {n t} (h : Ty.ok n t) : Has n [] (K t) (.arr t (P t)) :=
  .lam h (.gen (.lam (Nat.zero_lt_succ n) (.var rfl)))

theorem Etyped {n t} (h : Ty.ok n t) : Has n [] (E t) (.arr (P t) t) := by
  have hi : Ty.ok n I := ⟨Nat.zero_lt_succ n, Nat.zero_lt_succ n⟩
  have hf : Has n [P t] (var 0) (P t) := .var rfl
  have ht := Has.inst hf hi
  change Has _ _ _ (.arr I (Ty.put 0 I (t.liftAt 0))) at ht
  rw [Ty.cancel] at ht
  exact .lam (Pok h) (.app ht (.gen (.lam (Nat.zero_lt_succ n) (.var rfl))))

theorem compTyped {n a b c g f} (ha : Ty.ok n a)
    (hg : Has n [] g (.arr b c)) (hf : Has n [] f (.arr a b)) :
    Has n [] (comp a g f) (.arr a c) :=
  .lam ha (.app (hg.append [a]) (.app (hf.append [a]) (.var rfl)))

theorem compApply {a : Ty} {g f : Tm} (hg : g.bound 0) (hf : f.bound 0) (x : Tm) :
    Conv (app (comp a g f) x) (app g (app f x)) := by
  apply Conv.trans (Conv.beta _ _ x)
  rw [put, untouched hg, put, untouched hf]
  exact .refl

def LeftInv (d c : Tm) := Conv (app d (app c (var 0))) (var 0)

structure Embeds (n : Nat) (a b : Ty) (c d : Tm) : Prop where
  source : a.ok n
  target : b.ok n
  code : Has n [] c (.arr a b)
  decode : Has n [] d (.arr b a)
  left : LeftInv d c

theorem Embeds.atTerm {n a b c d} (h : Embeds n a b c d) (x : Tm) :
    Conv (app d (app c x)) x := by
  have e := Conv.replace h.left a x
  change Conv (app (put 0 x d) (app (put 0 x c) x)) x at e
  rw [untouched (k := 0) h.decode.bound, untouched (k := 0) h.code.bound] at e
  exact e

theorem reverseEmbedding {n t} (h : Ty.ok n t) : Embeds n t (P t) (K t) (E t) := by
  refine ⟨h, Pok h, Ktyped h, Etyped h, ?_⟩
  unfold LeftInv E K
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.app (Conv.inst I (Conv.beta t _ (var 0))) .refl)
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  exact Conv.beta _ _ _

def S (t : Ty) (c : Tm) := comp t c (K t)
def L (t : Ty) (d : Tm) := comp t (E t) d

theorem selfEmbedding {n t c d} (h : Embeds n (P t) t c d) :
    Embeds n t t (S t c) (L t d) := by
  have r := reverseEmbedding h.target
  refine ⟨h.target, h.target, compTyped h.target h.code r.code,
    compTyped h.target r.decode h.decode, ?_⟩
  exact (compApply r.decode.bound h.decode.bound _).trans
    ((Conv.app .refl ((Conv.app .refl (compApply h.code.bound r.code.bound _)).trans
      (h.atTerm _))).trans r.left)

/-- A reverse law for these particular composites would make K E the identity. -/
theorem cancelOuter {n t c d} (h : Embeds n (P t) t c d)
    (rev : LeftInv (S t c) (L t d)) : LeftInv (K t) (E t) := by
  have r := reverseEmbedding h.target
  have m := selfEmbedding h
  have z := Embeds.atTerm (c := L t d) (d := S t c)
    (n := n) (a := t) (b := t) ⟨h.target, h.target, m.decode, m.code, rev⟩ (app c (var 0))
  have zl : Conv (app (L t d) (app c (var 0))) (app (E t) (var 0)) :=
    (compApply r.decode.bound h.decode.bound _).trans (.app .refl h.left)
  have zs : Conv (app (S t c) (app (L t d) (app c (var 0))))
      (app c (app (K t) (app (E t) (var 0)))) :=
    (compApply h.code.bound r.code.bound _).trans (.app .refl (.app .refl zl))
  exact (h.atTerm _).symm.trans ((Conv.app .refl (zs.symm.trans z)).trans h.left)

theorem collapse {t} (h : LeftInv (K t) (E t)) :
    Conv (app (inst (var 0) I) (var 1)) (app (inst (var 0) I) (var 2)) := by
  have p (i : Nat) : Conv (app (inst (var 0) I) (var i)) (app (inst (var 0) I) ident) := by
    apply Conv.trans (Conv.app (.inst I (Conv.symm h)) .refl)
    apply Conv.trans (Conv.app (.inst I (.app .refl (Conv.beta _ _ _))) .refl)
    apply Conv.trans (Conv.app (.inst I (Conv.beta _ _ _)) .refl)
    apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
    exact Conv.beta _ _ _
  exact (p 1).trans (p 2).symm

end F17
