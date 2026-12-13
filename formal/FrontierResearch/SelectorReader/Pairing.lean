import FrontierResearch.SelectorReader.Law

/-! Positive control for #62. Ordinary open recovery alone suffices.
The result is uniform in the two maps. No assumption about recursion. -/
namespace F17.SelectorReader.Pairing
open Tm
open F17.Stream (subst)
open Pure.Model (Valid)

def bit := Ty.all (.arr (.var 0) (.arr (.var 0) (.var 0)))
def pick (i) := gen (lam (.var 0) (lam (.var 0) (var i)))
def choose (t) := lam bit (app (app (inst (var 0) t) (var 2)) (var 1))
def pair (t c) := lam t (lam t (app c (choose t)))
def get (t d i) := lam t (app (app d (var 0)) (pick i))
def xy (t c) := app (app (pair t c) (var 1)) (var 0)
def proj (t c d i) := app (get t d i) (xy t c)

variable {t : Ty} {c d : Tm}

theorem typed (o : t.ok 0) (hc : Has 0 [] c (.arr (.arr bit t) t))
    (hd : Has 0 [] d (.arr t (.arr bit t))) :
    Has 0 [] (pair t c) (.arr t (.arr t t)) ∧
    Has 0 [] (get t d 1) (.arr t t) ∧ Has 0 [] (get t d 0) (.arr t t) := by
  have e (i) (v : Has 0 [] (pick i) bit) : Has 0 [] (get t d i) (.arr t t) :=
    .lam o (.app (.app (hd.append _) (.var rfl)) (v.append _))
  refine ⟨.lam o (.lam o (.app (hc.append _) (.lam ?_ ?_))),
    e 1 (.gen (.lam (Nat.zero_lt_succ _) (.lam (Nat.zero_lt_succ _) (.var rfl)))),
    e 0 (.gen (.lam (Nat.zero_lt_succ _) (.lam (Nat.zero_lt_succ _) (.var rfl))))⟩
  · simp [bit,Ty.ok]
  have b : Has 0 [bit,t,t] (var 0) bit := .var rfl
  have f : Has 0 [bit,t,t] (inst (var 0) t) (.arr t (.arr t t)) := .inst b o
  exact .app (.app f (.var rfl)) (.var rfl)

theorem unpack (hc : Has 0 [] c (.arr (.arr bit t) t)) :
    Conv (xy t c) (app c (choose t)) := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  simp only [put,subst hc]
  apply Conv.trans (Conv.beta _ _ _)
  simp only [put,subst hc]
  exact .refl

theorem openPair (hc : Has 0 [] c (.arr (.arr bit t) t))
    (hd : Has 0 [] d (.arr t (.arr bit t)))
    (h : Conv (app d (app c (var 0))) (var 0)) :
    Conv (proj t c d 1) (var 1) ∧ Conv (proj t c d 0) (var 0) := by
  have p := h.replace (.arr bit t) (choose t)
  simp only [put,subst hc,subst hd] at p
  have e (i) (v : i = 1 ∨ i = 0) : Conv (proj t c d i) (app (choose t) (pick i)) := by
    apply Conv.trans (Conv.beta _ _ _)
    simp only [put,subst hd]
    apply Conv.app ((Conv.app .refl (unpack hc)).trans p)
    rcases v with rfl|rfl <;> exact .refl
  constructor
  · exact (e 1 (.inl rfl)).trans ((Conv.beta _ _ _).trans ((Conv.app
      (Conv.app (Conv.betaTy _ _) .refl) .refl).trans
      ((Conv.app (Conv.beta _ _ _) .refl).trans (Conv.beta _ _ _))))
  exact (e 0 (.inr rfl)).trans ((Conv.beta _ _ _).trans ((Conv.app
    (Conv.app (Conv.betaTy _ _) .refl) .refl).trans
    ((Conv.app (Conv.beta _ _ _) .refl).trans (Conv.beta _ _ _))))

theorem model (hc : Has 0 [] c (.arr (.arr bit t) t))
    (hd : Has 0 [] d (.arr t (.arr bit t)))
    (h : Conv (app d (app c (var 0))) (var 0)) {ξ ρ} (g : Valid ξ) (r : Valid ρ) :
    val (proj t c d 1) ξ ρ = ρ 1 ∧ val (proj t c d 0) ξ ρ = ρ 0 :=
  ⟨sound (openPair hc hd h).1 g r,sound (openPair hc hd h).2 g r⟩

end F17.SelectorReader.Pairing
