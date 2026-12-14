import FrontierResearch.DelayedInput.Typing

namespace F17.DelayedInput
open Pure.Model Tags Tm
open SelectedCalls (Sel child zero validZero)
open SelectedAnswers (Y)

def payload := point (.arr [] (.arr [gate] .ground))
def inputs := push payload zero
def env := push hval inputs
def choices : Types := fun _ => delay 0

theorem inputsValid : Valid inputs := validZero.pushD (cp _)
theorem envValid : Valid env := inputsValid.pushD (cp _)

theorem payloadPass (b σ i) : (read (P b) σ).mem i payload := by
  refine ⟨cp _,?_⟩
  intro l e c
  rw [payload,supply _ _ (codes.valid l) (by simp [Fits])]
  refine ⟨cp _,?_⟩
  intro j _ x hx
  have no : ¬ Fits x [gate] := fun u => c.avoid hx (u gate (by simp))
  rw [miss _ _ (c.closed hx) no]
  exact (read (Ty.liftAt 0 b) (add 0 c σ)).base j

/-- At the current stage use a fresh candidate that admits v only later. -/
theorem selected {i σ u} (hu : (read Sel σ).mem i u) (t : Ty) :
    ap (ap u (tag t zero)) payload = bot := by
  have e : tag t zero = codes.get 0 := by cases t <;> rfl
  rw [e]
  exact now ((hu.2 0 (.inl rfl) (delay (i+1))).2 i (Nat.le_refl _) _
    (payloadPass _ _ i))

-- In h,p,Γ and, under the binder, u,h,p,Γ.
def offer (t : Ty) := lam Sel (app (var 1) (child (var 0) t (var 2)))
def use (t : Ty) (m : Tm) := app (m.liftAt 0) (offer t)
def feed (t : Ty) := app (inst (var 1) (.arr t Y)) (var 0)
def target (t : Ty) := app (var 0) (feed t)
def answers := Ty.arr Sel Y

theorem asleep : ap hval bot = bot :=
  miss [token 0] .ground cb (fun q => q (token 0) (by simp))

theorem offerPass (i t) :
    (read answers choices).mem i (val (offer t) zero env) := by
  refine ⟨closedVal _ validZero envValid,?_⟩
  intro j _ u hu
  rw [offer,val,eval (finVal _ (fixed zero) (change env)) ((read Sel choices).closed hu)]
  change (choices 0).mem j (ap hval (ap (ap u (tag t zero)) payload))
  rw [selected hu,asleep]
  exact (choices 0).base _

theorem usable {n t Γ m b} (hm : Has n (P t :: Γ) m (.arr answers b)) :
    (read b choices).mem 0 (val (use t m) zero env) := by
  have p : FitsAt choices 0 (P t :: Γ) inputs := by
    intro j a ha
    cases j with
    | zero => simp at ha; subst a; exact payloadPass _ _ _
    | succ j => exact (read a choices).base _
  have w : Allowed codes legal zero := fun _ => ⟨0,.inl rfl,rfl⟩
  have a := typed hm validZero inputsValid w p
  have e : val (Tm.liftAt 0 m) zero env = val m zero inputs := by
    rw [env,← insert_zero,upTm]
  rw [use,val,e]
  exact a.2 0 (Nat.le_refl _) _ (offerPass 0 t)

theorem awake (t) : val (feed t) zero env = point .ground := by
  change ap (ap payload bot) hval = _
  have e : Fits hval [gate] := by
    intro u m
    rw [List.mem_singleton] at m
    subst u
    exact Ent.refl
  rw [payload,supply _ _ cb (by simp [Fits]),supply _ _ (show Closed hval from cp _) e]

theorem fired (t) : val (target t) zero env = point .ground := by
  have e : Fits (point .ground) [token 0] := by
    intro u m
    rw [List.mem_singleton] at m
    subst u
    exact topValue
  rw [target,val,awake]
  exact supply _ _ (cp _) e

/-- The failure occurs already at the payload, before applying h again. -/
theorem noFeed {n t Γ m} (hm : Has n (P t :: Γ) m (.arr answers t)) :
    ¬ Conv (use t m) (feed t) := by
  intro eq
  have e := usable hm
  rw [sound eq validZero envValid,awake] at e
  exact (read t choices).avoid e topGate

theorem impossible {n t Γ m} (hm : Has n (P t :: Γ) m (.arr answers Y)) :
    ¬ Conv (use t m) (target t) := by
  intro eq
  have e := usable hm
  rw [sound eq validZero envValid,fired] at e
  exact (read Y choices).avoid e topGate

end F17.DelayedInput
