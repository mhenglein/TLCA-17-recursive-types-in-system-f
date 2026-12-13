import FrontierResearch.Model
import FrontierResearch.SystemF

/-! Two environments, one for type tags and one for term arguments.
A nonvariable type always has the default tag. -/
namespace F17.Tags
open Pure.Model

def bot : D := fun _ => False
theorem cb : Closed bot := fun _ _ _ h => h

def ap (f x : D) : D := fun a => ∃ us, f (.arr us a) ∧ Fits x us
def absD (f : D → D) : D := fun a => f (hull (dom a)) (cod a)
def tag : Ty → Env → D
  | .var i, ξ => ξ i
  | _, _ => bot

def val : Tm → Env → Env → D
  | .var i, _, ρ => ρ i
  | .app f x, ξ, ρ => ap (val f ξ ρ) (val x ξ ρ)
  | .inst f t, ξ, ρ => ap (val f ξ ρ) (tag t ξ)
  | .lam _ b, ξ, ρ => absD (fun X => val b ξ (push X ρ))
  | .gen b, ξ, ρ => absD (fun X => val b (push X ξ) ρ)

def Fin (f : D → D) := ∀ X a, FiniteAt X (fun Y => f Y a)
def Family (g : D → Env) := ∀ i, Fin (fun X => g X i)

theorem constFin (x : D) : Fin (fun _ => x) :=
  fun _ _ e => ⟨[], by simp [Fits], fun _ _ => e⟩

theorem fixed (ξ : Env) : Family (fun _ => ξ) := fun _ => constFin _

theorem change (ξ : Env) : Family (fun X => push X ξ)
  | 0 => fun _ a e => ⟨[a], by simpa [Fits,push] using e, fun _ h => h a (by simp)⟩
  | i+1 => constFin (ξ i)

theorem Family.ext {g : D → Env} (h : Family g) (x) : Family (fun Y => push x (g Y))
  | 0 => constFin x
  | i+1 => h i

theorem finAp {f x : D → D} (hf : Fin f) (hx : Fin x) : Fin (fun Y => ap (f Y) (x Y)) := by
  rintro X a ⟨us,h,k⟩
  obtain ⟨ws,hw,s⟩ := both (hf X (.arr us a)) (many (p := x) (hx X) us) ⟨h,k⟩
  exact ⟨ws,hw,fun Y hy => ⟨us,s Y hy⟩⟩

theorem finVal (m : Tm) {g r} (hg : Family g) (hr : Family r) :
    Fin (fun X => val m (g X) (r X)) := by
  induction m generalizing g r with
  | var i => exact hr i
  | app f x hf hx => exact finAp (hf hg hr) (hx hg hr)
  | inst f t hf =>
    refine finAp (hf hg hr) (x := fun Y => tag t (g Y)) ?_
    cases t with
    | var i => exact hg i
    | _ => exact constFin bot
  | lam _ b hb => exact fun X a => hb hg (hr.ext (hull (dom a))) X (cod a)
  | gen b hb => exact fun X a => hb (hg.ext (hull (dom a))) hr X (cod a)

theorem Fin.mono {f} (h : Fin f) {x y : D} (le : ∀ a, x a → y a) {a} (hx : f x a) : f y a := by
  obtain ⟨us,k,s⟩ := h x a hx
  exact s y (fun u m => le u (k u m))

theorem closedAp {f : D} (h : Closed f) (x) : Closed (ap f x) := by
  rintro a b e ⟨us,g,z⟩
  exact ⟨us,h (Ent.arrow (a := .arr us a) (b := .arr us b) (fun u m => ⟨u,m,.refl⟩) e) g,z⟩

theorem closedAbs {f : D → D} (h : Fin f) (k : ∀ x, Closed x → Closed (f x)) :
    Closed (absD f) := by
  intro a b e ha
  apply k _ (closedHull (dom b)) (view e).2
  exact h.mono (x := hull (dom a)) (fun _ m => extend (closedHull _) (view e).1 m) ha

theorem closedVal (m : Tm) {ξ ρ} (g : Valid ξ) (r : Valid ρ) : Closed (val m ξ ρ) := by
  induction m generalizing ξ ρ with
  | var i => exact r i
  | app f x hf _ | inst f x hf => exact closedAp (hf g r) _
  | lam _ b hb => exact closedAbs (finVal b (fixed ξ) (change ρ)) (fun _ h => hb g (r.pushD h))
  | gen b hb => exact closedAbs (finVal b (change ξ) (fixed ρ)) (fun _ h => hb (g.pushD h) r)

theorem eval {f : D → D} (hf : Fin f) {x} (hx : Closed x) : ap (absD f) x = f x := by
  funext a
  apply propext
  constructor
  · rintro ⟨us,k,h⟩
    exact hf.mono (x := hull us) (fun _ m => extend hx h m) k
  · intro h
    obtain ⟨us,k,s⟩ := hf x a h
    exact ⟨us,s _ (fun _ m => member m),k⟩

theorem eta {x} (h : Closed x) : absD (ap x) = x :=
  funext fun a => propext (etaSem h a)

end F17.Tags
