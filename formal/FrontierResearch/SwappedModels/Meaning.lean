import FrontierResearch.SwappedModels.Row

namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

abbrev EnvR := Nat → Row
def add {α : Type} (k : Nat) (x : α) (σ : Nat → α) := fun i =>
  if i < k then σ i else if i = k then x else σ (i-1)
abbrev front {α : Type} := @add α 0

theorem next {α : Type} (k) (x y : α) (σ) :
    add (k+1) x (front y σ) = front y (add k x σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp [front,add]
    split
    · rfl
    split
    · rfl
    cases i with
    | zero => omega
    | succ i => simp

theorem head {α : Type} (x : α) (σ) : front x σ 0 = x := rfl
theorem tail {α : Type} (x : α) (σ i) : front x σ (i+1) = σ i := rfl

def tag : Ty → EnvR → Row
  | .var i, ξ => ξ i
  | _, _ => zero

def val : Tm → EnvR → EnvR → Row
  | .var i, _, ρ => ρ i
  | .app f x, ξ, ρ => act (val f ξ ρ) (val x ξ ρ)
  | .inst f a, ξ, ρ => act (val f ξ ρ) (tag a ξ)
  | .lam _ b, ξ, ρ => abstractR fun x => val b ξ (front x ρ)
  | .gen b, ξ, ρ => abstractR fun x => val b (front x ξ) ρ

def equiv (n) (ρ σ : EnvR) := ∀ i, same n (ρ i) (σ i)
def family (f : D → EnvR) := ∀ i, finite (fun x => f x i)
def good (ρ : EnvR) := ∀ i, valid (ρ i)

theorem equiv.ext {n x y ρ σ} (h : equiv n ρ σ) (c : same n x y) :
    equiv n (front x ρ) (front y σ)
  | 0 => c
  | i+1 => h i

theorem idem (n ρ) : equiv n ρ ρ := fun _ _ _ => rfl

theorem family.ext {x f} (h : family f) (c : finite x) :
    family (fun y => front (x y) (f y))
  | 0 => c
  | i+1 => h i

theorem fixed (ρ) : family (fun _ => ρ) := fun _ => copy _

theorem good.ext {x ρ} (h : good ρ) (c : valid x) :
    good (front x ρ)
  | 0 => c
  | i+1 => h i

theorem depends (t : Tm) {n ξ ζ ρ σ} (g : equiv n ξ ζ) (h : equiv n ρ σ) :
    same n (val t ξ ρ) (val t ζ σ) := by
  induction t generalizing ξ ζ ρ σ with
  | var i => exact h i
  | app _ _ p q => exact actSame (p g h) (q g h)
  | inst _ a p =>
    apply actSame (p g h)
    cases a with
    | var i => exact g i
    | _ => exact fun _ _ => rfl
  | lam _ _ p =>
    intro i l
    exact bindEq (fun x _ => p g (h.ext (x := x) (fun _ _ => rfl)) i l) _
  | gen _ p =>
    intro i l
    exact bindEq (fun x _ => p (g.ext (x := x) (fun _ _ => rfl)) h i l) _

theorem finiteVal (t : Tm) {ξ ρ} (g : family ξ) (h : family ρ) :
    finite (fun y => val t (ξ y) (ρ y)) := by
  induction t generalizing ξ ρ with
  | var i => exact h i
  | app _ _ p q => exact actFin (p g h) (q g h)
  | inst _ a p =>
    apply actFin (p g h)
    cases a with
    | var i => exact g i
    | _ => exact copy _
  | lam _ _ p => exact abstractFin (fun c => p g (h.ext c))
  | gen _ p => exact abstractFin (fun c => p (g.ext c) h)

theorem lamC (t ξ ρ) : continuousR (fun x => val t ξ (front x ρ)) :=
  fun c => finiteVal t (fixed _) ((fixed _).ext c)
theorem genC (t ξ ρ) : continuousR (fun x => val t (front x ξ) ρ) :=
  fun c => finiteVal t ((fixed _).ext c) (fixed _)

theorem validVal (t : Tm) {ξ ρ} (g : good ξ) (h : good ρ) :
    valid (val t ξ ρ) := by
  induction t generalizing ξ ρ with
  | var i => exact h i
  | app _ _ p _ | inst _ _ p => exact actValid (p g h) _
  | lam _ _ p => exact abstractValid (lamC _ _ _) (fun _ c => p g (h.ext c))
  | gen _ p => exact abstractValid (genC _ _ _) (fun _ c => p (g.ext c) h)

theorem lam (t b ξ ρ) {x} (c : valid x) :
    act (val (.lam t b) ξ ρ) x = val b ξ (front x ρ) :=
  betaR (lamC _ _ _) c fun n _ _ v => depends b (idem n _) ((idem n _).ext v)

theorem gen (b ξ ρ) {x} (c : valid x) :
    act (val (.gen b) ξ ρ) x = val b (front x ξ) ρ :=
  betaR (genC _ _ _) c fun n _ _ v => depends b ((idem n _).ext v) (idem n _)

end F17.SwappedModels
