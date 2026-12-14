import FrontierResearch.FamilyTraces.Trace

/-! Closed inhabited types. At a node a program may exchange the two continuations and apply the same involution under each. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open Tm
def Kt (a : Ty) := Ty.arr a I
def pair (a : Ty) := Ty.arr (Kt a) (.arr (Kt a) I)

def U : Nat → Ty
  | 0 => Kt I
  | n+1 => pair (U n)

theorem io : I.ok 0 := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
theorem ko {a : Ty} (h : a.ok 0) : (Kt a).ok 0 := ⟨h,io⟩
theorem po {a : Ty} (h : a.ok 0) : (pair a).ok 0 := ⟨ko h,ko h,io⟩
theorem uo (n) : (U n).ok 0 := by
  induction n with
  | zero => exact ko io
  | succ n h => exact po h

def unitTm := gen (lam (.var 0) (var 0))
theorem inhabited (n) : ∃ v, Has 0 [] v (U n) := by
  have h (Γ) : Has 0 Γ unitTm I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
  cases n with
  | zero => exact ⟨_,.lam io (h _)⟩
  | succ n => exact ⟨_,.lam (ko (uo n)) (.lam (ko (uo n)) (h _))⟩

def pass (a : Ty) (f : Tm) (i : Nat) := lam a (app (var i) (app f (var 0)))
def turn (a : Ty) (f : Tm) (flip : Bool) :=
  lam (pair a) (lam (Kt a) (lam (Kt a)
    (app (app (var 2) (pass a f (if flip then 1 else 2))) (pass a f (if flip then 2 else 1)))))

theorem hasTurn {a f} (h : Embeds 0 a a f f) (b) :
    Has 0 [] (turn a f b) (.arr (pair a) (pair a)) := by
  have v := h.code.append [a,Kt a,Kt a,pair a]
  have l : Has 0 [Kt a,Kt a,pair a] (pass a f 2) (Kt a) :=
    .lam h.source (.app (.var (a := Kt a) rfl) (.app v (.var rfl)))
  have r : Has 0 [Kt a,Kt a,pair a] (pass a f 1) (Kt a) :=
    .lam h.source (.app (.var (a := Kt a) rfl) (.app v (.var rfl)))
  have y : Has 0 [Kt a,Kt a,pair a] (var 2) (pair a) := .var rfl
  refine .lam (po h.source) (.lam (ko h.source) (.lam (ko h.source) ?_))
  cases b
  · exact .app (.app y l) r
  exact .app (.app y r) l

variable {a : Ty} {f : Tm}

def follow (a) (f : Tm) (i : Nat) := lam a (app (pass a f (i+1)) (app f (var 0)))

theorem twice (h : Embeds 0 a a f f) (i) : Conv (follow a f (i+1)) (var i) := by
  refine Conv.trans (.lam _ ((Conv.beta _ _ _).trans ?_)) (Conv.eta _ _)
  simp only [put,liftAt,Stream.subst h.code]
  exact .app .refl (h.atTerm _)

theorem turnBack (h : Embeds 0 a a f f) (b : Bool) :
    LeftInv (turn a f b) (turn a f b) := by
  cases b <;> apply Conv.trans (Conv.beta _ _ _)
  all_goals
    simp [put,liftAt,Stream.still h.code,Stream.subst h.code,turn,pass]
    apply Conv.trans _ (Conv.eta (Kt a) (var 0))
    apply Conv.lam
    apply Conv.trans _ (Conv.eta (Kt a) (app (var 1) (var 0)))
    apply Conv.lam
    apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
    simp [put,liftAt,Stream.subst h.code]
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    simp [put,liftAt,Stream.still h.code,Stream.subst h.code]
    apply Conv.trans (Conv.beta _ _ _)
    simp [put,liftAt,Stream.still h.code,Stream.subst h.code]
    exact .app (.app .refl (twice h 1)) (twice h 0)

theorem iso (h : Embeds 0 a a f f) (b) :
    Embeds 0 (pair a) (pair a) (turn a f b) (turn a f b) :=
  ⟨po h.source,po h.source,hasTurn h b,hasTurn h b,turnBack h b⟩

def same (a : Ty) := Tm.lam a (.var 0)

theorem sameIso (ok : a.ok 0) : Embeds 0 a a (same a) (same a) :=
  ⟨ok,ok,.lam ok (.var rfl),.lam ok (.var rfl), (Conv.beta _ _ _).trans (.beta _ _ _)⟩

end F17.FamilyTraces
