import FrontierResearch.Tags.Boundary
import FrontierResearch.Tags.Witness

/-! Index n uses the first n+1 components, supplied in descending order.
A row has an irrelevant tail when observed at finite depth. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

abbrev Row := Nat → D

def zero : Row := fun _ => bot
def valid (x : Row) := ∀ i, Closed (x i)
def finite (x : D → Row) := ∀ i, Tags.Fin (fun y => x y i)
def fill (r : Row) (n : Nat) (x : D) : Row := fun i => if i = n then x else r i
def clip (n : Nat) (r : Row) : Row := fun i => if i < n then r i else bot

theorem vz : valid zero := fun _ => cb
theorem copy (x : Row) : finite (fun _ => x) := fun _ => constFin _
theorem fillValid {r x} (h : valid r) (n) (c : Closed x) : valid (fill r n x) := by
  intro i; unfold fill; split
  · exact c
  exact h i

theorem fillFin {r x} (h : finite r) (n) (c : Tags.Fin x) :
    finite (fun y => fill (r y) n (x y)) := by
  intro i
  by_cases e : i = n
  · simpa only [fill,e,if_true] using c
  simpa only [fill,e,if_false] using h i

def feed : Nat → D → Row → D
  | 0, f, _ => f
  | n+1, f, x => feed n (ap f (x n)) x

def bind : Nat → (Row → D) → D
  | 0, f => f zero
  | n+1, f => absD fun y => bind n (fun r => f (fill r n y))

theorem feedBot (n x) : feed n bot x = bot := by
  induction n with
  | zero => rfl
  | succ n h => rw [feed,Tags.apBot,h]

theorem feedClosed {f} (h : Closed f) (n x) : Closed (feed n f x) := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact ih (closedAp h _)

theorem feedFin {f x} (h : Tags.Fin f) (a : finite x) (n) :
    Tags.Fin (fun y => feed n (f y) (x y)) := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact ih (finAp h (a n))

def continuous (f : Row → D) :=
  ∀ {x}, finite x → Tags.Fin (fun y => f (x y))

theorem bindFin {f : D → Row → D} (n)
    (h : ∀ {x}, finite x → Tags.Fin (fun y => f y (x y))) :
    Tags.Fin (fun y => bind n (f y)) := by
  induction n generalizing f with
  | zero => exact h (copy zero)
  | succ n ih =>
    intro x t
    exact ih (f := fun y r => f y (fill r n (hull (dom t))))
      (fun g => h (fillFin g n (constFin _))) x (cod t)

theorem outer {f} (h : continuous f) (n) :
    Tags.Fin (fun y => bind n (fun r => f (fill r n y))) :=
  bindFin n (fun g => h (fillFin g n finId))

theorem bindClosed {f} (h : continuous f) (c : ∀ r, valid r → Closed (f r)) (n) :
    Closed (bind n f) := by
  induction n generalizing f with
  | zero => exact c _ vz
  | succ n ih =>
    exact closedAbs (outer h n) fun _ cy => ih
      (fun g => h (fillFin g n (constFin _))) (fun _ v => c _ (fillValid v n cy))

theorem evalBind {f x} (h : continuous f) (v : valid x) (n) :
    feed n (bind n f) x = f (clip n x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e : fill (clip n x) n (x n) = clip (n+1) x := by
      funext i; unfold fill clip; split
      · subst i; simp
      split <;> split <;> first | rfl | omega
    rw [feed,bind,eval (outer h n) (v n),
      ih (f := fun r => f (fill r n (x n))) (fun g => h (fillFin g n (constFin _))),e]

theorem bindEq {f g : Row → D} (h : ∀ x, valid x → f x = g x) (n) :
    bind n f = bind n g := by
  induction n generalizing f g with
  | zero => exact h _ vz
  | succ n ih =>
    exact Tags.absEq fun _ c => ih fun _ v => h _ (fillValid v n c)

theorem eta {f} (c : Closed f) (n) : bind n (feed n f) = f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bind]
    refine Eq.trans (Tags.absEq (g := ap f) ?_) (Tags.eta c)
    intro y _
    refine Eq.trans ?_ (ih (closedAp c y))
    apply bindEq
    intro x _
    rw [feed,show fill x n y n = y by simp [fill]]
    suffices ∀ (k : Nat), k ≤ n → ∀ g, feed k g (fill x n y) = feed k g x from
      this n (Nat.le_refl _) _
    intro k
    induction k with
    | zero => intros; rfl
    | succ k h =>
      intro l g
      rw [feed,feed,show fill x n y k = x k by simp [fill,show k ≠ n by omega]]
      exact h (by omega) _


def act (f x : Row) : Row := fun n => feed (n+1) (f n) x
def abstractR (f : Row → Row) : Row := fun n => bind (n+1) (fun r => f r n)

theorem actValid {f} (c : valid f) (x) : valid (act f x) :=
  fun n => feedClosed (c n) _ _

theorem actFin {f x} (p : finite f) (q : finite x) : finite (fun y => act (f y) (x y)) :=
  fun n => feedFin (p n) q _

def continuousR (f : Row → Row) := ∀ {x}, finite x → finite (fun y => f (x y))

theorem abstractFin {f : D → Row → Row} (h : ∀ {x}, finite x → finite (fun y => f y (x y))) :
    finite (fun y => abstractR (f y)) :=
  fun n => bindFin (f := fun y r => f y r n) _ (fun g => h g n)

theorem abstractValid {f} (h : continuousR f) (v : ∀ x, valid x → valid (f x)) :
    valid (abstractR f) :=
  fun n => bindClosed (f := fun r => f r n) (fun g => h g n) (fun _ p => v _ p n) _

def same (n : Nat) (x y : Row) := ∀ i, i < n → x i = y i
theorem actSame {n f g x y} (h : same n f g) (k : same n x y) :
    same n (act f x) (act g y) := by
  intro i p
  unfold act
  rw [h i p]
  suffices ∀ m, m ≤ n → ∀ z, feed m z x = feed m z y from this (i+1) p _
  intro m
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro l z
    rw [feed,feed,k m l]
    exact ih (by omega) _

theorem betaR {f x} (h : continuousR f) (c : valid x)
    (p : ∀ n r s, same n r s → same n (f r) (f s)) : act (abstractR f) x = f x := by
  funext n
  refine (evalBind (f := fun y => f y n) (fun g => h g n) c _).trans ?_
  exact p (n+1) _ _ (fun i u => by simp [clip,u]) n (by omega)

theorem etaR {f} (h : valid f) : abstractR (act f) = f :=
  funext fun n => eta (h n) _

theorem abstractEq {f g} (h : ∀ r, valid r → f r = g r) : abstractR f = abstractR g :=
  funext fun n => bindEq (fun r c => congrFun (h r c) n) _

end F17.SwappedModels
