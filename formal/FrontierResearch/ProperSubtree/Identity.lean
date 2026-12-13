import FrontierResearch.ProperSubtree.Approx
import FrontierResearch.ProperSubtree.Exact

/-! A mixed fixed point for the polymorphic identity type. The two
predicates only have to agree on closed inputs, not at arbitrary D. -/
namespace F17.ProperSubtree.Interval
open Pure.Model Diagonal
open Tags (Can ap bot cb cp closedAp initial)
open Interaction (recursion)

theorem low {f} (h : Closed f) (b : ordinary f) : cut 0 f = bot := by
  have e : act f vv bot = bot := (b vv validVV (by decide) bot cb).elim id id
  have z : ¬ f Tok.ground := by
    intro v
    have u : act f vv bot .ground := high (closedAp h _) (high h v _) _
    rw [e] at u
    exact u
  funext a
  exact propext ⟨fun y => False.elim (z y),fun y => False.elim y⟩

theorem approximation (n) {f} (h : Closed f) (u : U f) : L (cut n f) := by
  induction n generalizing f with
  | zero => rw [low h (pair.up _ u).1]; exact base
  | succ n ih =>
    apply pair.down
    constructor
    · intro t o e x v
      rw [elsewhere n h e v]
      exact (pair.up _ u).1 t o e x v
    intro x v y
    rw [atI n f v]
    exact ih (closedAp (closedAp h _) _) ((pair.up _ u).2 _ (closedCut n v) (ih v y))

theorem coincide {f} (h : Closed f) : U f ↔ L f := by
  refine ⟨fun u => pair.complete f ?_,inside f⟩
  intro a v
  exact ⟨_,approximation (sizeOf a) h u,smaller _ h,recover _ h a (Nat.le_refl _) v⟩

theorem fixedPoint (f) : L f ↔ F L L f := by
  refine ⟨fun y => variance inside (refl L) f (lower improved _ y),fun y => ?_⟩
  exact pair.down _ ⟨y.1,fun x h u => y.2 x h ((coincide h).mp u)⟩

def Q : Can := ⟨L,base⟩
abbrev policy := Exact.policy I Q

/-- Read the actual System F interpretation at all closed tags.
At a free tag, {bottom,x} is itself an allowed candidate. -/
theorem original (f) : Q.holds f ↔ holds policy I initial f := by
  change L f ↔ _
  rw [fixedPoint]
  constructor
  · intro v t o q k x h r
    change q.holds (act f t x)
    change q.holds x at r
    by_cases e : t = I
    · subst t
      exact (k rfl _).mpr (v.2 x h ((k rfl x).mp r))
    rcases v.1 t o e x h with a|a
    · rw [a]; exact q.base
    · rw [a]; exact r
  intro v
  constructor
  · intro t o e x h
    let b : Can := ⟨fun y => y = bot ∨ y = x,.inl rfl⟩
    exact v t o b (Exact.outside Q e _) x h (show b.holds x from .inr rfl)
  intro x h r
  exact v I Pattern.oi Q (fun _ _ => Iff.rfl) x h r

theorem solution : Exact.Solution I Q :=
  ⟨Pattern.oi,by simp [I,bare,Ty.ok],by simp [I,check],
    by simp [I,check,safe,Instances.sign],original⟩

/-- Every proper closed subtree is I. Positions of both signs are allowed. -/
theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n) (z : covers (Exact.scope I) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r :=
  Exact.noRule solution o g z p v

end F17.ProperSubtree.Interval
