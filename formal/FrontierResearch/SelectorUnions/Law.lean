import FrontierResearch.SelectorUnions.Recovery
import FrontierResearch.ProperSubtree.Exact

/-! One exact candidate at K. The admissible candidates at every other
tag are unchanged until the single guard is added at N. -/
namespace F17.SelectorUnions
open Pure.Model Diagonal ProperSubtree
open Tags (Can ap bot initial)
open Interaction (recursion)

def Q : Can := ⟨L,pair.complete.base⟩
abbrev policy := Exact.policy K Q

theorem ok : K.ok 0 := by simp [K,Selector.K,Ty.ok]

theorem original (f) : Q.holds f ↔ holds policy K initial f := by
  change L f ↔ _
  rw [fixedPoint]
  constructor
  · intro v t o q k x h r y c s
    change q.holds (act f t x y)
    change q.holds x at r
    change q.holds y at s
    by_cases e : t = K
    · subst t
      exact (k rfl _).mpr (v.2 x y h c ((k rfl x).mp r) ((k rfl y).mp s))
    rcases v.1 t o e x y h c with a|a|a
    · rw [a]; exact q.base
    · rw [a]; exact r
    · rw [a]; exact s
  intro v
  constructor
  · intro t o e x y h c
    let b : Can := ⟨fun z => z = bot ∨ z = x ∨ z = y,.inl rfl⟩
    exact v t o b (Exact.outside Q e _) x h (show b.holds x from .inr (.inl rfl))
      y c (show b.holds y from .inr (.inr rfl))
  intro x y h c r s
  exact v K ok Q (fun _ _ => Iff.rfl) x h r y c s

theorem solution : Exact.Solution K Q :=
  ⟨ok,by simp [K,Selector.K,bare,Ty.ok],by simp [K,Selector.K,check],
    by simp [K,Selector.K,check,safe,Instances.sign],original⟩

/-- The *same* cuts recover K in both policies. No separate choice of
a fixed point after adding the guard is required. -/
theorem recoveryBoth {n w} (d : n ≠ K) (e : w ≠ Fibre.hi) {f} (h : Closed f) :
    (holds policy K initial f ↔ holds (add policy n w) K initial f) ∧
    (holds policy K initial f → Increasing (fun j => cut j f) ∧
      limit (fun j => cut j f) = f ∧ ∀ j, holds policy K initial (cut j f) ∧
        holds (add policy n w) K initial (cut j f)) := by
  have g := Exact.guarded solution d e
  refine ⟨(original f).symm.trans (g f),fun p => ⟨increasing h,recoverLimit h,?_⟩⟩
  intro j
  have v := approximation j h (inside f ((original f).mpr p))
  exact ⟨(original _).mp v,(g _).mp v⟩

/-- Every type argument, including a compound open pattern, is admitted.
Keep the actual candidate of the argument, with no chain closure applied. -/
theorem policies {n c a} (o : Ty.ok 0 n) (d : n ≠ K) (g : check true n)
    (z : covers (Exact.scope K) true n) (p : Has 0 [] c (.arr a n)) :
    accepts policy policy ∧
    holds (add policy n (start n c)) n initial (start n c) ∧
    accepts (add policy n (start n c)) (add policy n (start n c)) := by
  have r := Exact.ready solution d z
  have t := r.constructorPasses o g p
  exact ⟨r.before,t,r.complete o (distinct p) t⟩

theorem instantiate {W} (s : accepts W W) {τ σ} (l : legal τ) (u : agrees W τ σ)
    {b v} (p : holds W (.all b) σ v) (a) :
    holds W (Ty.put 0 a b) σ (ap v (tag a (coded τ))) := by
  rw [packed l,substitute]
  exact p _ (filledClosed l _ _) _ (s l u a)

/-- The open typing lemma with no syntactic exclusions on instances. -/
theorem unrestricted {W} (s : accepts W W) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ} (l : legal τ) (u : agrees W τ σ) (r : Valid ρ) (v : matchesEnv W σ Γ ρ) :
    holds W t σ (val m (coded τ) ρ) := by
  let bad : Sites := fun _ _ => False
  have permitsAll : permits W bad :=
    fun i j _ f => f _ (filledClosed i _ _) _ (s i j _)
  have none (a : Tm) (i Δ) : ¬ contains bad i Δ a := by
    induction a generalizing i Δ <;> simp_all [contains,bad]
  exact typing permitsAll p (none _ _ _) l u r v

/-- The full open equation fails whenever every closed proper subtree
is K, of either sign, and each negative universal in the carrier is safe. -/
theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n) (z : covers (Exact.scope K) true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r :=
  Exact.noRule solution o g z p v

end F17.SelectorUnions
