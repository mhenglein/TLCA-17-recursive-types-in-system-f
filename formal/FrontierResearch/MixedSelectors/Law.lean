import FrontierResearch.MixedSelectors.Recovery
import FrontierResearch.SelectorUnions.Law

/-! The exact policy has two distinct constrained tags. No closure
condition is imposed at free tags or on type substitution. -/
namespace F17.MixedSelectors
open Pure.Model Diagonal ProperSubtree
open Tags (Can initial bot)
open SelectorUnions (Increasing limit)
open Interaction (recursion)

def Q (s : Slot) : Can := ⟨L s,(bounds.complete s).base⟩
def policy : Policy := fun t q => ∀ j, t = ty j → ∀ x, q.holds x ↔ (Q j).holds x
def scope : Scope := fun _ t => ∃ j, t = ty j

theorem outside {t} (d : free t) (q) : policy t q := fun j e => False.elim (d j e)

theorem own (s) : policy (ty s) (Q s) := by
  intro j e
  cases unique e
  exact fun _ => Iff.rfl

theorem shape (s) : (ty s).ok 0 ∧ bare (ty s) ∧ check true (ty s) ∧ check false (ty s) := by
  cases s <;> simp [ty,I,K,SelectorUnions.K,Selector.K,Ty.ok,bare,check,safe,Instances.sign]

theorem meaning (W s f) :
    holds W (ty s) initial f ↔
    ∀ t, Ty.ok 0 t → ∀ q, W t q → ∀ x y, Closed x → Closed y → q.holds x → q.holds y →
      q.holds (act s f t x y) := by
  cases s
  · exact ⟨fun p t o q k x _ h _ a _ => p t o q k x h a,
      fun p t o q k x h a => p t o q k x x h h a a⟩
  · exact ⟨fun p t o q k x y h l a b => p t o q k x h a y l b,
      fun p t o q k x h a y l b => p t o q k x y h l a b⟩

/-- Both equations are solved in one policy, including the tests of
the unary selector at K and the binary selector at I. -/
theorem original (s f) : (Q s).holds f ↔ holds policy (ty s) initial f := by
  change L s f ↔ _
  rw [fixedPoint,meaning]
  constructor
  · intro v t o q k x y h l a b
    by_cases d : ∃ j, t = ty j
    · obtain ⟨j,e⟩ := d
      subst t
      exact (k j rfl _).mpr (v.2 j x y h l ((k j rfl x).mp a) ((k j rfl y).mp b))
    have z := v.1 t o (fun j e => d ⟨j,e⟩) x y h l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    rcases z with u|u|u
    · rw [u]; exact q.base
    · rw [u]; exact a
    · rw [u]; exact b
  intro p
  constructor
  · intro t o d x y h l
    let q : Can := ⟨fun v => v ∈ [bot,x,y],by simp⟩
    exact p t o q (outside d q) x y h l (by simp [q]) (by simp [q])
  intro j x y h l a b
  exact p (ty j) (shape j).1 (Q j) (own j) x y h l a b

theorem guarded {n w} (d : free n) (e : w ≠ Fibre.hi) (s f) :
    (Q s).holds f ↔ holds (add policy n w) (ty s) initial f := by
  rw [original]
  have m := move (outside d) e (ty s) initial f
  exact ⟨m.1 (shape s).2.2.1,m.2 (shape s).2.2.2⟩

theorem recoveryBoth {n w} (d : free n) (e : w ≠ Fibre.hi) (s) {f} (h : Closed f) :
    (holds policy (ty s) initial f ↔ holds (add policy n w) (ty s) initial f) ∧
    (holds policy (ty s) initial f → Increasing (fun m => cut m s f) ∧
      limit (fun m => cut m s f) = f ∧ ∀ m, holds policy (ty s) initial (cut m s f) ∧
        holds (add policy n w) (ty s) initial (cut m s f)) := by
  refine ⟨(original s f).symm.trans (guarded d e s f),
    fun p => ⟨increasing s h,recoverLimit s h,?_⟩⟩
  intro m
  have v := approximation m h (inside s f ((original s f).mpr p))
  exact ⟨(original _ _).mp v,(guarded d e _ _).mp v⟩

theorem repair {V : Policy} (p : ∀ s f, (Q s).holds f ↔ holds V (ty s) initial f) :
    accepts policy V ∧ Bridge scope policy V := by
  constructor
  · intro τ σ l h a
    by_cases v : ∃ i, a = Ty.var i
    · obtain ⟨i,rfl⟩ := v
      simpa [interp,fill,holds] using h i
    intro j e x
    have d := Diagonal.unique (shape j).2.1 a ⟨v,τ,l,e⟩
    subst a
    change holds V (ty j) σ x ↔ (Q j).holds x
    rw [fixed (shape j).1 V σ initial]
    exact (p j x).symm
  constructor
  · rintro t q ⟨j,rfl⟩ u x y
    exact (u j rfl x).mpr ((p j x).mpr y)
  · rintro t q ⟨j,rfl⟩ u x y
    exact (p j x).mp ((u j rfl x).mp y)

theorem ready {n} (d : free n) (z : covers scope true n) : Ready scope policy n := by
  refine ⟨z,outside d,?_,(repair original).1,fun _ e => repair (guarded d e)⟩
  unfold other
  split
  · exact ⟨Q .one,own .one⟩
  · exact ⟨Q .one,outside atO _⟩

/-- Apply SelectorUnions.instantiate and SelectorUnions.unrestricted
to either admission proof, with the ordinary substituted candidate. -/
theorem policies {n c a} (o : Ty.ok 0 n) (d : free n) (g : check true n)
    (z : covers scope true n) (p : Has 0 [] c (.arr a n)) :
    accepts policy policy ∧
    holds (add policy n (start n c)) n initial (start n c) ∧
    accepts (add policy n (start n c)) (add policy n (start n c)) := by
  have r := ready d z
  have t := r.constructorPasses o g p
  exact ⟨r.before,t,r.complete o (distinct p) t⟩

/-- All closed proper subtrees are I or K, in any combination of signs.
The equation is the full open law with both maps and the actual identity. -/
theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n) (z : covers scope true n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r := by
  by_cases b : ∃ j, n = ty j
  · obtain ⟨j,rfl⟩ := b
    exact Diagonal.noRule o (shape j).2.1 g p v
  have d : free n := fun j e => b ⟨j,e⟩
  obtain ⟨t,y,m⟩ := spare [n,I,K]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  have u : free t := by
    intro j
    cases j
    · exact m.2.1
    · exact m.2.2
  exact (ready d z).noRule o g y m.1 (outside u) p v

end F17.MixedSelectors
