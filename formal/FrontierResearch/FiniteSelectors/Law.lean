import FrontierResearch.FiniteSelectors.Recovery

/-! One policy for a finite set of arities. Only selected tags are
restricted. The final corollary infers a finite bound from the carrier. -/
namespace F17.FiniteSelectors
open Pure.Model Diagonal ProperSubtree
open Tags (Can initial bot)
open SelectorUnions (Increasing limit)
open Interaction (recursion)

def Q (J : List Nat) (s : Nat) : Can := ⟨L J s,((bounds J).complete s).base⟩
def policy (J : List Nat) : Policy := fun t q =>
  ∀ j ∈ J, t = sel j → ∀ x, q.holds x ↔ (Q J j).holds x
def scope (J : List Nat) : Scope := fun _ t => ∃ j ∈ J, t = sel j
def selectors : Scope := fun _ t => ∃ j, t = sel j

theorem outside {J t} (d : free J t) (q) : policy J t q :=
  fun j m e => False.elim (d j m e)

theorem own (J s) : policy J (sel s) (Q J s) := by
  intro j _ e
  cases injective e
  exact fun _ => Iff.rfl

theorem available (J t) : ∃ q, policy J t q := by
  by_cases b : ∃ j ∈ J, t = sel j
  · obtain ⟨j,_,rfl⟩ := b
    exact ⟨_,own J j⟩
  exact ⟨Q J 0,outside (fun j m e => b ⟨j,m,e⟩) _⟩

/-- Even arities outside J have this interpretation. Only the members
of J are tested with exact predicates during type application. -/
theorem original (J s f) : (Q J s).holds f ↔ holds (policy J) (sel s) initial f := by
  change L J s f ↔ _
  rw [fixedPoint,meaning]
  constructor
  · intro v t o q k xs l c a
    by_cases d : ∃ j ∈ J, t = sel j
    · obtain ⟨j,m,e⟩ := d
      subst t
      exact (k j m rfl _).mpr (v.2 j m xs l c (fun x p => (k j m rfl x).mp (a x p)))
    rcases List.mem_cons.mp (v.1 t o (fun j m e => d ⟨j,m,e⟩) xs l c) with u|u
    · rw [u]; exact q.base
    exact a _ u
  intro p
  constructor
  · intro t o d xs l c
    let q : Can := ⟨fun v => v ∈ bot :: xs,by simp⟩
    exact p t o q (outside d q) xs l c (fun _ m => List.mem_cons.mpr (.inr m))
  intro j _ xs l c a
  exact p (sel j) (shape j).1 (Q J j) (own J j) xs l c a

theorem guarded {J n w} (d : free J n) (e : w ≠ Fibre.hi) (s f) :
    (Q J s).holds f ↔ holds (add (policy J) n w) (sel s) initial f := by
  rw [original]
  have m := move (outside d) e (sel s) initial f
  exact ⟨m.1 ((shape s).2.2 true),m.2 ((shape s).2.2 false)⟩

theorem recoveryBoth {J n w} (d : free J n) (e : w ≠ Fibre.hi) (s) {f} (h : Closed f) :
    (holds (policy J) (sel s) initial f ↔ holds (add (policy J) n w) (sel s) initial f) ∧
    (holds (policy J) (sel s) initial f → Increasing (fun m => cut J m s f) ∧
      limit (fun m => cut J m s f) = f ∧ ∀ m,
        holds (policy J) (sel s) initial (cut J m s f) ∧
        holds (add (policy J) n w) (sel s) initial (cut J m s f)) := by
  refine ⟨(original J s f).symm.trans (guarded d e s f),
    fun p => ⟨increasing J s h,recoverLimit J s h,?_⟩⟩
  intro m
  have v := approximation m h (inside J s f ((original J s f).mpr p))
  exact ⟨(original _ _ _).mp v,(guarded d e _ _).mp v⟩

theorem repair {J V} (p : ∀ s f, (Q J s).holds f ↔ holds V (sel s) initial f) :
    accepts (policy J) V ∧ Bridge (scope J) (policy J) V := by
  constructor
  · intro τ σ l h a
    by_cases v : ∃ i, a = Ty.var i
    · obtain ⟨i,rfl⟩ := v
      simpa [interp,fill,holds] using h i
    intro j _ e x
    have d := Diagonal.unique (shape j).2.1 a ⟨v,τ,l,e⟩
    subst a
    change holds V (sel j) σ x ↔ (Q J j).holds x
    rw [fixed (shape j).1 V σ initial]
    exact (p j x).symm
  constructor
  · rintro t q ⟨j,m,rfl⟩ u x y
    exact (u j m rfl x).mpr ((p j x).mpr y)
  · rintro t q ⟨j,m,rfl⟩ u x y
    exact (p j x).mp ((u j m rfl x).mp y)

theorem ready {J n} (d : free J n) (z : covers (scope J) true n) :
    Ready (scope J) (policy J) n :=
  ⟨z,outside d,available J _,(repair (original J)).1,fun _ e => repair (guarded d e)⟩

/-- These two admission proofs are the premises of SelectorUnions.instantiate
and SelectorUnions.unrestricted. No extra closure operation on instances. -/
theorem policies {J n c a} (o : Ty.ok 0 n) (d : free J n) (g : check true n)
    (z : covers (scope J) true n) (p : Has 0 [] c (.arr a n)) :
    accepts (policy J) (policy J) ∧
    holds (add (policy J) n (start n c)) n initial (start n c) ∧
    accepts (add (policy J) n (start n c)) (add (policy J) n (start n c)) := by
  have r := ready d z
  have t := r.constructorPasses o g p
  exact ⟨r.before,t,r.complete o (distinct p) t⟩

theorem finiteNoRule {J n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers (scope J) true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r := by
  by_cases b : ∃ j ∈ J, n = sel j
  · obtain ⟨j,_,rfl⟩ := b
    exact Diagonal.noRule o (shape j).2.1 g p v
  have d : free J n := fun j m e => b ⟨j,m,e⟩
  obtain ⟨_,y,m,u⟩ := fresh J n
  exact (ready d z).noRule o g y m (outside u) p v

theorem sizeBound (s) : s < sizeOf (sel s) := by
  have h : s ≤ sizeOf (spine s) := by
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih => simp only [spine,Ty.arr.sizeOf_spec]; omega
  simp only [sel,Ty.all.sizeOf_spec]
  omega

theorem restrict {t : Ty} {b p} (v : sizeOf t ≤ b) (u : selectors p t) :
    scope (List.range b) p t := by
  obtain ⟨s,rfl⟩ := u
  exact ⟨s,List.mem_range.mpr (Nat.lt_of_lt_of_le (sizeBound s) v),rfl⟩

theorem bounded {n : Ty} {b p} (v : sizeOf n ≤ b) (u : covers selectors p n) :
    covers (scope (List.range b)) p n := by
  induction n generalizing p with
  | var => trivial
  | arr a t l r =>
    simp only [Ty.arr.sizeOf_spec] at v
    have y : sizeOf a ≤ b := by omega
    have z : sizeOf t ≤ b := by omega
    exact ⟨⟨fun o => restrict y (u.1.1 o),l y u.1.2⟩,
      ⟨fun o => restrict z (u.2.1 o),r z u.2.2⟩⟩
  | all t ih =>
    simp only [Ty.all.sizeOf_spec] at v
    have z : sizeOf t ≤ b := by omega
    exact ⟨fun o => restrict z (u.1 o),ih z u.2⟩

/-- No arity list is needed in the statement. Every closed proper
subtree must be a selector. Negative binders must still be safe. -/
theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n)
    (z : covers selectors true n) (p : Has 0 [] c (.arr a n))
    (v : Has 0 [] r (recursion n f)) : ¬ Algebra.Law n c r :=
  finiteNoRule o g (bounded (Nat.le_refl _) z) p v

end F17.FiniteSelectors
