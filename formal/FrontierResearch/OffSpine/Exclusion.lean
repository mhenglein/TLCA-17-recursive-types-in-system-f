import FrontierResearch.OffSpine.ConstructorTransfer

/-! The accessible-tree argument of Arrays.Exclusion, now with pair
observations and the direct transfer theorem for typed constructors. -/
namespace F17.OffSpine.Transfer
open Pure.Model Arrays
open Diagonal (code key hit builds answer other differs raw closedRaw noFix unique)
open Joins (Observation identity)
open Tags (ap cp cb bot closedAp finAp constFin eval)
open Tags.Boundary (finId)
open Interaction (recursion)
open Finite (mark transport)
open Pairs (big)

def observe (m : Nat) : Observation where
  test j := ∀ i ∈ privateTags, Pairs.seen i (ap j (Pairs.P i (m,none)))
  finite := by
    intro f p x
    exact Joins.every privateTags (fun i y => Pairs.seen i (ap (f y) (Pairs.P i (m,none))))
      (fun i => finAp (finAp (finAp p (constFin (Pairs.P i (m,none))))
        (constFin (code i))) (constFin (Pairs.handler none i)) x .ground)

theorem success (m) : (observe m).test identity := by
  intro i _
  rw [identity,eval finId (Pairs.goodP _ _)]
  exact Pairs.sees i m

theorem freeO (y q) : big y (fixed (other N)) q :=
  ⟨legalO,.inr ⟨_,rfl⟩,fun h => False.elim ((differs N).2 (sameTag h)),
    fun _ h d => False.elim ((fresh h).2.2 (sameTag d.symm))⟩
theorem available {y} (p : holds (big y) N initial start y) : Ready N (big y) :=
  ⟨freeO _,legalN,.inr ⟨_,rfl⟩,fun _ => .inl p,
    fun _ h d => False.elim ((fresh h).2.1 (sameTag d.symm))⟩

theorem splitTest {w t q j n} (d : big (diag w) t q)
    (u : ∀ x, good x → q.holds n x →
      holds (big (diag w)) N initial n (act j x)) :
    q.holds n (diag w) ∨ Soon (fun m =>
      ¬ (code (t m) (key N) ∧ (observe m).test (j (m,none)))) := by
  rcases d.2.1 with rfl|⟨r,rfl⟩
  · exact .inl trivial
  by_cases e : r = N
  · subst r
    rcases d.2.2.1 rfl with h|⟨i,v,h⟩
    · exact .inl (q.later (beginAt _) h)
    have g := u _ (Pairs.goodP _) (q.later (beginAt _) h)
    have p := actual.privateAt i v
    have y := Pairs.unseen p.1
      ⟨p.2.1,p.2.2.1,fun z => False.elim ((fresh v).2.1 (sameTag z)),p.2.2.2.2⟩ g
    exact .inr (y.imp fun m h k => h (k.2 i v))
  exact .inr (always fun _ h => e ((hit _ _).mp h.1))

theorem accessible {c r f}
    (p : holds (big (diag (Diagonal.start N c))) N initial start
      (diag (Diagonal.start N c)))
    (z : holds (big (diag (Diagonal.start N c))) (recursion N f)
      initial start (diag (raw N r))) :
    Soon (fun m => answer.holds
      (ap ((observe m).call N c r) (Diagonal.start N c))) := by
  let n := N
  let w := Diagonal.start n c
  have hw : good (diag w) := fun _ => closedAp (closedRaw n c) _
  apply z start (stay _) (fixed (other n)) (fun _ => (differs n).1) trees (freeO _ _)
    start (stay _) (fun j => (observe j.1).step n w) (fun _ => Observation.closed _ _ _) _
    start (stay _) (diag w) hw
  · rw [Arrays.weaken]; exact p
  intro k _ i _ q d a _ j hj u b ab v hv g r _ x hx _
  have test := splitTest (j := j) (n := a) d (by
    intro y c h
    have p := u a (stay _) y c h
    rw [Arrays.weaken,Arrays.weaken] at p
    exact p)
  change Soon fun m => answer.holds
    (ap (ap (ap (ap ((observe m).step n w) (code (i m))) (j (m,none)))
      (v (m,none))) (x (m,none)))
  have run (m : Nat) := (observe m).invoke n w (show Closed (code (i m)) from cp _)
    (hj (m,none)) (hv (m,none)) (hx (m,none))
  rcases test with h|h
  · have z := g b (stay _) (diag w) hw (q.later ab h)
    apply (show Soon (fun m => answer.holds (ap (v (m,none)) w)) from z).imp
    intro m h
    rw [run]
    by_cases e : code (i m) (key n) ∧ (observe m).test (j (m,none))
    · rw [Observation.success _ e]; exact builds h
    rw [Observation.silent _ e]; exact answer.base
  apply h.imp
  intro m e
  rw [run,Observation.silent _ e]; exact answer.base

theorem rigid : Diagonal.rigid N :=
  unique (by simp [N,V,J,H,S,Ty.liftAt,Ty.ok,Diagonal.bare])

theorem noRule {c r a f} (p : Has 0 [] c (.arr a N))
    (z : Has 0 [] r (recursion N f)) : ¬ Algebra.Law N c r := by
  intro h
  let w := diag (Diagonal.start N (mark N c))
  have b := constructorPasses p w start
  have g := Arrays.typed okN (available b) z
  obtain ⟨m,v⟩ := accessible b g
  exact noFix (v m (Nat.le_refl _))
    ((observe m).self okN (transport okN rigid h) (success m))

/-- Control at F(X)=X. Both typings exist, even using the constructor
that defeated the one-letter probe. -/
theorem inhabited :
    Has 0 [] constructor (.arr N N) ∧ ∃ r, Has 0 [] r (recursion N (.var 0)) := by
  let a := Ty.all (.arr (.arr (.var 0) N) (.arr (.arr (.var 0) (.var 1))
    (.arr (.var 0) (.var 1))))
  let u := Tm.gen (.lam (J (.var 0)) (.lam (.arr (.var 0) (.var 1)) (.lam (.var 0)
    (.app (.var 1) (.var 0)))))
  have run (Γ) : Has 1 Γ u (V (.var 0)) :=
    .gen (.lam (by simp [J,H,S,Ty.ok,Ty.liftAt])
      (.lam ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
        (.lam (Nat.zero_lt_succ _) (.app (.var rfl) (.var rfl)))))
  have alg : a.ok 1 :=
    ⟨⟨Nat.zero_lt_succ _,Diagonal.larger okN _⟩,⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,
      Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
  simp only [recursion,Stream.liftClosed okN]
  have inst : Has 1 [N,a] (.inst (.var 0) (.var 0)) (.arr (V (.var 0)) (.var 0)) :=
    Has.inst (b := .arr (V (.var 0)) (.var 0)) (.var rfl) (by simp [Ty.ok])
  exact ⟨OffSpine.typed,_,.gen (.lam alg (.lam (Stream.larger okN) (.app inst (run _))))⟩

/-- A probe is admitted in the auxiliary test but cannot be admitted at N
by the large policy. Thus a converse for all values would be false. -/
theorem directional (y) {i} (e : i ∈ privateTags) :
    rel (policy y i) N init none start (lift (Pairs.P i)) ∧
    ¬holds (big y) N initial start (Pairs.P i) :=
  ⟨probePass e _ _,(Pairs.separate y e start).2⟩

end F17.OffSpine.Transfer
