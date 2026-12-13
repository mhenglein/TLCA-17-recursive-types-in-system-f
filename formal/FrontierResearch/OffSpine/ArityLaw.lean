import FrontierResearch.OffSpine.ArityTransfer

/-! The same two observations refute the raw open law at every
fixed finite arity k≥2, with no bound on either source program. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays
open Diagonal (code key hit builds answer other differs raw closedRaw noFix unique)
open Joins (Observation)
open Tags (ap cp cb bot closedAp)
open Interaction (recursion)
open Finite (mark transport)
open Sparse (observe success goodP)

variable {r₀ : Nat}
theorem freeO (y q) : big r₀ y (fixed (other (carrier r₀))) q :=
  ⟨(tagO r₀),.inr ⟨_,rfl⟩,fun h => False.elim ((differs (carrier r₀)).2 (sameTag h)),
    fun _ h d => False.elim (((spare r₀) h).2.2 (sameTag d.symm))⟩
theorem available {y} (p : holds (big r₀ y) (carrier r₀) initial start y) : Ready (carrier r₀) (big r₀ y) :=
  ⟨freeO _,(tagN r₀),.inr ⟨_,rfl⟩,fun _ => .inl p,
    fun _ h d => False.elim (((spare r₀) h).2.1 (sameTag d.symm))⟩

theorem splitTest {w t q j n} (d : big r₀ (diag w) t q)
    (u : ∀ x, good x → q.holds n x →
      holds (big r₀ (diag w)) (carrier r₀) initial n (act j x)) :
    q.holds n (diag w) ∨ Soon (fun m =>
      ¬ (code (t m) (key (carrier r₀)) ∧ (observe m).test (j (m,none)))) := by
  rcases d.2.1 with rfl|⟨r,rfl⟩
  · exact .inl trivial
  by_cases e : r = (carrier r₀)
  · subst r
    rcases d.2.2.1 rfl with h|⟨i,v,h⟩
    · exact .inl (q.later (beginAt _) h)
    have g := u _ (goodP _) (q.later (beginAt _) h)
    have y := unseen ((spare r₀) v).1 (privateOne r₀ _ v) g
    exact .inr (y.imp fun m h k => h (k.2 i v))
  exact .inr (always fun _ h => e ((hit _ _).mp h.1))

theorem accessible {c r f}
    (p : holds (big r₀ (diag (Diagonal.start (carrier r₀) c))) (carrier r₀) initial start
      (diag (Diagonal.start (carrier r₀) c)))
    (z : holds (big r₀ (diag (Diagonal.start (carrier r₀) c))) (recursion (carrier r₀) f)
      initial start (diag (raw (carrier r₀) r))) :
    Soon (fun m => answer.holds
      (ap ((observe m).call (carrier r₀) c r) (Diagonal.start (carrier r₀) c))) := by
  let n := (carrier r₀)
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

variable (r₀)
theorem rigid : Diagonal.rigid (carrier r₀) :=
  unique (by simp [carrier,handlerTy,query,H,S,Ty.liftAt,Ty.ok,Diagonal.bare,opOK,opBare])

theorem noRule {c r a f} (p : Has 0 [] c (.arr a (carrier r₀)))
    (z : Has 0 [] r (recursion (carrier r₀) f)) : ¬ Algebra.Law (carrier r₀) c r := by
  intro h
  let w := diag (Diagonal.start (carrier r₀) (mark (carrier r₀) c))
  have b := constructorPasses p w start
  have g := Arrays.typed (okCarrier r₀) (available b) z
  obtain ⟨m,v⟩ := accessible b g
  exact noFix (v m (Nat.le_refl _))
    ((observe m).self (okCarrier r₀) (transport (okCarrier r₀) (rigid r₀) h) (success m))



theorem ternary {c r a f} (p : Has 0 [] c (.arr a (carrier 1)))
    (z : Has 0 [] r (recursion (carrier 1) f)) : ¬ Algebra.Law (carrier 1) c r :=
  noRule 1 p z

theorem putOp (k b t i) : Ty.put i t (op k b) = op k (Ty.put i t b) := by
  induction k <;> simp_all [op,Ty.put]

/-- Both closed types are inhabited for F(X)=X. -/
theorem inhabited :
    Has 0 [] (.lam (carrier r₀) (.var 0)) (.arr (carrier r₀) (carrier r₀)) ∧ ∃ r, Has 0 [] r (recursion (carrier r₀) (.var 0)) := by
  let a := Ty.all (.arr (.arr (.var 0) (carrier r₀)) (.arr (.arr (.var 0) (.var 1))
    (.arr (.var 0) (.var 1))))
  let u := Tm.gen (.lam (query r₀ (.var 0)) (.lam (.arr (.var 0) (.var 1)) (.lam (.var 0)
    (.app (.var 1) (.var 0)))))
  have run (Γ) : Has 1 Γ u (handlerTy r₀ (.var 0)) :=
    .gen (.lam (by simp [query,opOK,H,S,Ty.ok,Ty.liftAt])
      (.lam ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
        (.lam (Nat.zero_lt_succ _) (.app (.var rfl) (.var rfl)))))
  have alg : a.ok 1 :=
    ⟨⟨Nat.zero_lt_succ _,Diagonal.larger (okCarrier r₀) _⟩,⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,
      Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
  simp only [recursion,Stream.liftClosed (okCarrier r₀)]
  have inst : Has 1 [(carrier r₀),a] (.inst (.var 0) (.var 0)) (.arr (handlerTy r₀ (.var 0)) (.var 0)) := by
    have g : Has 1 [carrier r₀,a] (.var 0) (carrier r₀) := .var rfl
    have v := Has.inst (a := Ty.var 0) g (by simp [Ty.ok])
    simpa [handlerTy,query,H,S,Ty.liftAt,Ty.put,putOp] using v
  exact ⟨.lam (okCarrier r₀) (.var rfl),_,.gen (.lam alg (.lam (Stream.larger (okCarrier r₀)) (.app inst (run _))))⟩

end F17.OffSpine.Arity
