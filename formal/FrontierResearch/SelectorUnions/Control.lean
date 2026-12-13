import FrontierResearch.SelectorUnions.Law
import FrontierResearch.ProperSubtree.Example

/-! A carrier with a genuine proper match at both signs, and controls
for the boundary between increasing and arbitrary unions. -/
namespace F17.SelectorUnions.Control
open Pure.Model Diagonal ProperSubtree
open Interaction (recursion)
open Tags (initial ap)
open Selector (left right options)

/-- Both projections still pass. Even for the solved predicate their
arbitrary union fails. -/
theorem separation :
    Stable Q.holds ∧ Q.holds left ∧ Q.holds right ∧ ¬ Q.holds (Square.joinD left right) ∧
    ¬ Interval.stable Q.holds := by
  have a : policy vv options := Exact.outside Q (by decide) _
  obtain ⟨_,_,u,v,b⟩ := Selector.counterexample a
  have e : Q.holds = holds policy K initial := funext fun f => propext (original f)
  refine ⟨pair.complete,(original _).mpr u,(original _).mpr v,fun w => b ((original _).mp w),?_⟩
  rw [e]
  exact Selector.boundary a

def payload (k : Ty) := P (.arr k (.arr (Example.arg k) (.var 0)))
def body (k : Ty) := Ty.arr (.arr (payload k) (.var 0)) (.var 0)
def N := Ty.all (body K)

theorem valid : N.ok 0 := by
  simp [N,body,payload,Example.arg,K,Selector.K,P,Ty.ok,Ty.liftAt]

theorem safeN : check true N := by
  simp [N,body,payload,Example.arg,K,Selector.K,P,Ty.liftAt,check,safe,Instances.sign]

/-- The only closed proper subtree is K, once at each sign. -/
theorem signs (s) : covers s true N ↔ s false K ∧ s true K := by
  simp [N,body,payload,Example.arg,K,Selector.K,P,Ty.ok,Ty.liftAt,covers]

theorem covered : covers (Exact.scope K) true N := (signs _).mpr ⟨rfl,rfl⟩

theorem outside :
    (∀ l, ¬ covers (upward l) true N) ∧ ¬ covers (Exact.scope I) true N ∧
    ¬ covers (Exact.scope vv) true N ∧ ¬ bare N ∧ ¬ Returning.eligible N ∧
    ¬ MIterator.Shape true (body K) ∧ ¬ Fibre.Body (body K) ∧ (∀ ρ, ¬ Truth.means N ρ) := by
  have h : ¬ MIterator.Shape true (body K) := by
    intro k
    have e := Example.required k
    simp [body,payload,Example.arg,K,Selector.K,P,Ty.liftAt,Example.nonreturn,Returning.endsAt] at e
  refine ⟨fun l v => (by decide : false ≠ true) ((signs _).mp v).1.1,
    fun v => (by decide : K ≠ I) ((signs _).mp v).1,
    fun v => (by decide : K ≠ vv) ((signs _).mp v).1,?_,?_,h,fun b => h (MIterator.simple b _),?_⟩
  · simp [N,body,payload,Example.arg,K,Selector.K,P,Ty.ok,Ty.liftAt,bare]
  · simp [N,body,payload,Example.arg,K,Selector.K,P,Ty.liftAt,Returning.eligible,
      Returning.vary,Returning.endsAt]
  intro ρ z
  apply z False
  intro p
  exact (Truth.poly _ _).mp p (fun _ x _ => x) (fun _ x => x)

theorem exclusion {c r a f} (p : Has 0 [] c (.arr a N))
    (v : Has 0 [] r (recursion N f)) : ¬ Algebra.Law N c r :=
  noRule valid safeN covered p v

/-- Both occurrences can be filled through the same type variable
under A and B. Use the unsafe receiver from the first round. -/
def hole := Ty.all (body (.var 1))
def τ : Assign := fun _ => K
def σ : Tags.Assignment := fun _ => Q

theorem site :
    Has 1 [.all Pattern.B] (.inst (.var 0) hole) (Ty.put 0 hole Pattern.B) ∧
    critical N true hole Pattern.B ∧ fill τ hole 0 = N :=
  ⟨.inst (.var rfl) (by simp [hole,body,payload,P,Example.arg,Ty.ok,Ty.liftAt]),
    ⟨⟨by simp [hole],τ,fun _ => ok,rfl⟩,fun _ => by decide,
      by simp [safe,Pattern.B,Instances.sign]⟩,rfl⟩

theorem guardedSite {c a} (p : Has 0 [] c (.arr a N)) :
    let W := add policy N (start N c)
    agrees W τ σ ∧ W N (interp W hole σ) ∧
    ∀ ρ, agrees W τ ρ → ∀ v, holds W (.all Pattern.B) ρ v →
      holds W (Ty.put 0 hole Pattern.B) ρ (ap v (tag hole (coded τ))) := by
  intro W
  have l : legal τ := fun _ => ok
  have m : agrees W τ σ :=
    fun _ => ⟨fun _ _ => Iff.rfl,fun e => False.elim ((by decide : K ≠ N) e)⟩
  have s : accepts W W := (policies valid (by decide) safeN covered p).2.2
  exact ⟨m,s l m hole,fun _ u _ v => instantiate s l u v hole⟩

def first := Tm.gen (.lam (.var 0) (.lam (.var 0) (.var 1)))
def handle := Tm.lam (payload K)
  (.app (.app (.app (.inst (.var 0) I) ident) first) (.lam K (.lam (.var 0) (.var 0))))
def alg (t : Ty) := Ty.all (.arr (.arr (.var 0) N)
  (.arr (.arr (.var 0) (.var 1)) (.arr t (.var 1))))
def reader (t : Ty) := Tm.gen (.lam (alg t) (.lam N (.app (.inst (.var 0) (.var 0)) handle)))

theorem readerHas {t : Ty} (u : t.ok 2) : Has 0 [] (reader t) (recursion N t) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have i : I.ok 1 := Stream.larger Pattern.oi
  have k : K.ok 1 := Stream.larger ok
  have j : (payload K).ok 1 :=
    by simp [payload,P,Example.arg,K,Selector.K,Ty.ok,Ty.liftAt]
  have w : (alg t).ok 1 := ⟨⟨Nat.zero_lt_succ _,larger valid _⟩,
    ⟨⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,u,Nat.lt_succ_self _⟩⟩
  have h (Γ) : Has 1 Γ handle (.arr (payload K) (.var 0)) := by
    apply Has.lam j
    have v : Has 1 (payload K :: Γ) (.var 0) (payload K) := .var rfl
    have z : Has 1 (payload K :: Γ) (.inst (.var 0) I)
        (.arr I (.arr K (.arr (Example.arg K) (.var 0)))) := v.inst i
    have ii : Has 1 (payload K :: Γ) ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
    have kk : Has 1 (payload K :: Γ) first K :=
      .gen (.lam (Nat.zero_lt_succ _) (.lam (Nat.zero_lt_succ _) (.var rfl)))
    exact .app (.app (.app z ii) kk) (.lam k (.lam y (.var rfl)))
  simp only [recursion,F17.Stream.liftClosed valid]
  apply Has.gen
  apply Has.lam w
  apply Has.lam (Stream.larger valid)
  have x : Has 1 [N,alg t] (.var 0) N := .var rfl
  have b : Has 1 [N,alg t] (.inst (.var 0) (.var 0)) (body K) := x.inst y
  exact .app b (h _)

theorem inhabited :
    Has 0 [] (.lam N (.var 0)) (.arr N N) ∧
    Has 0 [] (reader (.var 0)) (recursion N (.var 0)) ∧
    Has 0 [] (E N) (.arr (P N) N) ∧
    Has 0 [] (reader (P (.var 0))) (RType N) :=
  ⟨.lam valid (.var rfl),readerHas (Nat.zero_lt_succ _),Etyped valid,readerHas (Pok (Nat.zero_lt_succ _))⟩

end F17.SelectorUnions.Control
