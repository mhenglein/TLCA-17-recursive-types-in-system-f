import FrontierResearch.MixedSelectors.Boundary
import FrontierResearch.SelectorUnions.Control

/-! A mixed carrier with both polarities of both components. The
constructor and recursor types are inhabited for X and P(X). -/
namespace F17.MixedSelectors.Control
open Pure.Model Diagonal ProperSubtree
open Interaction (recursion)
open Tags (ap initial)
open SelectorUnions.Control (first)

def arg (i k : Ty) := Ty.arr i (.arr k (.arr (.var 0) (.var 0)))
def payload (i k : Ty) := P (.arr i (.arr k (.arr (arg i k) (.var 0))))
def body (i k : Ty) := Ty.arr (.arr (payload i k) (.var 0)) (.var 0)
def N := Ty.all (body I K)

theorem valid : N.ok 0 := by
  simp [N,body,payload,arg,I,K,SelectorUnions.K,Selector.K,P,Ty.ok,Ty.liftAt]

theorem freeN : free N := by intro j; cases j <;> decide

theorem safeN : check true N := by
  simp [N,body,payload,arg,I,K,SelectorUnions.K,Selector.K,P,Ty.liftAt,check,safe,Instances.sign]

theorem signs (s) : covers s true N ↔ s false I ∧ s false K ∧ s true I ∧ s true K := by
  simp [N,body,payload,arg,I,K,SelectorUnions.K,Selector.K,P,Ty.ok,Ty.liftAt,covers]

theorem covered : covers scope true N :=
  (signs _).mpr ⟨⟨.one,rfl⟩,⟨.two,rfl⟩,⟨.one,rfl⟩,⟨.two,rfl⟩⟩

theorem outside :
    (∀ l, ¬ covers (upward l) true N) ∧ (∀ t, ¬ covers (Exact.scope t) true N) ∧
    ¬ bare N ∧ ¬ Returning.eligible N ∧ ¬ MIterator.Shape true (body I K) ∧
    ¬ Fibre.Body (body I K) ∧ (∀ ρ, ¬ Truth.means N ρ) := by
  have h : ¬ MIterator.Shape true (body I K) := by
    intro k
    have e := Example.required k
    simp [body,payload,arg,I,K,SelectorUnions.K,Selector.K,P,Ty.liftAt,
      Example.nonreturn,Returning.endsAt] at e
  refine ⟨fun l v => (by decide : false ≠ true) ((signs _).mp v).1.1,?_,?_,?_,h,
    fun b => h (MIterator.simple b _),?_⟩
  · intro t v
    have z := (signs _).mp v
    exact disjoint ((show I = t from z.1).trans (show K = t from z.2.1).symm)
  · simp [N,body,payload,arg,I,K,SelectorUnions.K,Selector.K,P,Ty.ok,Ty.liftAt,bare]
  · simp [N,body,payload,arg,I,K,SelectorUnions.K,Selector.K,P,Ty.liftAt,
      Returning.eligible,Returning.vary,Returning.endsAt]
  intro ρ z
  apply z False
  intro p
  exact (Truth.poly _ _).mp p (fun _ x => x) (fun _ x _ => x) (fun _ _ x => x)

theorem exclusion {c r a f} (p : Has 0 [] c (.arr a N))
    (v : Has 0 [] r (recursion N f)) : ¬ Algebra.Law N c r :=
  noRule valid safeN covered p v

/-- Two distinct holes, both shared between a negative and a positive
position, under the A and B binders. -/
def hole := Ty.all (body (.var 1) (.var 2))
def index : Nat → Slot
  | 0 => .one
  | _+1 => .two
def τ : Assign := fun i => ty (index i)
def σ : Tags.Assignment := fun i => Q (index i)

theorem legalTags : legal τ := fun i => (shape (index i)).1

theorem site :
    Has 2 [.all Pattern.B] (.inst (.var 0) hole) (Ty.put 0 hole Pattern.B) ∧
    critical N true hole Pattern.B ∧ fill τ hole 0 = N ∧ τ 0 ≠ τ 1 :=
  ⟨.inst (.var rfl) (by simp [hole,body,payload,P,arg,Ty.ok,Ty.liftAt]),
    ⟨⟨by simp [hole],τ,legalTags,rfl⟩,fun _ => by decide,
      by simp [safe,Pattern.B,Instances.sign]⟩,rfl,disjoint⟩

def SiteAt (W : Policy) :=
  agrees W τ σ ∧ W N (interp W hole σ) ∧
    ∀ ρ, agrees W τ ρ → ∀ v, holds W (.all Pattern.B) ρ v →
      holds W (Ty.put 0 hole Pattern.B) ρ (ap v (tag hole (coded τ)))

theorem siteAt {W} (p : accepts W W) (u : agrees W τ σ) : SiteAt W :=
  ⟨u,p legalTags u hole,fun _ h _ v => SelectorUnions.instantiate p legalTags h v hole⟩

theorem checkedSite {c a} (p : Has 0 [] c (.arr a N)) :
    SiteAt policy ∧ SiteAt (add policy N (start N c)) := by
  have s := policies valid freeN safeN covered p
  have m : agrees policy τ σ := fun i => own (index i)
  exact ⟨siteAt s.1 m,siteAt s.2.2 (fun i =>
    ⟨m i,fun e => False.elim (freeN (index i) e.symm)⟩)⟩

def handle := Tm.lam (payload I K)
  (.app (.app (.app (.app (.inst (.var 0) I) ident) ident) first)
    (.lam I (.lam K (.lam (.var 0) (.var 0)))))
def alg (t : Ty) := Ty.all (.arr (.arr (.var 0) N)
  (.arr (.arr (.var 0) (.var 1)) (.arr t (.var 1))))
def reader (t : Ty) := Tm.gen (.lam (alg t) (.lam N (.app (.inst (.var 0) (.var 0)) handle)))

theorem readerHas {t : Ty} (u : t.ok 2) : Has 0 [] (reader t) (recursion N t) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have i : I.ok 1 := Stream.larger Pattern.oi
  have k : K.ok 1 := Stream.larger SelectorUnions.ok
  have j : (payload I K).ok 1 :=
    by simp [payload,P,arg,I,K,SelectorUnions.K,Selector.K,Ty.ok,Ty.liftAt]
  have w : (alg t).ok 1 := ⟨⟨Nat.zero_lt_succ _,larger valid _⟩,
    ⟨⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,u,Nat.lt_succ_self _⟩⟩
  have h (Γ) : Has 1 Γ handle (.arr (payload I K) (.var 0)) := by
    apply Has.lam j
    have v : Has 1 (payload I K :: Γ) (.var 0) (payload I K) := .var rfl
    have z : Has 1 (payload I K :: Γ) (.inst (.var 0) I)
        (.arr I (.arr I (.arr K (.arr (arg I K) (.var 0))))) := v.inst i
    have ii : Has 1 (payload I K :: Γ) ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
    have kk : Has 1 (payload I K :: Γ) first K :=
      .gen (.lam (Nat.zero_lt_succ _) (.lam (Nat.zero_lt_succ _) (.var rfl)))
    exact .app (.app (.app (.app z ii) ii) kk) (.lam i (.lam k (.lam y (.var rfl))))
  simp only [recursion,F17.Stream.liftClosed valid]
  apply Has.gen
  apply Has.lam w
  apply Has.lam (Stream.larger valid)
  have x : Has 1 [N,alg t] (.var 0) N := .var rfl
  have b : Has 1 [N,alg t] (.inst (.var 0) (.var 0)) (body I K) := x.inst y
  exact .app b (h _)

theorem inhabited :
    Has 0 [] (.lam N (.var 0)) (.arr N N) ∧
    Has 0 [] (reader (.var 0)) (recursion N (.var 0)) ∧
    Has 0 [] (E N) (.arr (P N) N) ∧
    Has 0 [] (reader (P (.var 0))) (RType N) :=
  ⟨.lam valid (.var rfl),readerHas (Nat.zero_lt_succ _),Etyped valid,readerHas (Pok (Nat.zero_lt_succ _))⟩

end F17.MixedSelectors.Control
