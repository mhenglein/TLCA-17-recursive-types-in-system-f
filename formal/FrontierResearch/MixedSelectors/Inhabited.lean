import FrontierResearch.MixedSelectors.Control

/-! An inhabited carrier, as well as two inhabited program types.
The body is the positive option G(X) = ∀Z.Z → (X → Z) → Z. -/
namespace F17.MixedSelectors.Inhabited
open Tm Diagonal ProperSubtree
open F17.Stream (larger liftClosed subst)
open Scott (G goodG inZero inSucc recTy)
open Control (payload)

def handler := Ty.arr (payload I K) (.var 0)
def M := Ty.all (.arr handler (.arr (.var 0) (.var 0)))

theorem valid : M.ok 0 := by
  simp [M,handler,payload,Control.arg,I,K,SelectorUnions.K,Selector.K,P,Ty.ok,Ty.liftAt]

theorem safeM : check true M := by
  simp [M,handler,payload,Control.arg,I,K,SelectorUnions.K,Selector.K,P,Ty.liftAt,
    check,safe,Instances.sign]

theorem signs (s) : covers s true M ↔ s false I ∧ s false K ∧ s true I ∧ s true K := by
  simp [M,handler,payload,Control.arg,I,K,SelectorUnions.K,Selector.K,P,Ty.ok,Ty.liftAt,covers]

theorem outside :
    (∀ l, ¬ covers (upward l) true M) ∧ (∀ t, ¬ covers (Exact.scope t) true M) ∧
    ¬ bare M ∧ ¬ Returning.eligible M ∧
    ¬ MIterator.Shape true (.arr handler (.arr (.var 0) (.var 0))) ∧
    ¬ Fibre.Body (.arr handler (.arr (.var 0) (.var 0))) := by
  have h : ¬ MIterator.Shape true (.arr handler (.arr (.var 0) (.var 0))) := by
    intro k
    have e := Example.required k
    simp [handler,payload,Control.arg,I,K,SelectorUnions.K,Selector.K,P,Ty.liftAt,
      Example.nonreturn,Returning.endsAt] at e
  refine ⟨fun l v => (by decide : false ≠ true) ((signs _).mp v).1.1,?_,?_,?_,h,
    fun b => h (MIterator.simple b _)⟩
  · intro t v
    have z := (signs _).mp v
    exact disjoint ((show I = t from z.1).trans (show K = t from z.2.1).symm)
  · simp [M,handler,payload,Control.arg,I,K,SelectorUnions.K,Selector.K,P,Ty.ok,Ty.liftAt,bare]
  · simp [M,handler,payload,Control.arg,I,K,SelectorUnions.K,Selector.K,P,Ty.liftAt,
      Returning.eligible,Returning.vary,Returning.endsAt]

def supply := gen (lam (.var 0) (lam I (lam K
  (lam (.arr I (.arr K (.arr (.var 1) (.var 1))))
    (app (app (app (var 0) (var 2)) (var 1)) (var 4))))))

/-- ΛA.λh a. h (ΛB.λb i k u. u i k a). -/
def seed := gen (lam handler (lam (.var 0) (app (var 1) supply)))

theorem seedHas : Has 0 [] seed M := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have b : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have i := larger (larger Pattern.oi)
  have k := larger (larger SelectorUnions.ok)
  have u : Ty.ok 2 (.arr I (.arr K (.arr (.var 1) (.var 1)))) :=
    ⟨i,k,show 1 < 2 by decide,show 1 < 2 by decide⟩
  apply Has.gen
  apply Has.lam (show handler.ok 1 from valid.1)
  apply Has.lam a
  apply Has.app (a := payload I K) (.var rfl)
  apply Has.gen
  apply Has.lam b
  apply Has.lam i
  apply Has.lam k
  apply Has.lam u
  exact .app (a := .var 1) (.app (a := K) (.app (a := I) (.var rfl) (.var rfl))
    (.var rfl)) (.var rfl)

/-- c p = p[M] seed (λm.m). -/
def codeM := lam (G M) (app (app (inst (var 0) M) seed) (lam M (var 0)))

theorem codeHas : Has 0 [] codeM (.arr (G M) M) := by
  apply Has.lam (goodG valid)
  exact .app (a := .arr M M)
    (.app (Scott.useG (n := M) (.var rfl) valid) (seedHas.append _)) (.lam valid (.var rfl))

theorem codeActs :
    Conv (app codeM (inZero M)) seed ∧
    Conv (app codeM (app (inSucc M) (var 0))) (var 0) := by
  have e (x) : Conv (app codeM x) (app (app (inst x M) seed) (lam M (var 0))) := by
    apply Conv.trans (Conv.beta _ _ _)
    simp [put,subst seedHas]
    exact .refl
  refine ⟨(e _).trans (Scott.onZero _ _ _ _),(e _).trans ?_⟩
  exact (Scott.onSucc _ _ _ _ 0).trans (Conv.beta _ _ _)

/-- r[Y] g m = g[Y] (λ_:Y.m) (λy:Y.y) (ΛZ.λz:Z.λu:Y→Z.z). -/
def readM := gen (lam (Scott.alg M (.var 0)) (lam M
  (app (app (app (inst (var 1) (.var 0)) (lam (.var 0) (var 1)))
    (lam (.var 0) (var 0))) (inZero (.var 1)))))

theorem readHas : Has 0 [] readM (recTy M) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have x : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have z : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  have v : Ty.ok 1 (Scott.alg M (.var 0)) :=
    ⟨⟨x,Ty.up (larger valid) 0⟩,⟨x,z⟩,goodG x,z⟩
  simp only [recTy,Scott.scheme,liftClosed valid]
  apply Has.gen
  apply Has.lam v
  apply Has.lam (larger valid)
  have g : Has 1 [M,Scott.alg M (.var 0)] (var 1) (Scott.alg M (.var 0)) := .var rfl
  have h := Has.inst g y
  simp only [Ty.put,Ty.cancel,Tower.Option.replacement] at h
  exact .app (.app (.app h (.lam y (.var rfl))) (.lam y (.var rfl)))
    (.gen (.lam x (.lam ⟨z,x⟩ (.var rfl))))

theorem inhabited : Has 0 [] seed M ∧ Has 0 [] codeM (.arr (G M) M) ∧
    Has 0 [] readM (Interaction.recursion M (G (.var 0))) :=
  ⟨seedHas,codeHas,readHas⟩

theorem exclusion {c r} (p : Has 0 [] c (.arr (G M) M)) (v : Has 0 [] r (recTy M)) :
    ¬ Algebra.Law M c r := by
  have z : covers scope true M :=
    (signs _).mpr ⟨⟨.one,rfl⟩,⟨.two,rfl⟩,⟨.one,rfl⟩,⟨.two,rfl⟩⟩
  exact noRule (f := G (.var 0)) valid safeM z p v

end F17.MixedSelectors.Inhabited
