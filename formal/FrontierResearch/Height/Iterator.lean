import FrontierResearch.Height.Bound

/-! The usual iterator has exactly the semantic tree observation used
for descent. It still cannot recover an arbitrary input. -/
namespace F17.Height
open Pure.Model Tags
open Tags.Boundary (finId)
open Square (obs)
namespace Iterator
open Tm

def T := Fibre.callback (.var 0)
def A := Ty.arr (P (.var 0)) (.var 0)

/-- C x [A] k = k (ΛB. λb. x[B] b [A] k). -/
def introT :=
  lam (P T) (gen (lam A (app (var 0)
    (gen (lam (.var 0) (app (inst (app (inst (var 2) (.var 0)) (var 0)) (.var 1)) (var 1)))))))

theorem ok (n) : Ty.ok n T := by simp [T,Fibre.callback,P,Ty.ok,Ty.liftAt]

theorem typed : Has 0 [] introT (.arr (P T) T) := by
  apply Has.lam (Pok (ok 0))
  apply Has.gen
  apply Has.lam
  · simp [A,P,Ty.liftAt,Ty.ok]
  refine Has.app (a := P (.var 0)) (.var rfl) (.gen (.lam (by simp [Ty.ok]) ?_))
  have x : Has 2 [.var 0,A.liftAt 0,P T] (var 2) (P T) := .var rfl
  have u : Has 2 [.var 0,A.liftAt 0,P T] (app (inst (var 2) (.var 0)) (var 0)) T :=
    .app (.inst x (by simp [Ty.ok])) (.var rfl)
  exact .app (.inst u (a := .var 1) (by simp [Ty.ok])) (.var rfl)

def box := absD node
def look (x : D) := ap (ap x bot) box
def read := absD look

theorem nodeFin : Tags.Fin node := Halving.packFin (constFin _) finId
theorem boxClosed : Closed box :=
  closedAbs nodeFin (fun _ h => Halving.packClosed (cp _) h)

theorem lookFin : Tags.Fin look := finAp (finAp finId (constFin _)) (constFin _)

theorem equation {ξ ρ} (g : Valid ξ) (q : Valid ρ) (p) (h : Closed p) :
    ap read (ap (val introT ξ ρ) p) = node (branches read p) := by
  rw [read,eval lookFin (closedAp (closedVal introT g q) p)]
  unfold look introT
  rw [val,eval (finVal _ (Tags.fixed ξ) (change ρ)) h,
    val,eval (finVal _ (change _) (Tags.fixed _)) cb,
    val,eval (finVal _ (Tags.fixed _) (change _)) boxClosed]
  rw [val,val]
  change ap box (val (.gen _) _ _) = _
  conv => lhs; arg 1; unfold box
  rw [eval nodeFin (closedVal _ (g.pushD cb) ((q.pushD h).pushD boxClosed)),val]
  apply congrArg node
  unfold branches
  apply absEq
  intro i _
  rw [val]
  apply absEq
  intro b _
  change look (ap (ap p i) b) = ap (absD look) (ap (ap p i) b)
  exact (eval lookFin (closedAp (closedAp h _) _)).symm


/-- This observation witnesses descent despite the absence of a decoder. -/
theorem passes {z W σ y ξ ρ} (w : W 0) (g : Valid ξ) (q : Valid ρ)
    (hy : Closed y) (u : holds z W T σ y) :
    Acc (below z W (val introT ξ ρ)) y := by
  have a : holds z W A (extendAt 0 (trees z W) σ) box := by
    intro p hp r
    change Acc (edge z W) (ap (absD node) p)
    rw [eval nodeFin hp]
    apply build
    intro i wi b hb
    exact r i wi ⟨fun _ => True,trivial⟩ b hb trivial
  have e : Acc (edge z W) (ap read y) := by
    rw [read,eval lookFin hy,look,← z.zero]
    exact u 0 w (trees z W) box boxClosed a
  exact pull (F := ap read) (h := edge z W) (fun _ _ b => mapped (equation g q) b) e y rfl

theorem control : Has 0 [] introT (.arr (P T) T) ∧
    (∀ d, ¬ Embeds 0 (P T) T introT d) ∧
    (∀ z W, W 0 → ∀ σ y, Closed y → holds z W T σ y →
      Acc (below z W (Fibre.run introT bot)) y) :=
  ⟨typed,fun _ => Fibre.callbackBound (.var _),
    fun _ _ w _ _ h u => passes w (fun _ => cb) (fun _ => cb) h u⟩

end Iterator
end F17.Height
