import FrontierResearch.ChargedTests.Acyclic

/-! A one-clause example at H(V) that preserves the uncharged
answer for every policy and marked menu. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)

open FiniteSpecialisation.Relative (T)
open ExactResources (Grade)


open ExactResources (fits fitsOne fitsEmpty fitsAt Assignment nothing init)

def tiny (w : Web) (k z) := w.ty.code k (w.tm.code 0 z)
def fake (w : Web) (k z) :=
  let p := tiny w k z
  clause w p [literal w p k 0 [single z]] []
def proposed (w : Web) (k z) := wrapped w (tiny w k z) (single (fake w k z))

def boolTest (w : Web) (m : Pred w.L → Pred w.D → Prop) :
    Ty → Assignment w → Pred w.D
  | .var i, σ => σ i
  | .arr a b, σ => fun p =>
      fits (boolTest w m a σ) (w.tm.arg p) → boolTest w m b σ (w.tm.result p)
  | .all t, σ => fun p => ∀ L P, m L P → fits L (w.ty.arg p) →
      boolTest w m t (front P σ) (w.ty.result p)

theorem oldPolicy (m : ExactResources.Policy w) (t σ) :
    ExactResources.interp m t σ = boolTest w m.permits t σ := by
  induction t generalizing σ with
  | var => rfl
  | arr a b f g => simp only [ExactResources.interp,boolTest,f,g]
  | all t f => simp only [ExactResources.interp,boolTest,f]

theorem oldMenu {H : MarkedObservations.Heads} (m : MarkedObservations.Menu H) (t σ) :
    MarkedObservations.interp m t σ = boolTest H.w m.permits t σ := by
  induction t generalizing σ with
  | var => rfl
  | arr a b f g => simp only [MarkedObservations.interp,boolTest,f,g]
  | all t f => simp only [MarkedObservations.interp,boolTest,f]

variable (m : Pred w.L → Pred w.D → Prop)

theorem answer (k z σ) : boolTest w m (T V) σ (tiny w k z) ↔
    ∀ L P, m L P → fits L k → P z := by
  simp only [T,tiny,boolTest,w.ty.left,w.ty.right,w.tm.left,w.tm.right,
    fitsEmpty,true_implies,FiniteSpecialisation.Relative.a,head]

theorem noCost (p c σ) : boolTest w m U σ (pad w p c) := by
  simp only [U,pad,boolTest,w.tm.left,w.tm.right,fitsEmpty,true_implies]
  intro h
  obtain ⟨l,rfl⟩ := listRep c
  exact (fitsAt _ _).mp h _ List.mem_cons_self

theorem readClause (k z σ) (P : Pred w.D) (h : ¬ P (tiny w k z)) :
    boolTest w m U (front P σ) (fake w k z) ↔
      ¬ boolTest w m (T V) σ (tiny w k z) := by
  rw [answer]
  simp only [fake,U,clause,B,literal,boolTest,w.tm.left,w.tm.right,w.ty.left,w.ty.right,
    show bag ([] : List w.D) = 0 from rfl, List.map_nil,List.map_cons,
    show ∀ q : w.D, bag [q] = single q from fun _ => rfl,
    fitsEmpty,fitsOne,true_implies,head,show ∀ X : Pred w.D,
      front X (front P σ) 1 = P from fun _ => rfl,h,imp_false,Classical.not_not,not_true_eq_false]


theorem compare (k z σ) (v : (∀ L P, m L P → P (tiny w k z)) →
    boolTest w m (T V) σ (tiny w k z)) :
    boolTest w m (T V) σ (tiny w k z) ↔ boolTest w m V σ (proposed w k z) := by
  have a (Q : Pred w.D) :
      fits (boolTest w m U (front Q σ)) (single (pad w (tiny w k z) (single (fake w k z))) +
        single (fake w k z)) ↔ boolTest w m U (front Q σ) (fake w k z) := by
    rw [show ∀ x y : w.D, single x + single y = bag [x,y] from fun _ _ => rfl]
    simp [fitsAt,noCost]
  unfold proposed wrapped V
  simp only [boolTest,w.ty.left,w.ty.right,w.tm.left,w.tm.right,fitsEmpty,true_implies]
  constructor
  · intro h L P _ y
    by_cases g : P (tiny w k z)
    · exact g
    exact False.elim (((readClause m k z σ P g).mp ((a P).mp y)) h)
  intro f
  apply Classical.byContradiction
  intro h
  apply h
  apply v
  intro L P u
  apply Classical.byContradiction
  intro g
  exact g (f L P u ((a P).mpr ((readClause m k z σ P g).mpr h)))

theorem uncharged (m : ExactResources.Policy w) (k z) :
    ExactResources.interp m (T V) (init w) (tiny w k z) ↔
      ExactResources.interp m V (init w) (proposed w k z) := by
  rw [oldPolicy,oldPolicy]
  exact compare _ _ _ _ (fun h => False.elim (h _ _ (m.all (nothing _))))

theorem marked {H : MarkedObservations.Heads} (m : MarkedObservations.Menu H) (k z) :
    MarkedObservations.interp m (T V) (MarkedObservations.origin H) (tiny H.w k z) ↔
      MarkedObservations.interp m V (MarkedObservations.origin H) (proposed H.w k z) := by
  rw [oldMenu,oldMenu]
  apply compare
  intro a
  have x := a (nothing H.w.L) (fun p => ¬ m.live (H.name p)) (.inl ⟨rfl,fun _ h => h⟩)
  rw [← oldMenu]
  exact MarkedObservations.inactive (MarkedObservations.initial m) _ _ x

theorem trueSource (w : Web) {k} (u : k ≠ 0) (z) : rigid w (T V) (tiny w k z) := by
  have b : guarded w (T V) (tiny w k z) := by
    simp only [guarded,T,tiny,w.ty.left,w.ty.right,w.tm.left,FiniteSpecialisation.Relative.a]
    refine ⟨u,fun q v => ?_,trivial⟩
    obtain ⟨l,e,t⟩ := v
    have s := List.Perm.eq_nil (ExactResources.bagEq.mp (show bag l = bag [] from e))
    simp [s] at t
  exact basic b (by simp [T,RAlg,FiniteSpecialisation.Relative.a,Ty.ok,Ty.liftAt,V,U,B,P])

theorem oneValid (w : Web) (k z) : validClause w (tiny w k z) (fake w k z) := by
  refine ⟨_,_,rfl,?_,?_⟩
  · simp only [List.forall_mem_singleton]
    exact ⟨_,_,_,rfl⟩
  simp


theorem falseTarget (a : acyclic w) (k z) : ¬ rigid w V (proposed w k z) := by
  apply impossible a [fake w k z]
  simpa only [List.forall_mem_singleton] using oneValid w k z

theorem contrast (a : acyclic w) {k} (u : k ≠ 0) (z) :
    (∀ m : ExactResources.Policy w, ExactResources.interp m (T V) (init w) (tiny w k z) ↔
      ExactResources.interp m V (init w) (proposed w k z)) ∧
    (∀ g : Grade w, g.term (proposed w k z) = g.term (tiny w k z)) ∧
    rigid w (T V) (tiny w k z) ∧ ¬ rigid w V (proposed w k z) :=
  ⟨fun m => uncharged m k z,fun g => wrapGrade g _ _,trueSource w u z,falseTarget a k z⟩

end F17.ChargedTests
