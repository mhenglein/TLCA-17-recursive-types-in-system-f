import FrontierResearch.RigidAnswer.Expansion
import FrontierResearch.RigidAnswer.Coverage

/-! Membership at the ordinary Church type is at least as hard as
membership at the semantic least fixed point, uniformly in A. -/
namespace F17.RigidAnswer.Church
open Pure.Model Diagonal
open Tags (Can ap bot cb absD closedAbs closedAp eval constFin finAp cp)
open Tags.Boundary (finId)
open Joins (identity ci)
open Halving (pack packClosed)

def algebra (a X : Can) (g : D) :=
  ∀ p, Closed p → result a X.holds p → X.holds (ap g p)

def least (a : Can) : Can where
  holds t := ∀ X : Can, algebra a X identity → X.holds t
  base X _ := X.base

theorem idAt {x} (u : Closed x) : ap identity x = x := eval finId u
theorem liftResult {a X Y : Can} (s : sub X Y) {p} (h : result a X.holds p) :
    result a Y.holds p :=
  fun k ck v => h k ck (fun x cx t => v x cx (s x t))

theorem introLeast (a) : algebra a (least a) identity := by
  intro p cp' h X v
  exact v p cp' (liftResult (X := least a) (Y := X) (fun _ w => w _ v) h)

theorem reflectLeast (a) : Reflect a (least a).holds identity := by
  refine ⟨ci,(least a).base,fun p c => ⟨?_,introLeast a p c⟩⟩
  let X : Can := ⟨fun z => Closed z ∧ result a (least a).holds z,
    ⟨cb,fun k _ _ => by rw [Tags.apBot]; exact a.base⟩⟩
  have m : sub X (least a) := by
    intro x h
    -- Membership constraints on an algebra only apply to closed inputs.
    have v := introLeast a x h.1 h.2
    rwa [idAt h.1] at v
  have w : algebra a X identity := by
    intro t ct u
    rw [idAt ct]
    exact ⟨ct,liftResult m u⟩
  intro h
  rw [idAt c] at h
  exact (h X w).2

/-- C(A) = ∀X.(((X → A) → A) → X) → X. -/
def input := Ty.arr (.arr (.var 0) (.var 1)) (.var 1)
def C := Ty.all (.arr (.arr input (.var 0)) (.var 0))
def encode (t : D) := constD (ap L t)
theorem encodeClosed : maps encode :=
  fun t _ => closedAbs (constFin _) fun _ _ => closedAp fix.1 t

theorem fold {a X g} (cg : Closed g) (v : algebra a X g) {t}
    (h : (least a).holds t) : X.holds (run t g) := by
  have base : run bot g = ap g bot := by
    rw [runEq cb cg]
    suffices q : absD (layer L bot g) = bot by rw [q]
    funext u
    change ap bot _ (cod u) = bot u
    rw [Tags.apBot]
    rfl
  let Y : Can := ⟨fun z => X.holds (run z g),by
    rw [base]; exact v bot cb (fun _ _ _ => by rw [Tags.apBot]; exact a.base)⟩
  apply h Y
  intro p c t
  rw [idAt c]
  change X.holds (run p g)
  rw [runEq c cg]
  apply v _ (clayer c _)
  intro k ck legal
  rw [eval (layerFin (constFin _) (constFin _) (constFin _) finId) ck]
  apply t _ (cback g ck)
  intro x cx y
  rw [eval (backFin (constFin _) (constFin _) (constFin _) finId) cx]
  exact legal _ (runClosed x g) y

theorem reduces (a) {t} (ct : Closed t) :
    test a C (encode t) ↔ (least a).holds t := by
  constructor
  · intro h
    have j := h vv validVV (least a) trivial identity ci (introLeast a)
    change (least a).holds (ap (ap (encode t) (code vv)) identity) at j
    rw [encode,constD,eval (constFin _) (show Closed (code vv) from cp _)] at j
    change (least a).holds (expand t) at j
    rwa [identical ct] at j
  · intro h i _ X _ g cg k
    change X.holds (ap (ap (encode t) (code i)) g)
    rw [encode,constD,eval (constFin _) (show Closed (code i) from cp _)]
    exact fold (a := a) cg k h

theorem reindex {P} (p : Formula P) (f : D → D) (m : maps f) :
    Formula (fun a x => P a (f x)) := by
  induction p generalizing f with
  | atom u => exact .atom fun {_ _} h _ => u h _
  | imp _ _ i j => exact (i f m).imp (j f m)
  | all _ i =>
    have z := i (fun x => pack (f (fst x)) (snd x))
      (fun x cx => packClosed (m _ (firstMaps x cx)) (secondMaps _ cx))
    exact z.all.equiv fun _ _ _ => by simp only [getFst,getSnd]
  | equiv _ e i => exact (i f m).equiv fun _ x c => e _ _ (m x c)

theorem obstruction : ¬ Formula (fun a => test a C) := by
  intro h
  have k : Formula (fun a => (least a).holds) :=
    (reindex h encode encodeClosed).equiv fun a _ c => reduces a c
  obtain ⟨B,m,f⟩ := compileFormula k
  obtain ⟨_,c,u⟩ := (f B m (fun t => ⟨t,fun _ => rfl⟩) (reflectLeast (answer rules B))).2
  exact diagonal c u

end F17.RigidAnswer.Church
