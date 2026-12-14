import FrontierResearch.ReplyGrowth.Examples

/-! No test confined to constant packages can establish a general
separation in the lower context. The term stays fixed. The semantic
operation at L D can depend on the proposed test. -/
namespace F17.ReplyGrowth
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment
  absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low read readClosed readAt readPass constant constClosed constPass ΓD Good)
open Layered.Request

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Tm
open Stream.Raw (empty)
open ReplyRange (const kc cc finConst)

-- Under q and l', use q[D] id id l' in both fields.
def body := call (var 0) a identA identA (var 1)
def wrapped := lam (Q a) (app (app (var 1) (ReplyRange.c body))
  (lam (FiniteSpecialisation.Joint.K a) (body.liftAt 0)))

theorem wrappedTyped : Has 4 ΓD wrapped (H a) := FiniteSpecialisation.Check.sound rfl

def offer (h : D) := absD (fun s => ap h (constant (ap s bot)))
def use (h) := const (offer h)
def env (h) := push (use h) empty

theorem finite (h : D) : Tags.Fin (fun s => ap h (constant (ap s bot))) :=
  finAp (constFin h) (finConst (finConst (finConst (finConst (finAp finId (constFin _))))))

theorem ok {h} (ch : Closed h) : Closed (use h) :=
  cc (closedAbs (finite h) fun _ _ => closedAp ch _)

theorem computes (h) {r s} (cr : Closed r) (cs : Closed s) :
    ap (ap (use h) r) s = ap h (constant (ap s bot)) := by
  rw [use,kc cr,offer,eval (finite _) cs]

theorem passing {h A π} (ph : low (H a) (add A π) h) :
    low (FiniteSpecialisation.Joint.L a) (add A π) (use h) := by
  intro r cr _ s cs ps
  rw [computes _ cr cs]
  exact ph _ (constClosed (closedAp cs _))
    (constPass (A := A) (ps bot cb (Tags.basic _ _ _ _)) π)

def tags := push (codes.get 1) empty
theorem valid : Valid tags := Layered.ce.pushD (codes.valid _)

theorem good (sample : Layered.Sample) (t d B Z) :
    Good (add (name (large t)) (add Z (add B (add (name d) seed)))) ΓD
      tags (env sample.value) := by
  refine ⟨valid,Layered.ce.pushD (ok sample.legal),?_,?_⟩
  · intro i
    cases i with
    | zero => exact ⟨1,trivial,rfl⟩
    | succ i => exact ⟨0,trivial,rfl⟩
  intro i u p
  cases i with
  | succ i => exact Tags.basic _ _ _ _
  | zero =>
    simp [ΓD] at p
    subst u
    apply passing
    exact sample.passes t

theorem agrees {h z} (ch : Closed h) (cz : Closed z) :
    ap (Tags.val wrapped tags (env h)) (constant z) = ap h (constant z) := by
  have c := constClosed cz
  have r : Valid (env h) := Layered.ce.pushD (ok ch)
  have r' := r.pushD c
  rw [wrapped,ReplyRange.arg _ _ _ _ c,Tags.val,Tags.val]
  change ap (ap (use h) _) _ = _
  rw [computes _ (closedVal _ valid r') (closedVal _ valid r'),
    ReplyRange.arg _ _ _ _ cb,← insert_zero,Tags.upTm]
  have eq := preserves cz a identA identA (var 1) valid r
  rw [direct,ReplyRange.arg _ _ _ _ c] at eq
  exact congrArg (fun x => ap h (constant x)) eq

theorem failsBoth (t : Ty) :
    ¬ (ap (Tags.val wrapped tags (env handler)) bot = bot ∨
      Bounded t (Tags.val wrapped tags (env handler))) := by
  intro e
  apply different (t := t) (m := handler) _ rfl
  rcases e with z | ⟨b,c,h,image⟩
  · left
    have k := agrees closed cb
    have emptyPackage : constant bot = bot := rfl
    rw [emptyPackage,z] at k
    exact k.symm
  refine .inr ⟨b,c,h,?_⟩
  intro w cw pw
  rw [← agrees closed cw]
  exact image _ cw pw

theorem noCoverage (c : Covers wrapped) : False :=
  failsBoth (c.target a) (c.check (good sample (c.target a) a (name a) (name a)) rfl)

/-- Under the package binder, f and g are still maps between B and A.
They cannot be reused directly as the two maps between B and D. -/
theorem oldMaps :
    Has 4 (Q a :: ΓD) (var 9) (.arr (.var 2) (.var 3)) ∧
    Has 4 (Q a :: ΓD) (var 8) (.arr (.var 3) (.var 2)) ∧
    ¬ Has 4 (Q a :: ΓD) (var 9) (.arr (.var 2) a) ∧
    ¬ Has 4 (Q a :: ΓD) (var 8) (.arr a (.var 2)) := by
  refine ⟨.var rfl,.var rfl,?_,?_⟩
  all_goals
    intro h
    cases h with | var e => contradiction

end F17.ReplyGrowth
