import FrontierResearch.ReplyRange.Boundary

/-! The intermediate type may quantify and may be constant in A.
The extra arrow from A prevents a collision at the direct call. -/
namespace F17.Layered.Request
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Tags (absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)

def raised (T : Ty) := ((T.liftAt 0).liftAt 0).liftAt 0
def labelFor (T d : Ty) := Ty.arr d (Ty.put 0 d T)

theorem apart T d : d ≠ large (labelFor T d) := by
  intro e
  have eq := congrArg sizeOf e
  simp [large,labelFor] at eq
  omega

theorem named (T d B Z D) :
    low (raised T) (add D (add Z (add B (add (name d) seed)))) =
      (name (Ty.put 0 d T)).holds := by
  unfold raised low add
  rw [Tags.weaken,Tags.weaken,Tags.weaken]
  exact (Tags.substitute _ _ _ 0 d seed).symm

def through (x : D) := absD (fun p => ap x (ap p bot))
theorem throughAt {x p} (cp' : Closed p) : ap (through x) p = ap x (ap p bot) :=
  eval (finAp (constFin _) (finAp finId (constFin _))) cp'
theorem throughClosed {x} (cx : Closed x) : Closed (through x) :=
  closedAbs (finAp (constFin _) (finAp finId (constFin _))) fun _ _ => closedAp cx _

/-- e is typed *outside* the package binder. The argument u can mention
the package and all the surrounding variables. -/
structure Factors (m : Tm) (T : Ty) (e u : Tm) : Prop where
  scope : T.ok 1
  typed : Has 4 ΓD m (H a)
  lastMap : Has 4 ΓD e (.arr (raised T) a)
  arg : Has 4 (Q a :: ΓD) u (raised T)
  equation : Conv m (.lam (Q a) (.app (e.liftAt 0) u))

variable {m e u : Tm} {T : Ty}

theorem misses (f : Factors m T e u) {d B Z ζ s}
    (v : Good (add (name (large (labelFor T d))) (add Z (add B (add (name d) seed)))) ΓD ζ s) :
    ∃ z, Closed z ∧ (name (large (labelFor T d))).holds z ∧
      ap (Tags.val m ζ s) (constant z) ≠ z := by
  have ce := closedVal e v.g v.r
  have p := v.get _ _ _ f.lastMap
  have into : ∀ y, Closed y → (name (labelFor T d)).holds y →
      (name (large (labelFor T d))).holds (ap (through (Tags.val e ζ s)) y) := by
    intro y cy py
    rw [throughAt cy]
    apply p _ (closedAp cy _)
    change low (raised T) (add (name (large (labelFor T d))) (add Z (add B (add (name d) seed)))) _
    rw [named]
    exact py bot cb (name d).base
  obtain ⟨z,cz,pz,outside⟩ := ReplyRange.omitted (throughClosed ce) into
  refine ⟨z,cz,pz,?_⟩
  have c := constClosed cz
  have w := v.tm (Q a) c (constPass pz _)
  have q := w.get _ _ _ f.arg
  rw [named] at q
  have cy := ReplyRange.cc (closedVal u w.g w.r)
  have bad := outside _ cy (by intro x cx _; rw [ReplyRange.kc cx]; exact q)
  rw [throughAt cy,ReplyRange.kc cb] at bad
  rw [Tags.sound f.equation v.g v.r,ReplyRange.arg _ _ _ _ c,Tags.val,
    ← insert_zero,Tags.upTm,insert_zero]
  exact bad

theorem rejects (f : Factors m T e u) {d B Z ζ s}
    (v : Good (add (name (large (labelFor T d))) (add Z (add B (add (name d) seed)))) ΓD ζ s) :
    Tags.val m ζ s ≠ read := by
  intro h
  obtain ⟨z,cz,_,miss⟩ := misses f v
  exact miss (by rw [h,readAt cz])

def testOf (f : Factors m T e u) : Test m where
  typed := f.typed
  target := labelFor T
  fresh := apart T
  different := fun v _ => rejects f v

theorem noRecursor (f : Factors m T e u) {r body}
    (hr : Has 0 [] r (Interaction.recursion N body)) : ¬ Algebra.Law N (ctor m) r :=
  noRule (testOf f) hr

end F17.Layered.Request
