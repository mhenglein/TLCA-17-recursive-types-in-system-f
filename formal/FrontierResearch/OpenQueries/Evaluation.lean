import FrontierResearch.OpenQueries.Handler

/-! Evaluate the open type request and the direct recursive branch.
The same semantic map both signals on every listed probe and
dominates evaluation of the original child at the outer handler. -/

namespace F17.FiniteSpecialisation.Joint.OpenQueries
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open BooleanPairing.Head (pulse closedPulse)
open Paths.Mixed.Boundary (tower strict)
open Growth (union unionFin)
open Joins (identity ci)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def typesA := push point (coded (base N))
def typesB := push point typesA
def termsA (l) := push (testH l) (push bot F17.Stream.Raw.empty)
def termsB (l) := push (testL l) (push identity (push identity (termsA l)))
def termsK (l) := push (testK l) (termsB l)
theorem va : Valid typesA := (valid (base N)).pushD pointClosed
theorem vb : Valid typesB := va.pushD pointClosed
theorem ra (l) : Valid (termsA l) := (F17.Stream.Raw.valid.pushD cb).pushD (closedH l)
theorem rb (l) : Valid (termsB l) := (((ra l).pushD ci).pushD ci).pushD (closedL l)
theorem rk (l) : Valid (termsK l) := (rb l).pushD (closedK l)
theorem tagN : tag N typesB = code N := by
  unfold typesB typesA point
  rw [envEq,envEq]
  have u : legal (extend keyTy (extend keyTy (base N))) := by
    rintro (_|_|j)
    · exact pointOk
    · exact pointOk
    · exact legalBase N j
  rw [packed u,literal closedN]

def pipe (l) := val view typesB (termsK l)
def package (l n) := val query (push point typesB) (push bot (push n (termsK l)))
def run (l x) := ap (ap x point) (testH l)
theorem closedPipe (l) : Closed (pipe l) := closedVal _ vb (rk l)
theorem closedPackage (l) {n} (h : Closed n) : Closed (package l n) :=
  closedVal _ (vb.pushD pointClosed) (((rk l).pushD h).pushD cb)

theorem askAt (l n) :
    ap (ap (val ask typesB (push n (termsK l))) point) bot =
      ap (testH l) (package l n) := by
  rw [ask,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) pointClosed,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,val,val,val,val]
  exact idAt (closedAp (closedH l) (package l n))

theorem directAt (l) {n} (h : Closed n) :
    ap (val direct typesB (push n (termsK l))) (testK l) = run l n := by
  rw [direct,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedK l)]
  simp only [val]
  exact idAt (closedAp (closedAp h point) (testH l))

theorem atPipe (l) {n} (h : Closed n) :
    ap (pipe l) n = union (ap (testH l) (package l n)) (run l n) := by
  rw [pipe,view,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) h,val,val,val]
  have e := (rk l).pushD h
  change ap (ap (testL l) (val ask typesB (push n (termsK l))))
    (val direct typesB (push n (termsK l))) = _
  rw [applyL l (closedVal _ vb e) (closedVal _ vb e),bothFields,askAt l n,directAt l h]

/-- The supplied type i is chosen by the semantic consumer of the package. -/
theorem consult (l i) : visit (package l (pulse i)) i bot .ground := by
  have c : Closed (code i) := cp _
  rw [visit,package,query,pack,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) c,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb]
  simp only [val,tag,a,push]
  rw [idAt (closedAp (closedAp (closedPulse i) (code i)) _)]
  exact (sub.refl (ap (pulse i) (code i))).app
    (fun _ e => False.elim e) _ (BooleanPairing.Head.lights i)

theorem triggers (l) : fire l (code N) (pipe l) := by
  refine ⟨Ent.refl,?_⟩
  intro i v
  rw [atPipe l (closedPulse i),applyH _ (closedPackage _ (closedPulse _))]
  exact .inl (.inl (visits v _ (consult l i)))

theorem retains (l) : sub (run l w) (ap (pipe l) w) := by
  rw [atPipe _ cw]
  exact fun _ h => .inr h

end F17.FiniteSpecialisation.Joint.OpenQueries
