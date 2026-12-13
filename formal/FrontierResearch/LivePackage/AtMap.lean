import FrontierResearch.LivePackage.Scanner

/-! The iterator field receives a single map for all the samples. -/
namespace F17.FiniteSpecialisation.Joint.Live
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open Joins (identity ci)
open Growth (union unionFin)
open OpenQueries (keyTy point pointClosed pointOk idAt bounds merge above noLoop noSignal
  good combine visit scan visits finVisit finScan closedVisit closedScan outer inner typesA typesB va vb tagN)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def termsA (xs l) := push (testH xs l) (push bot F17.Stream.Raw.empty)
def termsB (xs l) := push (testL xs) (push identity (push identity (termsA xs l)))
def termsK (xs l) := push (testK xs) (termsB xs l)
theorem ra (xs l) : Valid (termsA xs l) := (F17.Stream.Raw.valid.pushD cb).pushD (closedH xs l)
theorem rb (xs l) : Valid (termsB xs l) := (((ra xs l).pushD ci).pushD ci).pushD (closedL xs)
theorem rk (xs l) : Valid (termsK xs l) := (rb xs l).pushD (closedK xs)
def pipe (xs l) := val view typesB (termsK xs l)
def package (xs l n) := val query (push point typesB) (push bot (push n (termsK xs l)))
def run (xs l x) := ap (ap x point) (testH xs l)
theorem closedPipe (xs l) : Closed (pipe xs l) := closedVal _ vb (rk xs l)
theorem closedPackage (xs l) {n} (h : Closed n) : Closed (package xs l n) :=
  closedVal _ (vb.pushD pointClosed) (((rk xs l).pushD h).pushD cb)

theorem askAt (xs l n) :
    ap (ap (val ask typesB (push n (termsK xs l))) point) bot =
      ap (testH xs l) (package xs l n) := by
  rw [ask,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) pointClosed,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,val,val,val,val]
  exact idAt (closedAp (closedH xs l) (package xs l n))

theorem directAt (xs l) {n} (h : Closed n) :
    ap (val direct typesB (push n (termsK xs l))) (testK xs) = run xs l n := by
  rw [direct,OpenQueries.direct,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) (closedK xs)]
  simp only [val]
  exact idAt (closedAp (closedAp h point) (testH xs l))

theorem atPipe (xs l) {n} (h : Closed n) :
    ap (pipe xs l) n = union (ap (testH xs l) (package xs l n)) (run xs l n) := by
  rw [pipe,view,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) h,val,val,val]
  have e := (rk xs l).pushD h
  change ap (ap (testL xs) (val ask typesB (push n (termsK xs l))))
    (val direct typesB (push n (termsK xs l))) = _
  rw [applyL xs (closedVal _ vb e) (closedVal _ vb e),bothFields,askAt xs l n,directAt xs l h]

def detectable (l : List Ty) (x : Pure.Model.D) :=
  Closed x ∧ ∃ i ∈ l, Active.lit i x

theorem consult (xs l i) {x} (c : Closed x) (s : Active.lit i x) :
    visit (package xs l x) i bot .ground := by
  have o : Closed (code i) := cp _
  rw [visit,package,query,pack,val,eval (finVal _ (Tags.change _) (Tags.fixed _)) o,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ci,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb,
    val,val,val,val,val,handler (c := closedH xs l) rfl rfl]
  change ap identity (ap (ap x (code i)) (testH xs l)) .ground
  rw [idAt (closedAp (closedAp c _) _)]
  exact (sub.refl _).app (stronger xs l) _ s

theorem triggers {xs l} (d : ∀ x ∈ xs, detectable l x) : fire xs (code N) (pipe xs l) := by
  refine ⟨Ent.refl,?_⟩
  intro x u
  obtain ⟨c,i,v,s⟩ := d x u
  rw [atPipe xs l c,applyH _ _ (closedPackage _ _ c)]
  exact .inl (.inl (visits v _ (consult xs l i c s)))

theorem retains (xs l) : sub (run xs l w) (ap (pipe xs l) w) := by
  rw [atPipe _ _ cw]
  exact fun _ h => .inr h

end F17.FiniteSpecialisation.Joint.Live
