import FrontierResearch.Algebra.Law

namespace F17.Algebra
open Pure.Model Square Instances
open Tags (codes bot cb ap absD closedAp closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Fibre (hi two goodTwo run program okRun repeatRow)
open Instances (code seq input inputClosed atInput valid)

variable {n : Nat} {t : Ty} {c r : Tm} {us : List Ty}

/-- The fresh result variable can be assigned any entry q. No table
membership for the whole carrier or P(t) occurs in this argument. -/
theorem reflect (hr : Has n [] r (RType t)) (p : uses us 0 r) (law : Law t c r)
    {x} (gx : good x)
    (rel : holds (table (tests us)) t start (act (program c x) x)) :
    holds (table (tests us)) (P t) start x := by
  rw [pair]
  intro i a b gb
  have g : good (atTag x i b) := actGood (actGood gx _) _
  apply observe (fun _ => (ok us).low) g
  intro q m k gk f
  let y := act (program c x) x
  have gy : good y := fun j => closedAp (okRun c _ (gx j)) _
  have rt : holds (table (tests us)) (RType t) start (program r x) :=
    Instances.typing hr p (fun _ => cb) (fun j _ => gx j)
      (fun _ => ⟨0,⟨by unfold three; decide,(ok us).low⟩,rfl⟩) (fun _ _ => rfl)
      (by intro i a u; simp at u)
  have rq := rt 0 q ⟨by unfold three; decide,m⟩
  have gs : good (steps i k b) := fun j => stepGood _ _ (gk j)
  have ret := rq _ gs (related (ok us) a gb f) y gy (by rw [weaken]; exact rel)
  have e : act (act (act (program r x) (diag (codes.get 0))) (steps i k b)) y =
      act k (atTag x i b) :=
    funext fun j => lawValue law i _ _ (gx j) (gk j)
  rw [← e]
  exact ret

theorem selected (hr : Has n [] r (RType t)) (p : uses us 0 r) (law : Law t c r) {j k v u}
    (hv : Closed v) (hu : Closed u)
    (rel : holds (table (tests us)) t start (two (code c j v) (code c k u)))
    (i) (a : three i) :
    holds (table (tests us)) t start (two (Fibre.Window.select j v i) (Fibre.Window.select k u i)) := by
  let z := two (input j v) (input k u)
  have g : good z := goodTwo (inputClosed j hv) (inputClosed k hu)
  have e : act (program c z) z = two (code c j v) (code c k u) := by
    funext l; cases l <;> rfl
  have out := reflect hr p law g (by rw [e]; exact rel)
  rw [pair] at out
  have b : atTag z i (diag bot) = two (Fibre.Window.select j v i) (Fibre.Window.select k u i) := by
    funext l; cases l <;> exact atInput _ _ _ cb
  exact b ▸ out i a _ (fun _ => cb)

theorem separate (hr : Has n [] r (RType t)) (p : uses us 0 r) (law : Law t c r)
    {i j} (e : i < j) :
    ¬ holds (table (tests us)) t start (two (seq c i) (seq c j)) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact separates (ok us) t (selected hr p law (j := 1) (k := 0) (Tags.cp .ground) (valid c j) r 2
        (by unfold three; decide))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact ih (Nat.lt_of_succ_lt_succ e)
        (selected hr p law (j := 0) (k := 0) (valid c i) (valid c j) r 1
          (by unfold three; decide))

theorem exclude (hc : Has n [] c (.arr (P t) t)) (hr : Has n [] r (RType t))
    (u : uses us 0 c) (p : uses us 0 r) (law : Law t c r) : False := by
  obtain ⟨R,f,s⟩ := (readyType (ok us) t (ρ := start) (fun _ => readyLeast)).1
  obtain ⟨i,j,e,a⟩ := repeatRow f (seq c)
  apply separate hr p law e
  apply (s _).mpr
  change R (seq c i) (seq c j)
  rw [a]
  exact (s _).mp (Instances.self hc u j)

end F17.Algebra
