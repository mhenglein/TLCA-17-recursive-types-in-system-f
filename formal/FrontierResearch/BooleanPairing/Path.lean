import FrontierResearch.BooleanPairing.Clock
import FrontierResearch.BooleanPairing.Channels
namespace F17.BooleanPairing.Signal
open Pure.Model Square F17.Stream
open F17.Positions (big bigClosed bigAp)
open Tags (bot cb ap apBot val closedAp closedAbs eval absD constFin finAp)

abbrev steps := Clock.iter

def partialN (k : Nat) := absD (fun _ => absD (fun f => absD (fun _ => steps f k bot)))

theorem finSteps (k) : Tags.Fin (fun f => steps f k bot) := by
  induction k with
  | zero => exact constFin _
  | succ k ih => exact finAp Tags.Boundary.finId ih

theorem goodSteps {f} (h : Closed f) (k) {x} (c : Closed x) : Closed (steps f k x) := by
  cases k with
  | zero => exact c
  | succ k => exact closedAp h _

theorem finWrap (k) : Tags.Fin (fun f => absD (fun _ => steps f k bot)) :=
  fun x a => finSteps k x (cod a)

theorem goodPartial (k) : Closed (partialN k) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (finWrap k)
    (fun _ h => closedAbs (constFin _) (fun _ _ => goodSteps h k cb)))

theorem partialRun (k) {f z} (u : Closed f) (v : Closed z) :
    app3 (partialN k) f z = steps f k bot := by
  rw [app3,partialN,eval (constFin _) cb,eval (finWrap _) u,eval (constFin _) v]

def walks (f : Row) (k : Nat) (z : Row) : Row := fun i => steps (f i) k (z i)
theorem goodWalk {f z} (u : good f) (v : good z) (k) : good (walks f k z) :=
  fun j => goodSteps (u j) _ (v j)

theorem keepWalk {c f z} (u : good f) (v : good z) (h : preserves c f)
    (a : c.holds z) (k) : c.holds (walks f k z) := by
  induction k with
  | zero => exact a
  | succ k ih => exact h _ (goodWalk u v k) ih

theorem partialTest (b k) : H b Church.N (diag (partialN k)) := by
  apply numeral.mpr
  intro c _ f u h z v _
  have eq : run (diag (partialN k)) f z = walks f k (diag bot) :=
    funext fun j => partialRun _ (u j) (v j)
  rw [eq]; exact keepWalk u (fun _ => cb) h c.base k

def traceC (f z : Row) : Can :=
  ⟨fun x => ∃ k, x = walks f k (diag bot) ∨ x = walks f k signal ∨ x = walks f k z,
    ⟨0,Or.inl rfl⟩⟩

theorem trace {n} (a : H small Church.N n) {f z} (u : good f) (v : good z) :
    (traceC f z).holds (run n f z) := by
  apply numeral.mp a (traceC f z) _ f u _ z v ⟨0,Or.inr (Or.inr rfl)⟩
  · rintro _ (rfl|rfl)
    · exact (traceC f z).base
    · exact ⟨0,Or.inr (Or.inl rfl)⟩
  · rintro _ _ ⟨k,rfl|rfl|rfl⟩
    · exact ⟨k+1,Or.inl rfl⟩
    · exact ⟨k+1,Or.inr (Or.inl rfl)⟩
    · exact ⟨k+1,Or.inr (Or.inr rfl)⟩

def Path (n : Row) (k : Nat) (b : Bool) :=
  ∀ f z, good f → good z →
    let x := app3 (n .a) (f .a) (z .a)
    let y := app3 (n .b) (f .b) (z .b)
    if b then x = steps (f .a) k (z .a) ∧ y = steps (f .b) k (z .b)
    else (x = steps (f .a) k bot ∧ y = steps (f .b) k bot) ∨
      (x = steps (f .a) k big ∧ y = steps (f .b) k big)

def Unique (tick : D) :=
  ∀ {i j : Nat} {x y : Bool}, steps tick i (if x then big else bot) =
    steps tick j (if y then big else bot) → i = j ∧ x = y

theorem path {tick} (ct : Closed tick) (un : Unique tick) {n} (a : H small Church.N n) :
    ∃ k b, Path n k b := by
  have e : ∃ (k : Nat) (b : Bool), app3 (n .d) tick big = steps tick k (if b then big else bot) := by
    obtain ⟨k,h|h|h⟩ := trace a (four cb cb cb ct) (four cb cb cb bigClosed)
    · exact ⟨k,false,congrFun h .d⟩
    · exact ⟨k,false,congrFun h .d⟩
    · exact ⟨k,true,congrFun h .d⟩
  obtain ⟨k,b,w⟩ := e
  refine ⟨k,b,?_⟩
  intro f z u v
  obtain ⟨j,h|h|h⟩ := trace a (four (u .a) (u .b) cb ct) (four (v .a) (v .b) cb bigClosed)
  · obtain ⟨rfl,rfl⟩ := un (j := j) (y := false) (w.symm.trans (congrFun h .d))
    exact Or.inl ⟨congrFun h .a,congrFun h .b⟩
  · obtain ⟨rfl,rfl⟩ := un (j := j) (y := false) (w.symm.trans (congrFun h .d))
    exact Or.inr ⟨congrFun h .a,congrFun h .b⟩
  · obtain ⟨rfl,rfl⟩ := un (j := j) (y := true) (w.symm.trans (congrFun h .d))
    exact ⟨congrFun h .a,congrFun h .b⟩

end F17.BooleanPairing.Signal
