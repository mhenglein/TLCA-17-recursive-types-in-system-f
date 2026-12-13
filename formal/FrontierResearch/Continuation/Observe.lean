import FrontierResearch.Continuation.Inner

/-! Two kinds of callbacks recover exactly the observations needed at M.
One tests any token at the default tag. The other runs a fixed list of
arguments at the private tag. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Tags (ap absD eval bot cb codes closedAbs closedAp constFin)
open Positions (bit call callClosed callFin)
open Six (Simple)

def Thin (m : Ty) := Fibre.arrow (callback m bit) bit.rel

def readToken (a : Tok) (u : D) : D := fun _ => slice u 0 a
def readList (us : List D) (u : D) := call (slice u 1) us

structure Observer (f : D → D) : Prop where
  finite : Tags.Fin f
  closed : ∀ u, Closed u → Closed (f u)
  same : ∀ {u v}, Same u v → f u = f v

theorem tokenTest (a) : Observer (readToken a) where
  finite u _ := Tags.finAp Tags.Boundary.finId (constFin (codes.get 0)) u a
  closed _ _ := fun _ _ _ t => t
  same h := by unfold readToken; rw [h 0 (by decide)]

theorem listTest (us) : Observer (readList us) where
  finite := callFin us (Tags.finAp Tags.Boundary.finId (constFin _))
  closed _ c := callClosed us (sliceClosed c 1)
  same h := by unfold readList; rw [h 1 (by decide)]

theorem tokenEmpty {a u} : readToken a u = bot ↔ ¬ slice u 0 a :=
  ⟨fun h t => show bot .ground from h ▸ (show readToken a u .ground from t),
   fun h => funext fun _ => propext ⟨fun t => h t,False.elim⟩⟩

variable {b : Ty} {z s h} (p : Simple b)
  (q : Case (wrap (.all b)) (wrap (.all b)) z s h)
  {x y} (vx : ValidAt (wrap (.all b)) x) (vy : ValidAt (wrap (.all b)) y)

include p q vx in
theorem observerAp {i} (hi : i ≤ 1) {f} (u : Observer f) :
    ap (slice (step s x) i) (absD f) = f (sample (step s x) i) := by
  obtain ⟨r,cr,a,b⟩ := represent q p vx hi (closedAbs u.finite u.closed)
  rw [a,eval u.finite cr,u.same b]

include p q vx vy

theorem compare {i} (hi : i ≤ 1)
    (r : Thin (.all b) (slice (step s x) i) (slice (step s y) i))
    {f g} (u : Observer f) (v : Observer g)
    (a : ∀ d e, Closed d → Closed e → R (.all b) d e → bit.rel (f d) (g e)) :
    bit.rel (f (sample (step s x) i)) (g (sample (step s y) i)) := by
  rw [← observerAp p q vx hi u,← observerAp p q vy hi v]
  apply r _ _ (closedAbs u.finite u.closed) (closedAbs v.finite v.closed)
  intro d e cd ce m
  rw [eval u.finite cd,eval v.finite ce]
  exact a d e cd ce m

theorem recover (o : Ty.ok 1 b) {i} (hi : i ≤ 1)
    (r : Thin (.all b) (slice (step s x) i) (slice (step s y) i)) :
    R (.all b) (sample (step s x) i) (sample (step s y) i) := by
  apply rebuild p (sampleSelf p (vy.step q.step) hi)
  · funext a
    have w := compare p q vx vy hi r (tokenTest a) (tokenTest a) (by
      intro d e cd ce m
      unfold readToken
      rw [show slice d 0 = slice e 0 from sameZero p o cd ce m]
      exact Iff.rfl)
    change _ = bot ↔ _ = bot at w
    rw [tokenEmpty,tokenEmpty] at w
    exact propext ⟨fun u => Classical.byContradiction (fun d => w.mpr d u),
      fun v => Classical.byContradiction (fun d => w.mp d v)⟩
  · apply Positions.observe (Markers.simple p).1
    intro us vs g
    exact compare p q vx vy hi r (listTest us) (listTest vs) fun d e cd ce m =>
      g _ _ (sliceClosed cd 1) (sliceClosed ce 1) (atOne p m)

theorem assemble
    (a : ∀ i, i ≤ 1 → R (.all b) (sample (step s x) i) (sample (step s y) i)) :
    R (wrap (.all b)) (step s x) (step s y) := by
  apply (wrapTest _ _ _).mpr
  intro i c test k l ck cl r
  have t : i ≤ 1 := test.elim (by rintro rfl; decide) (fun q => q.1)
  obtain ⟨u,cu,f,g⟩ := represent q p vx t ck
  obtain ⟨v,cv,j,h⟩ := represent q p vy t cl
  rw [f,j]
  exact r _ _ cu cv (transfer (a i t) g h)

end F17.Continuation
