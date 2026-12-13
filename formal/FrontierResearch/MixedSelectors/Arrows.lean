import FrontierResearch.MixedSelectors.Bounds
import FrontierResearch.ProperSubtree.Approx

/-! Approximate one arrow at a time. A bound on the depth needed
to recover an observation survives wrapping one or two arrows. -/
namespace F17.MixedSelectors
open Pure.Model
open Height (sub)
open ProperSubtree.Interval (compose high)
open Tags (ap absD eval constFin finAp closedAp closedAbs)
open Tags.Boundary (finId)

abbrev Cut := D → D

def wrap (g h : Cut) (f : D) : D := absD (fun x => h (ap f (g x)))

def arrows (s : Slot) (g : Cut) : Cut :=
  match s with
  | .one => wrap g g
  | .two => wrap g (wrap g g)

theorem finWrap {g h} (v : Tags.Fin h) : Tags.Fin (wrap g h) :=
  fun f a => compose v (finAp finId (constFin (g (hull (dom a))))) f (cod a)

theorem finArrows {g} (v : Tags.Fin g) (s) : Tags.Fin (arrows s g) := by
  cases s
  · exact finWrap v
  · exact finWrap (finWrap v)

theorem evalWrap {g h} (u : Tags.Fin g) (v : Tags.Fin h) (f) {x} (p : Closed x) :
    ap (wrap g h f) x = h (ap f (g x)) :=
  eval (compose v (finAp (constFin f) u)) p

theorem evalArrows {g} (u : Tags.Fin g) (s f) {x y} (p : Closed x) (q : Closed y) :
    run s (arrows s g f) x y = g (run s f (g x) (g y)) := by
  cases s
  · exact evalWrap u u f p
  · simp only [run,arrows,evalWrap u (finWrap u) f p,evalWrap u u _ q]

def Preserves (g : Cut) := ∀ ⦃f⦄, Closed f → Closed (g f)
def Below (g : Cut) := ∀ ⦃f⦄, Closed f → sub (g f) f
def Grows (g g' : Cut) := ∀ ⦃f⦄, Closed f → sub (g f) (g' f)
def Ground (g : Cut) := ∀ ⦃f : D⦄, Closed f → f .ground → g f .ground
def Recovers (n : Nat) (g : Cut) :=
  ∀ ⦃f⦄, Closed f → ∀ a, sizeOf a ≤ n → f a → g f a

theorem wrapClosed {g h} (u : Tags.Fin g) (v : Tags.Fin h) (c : Preserves h) :
    Preserves (wrap g h) :=
  fun f p => closedAbs (compose v (finAp (constFin f) u)) (fun _ _ => c (closedAp p _))

theorem arrowsClosed {g} (u : Tags.Fin g) (c : Preserves g) (s) :
    Preserves (arrows s g) := by
  cases s
  · exact wrapClosed u u c
  · exact wrapClosed u (finWrap u) (wrapClosed u u c)

theorem wrapBelow {g h} (u : Below g) (v : Below h) : Below (wrap g h) := by
  intro f p a m
  apply (etaSem p a).mp
  exact ((v (closedAp p _)).trans ((sub.refl f).app (u (closedHull _)))) _ m

theorem arrowsBelow {g} (u : Below g) (s) : Below (arrows s g) := by
  cases s
  · exact wrapBelow u u
  · exact wrapBelow u (wrapBelow u u)

theorem wrapGrows {g g' h h'} (u : Grows g g') (v : Grows h h') (k : Tags.Fin h') :
    Grows (wrap g h) (wrap g' h') := by
  intro f p a m
  have j := (sub.refl f).app (u (closedHull (dom a)))
  exact k.mono j (v (closedAp p _) (cod a) m)

theorem arrowsGrows {g g'} (u : Grows g g') (k : Tags.Fin g') (s) :
    Grows (arrows s g) (arrows s g') := by
  cases s
  · exact wrapGrows u u k
  · exact wrapGrows u (wrapGrows u u k) (finWrap k)

theorem wrapGround {g h} (u : Ground h) : Ground (wrap g h) :=
  fun _ p m => u (closedAp p _) (high p m _)

theorem arrowsGround {g} (u : Ground g) (s) : Ground (arrows s g) := by
  cases s
  · exact wrapGround u
  · exact wrapGround (wrapGround u)

theorem wrapRecovers {g h n} (u : Recovers n g) (v : Recovers n h) :
    Recovers n (wrap g h) := by
  intro f p a k m
  have c : sizeOf (cod a) ≤ sizeOf a := by cases a <;> simp [cod] <;> omega
  apply v (closedAp p (g (hull (dom a)))) (cod a) (Nat.le_trans c k)
  refine ⟨dom a,p (Ent.arrow (a := a) (b := .arr (dom a) (cod a))
    (fun x e => ⟨x,e,.refl⟩) .refl) m,?_⟩
  intro b e
  have d : sizeOf b < sizeOf a := by
    cases a with
    | ground => simp [dom] at e
    | arr us z =>
      have l : sizeOf b < sizeOf us := List.sizeOf_lt_of_mem e
      simp only [Tok.arr.sizeOf_spec]
      omega
  exact u (closedHull _) b (Nat.le_trans (Nat.le_of_lt d) k) (member e)

theorem arrowsRecovers {g n} (u : Recovers n g) (s) : Recovers n (arrows s g) := by
  cases s
  · exact wrapRecovers u u
  · exact wrapRecovers u (wrapRecovers u u)

end F17.MixedSelectors
