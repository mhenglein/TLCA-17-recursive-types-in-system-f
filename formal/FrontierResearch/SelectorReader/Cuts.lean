import FrontierResearch.SelectorReader.Bounds

/-! One projection for every slot and tag. Downward closure lets us
discard the cut on the code in the upper bound for an application. -/
namespace F17.SelectorReader
open Pure.Model
open Height (sub)
open Tags (ap bot cb closedAp)
open MixedSelectors (Cut wrap Preserves Below Grows Ground Recovers)
open SelectorUnions (Increasing limit)

def cut : Nat → Cut
  | 0 => fun f _ => f .ground
  | n+1 => wrap (cut n) (cut n)

theorem finite (n) : Tags.Fin (cut n) := by
  induction n with
  | zero => exact fun f _ => Tags.Boundary.finId f .ground
  | succ n h => exact MixedSelectors.finWrap h

theorem closedCut (n) : Preserves (cut n) := by
  induction n with
  | zero => exact fun _ _ _ _ _ h => h
  | succ n h => exact MixedSelectors.wrapClosed (finite n) (finite n) h

theorem smaller (n) : Below (cut n) := by
  induction n with
  | zero => exact fun _ c a h => c (Square.greatest a) h
  | succ n h => exact MixedSelectors.wrapBelow h h

theorem ground (n) : Ground (cut n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n h => exact MixedSelectors.wrapGround h

theorem nextCut (n) : Grows (cut n) (cut (n+1)) := by
  induction n with
  | zero => exact fun _ c a z => closedCut 1 c (Square.greatest a) (ground 1 c z)
  | succ n h => exact MixedSelectors.wrapGrows h h (finite _)

theorem increasing {f} (p : Closed f) : Increasing (fun n => cut n f) := by
  intro i j e
  induction e with
  | refl => exact sub.refl _
  | step _ ih => exact ih.trans (nextCut _ p)

theorem recover (n) : Recovers n (cut n) := by
  induction n with
  | zero =>
    intro f _ a k
    cases a <;> simp at k
  | succ n ih =>
    intro f p a k v
    cases a with
    | ground => exact ground _ p v
    | arr us b =>
      simp only [Tok.arr.sizeOf_spec] at k
      apply ih (closedAp p (cut n (hull us))) b (by omega)
      refine ⟨us,v,?_⟩
      intro x e
      have y : sizeOf x < sizeOf us := List.sizeOf_lt_of_mem e
      exact ih (closedHull us) x (by omega) (member e)

theorem recoverLimit {f} (p : Closed f) : limit (fun n => cut n f) = f := by
  funext a
  apply propext
  refine ⟨?_,fun v => ⟨sizeOf a,recover _ p _ (Nat.le_refl _) v⟩⟩
  rintro ⟨n,v⟩
  exact smaller n p a v

theorem cleanCut (n) {f} (c : Closed f) (d : Clean f) : Clean (cut n f) :=
  (below.ofSub (smaller _ c)).clean d

theorem cutAp (n f) {x} (p : Closed x) : ap (cut (n+1) f) x = cut n (ap f (cut n x)) :=
  MixedSelectors.evalWrap (finite _) (finite _) _ p

theorem cutAct (n f t) {x} (p : Closed x) :
    sub (act (cut (n+2) f) t x) (cut n (act f t (cut n x))) := by
  have c := (tagLegal t).1
  rw [act,cutAp _ _ c,cutAp _ _ p]
  exact fun _ => (finite n).mono (((sub.refl f).app (smaller (n+1) c)).app (.refl _))

theorem atBottom {s f} (p : U s f) {t} (o : Ty.ok 0 t) (d : Free t) :
    small.holds (act f t bot) := by
  apply (bounds.up _ _ p).1 t o d small smallGood bot cb (fun _ h => h)
  cases s with
  | one => exact small.base
  | read => intro y _ _; rw [Tags.apBot]; exact small.base

theorem cleanU {s f} (c : Closed f) (p : U s f) : Clean f := by
  intro t h
  obtain ⟨i,o,_,d⟩ := spare I
  have v : ap f (code i) .ground :=
    ⟨[challenge t],h,by intro a m; simp at m; subst a; exact supply _ _⟩
  exact atBottom p o d _ .stop (ProperSubtree.Interval.high (closedAp c _) v bot)

theorem goodL (s) : Good (L s) :=
  ⟨fun _ _ h u => (bounds.complete s).down h u,fun _ c u => cleanU c (inside s _ u)⟩

theorem zeroCut {f} (h : ¬ f Tok.ground) : cut 0 f = bot := by
  funext a
  exact propext ⟨fun v => False.elim (h v),fun v => False.elim v⟩

theorem oneCut {s f} (c : Closed f) (p : U s f) (i x) : act (cut 1 f) i x = bot := by
  have u : ¬ ap f bot .ground := by
    intro v
    obtain ⟨t,o,_,d⟩ := spare I
    have k : sub bot (code t) := fun _ h => False.elim h
    exact atBottom p o d _ .stop (ProperSubtree.Interval.high (closedAp c _)
      (((sub.refl f).app k) _ v) bot)
  rw [act,cutAp _ _ (tagLegal i).1,zeroCut (codeLow i),zeroCut u,Tags.apBot]

end F17.SelectorReader
