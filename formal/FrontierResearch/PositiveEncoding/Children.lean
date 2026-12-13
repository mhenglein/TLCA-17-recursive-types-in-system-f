import FrontierResearch.PositiveEncoding.Words

/-! Every private child lies below the same masked greatest value.
A child either sees a response at the upper bound or asks its own word.
The former forces agreement of the live calls. In the latter case the
successor cannot respond, even on supplying the greatest call. -/
namespace F17.PositiveEncoding
open Tm F17.Stream Pure.Model Positions
open Tags (ap absD bot cb eval closedAp closedAbs constFin finAp)
open Tags.Boundary (finId)
open Continuation (identClosed identAp)

def upper := mask big
theorem upperClosed : Closed upper := closedMask bigClosed
theorem upperSelf : R N upper upper := by
  intro j c allow b b' _ _ _ k l _ _ _
  cases j with
  | false =>
    change c.rel (ap (ap (ap upper bot) b) k) (ap (ap (ap upper bot) b') l)
    rw [upper,off,Tags.apBot,Tags.apBot,Tags.apBot,Tags.apBot]
    exact c.base
  | true =>
    rcases allow with bad|rfl|⟨_,rfl⟩
    · contradiction
    · exact trivial
    · change bit.rel (ap (ap (read upper) b) k) (ap (ap (read upper) b') l)
      rw [upper,back,bigAp,bigAp,bigAp,bigAp]
      exact Iff.rfl

structure Cap where
  d : D
  valid : Closed d
  self : R (.arr N W) d d

def on (m : Cap) (k : D) := send k bot big m.d upper ≠ bot
def yes (k : D) (i : Nat) := send k bot bot Continuation.ident (word i) ≠ bot
def answerAt (m : Cap) (i : Nat) (k : D) : D := fun _ => on m k ∨ yes k i
def child (m i) := mask (absD (fun _ => absD (answerAt m i)))

theorem sendFin (r d x) : Tags.Fin (fun k => send k bot r d x) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem nonemptyFin {f} (p : Tags.Fin f) (x : D) :
    FiniteAt x (fun y => f y ≠ bot) := by
  intro h
  have hit : ∃ a, f x a := Classical.byContradiction (fun e =>
    h (funext fun a => propext ⟨fun v => e ⟨a,v⟩,False.elim⟩))
  obtain ⟨a,v⟩ := hit
  obtain ⟨us,m,q⟩ := p _ _ v
  exact ⟨us,m,fun y fit b => show bot a from b ▸ q y fit⟩

variable (m : Cap)

theorem answerFin (i) : Tags.Fin (answerAt m i) := by
  rintro k a (u|u)
  · obtain ⟨us,p,q⟩ := nonemptyFin (sendFin big m.d upper) k u
    exact ⟨us,p,fun _ h => Or.inl (q _ h)⟩
  · obtain ⟨us,p,q⟩ := nonemptyFin (sendFin bot Continuation.ident (word i)) k u
    exact ⟨us,p,fun _ h => Or.inr (q _ h)⟩

theorem childClosed (i) : Closed (child m i) :=
  closedMask (closedAbs (constFin _) (fun _ _ =>
    closedAbs (answerFin m i) (fun _ _ _ _ _ h => h)))

theorem childBelow (i) : Square.subsetD (child m i) upper :=
  fun _ h => ⟨h.1,trivial⟩

theorem childAt (i) {b k} (a : Closed b) (c : Closed k) :
    ap (ap (read (child m i)) b) k = answerAt m i k := by
  rw [child,back,eval (constFin _) a,eval (answerFin _ _) c]

theorem loud (i) {b k} (a : Closed b) (c : Closed k) (u : on m k) :
    ap (ap (read (child m i)) b) k = big := by
  rw [childAt _ _ a c]
  exact funext fun _ => propext ⟨fun _ => trivial,fun _ => Or.inl u⟩

theorem agreeOn {k l} (r : KAt bit k l) : on m k ↔ on m l := by
  let c := interp (two True) N σ
  have dr : holds True (.arr (.var 0) W) (insertAt 0 c (insertAt 0 bit σ)) m.d m.d := by
    intro x y cx cy hh
    change holds True W _ _ _
    rw [constant wOK,constant wOK]
    exact m.self x y cx cy hh
  have br : holds True (.arr (.var 0) (.var 1)) (insertAt 0 c (insertAt 0 bit σ)) big big := by
    intro x y _ _ _
    change bit.rel (ap big x) (ap big y)
    rw [bigAp,bigAp]
    exact Iff.rfl
  have e : bit.rel (send k bot big m.d upper) (send l bot big m.d upper) :=
    r false c (Or.inl rfl) _ _ bigClosed bigClosed br _ _ m.valid m.valid dr
      _ _ upperClosed upperClosed upperSelf
  exact not_congr e

theorem agreeYes {k l} (r : KAt bit k l) (i) : yes k i ↔ yes l i := by
  let c := interp (two True) W σ
  have d : holds True (.arr (.var 0) W) (insertAt 0 c (insertAt 0 bit σ)) Continuation.ident Continuation.ident := by
    intro x y cx cy rel
    change holds True W _ _ _
    rw [constant wOK,constant wOK,identAp cx,identAp cy]
    exact rel
  have e : bit.rel (send k bot bot Continuation.ident (word i)) (send l bot bot Continuation.ident (word i)) :=
    r false c (Or.inl rfl) _ _ cb cb (basic _ _ _) _ _ identClosed identClosed d
      _ _ (wordClosed _) (wordClosed _) (wordSelf i)
  exact not_congr e

theorem childWeak (i j) : holds False N σ (child m i) (child m j) :=
  safe (t := .arr (.var 0) (.arr K (.var 0))) rfl _ _

theorem childSelf (i) : R N (child m i) (child m i) := by
  intro j c allow b b' cb₁ cb₂ _ k l ck cl r
  cases j with
  | false =>
    change c.rel (ap (ap (ap (child m i) bot) b) k) (ap (ap (ap (child m i) bot) b') l)
    rw [child,off,Tags.apBot,Tags.apBot,Tags.apBot,Tags.apBot]
    exact c.base
  | true =>
    rcases allow with bad|rfl|⟨_,rfl⟩
    · contradiction
    · exact trivial
    · change bit.rel (ap (ap (read (child m i)) b) k) (ap (ap (read (child m i)) b') l)
      have e : answerAt m i k = answerAt m i l := funext fun _ => propext
        (or_congr (agreeOn m r) (agreeYes r i))
      rw [childAt _ _ cb₁ ck,childAt _ _ cb₂ cl,e]
      exact Iff.rfl

theorem handlerYes (i j) : yes (handler i) j ↔ i = j := by
  rw [yes,accepted i cb cb identClosed (wordClosed _),identAp (wordClosed _),
    accepts,inspectWord]
  exact ⟨fun h => (Nat.succ.inj (Tags.unique h)).symm,fun e => by subst j; exact Ent.refl⟩

theorem oneHit {i j} (a : on m (handler i)) (b : on m (handler j)) : i = j := by
  have hit (n) : on m (handler n) ↔ accepts n (ap m.d upper) :=
    accepted _ cb bigClosed m.valid upperClosed
  have x := (hit _).mp a
  have y := (hit _).mp b
  unfold accepts at x y
  rcases simpleInspect (m.self _ _ upperClosed upperClosed upperSelf) with e|⟨n,e⟩
  · rw [e] at x; contradiction
  · rw [e] at x y
    exact Nat.succ.inj ((Tags.unique x).symm.trans (Tags.unique y))

theorem ignores {i j} (lt : i < j) : ∃ a, ¬ on m (handler a) ∧ (a = i ∨ a = j) := by
  by_cases p : on m (handler i)
  · exact ⟨j,fun q => Nat.ne_of_lt lt (oneHit m p q),Or.inr rfl⟩
  · exact ⟨i,p,Or.inl rfl⟩

theorem separated {i j a} (lt : i < j) (u : ¬ on m (handler a)) (choice : a = i ∨ a = j) :
    ¬ bit.rel (ap (ap (read (child m i)) bot) (handler a))
              (ap (ap (read (child m j)) bot) (handler a)) := by
  rw [childAt _ _ cb (handlerClosed _),childAt _ _ cb (handlerClosed _)]
  have hit (l) : answerAt m l (handler a) = bot ↔ a ≠ l := by
    refine ⟨fun b p => ?_,fun p => funext fun _ => propext ⟨fun h => ?_,False.elim⟩⟩
    · have t : answerAt m l (handler a) .ground := Or.inr ((handlerYes a l).mpr p)
      rw [b] at t
      exact t
    · exact h.elim u (fun v => p ((handlerYes a l).mp v))
  change ¬ (answerAt m i (handler a) = bot ↔ answerAt m j (handler a) = bot)
  rw [hit,hit]
  omega

/-- The requested successor equation alone. There is no zero premise. -/
structure Next (s h : Tm) : Prop where
  step : Has 0 [] s (.arr N N)
  choose : Has 0 [] h (selector N N)
  law : Conv (app (app (app h (var 0)) (var 2)) (app s (var 1))) (app (var 2) (var 1))

theorem rawNext {s h} (q : Next s h) {f v} (cf : Closed f) (cv : Closed v) :
    ap (ap (ap (Raw.value h) bot) f) (ap (Raw.value s) v) = ap f v := by
  have e := Tags.sound q.law Raw.valid (((Raw.valid.pushD cf).pushD cv).pushD cb)
  simp only [Tags.val,Raw.ignore q.choose,Raw.ignore q.step] at e
  exact e

/-- Observe one private handler through C021's actual result E. -/
theorem reflectChild {s h i j} (q : Next s h) (lt : i < j) :
    ¬ R N (ap (Raw.value s) (child m i)) (ap (Raw.value s) (child m j)) := by
  intro r
  obtain ⟨a,off,choice⟩ := ignores m lt
  let us := [bot,handler a]
  have g : R (seq N) (probe us) (probe us) := by
    intro u v cu cv rel x y cx cy _
    rw [applyProbe us cu cx,applyProbe us cv cy]
    apply tell
    exact rel true bit (Or.inr (Or.inr ⟨trivial,rfl⟩)) _ _ cb cb bit.base
      _ _ (handlerClosed _) (handlerClosed _) (handlerSelf a)
  have cs : Closed (Raw.value s) := Tags.closedVal _ Raw.valid Raw.valid
  have p := program q.choose True bot bot cb cb (basic _ _ _)
    _ _ (probeClosed us) (probeClosed us) g _ _ (closedAp cs _) (closedAp cs _) r
  rw [rawNext q (probeClosed us) (childClosed m i),rawNext q (probeClosed us) (childClosed m j)] at p
  have d := p bot bot cb cb (basic _ _ _)
  rw [applyProbe us (childClosed m i) cb,applyProbe us (childClosed m j) cb] at d
  have e : bit.rel (read (mask (call (read (child m i)) us)))
      (read (mask (call (read (child m j)) us))) :=
    d true bit (Or.inr (Or.inr ⟨trivial,rfl⟩))
  rw [back,back] at e
  exact separated m lt off choice e

end F17.PositiveEncoding
