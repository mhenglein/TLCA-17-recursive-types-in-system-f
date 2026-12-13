import FrontierResearch.PositiveEncoding.Reader

/-! The live call is made on the actual child, with the actual handler.
No tag, nonemptiness or strictness condition is imposed on the reader. -/
namespace F17.PositiveEncoding
open Tm F17.Stream Pure.Model Positions
open Tags (ap absD bot cb closedAp closedVal eval finAp constFin)
open Square (subsetD)

def recurse := lam N (app (app (inst (var 0) (.var 0)) (var 2)) (var 1))
def live (e : Tm) := lam N (gen (lam (.var 0) (lam K
  (app (app (app (inst (var 0) N) recurse) (app e (var 2))) (var 2)))))

theorem liveTyped {e} (v : Has 0 [] e (reader W)) : Has 0 [] (live e) (.arr N N) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have k : K.ok 1 := nOK.2.1
  have t : Has 1 [K,.var 0,N] (var 0) K := .var rfl
  have r := Has.inst t (larger nOK)
  have x : Has 1 [N,K,.var 0,N] (var 0) N := .var rfl
  have call := Has.inst x a
  have u : Has 1 [K,.var 0,N] recurse (.arr N (.var 0)) :=
    .lam (larger nOK) (.app (.app call (.var rfl)) (.var rfl))
  exact .lam nOK (.gen (.lam a (.lam k (.app (.app (.app r u)
    (.app ((more v).append [K,.var 0,N]) (.var rfl))) (.var rfl)))))

def recur (tag b k : D) := absD (fun x => ap (ap (ap x tag) b) k)
theorem recurFin (t b k) : Tags.Fin (fun x => ap (ap (ap x t) b) k) :=
  finAp (finAp (finAp Tags.Boundary.finId (constFin _)) (constFin _)) (constFin _)
theorem recurClosed (t b k) : Closed (recur t b k) :=
  Tags.closedAbs (recurFin _ _ _) (fun _ h => closedAp (closedAp (closedAp h _) _) _)
theorem recurBot (t b k) : ap (recur t b k) bot = bot := by
  rw [recur,eval (recurFin _ _ _) cb,Tags.apBot,Tags.apBot,Tags.apBot]

theorem readClosedTerm {e q} (v : Has 0 [] e q) (t ρ) :
    Tags.val e (push t Raw.empty) ρ = Tags.val e Raw.empty ρ := by
  simpa only [insert_zero,(typeFree v).1] using Tags.upTy e 0 t Raw.empty ρ

theorem liveAt (m : Cap) {e} (v : Has 0 [] e (reader W)) (i) {tag b k}
    (ct : Closed tag) (cb₁ : Closed b) (ck : Closed k) :
    ap (ap (ap (ap (Raw.value (live e)) (child m i)) tag) b) k =
      send k bot (recur tag b k) (atChild m e i) (child m i) := by
  unfold Raw.value live
  rw [Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) (childClosed m i)]
  rw [Tags.val,eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) ct]
  rw [Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) cb₁]
  rw [Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) ck]
  simp only [Tags.val,readClosedTerm v,Raw.ignore v]
  rfl

theorem subAp {f g x y} (u : subsetD f g) (v : subsetD x y) :
    subsetD (ap f x) (ap g y) := by
  rintro a ⟨us,h,k⟩
  exact ⟨us,u _ h,fun t m => v _ (k t m)⟩

def ceiling {e} (v : Has 0 [] e (reader W)) : Cap where
  query k := send k bot big (ap (Raw.value e) upper) upper
  finite := sendFin _ _ _
  agree := by
    intro k l _ _ r
    let d := ap (Raw.value e) upper
    have cd : Closed d := closedAp (closedVal _ Raw.valid Raw.valid) _
    have dd : R (.arr N W) d d := program v True _ _ upperClosed upperClosed upperSelf
    let c := interp (two True) N σ
    have dr : holds True (.arr (.var 0) W) (insertAt 0 c (insertAt 0 bit σ)) d d := by
      intro x y cx cy hh
      change holds True W _ _ _
      rw [constant wOK,constant wOK]
      exact dd x y cx cy hh
    have br : holds True (.arr (.var 0) (.var 1)) (insertAt 0 c (insertAt 0 bit σ)) big big := by
      intro x y _ _ _
      change bit.rel (ap big x) (ap big y)
      rw [bigAp,bigAp]
      exact Iff.rfl
    exact r false c (Or.inl rfl) _ _ bigClosed bigClosed br _ _ cd cd dr
      _ _ upperClosed upperClosed upperSelf
  single := by
    intro i j a b
    let d := ap (Raw.value e) upper
    have cd : Closed d := closedAp (closedVal _ Raw.valid Raw.valid) _
    have dd : R (.arr N W) d d := program v True _ _ upperClosed upperClosed upperSelf
    have x := (accepted i cb bigClosed cd upperClosed).mp a
    have y := (accepted j cb bigClosed cd upperClosed).mp b
    unfold accepts at x y
    rcases simpleInspect (dd _ _ upperClosed upperClosed upperSelf) with u|⟨n,u⟩
    · rw [u] at x; contradiction
    · rw [u] at x y
      exact Nat.succ.inj ((Tags.unique x).symm.trans (Tags.unique y))

/-- When the upper query is empty, monotonicity forces the successor
query to be empty regardless of the recursive call. -/
theorem quiet {e} (v : Has 0 [] e (reader W)) (i) {k} (h : ¬ on (ceiling v) k) (r) :
    send k bot r (atChild (ceiling v) e i) (child (ceiling v) i) = bot := by
  have d : subsetD (atChild (ceiling v) e i) (ap (Raw.value e) upper) :=
    subAp (fun _ a => a) (childBelow _ _)
  have sub : subsetD (send k bot r (atChild (ceiling v) e i) (child (ceiling v) i))
      (send k bot big (ap (Raw.value e) upper) upper) :=
    subAp (subAp (subAp (fun _ a => a) (fun _ _ => trivial)) d) (childBelow _ _)
  have eq : send k bot big (ap (Raw.value e) upper) upper = bot := Classical.byContradiction h
  rw [eq] at sub
  exact funext fun _ => propext ⟨sub _,False.elim⟩

theorem viaCall (m : Cap) {q : Ty} {e i j} (ok : q.ok 0) (pairs : twins m q e i j)
    {k l u v c tag b b' t t'} (r : holds True (channel q) (insertAt 0 c σ) u v) (calls : c.rel t t')
    (x : ap (recur tag b k) (child m i) = t)
    (y : ap (recur tag b' l) (child m j) = t') :
    c.rel (send u bot (recur tag b k) (atChild m e i) (child m i))
      (send v bot (recur tag b' l) (atChild m e j) (child m j)) := by
  let a := Hidden.rect (child m i) (child m j)
  have f : holds True (.arr (.var 0) (.var 1)) (insertAt 0 a (insertAt 0 c σ))
      (recur tag b k) (recur tag b' l) := by
    intro u v _ _ rel
    change c.rel _ _
    rcases show a.rel u v from rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [recurBot,recurBot]; exact c.base
    · rw [x,y]; exact calls
  have d : holds True (.arr (.var 0) q) (insertAt 0 a (insertAt 0 c σ))
      (atChild m e i) (atChild m e j) := by
    intro u v cu cv rel
    change holds True q _ _ _
    rw [constant ok,constant ok]
    exact pairs _ _ cu cv rel
  exact r false a (Or.inl rfl) _ _ (recurClosed _ _ _) (recurClosed _ _ _) f
    _ _ (atClosed m e i) (atClosed m e j) d _ _ (childClosed m i) (childClosed m j)
    (show a.rel (child m i) (child m j) from Or.inr ⟨rfl,rfl⟩)

theorem noLive {e h} (v : Has 0 [] e (reader W)) : ¬ Next (live e) h := by
  intro next
  let m := ceiling v
  obtain ⟨i,j,lt,twin⟩ := repeated m wordBodyOK v
  apply reflectChild m next lt
  intro tag c allow b b' cb₁ cb₂ _ k l ck cl r
  change c.rel (ap (ap (ap _ (codeAt tag)) b) k) (ap (ap (ap _ (codeAt tag)) b') l)
  rw [liveAt m v i (validCode tag) cb₁ ck,liveAt m v j (validCode tag) cb₂ cl]
  cases tag with
  | false =>
    apply viaCall m wOK twin r c.base
    · rw [recur,eval (recurFin _ _ _) (childClosed _ _),codeAt,child,off,Tags.apBot,Tags.apBot]
    · rw [recur,eval (recurFin _ _ _) (childClosed _ _),codeAt,child,off,Tags.apBot,Tags.apBot]
  | true =>
    rcases allow with bad|rfl|⟨_,rfl⟩
    · contradiction
    · exact trivial
    · by_cases sig : on m k
      · apply viaCall m wOK twin r (show bit.rel big big from Iff.rfl)
        · rw [recur,eval (recurFin _ _ _) (childClosed _ _)]
          exact loud m i cb₁ ck sig
        · rw [recur,eval (recurFin _ _ _) (childClosed _ _)]
          exact loud m j cb₂ cl ((agreeOn m ck cl r).mp sig)
      · have offL := quiet v i sig (recur big b k)
        have offR := quiet v j (mt (agreeOn m ck cl r).mpr sig) (recur big b' l)
        exact iff_of_true offL offR

theorem noCase {z e h} (v : Has 0 [] e (reader W)) :
    ¬ Case N N z (live e) h :=
  fun c => noLive v ⟨c.step,c.choose,c.next⟩

end F17.PositiveEncoding
