import FrontierResearch.PositiveEncoding.Signal
import FrontierResearch.PositiveEncoding.Live

/-! Allow an arbitrary program to use the live call and a separate
reader at the hidden type. Both case laws are now required. -/
namespace F17.PositiveEncoding
open Tm F17.Stream Pure.Model Positions
open Tags (ap bot cb eval closedAp closedVal)

def builder (q : Ty) := Ty.all (.arr (.var 0) (.arr K (channel q)))
def relay (p e : Tm) := lam N (gen (lam (.var 0) (lam K
  (app (app (app (inst (app (app (inst p (.var 0)) (var 1)) (var 0)) N)
    recurse) (app e (var 2))) (var 2)))))

theorem relayTyped {q : Ty} {p e} (ok : q.ok 0) (a : Has 0 [] p (builder q))
    (v : Has 0 [] e (reader q)) : Has 0 [] (relay p e) (.arr N N) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have k : K.ok 1 := nOK.2.1
  have g := Has.inst ((more a).append [K,.var 0,N]) y
  simp [Ty.put,channel,Ty.liftAt,putClosed (larger ok)] at g
  have f := Has.inst (Has.app (Has.app g (.var (i := 1) rfl)) (.var (i := 0) rfl)) (larger nOK)
  simp [Ty.put,putClosed ok] at f
  have x : Has 1 [N,K,.var 0,N] (var 0) N := .var rfl
  have call := Has.inst x y
  have u : Has 1 [K,.var 0,N] recurse (.arr N (.var 0)) :=
    .lam (larger nOK) (.app (.app call (.var rfl)) (.var rfl))
  exact .lam nOK (.gen (.lam y (.lam k (.app (.app (.app f u)
    (.app ((more v).append [K,.var 0,N]) (.var rfl))) (.var rfl)))))

def finalStep (p : Tm) (tag b k : D) := ap (ap (ap (Raw.value p) tag) b) k

theorem relayAt (m : Cap) {q p e} (a : Has 0 [] p (builder q)) (v : Has 0 [] e (reader q))
    (i) {tag b k} (ct : Closed tag) (cb₁ : Closed b) (ck : Closed k) :
    ap (ap (ap (ap (Raw.value (relay p e)) (child m i)) tag) b) k =
      send (finalStep p tag b k) bot (recur tag b k) (atChild m e i) (child m i) := by
  unfold Raw.value relay
  rw [Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) (childClosed m i)]
  rw [Tags.val,eval (Tags.finVal _ (Tags.change _) (Tags.fixed _)) ct]
  rw [Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) cb₁]
  rw [Tags.val,eval (Tags.finVal _ (Tags.fixed _) (Tags.change _)) ck]
  simp only [Tags.val,readClosedTerm a,readClosedTerm v,Raw.ignore a,Raw.ignore v]
  rfl

def successCap {s z h} (q : Case N N z s h) : Cap where
  query := ap (Signal.signal s)
  finite := Tags.finAp (Tags.constFin _) Tags.Boundary.finId
  agree := by
    intro k l ck cl r
    exact program q.step True _ _ upperClosed upperClosed upperSelf true bit
      (Or.inr (Or.inr ⟨trivial,rfl⟩)) _ _ bigClosed bigClosed (show bit.rel big big from Iff.rfl)
      _ _ ck cl r
  single := Signal.atMostOne q

theorem silence {s z h} (q : Case N N z s h) (i b) {k} (u : ¬ on (successCap q) k) :
    ap (ap (read (ap (Raw.value s) (child (successCap q) i))) b) k = bot := by
  have sub : Square.subsetD (ap (ap (read (ap (Raw.value s) (child (successCap q) i))) b) k)
      (ap (Signal.signal s) k) :=
    subAp (subAp (subAp (subAp (fun _ a => a) (childBelow _ _)) (fun _ a => a))
      (fun _ _ => trivial)) (fun _ a => a)
  have eq : ap (Signal.signal s) k = bot := Classical.byContradiction u
  rw [eq] at sub
  exact funext fun _ => propext ⟨sub _,False.elim⟩

/-- The builder and reader are both unrestricted closed programs of
their stated types. No normal form or Church-style discipline on either. -/
theorem noRelay {t : Ty} {z p e h} (body : Fibre.Body t) (ok : Ty.ok 0 (.all t))
    (a : Has 0 [] p (builder (.all t))) (v : Has 0 [] e (reader (.all t))) :
    ¬ Case N N z (relay p e) h := by
  intro q
  let m := successCap q
  obtain ⟨i,j,lt,twin⟩ := repeated m body v
  apply reflectChild m ⟨q.step,q.choose,q.next⟩ lt
  intro tag c allow b b' cb₁ cb₂ bs k l ck cl r
  have step : holds True (channel (.all t)) (insertAt 0 c σ)
      (finalStep p (codeAt tag) b k) (finalStep p (codeAt tag) b' l) :=
    program a True tag c allow _ _ cb₁ cb₂ bs _ _ ck cl r
  change c.rel (ap (ap (ap _ (codeAt tag)) b) k) (ap (ap (ap _ (codeAt tag)) b') l)
  cases tag with
  | false =>
    rw [relayAt m a v i (validCode false) cb₁ ck,relayAt m a v j (validCode false) cb₂ cl]
    apply viaCall m ok twin step c.base
    · rw [recur,eval (recurFin _ _ _) (childClosed _ _),codeAt,child,off,Tags.apBot,Tags.apBot]
    · rw [recur,eval (recurFin _ _ _) (childClosed _ _),codeAt,child,off,Tags.apBot,Tags.apBot]
  | true =>
    rcases allow with bad|rfl|⟨_,rfl⟩
    · contradiction
    · exact trivial
    · by_cases sig : on m k
      · rw [relayAt m a v i (validCode true) cb₁ ck,relayAt m a v j (validCode true) cb₂ cl]
        apply viaCall m ok twin step (show bit.rel big big from Iff.rfl)
        · rw [recur,eval (recurFin _ _ _) (childClosed _ _)]
          exact loud m i cb₁ ck sig
        · rw [recur,eval (recurFin _ _ _) (childClosed _ _)]
          exact loud m j cb₂ cl ((agreeOn m ck cl r).mp sig)
      · exact iff_of_true (silence q i b sig) (silence q j b' (mt (agreeOn m ck cl r).mpr sig))

end F17.PositiveEncoding
