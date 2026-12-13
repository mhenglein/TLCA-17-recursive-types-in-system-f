import FrontierResearch.ChildTransform.ReaderFamily
import FrontierResearch.FiniteSpecialisation.Separation
/-! Joint check for #58. Use the Boolean reader of #62 at 202f630.
    This file is outside the ordinary import tree. See reader-family.md.
    Pairing holds at S. The open case result is at the different type N(S). -/
namespace F17.ChildTransform.ReaderFamily.Check62
open Tm FiniteSpecialisation
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- S is the Boolean-reader carrier only. Free variables are x at 1 and y at 0.
def S := T false
def choose (i : Nat) := gen (lam a (lam a (var i)))
def readXY := lam bit (app (app (inst (var 0) S) (var 2)) (var 1))
def shared := lam S (lam S (app (C false) readXY))
def getSide (i : Nat) := lam S (app (app (D false) (var 0)) (choose i))

theorem maps :
    Has 0 [] shared (.arr S (.arr S S)) ∧
    Has 0 [] (getSide 1) (.arr S S) ∧ Has 0 [] (getSide 0) (.arr S S) := by
  exact ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl⟩

theorem recoverXY :
    Conv (app (D false) (app (C false) readXY)) readXY :=
  (recovery false).replace (R false S) readXY

theorem both :
    Conv (app (getSide 1) (app (app shared (var 1)) (var 0))) (var 1) ∧
    Conv (app (getSide 0) (app (app shared (var 1)) (var 0))) (var 0) := by
  constructor
  · apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.app (Conv.app .refl (Conv.app (Conv.beta _ _ _) .refl)) .refl)
    apply Conv.trans (Conv.app (Conv.app .refl (Conv.beta _ _ _)) .refl)
    apply Conv.trans (Conv.app recoverXY .refl)
    exact (Check.norm 8 (app readXY (choose 1))).property
  · apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.app (Conv.app .refl (Conv.app (Conv.beta _ _ _) .refl)) .refl)
    apply Conv.trans (Conv.app (Conv.app .refl (Conv.beta _ _ _)) .refl)
    apply Conv.trans (Conv.app recoverXY .refl)
    exact (Check.norm 8 (app readXY (choose 0))).property

theorem outside (p : Bool) :
    (∀ q, T p ≠ carrier q) ∧ ¬ Reader (.arr (H p a) a) := by
  constructor
  · intro q eq
    cases eq
  · intro h
    cases h with
    | opaqueArg lt _ _ _ => omega
    | arr domain _ =>
      cases domain with
      | opaqueArg lt _ _ _ => omega
      | arr arg _ =>
        cases arg with
        | quant inner =>
          cases inner with
          | opaqueArg lt _ last _ => simp [a,Ty.liftAt,Returning.endsAt] at last; omega
          | arr f _ =>
            cases f with
            | arr i _ => cases i
            | opaqueArg _ pos last _ =>
              simp [a,Returning.endsAt] at last
              subst_vars
              contradiction

def N := carrier S
def K := PositiveEncoding.channel S
def tag (flip : Bool) :=
  -- z, b, g, f, h. The last Boolean z is unused.
  let u := app (var 3) (var 1)
  gen (lam (H false a) (app (var 0) (pack false a
    (if flip then app (var 3) (app (var 2) u) else u))))
def neg := lam bit (app (app (inst (var 0) bit) (choose 0)) (choose 1))
def flag :=
  let reader := lam (Q false bit)
    (app (app (app (app (inst (var 0) bit) (lam bit (var 0))) neg) (choose 1)) (choose 1))
  lam S (app (inst (var 0) bit) reader)

def join (x y : Tm) := app (app shared x) y
def stop := join (tag false) (tag false)
def mark (w : Tm) := join (tag true) w
def testStop (w : Tm) := app flag (app (getSide 1) w)
def drop (w : Tm) := app (getSide 0) w

def expandS := allE (arrowE (H false a) (arrowE (Q false a) (packageE false) same) same)

theorem codes :
    Has 0 [] stop S ∧ Has 0 [] (lam S (mark (var 0))) (.arr S S) ∧
    Has 0 [] (lam S (testStop (var 0))) (.arr S bit) ∧
    Conv (testStop stop) (choose 1) ∧ Conv (testStop (mark (var 0))) (choose 0) ∧
    Conv (drop (mark (var 0))) (var 0) := by
  refine ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl,?_,?_,?_⟩
  · exact (Check.norm 10 (testStop stop)).property
  · exact (Check.norm 10 (testStop (mark (var 0)))).property
  · apply Conv.trans _ (expandS (var 0)).property
    exact (Check.norm 26 (drop (mark (var 0)))).property

def send (k : Tm) (ty : Ty) (r d y : Tm) :=
  app (app (app (inst k ty) r) d) y
def bindK (body : Tm) :=
  gen (lam (.arr a (.var 1)) (lam (.arr a S) (lam a body)))
-- y,d,r,x,l,b,n
def wrap := bindK (send (var 4) a (var 2)
  (lam a (mark (app (var 2) (var 0)))) (var 0))
-- y,d,r,k,b,t
def probeK := bindK (app (app (inst (testStop (app (var 1) (var 0))) (.var 1))
  (app (var 2) (var 0))) (send (var 3) a (var 2)
    (lam a (drop (app (var 2) (var 0)))) (var 0)))
def introN (body : Tm) := gen (lam a (lam K body))
def zero := introN (var 1)
def successor := lam N (introN (send (var 0) N
  (lam N (app (app (inst (var 0) a) (var 2)) wrap)) (lam N stop) (var 2)))
def recover := lam N (introN (app (app (inst (var 2) a) (var 1)) probeK))
-- y,d,r,t,f,b
def select := lam Stream.cell (lam (Stream.seq N) (lam N
  (app (app (inst (var 0) Stream.cell) (var 2))
    (gen (lam (.arr a Stream.cell) (lam (.arr a S) (lam a
      (app (var 4) (app recover (var 3))))))))))

theorem types :
    Has 0 [] zero N ∧ Has 0 [] successor (.arr N N) ∧
    Has 0 [] recover (.arr N N) ∧ Has 0 [] select (Stream.selector N N) := by
  exact ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl,Check.sound rfl⟩

def expandK := allE (arrowE (.arr a (.var 1)) same (arrowE (.arr a S)
    (arrowE a same expandS) (arrowE a same same)))
def expandN := allE (arrowE a same (arrowE K expandK same))
def roundTrip := app recover (app successor (var 0))

theorem restore : Conv roundTrip (var 0) := by
  apply Conv.trans _ (expandN (var 0)).property
  exact (Check.norm 30 roundTrip).property

def ask (x : Tm) := app (app (app select (var 0)) (var 2)) x

theorem exactCases : Stream.Case N N zero successor select := by
  have ok : N.ok 0 := carrierOK (by simp [S,T,H,Q,R,a,bit,sel,Ty.liftAt,Ty.ok])
  refine ⟨ok,ok,types.1,types.2.1,types.2.2.2,?_,?_⟩
  · exact (Check.norm 6 (app (app (app select (var 0)) (var 1)) zero)).property
  · apply Conv.trans _ (Conv.app (Conv.refl (x := var 2)) (expandN (var 1)).property)
    exact (Check.norm 32 (ask (app successor (var 1)))).property

/-- The auxiliary field depends on both n and x. It is never used to
    approximate the open reader w, which is saved as a separate field. -/
def forget := gen (lam (.arr a S) (lam (.arr a S) (lam a (tag true))))
def aux (n x : Tm) := app (app (inst n S)
  (app (app (inst x S) (tag false)) forget)) forget
def marked (n x w : Tm) := join (tag true) (join (aux n x) w)

-- v,y,d,r,x,l,b,n under the new reader lambda.
def dependentWrap := bindK (send (var 4) a (var 2)
  (lam a (marked (var 7) (var 4) (app (var 2) (var 0)))) (var 0))
def dependentProbe := bindK (app (app (inst (testStop (app (var 1) (var 0))) (.var 1))
  (app (var 2) (var 0))) (send (var 3) a (var 2)
    (lam a (drop (drop (app (var 2) (var 0))))) (var 0)))
def predN := lam N (introN (app (app (inst (var 2) a) (var 1)) dependentProbe))
def casesN := lam Stream.cell (lam (Stream.seq N) (lam N
  (app (app (inst (var 0) Stream.cell) (var 2))
    (gen (lam (.arr a Stream.cell) (lam (.arr a S) (lam a
      (app (var 4) (app predN (var 3))))))))))
-- l,b,n. The extra call has x,l,b,n in scope.
def directCall := lam N (app (app (inst (var 0) a) (var 2)) dependentWrap)
def anotherCall := lam N (send (var 1) N (directCall.liftAt 0) (lam N stop) (var 0))
def step (nested : Bool) := lam N (introN (send (var 0) N
  (if nested then anotherCall else directCall) (lam N stop) (var 2)))

theorem dependentTypes (nested : Bool) :
    Has 0 [] (step nested) (.arr N N) ∧ Has 0 [] predN (.arr N N) ∧
    Has 0 [] casesN (Stream.selector N N) := by
  cases nested <;> exact ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl⟩

/-- n,x,w are distinct open variables (indices 2,1,0). -/
def sample := marked (var 2) (var 1) (var 0)
theorem data :
    Has 0 [S,N,N] sample S ∧ Conv (testStop sample) (choose 0) ∧
    Conv (drop (drop sample)) (var 0) := by
  refine ⟨Check.sound rfl,(Check.norm 12 (testStop sample)).property,?_⟩
  apply Conv.trans _ (expandS (var 0)).property
  exact (Check.norm 30 (drop (drop sample))).property

theorem dependentRestore (nested : Bool) :
    Conv (app predN (app (step nested) (var 0))) (var 0) := by
  apply Conv.trans _ (expandN (var 0)).property
  cases nested
  · exact (Check.norm 32 (app predN (app (step false) (var 0)))).property
  · exact (Check.norm 32 (app predN (app (step true) (var 0)))).property

def onChild (nested : Bool) :=
  app (app (app casesN (var 0)) (var 2)) (app (step nested) (var 1))

/-- The two open equations at exactly N(S). In the true branch the
    actual supplied call also has head l. Both branches share casesN. -/
theorem dependentCases (nested : Bool) :
    Stream.Case N N zero (step nested) casesN := by
  have t := dependentTypes nested
  refine ⟨exactCases.input,exactCases.output,types.1,t.1,t.2.2,?_,?_⟩
  · exact (Check.norm 6 (app (app (app casesN (var 0)) (var 1)) zero)).property
  · apply Conv.trans _ (Conv.app (Conv.refl (x := var 2)) (expandN (var 1)).property)
    cases nested
    · exact (Check.norm 32 (onChild false)).property
    · exact (Check.norm 32 (onChild true)).property

end F17.ChildTransform.ReaderFamily.Check62
