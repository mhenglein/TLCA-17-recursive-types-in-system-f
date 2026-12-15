# A genuine open inverse with a duplicated probe and a private operand

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Input

namespace Colour117.Nest
open F17 FirstPass Cut17.Numbered Copied
open Cut17.Numbered.Shadow.Check (left right g align)
open R2Split (Unpack Leaf)

def K1 := Ty.all (.var 1)
def W := Ty.all (.arr K1 (.var 0))
def privateT := Ty.all (.arr (.var 1) (.var 0))

def duplicate (a : Ty) (f : Tm) := Tm.app (.app (.lam a (.lam a (.var 0))) f) f
def param := Tm.gen (duplicate (.var 1) (.var 0))
def send (x : Tm) := Tm.gen (.lam K1 (.app (.inst x (.var 0))
  (.inst (.var 0) privateT)))
def readBack (x : Tm) := Tm.gen (.lam (.var 0) (.app (.inst x (.var 0)) param))
def e := Tm.lam U (send (.var 1))
def d := Tm.lam W (readBack (.var 1))

theorem scope : W.ok 0 := by simp [W,K1,Ty.ok]

theorem encoded : Has 0 [] e (.arr U W) :=
  .lam scopedU (.gen (.lam (by simp [K1,Ty.ok])
    (.app (.inst (b:=.arr (.var 0) (.var 0)) (.var rfl) (by simp [Ty.ok]))
      (.inst (b:=.var 1) (.var rfl) (by simp [privateT,Ty.ok])))))

theorem decoded : Has 0 [] d (.arr W U) :=
  .lam scope (.gen (.lam (by simp [Ty.ok]) (.app
    (.inst (b:=.arr K1 (.var 0)) (.var rfl) (by simp [Ty.ok]))
    (.gen (.app (.app (.lam (a:=.var 1) (by simp [Ty.ok])
      (.lam (a:=.var 1) (by simp [Ty.ok]) (.var rfl))) (.var rfl)) (.var rfl))))))

theorem raw : Conv (.app d (.app e (.var 0))) (.var 0) := by
  let x := Tm.inst (.var 1) (.var 0)
  let k := Tm.lam K1 (.app (.inst (.var 2) (.var 0)) (.inst (.var 0) privateT))
  have a : Conv (.app d (.app e (.var 0))) (readBack (.app e (.var 1))) :=
    .beta W _ _
  have b : Conv (.app e (.var 1)) (.gen k) := .beta U _ _
  have c : Conv (.app (.inst (.app e (.var 1)) (.var 0)) param)
      (.app x (.inst param privateT)) :=
    .trans (.app (.trans (.inst _ b) (.betaTy k _)) .refl)
      (.beta K1 (.app (.inst (.var 2) (.var 0)) (.inst (.var 0) privateT)) param)
  have r : Conv (.inst param privateT) (.var 0) :=
    .trans (.betaTy (duplicate (.var 1) (.var 0)) privateT)
      (.trans (.app (.beta (.var 0) (.lam (.var 0) (.var 0)) (.var 0)) .refl)
        (.beta (.var 0) (.var 0) (.var 0)))
  exact .trans a (.trans (.gen (.lam _ (.trans c (.app .refl r))))
    (.trans (.gen (.eta (.var 0) (.inst (.var 0) (.var 0)))) (.etaTy (.var 0))))


def x := FirstPass.V.ref 0 (at0 base U)
def f := FirstPass.V.ref 2 (.ext 1)
def gate := FirstPass.V.gate W base base (applyV (close e) x)
def decodeArg := FirstPass.V.code (.var 0) base (add (fun _ => close d) gate)
def encodeArg := FirstPass.V.code (.var 0) base (add (fun _ => close e) x)
def emptyEnv := fun _ : Nat => FirstPass.V.ref 0 (.ext 0)
def sent := FirstPass.V.code param left (add (add emptyEnv decodeArg) f)
def reply := FirstPass.V.code (.inst (.var 0) privateT) right
  (add (add emptyEnv encodeArg) (.gate K1 left right sent))

def und : ∀ j, D (emptyEnv j) := fun _ => .ref 0
def markG : D gate := .gate rootTag (by intro i; simp [rootTag])
  (appD (closedCode e) (.ref 0))
def markD : D decodeArg := .code (bind (fun _ => closedCode d) markG)
def markE : D encodeArg := .code (bind (fun _ => closedCode e) (.ref 0))
def markS : D sent := .code (bind (bind und markD) (.ref 2))
def markR : D reply := .code (bind (bind und markE) (.gate g align markS))

def initial := start U W e d
def path₀ : Fs := [.inst (.rx 0 (.ext 1)),.arg reply,.down 0]
def out : Deck path₀ := .inst (.arg markR (.down .nil))
def event : Event := ⟨rootTag,W,base,base,0,1,1,2⟩

theorem exactDeck {i t k m hist o l} {y : Deck l}
    (p : Run (z:=.ref i t) 0 1 [] k m hist initial (entry base 1 U) (.ref o) y) :
    k = 1 ∧ m = 2 ∧ hist = [event] ∧ (⟨_,y⟩ : NumberedStack) = ⟨_,out⟩ := by
  have p1 := step (step (step (step (step p .app) .fetch) .lam) .gen) .lam
  have p2 := step (step (step (step p1 .app) .inst) .fetch) .fetch
  have p3 := cross p2 (.all (.arr (extend (by intro i; simp [rootTag]) _ _) (.stop .down)))
  have p4 := step (step (step (step (step p3 .app) .fetch) .lam) .gen) .lam
  have p5 := step (step (step (step p4 .app) .inst) .fetch) .fetch
  cases p5 with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | step _ m => cases m


open R2Head

theorem selected : Selected out 1 markR := .inst .here
theorem slot : Pick (showEnv base) U (drop path₀) 1 (.var 0)
    (add (showEnv base) (.ext 1)) (FirstPass.erase reply) := .all trivial .here

theorem here : AtCut W (.var 0) right left 2 3 1 2 [event] [(0,1)] markR := by
  cases fromRawBoth scope encoded decoded raw with
  | head _ _ _ run _ kids =>
    obtain ⟨rfl,rfl,rfl,eq⟩ := exactDeck run
    cases eq
    cases kids _ _ _ _ slot with
    | found chosen child =>
      have eq := selectedUnique chosen.restore selected
      cases eq
      cases child
      assumption

def site : Site := ⟨0,g,K1,left,right⟩
def location : Address := ⟨2,2,.ext 1,[site]⟩
def label (n : Nat) : Incoming := ⟨2,2,.ext 1,.cut n,[site],.old [site] (.ext 1)⟩

theorem indistinguishable :
    address markR 0 [] 1 = some location ∧ address markR 0 [] 2 = some location ∧
    incoming (prime markR 0 []) 1 = some (label 1) ∧
    incoming (prime markR 0 []) 2 = some (label 2) ∧ label 1 ≠ label 2 := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro eq
  have p : Place.cut 1 = .cut 2 := congrArg Incoming.place eq
  cases p

end Colour117.Nest
````
