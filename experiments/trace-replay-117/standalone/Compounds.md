# Can a private type connect old choices?

An independent reader proposed `((id[A] k)[C]) h` with A = ∀Z.(X→Y)→Z. Here the two old names can occur together in a received type. Track both the local application and two opposite boundary crossings at a written variable. This is a local control. Its tags are test data and no global retraction is assumed.

````lean
import Components

namespace TLCA17.Private
open F17 FirstPass Cut17 Cut17.Numbered

/-- An opening at a written variable never follows the structure of
    its supplied operand, even if that operand begins with a universal. -/
theorem atVariable {ev path i s t w pos n j l u m k} {b : Deck l} {r : Deck u}
    (op : Opening ev path (.var i) s t w pos n j b r m k) :
    n = j ∧ m = k ∧ Ending (_a:=s i) (_b:=t i) b r ∧
    ∀ d g, ¬ Emits ev path (.var i) w pos n m d g := by
  cases op with
  | stop e => exact ⟨rfl,rfl,e,fun _ _ h => by cases h⟩

/-- If the available gates all have variable written types, no amount
    of intervening local computation can create a new written domain.
    This does not restrict the private types of those computations. -/
def simple (d : Ty) (_ : Tag) := ∃ i, d = .var i

theorem unchanged {v l n m past x f j k hist} {a : D v} {b : Deck l}
    {c : D x} {e : Deck f} (r : Run n m past j k hist a b c e)
    (head : Track simple a) (stack : All simple b) :
    n = j ∧ m = k ∧ ∀ t d g, Born t hist d g ↔ Born t past d g := by
  induction r with
  | done => exact ⟨rfl,rfl,fun _ _ _ => Iff.rfl⟩
  | step _ _ mv _ ih =>
    obtain ⟨h,s⟩ := moveKeep mv head stack
    exact ih h s
  | gate _ _ op _ ih =>
    obtain ⟨⟨i,rfl⟩,inner⟩ := head
    obtain ⟨fin,last,ending,none⟩ := atVariable op
    obtain ⟨f,l,mem⟩ := ih inner (endKeep ending stack)
    refine ⟨fin.trans f,last.trans l,?_⟩
    intro t d g
    rw [mem]
    constructor
    · intro more
      cases more with
      | prior before => exact before
      | fresh h => exact False.elim (none d g h)
    · exact Born.prior

/-- The other case. If the arrow is genuinely written, both older
    slots are already free together in the entering gate. -/
theorem togetherBefore {ev path d w pos n m a g i j}
    (child : Emits ev path d w pos n m a g) (old : i < n) (old' : j < n)
    (x : slotAt a g.slots i) (y : slotAt a g.slots j) :
    slotAt d w i ∧ slotAt d w j :=
  ⟨olderSlot child old x,olderSlot child old' y⟩

end TLCA17.Private

namespace TLCA17.Private
open F17 FirstPass Cut17 Cut17.Numbered Tm

-- X, Y are distinct older receptions. C is a fresh exterior name.
def names := add (add (add base (.ext 5)) (.rx 1 (.ext 4))) (.rx 0 (.ext 3))
def xy := Ty.arr (.var 0) (.var 1)
def mixed := Ty.all (.arr (xy.liftAt 0) (.var 0))
def actual := at0 names mixed
def naked := add base actual
def received := add base (.rx 2 actual)

theorem goodNames : Safe names :=
  push (push (push safe (a:=.ext 5) trivial) (a:=.rx 1 (.ext 4)) trivial)
    (a:=.rx 0 (.ext 3)) trivial

theorem form : actual = .all (.arr (.arr (.rx 0 (.ext 3)) (.rx 1 (.ext 4))) (.idx 0)) := rfl

theorem good : Good received naked :=
  FirstPass.grow (s:=base) (t:=base) ⟨safe,safe,fun _ => .eq⟩
    (well goodNames 0 mixed) 2

def inside := V.gate (.var 0) naked received (.ref 6 actual)
def outside := V.gate (.var 0) received naked inside
def env := add (fun _ => V.ref 7 (at0 names xy)) outside

-- ((id [∀Z.(X→Y)→Z] k) [C]) h
def phrase :=
  app (inst (app (inst ident mixed) (var 0)) (.var 2)) (var 1)

theorem typed : Has 3 [mixed,xy] phrase (.var 2) :=
  F17.FiniteSpecialisation.Check.sound rfl

theorem startOK : Ready (.code phrase names env) [] := by
  have w : W outside actual :=
    .gate (d:=.var 0) good (.gate (d:=.var 0) (rev good) (.ref (well goodNames 0 mixed)))
  refine ⟨_,.code typed goodNames ?_,.stop (.done ?_)⟩
  · intro i a h
    match i with
    | 0 => simp at h; subst a; exact w
    | 1 => simp at h; subst a; exact .ref (well goodNames 0 xy)
    | _+2 => simp at h
  · exact show atom (.ext 5) from trivial

def terminalStack : Fs := [.inst (.ext 5),.arg (.code (.var 1) names env)]

theorem openIt :
    Exec (.code phrase names env) [] 3 3 (.ref 6 actual) terminalStack := by
  have h₀ := startOK
  obtain ⟨_,_,p₁,h₁⟩ := advance h₀
  cases p₁
  obtain ⟨_,_,p₂,h₂⟩ := advance h₁
  cases p₂
  obtain ⟨_,_,p₃,h₃⟩ := advance h₂
  cases p₃
  obtain ⟨_,_,p₄,h₄⟩ := advance h₃
  cases p₄
  obtain ⟨_,_,p₅,h₅⟩ := advance h₄
  cases p₅
  obtain ⟨_,_,p₆,h₆⟩ := advance h₅
  cases p₆
  obtain ⟨_,_,p₇,h₇⟩ := advance h₆
  cases p₇
  obtain ⟨_,_,p₈,h₈⟩ := advance h₇
  cases p₈
  have ok : Fit actual terminalStack := by
    obtain ⟨_,w,f⟩ := h₈
    cases w
    exact f
  have a : Ready inside (.down 2 :: terminalStack) :=
    ⟨_,.gate (d:=.var 0) (rev good) (.ref (well goodNames 0 mixed)),.down ok⟩
  have b : Ready (.ref 6 actual) terminalStack := ⟨_,.ref (well goodNames 0 mixed),ok⟩
  exact .step h₀ .app (.step h₁ .inst (.step h₂ .app (.step h₃ .inst
    (.step h₄ .gen (.step h₅ .lam (.step h₆ .fetch (.step h₇ .fetch
      (.gate h₈ (.done .down) (.gate a (.done .cancel) (.done b))))))))))

/-- The labels are local to this control. The generic statement
    `unchanged` also applies to tags from any reachable earlier history. -/
def leftTag : Tag := ⟨1,[0],some 0,[2]⟩
def rightTag : Tag := ⟨2,[1],some 0,[2]⟩

theorem pair : Aligned received naked [2] :=
  extend (s:=base) (t:=base) (w:=[]) (fun _ => by simp) 2 actual

def detail : ∀ i, D (env i)
  | 0 => .gate leftTag pair (.gate rightTag (reverseSides pair) (.ref 6))
  | _+1 => .ref 7

def tag : D (.code phrase names env) := .code detail

theorem stress (past : List Event) (m : Nat) :
    ∃ hist, ∃ c : D (.ref 6 actual), ∃ r : Deck terminalStack,
      Run 3 m past 3 m hist tag .nil c r ∧
      ∀ t d g, Born t hist d g ↔ Born t past d g := by
  have here : Track simple tag := by
    intro i
    cases i with
    | zero => exact ⟨⟨0,rfl⟩,⟨0,rfl⟩,trivial⟩
    | succ => trivial
  obtain ⟨k,hist,c,r,run⟩ := liftRun openIt m past tag .nil
  obtain ⟨_,rfl,same⟩ := unchanged run here trivial
  exact ⟨hist,c,r,run,same⟩

end TLCA17.Private
````
