import FrontierResearch.Six.Carrier

namespace F17.Six
open Pure.Model
open Tags (World codes bot cb ap apBot point cp absD closedAp)
open Square (bit bz bt bound monoArg joinD cj subsetD obs three)
noncomputable section

open Fibre (hi guard guardClosed onTag offTag hiAp)

/-- A single exceptional coordinate, exposed at tag 2. -/
def exceptional : Row := row (spike 1) bot bot bot bot bot
theorem clean : good exceptional := by
  intro j; cases j
  · exact spikeClosed _
  all_goals exact cb

def feed : Row := fun j => absD (Square.call (exceptional j))
def probe : Row := fun j => guard 0 (absD (fun _ => guard 2 (feed j)))

theorem feedGood : good feed :=
  fun _ => Tags.closedAbs (Square.cf _) (fun _ h => closedAp h _)
theorem probeGood : good probe :=
  fun j => guardClosed 0 (Tags.closedAbs (Tags.constFin _) (fun _ _ => guardClosed 2 (feedGood j)))

theorem onInput {x} (h : good x) :
    tailAt (atTag probe 1 x) 3 = feed := by
  funext j
  change ap (ap (ap (guard 0 _) (codes.get (0+1))) (x j)) (codes.get (2+1)) = _
  rw [onTag,Tags.eval (Tags.constFin _) (h j),onTag]

theorem offInput {x} (h : good x) {i j} (ne : i ≠ 1 ∨ j ≠ 3) :
    tailAt (atTag probe i x) j = diag bot := by
  funext l
  change ap (ap (ap (guard 0 _) (codes.get i)) (x l)) (codes.get j) = bot
  by_cases a : i = 1
  · have b := ne.resolve_left (by simpa using a)
    subst i
    rw [onTag,Tags.eval (Tags.constFin _) (h l),offTag _ _ _ b]
  · rw [offTag _ _ _ a,apBot,apBot]

theorem reply {k} (h : good k) : act feed k = act k exceptional :=
  funext fun j => Tags.eval (Square.cf _) (h j)

theorem equalPass (W U) : passes W U eq5 exceptional := by
  intro i _ u _ x _ _ j l a b
  have z (t : Slot) (nt : t ≠ .a) : exceptional t = bot := by
    cases t <;> first | rfl | contradiction
  simp only [act,atTag,tailAt,z j a,z l b,apBot]

theorem silentPass {W : World} (U) (m : ¬ W 2) : passes W U bal exceptional := by
  intro i hi u _ x _ _
  have e : act (atTag exceptional i u) x = diag bot := by
    have ne : i ≠ 2 := fun h => m (h ▸ hi)
    funext j
    cases j <;> simp [act,atTag,tailAt,exceptional,row,diag,spike,offTag _ _ _ ne]
  rw [e]
  exact bal.base

theorem safe {W : World} {e : Prop} (s : Ty) (h : W 1 → e → ¬ W 2) :
    holds (tests W e) (P (carrier s)) env probe := by
  rw [poly]
  intro i wi u gu j c m
  change holds _ _ _ (tailAt (atTag probe i u) j)
  by_cases hit : i = 1 ∧ j = 3
  · obtain ⟨rfl,rfl⟩ := hit
    rw [onInput gu,checkBody]
    intro k g r
    rw [reply g]
    rcases m.2 with bad|rfl|⟨_,rfl|⟨a,rfl⟩⟩
    · contradiction
    · exact trivial
    · exact r _ clean (equalPass _ _)
    · exact r _ clean (silentPass _ (h wi a))
  · rw [offInput gu (by omega)]
    exact basic _ _ _

def evaluate (p : D) := ap (obs p 2 bot) bot
theorem finiteEval : Tags.Fin evaluate := Tags.finAp Square.lf (Tags.constFin _)
theorem validEval : good (diag (absD evaluate)) :=
  fun _ => Tags.closedAbs finiteEval (fun _ h => closedAp (closedAp (closedAp h _) _) _)
theorem evaluates {x} (h : good x) : act (diag (absD evaluate)) x =
    act (atTag x 2 (diag bot)) (diag bot) :=
  funext fun j => Tags.eval finiteEval (h j)

theorem fails (s : Ty) : ¬ holds (tests three True) (P (carrier s)) env probe := by
  rw [poly]
  intro h
  have m := h 1 at1 (diag bot) (fun _ => cb) 3 bal
    ⟨at3,Or.inr (Or.inr ⟨rfl,Or.inr ⟨trivial,rfl⟩⟩)⟩
  change holds _ _ _ (tailAt (atTag probe 1 (diag bot)) 3) at m
  rw [onInput (x := diag bot) (fun _ => cb),checkBody] at m
  have ok : callback three (inputTest three True s bal) bal (diag (absD evaluate)) := by
    intro x g r
    rw [evaluates g]
    exact r 2 at2 _ (fun _ => cb) _ (fun _ => cb) (basic _ _ _)
  have y : sum (act feed (diag (absD evaluate))) := m _ validEval ok
  rw [reply validEval,evaluates clean] at y
  have one : bit (act (atTag exceptional 2 (diag bot)) (diag bot) .a) = 1 :=
    readSpike 1 2 cb cb
  simp only [sum,one] at y
  simp [act,atTag,tailAt,exceptional,row,diag] at y

end
end F17.Six
