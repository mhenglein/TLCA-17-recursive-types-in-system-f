import FrontierResearch.MenuDiagonal.Negative
import FrontierResearch.CarrierAmplification.Controls

/-! The common outer fields of both known packages also read the
complement of a union. There is no split hypothesis here. -/
namespace F17.MenuDiagonal.Field
open Pure.Model Diagonal CarrierAmplification
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval initial)
open Tags.Boundary (finId)
open PositiveRequests (atCode)

def inner (x g : D) := absD fun _ => pair x (ap g bot)
def probe (b : Ty) (x : D) := atTag b (absD fun _ => absD (inner x))
def trial (b c : Ty) (x : D) := atTag c (absD fun h => ap h (probe b x))
def ask (b : Ty) (g h : D) := ap (ap (ap (ap h (code b)) bot) g) bot

theorem innerFin (x) : Tags.Fin (inner x) :=
  fun y t => pairFin (constFin x) (finAp finId (constFin bot)) y (cod t)

theorem askFin (b g) : Tags.Fin (ask b g) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem trialFin (b c) {x} (u : Tags.Fin x) : Tags.Fin (fun y => trial b c (x y)) := by
  have f : Tags.Fin (fun y => probe b (x y)) :=
    tagged b (fun y t =>
      pairFin u (constFin (ap (hull (dom (cod t))) bot)) y (cod (cod (cod t))))
  exact tagged c (fun y t => finAp (constFin (hull (dom t))) f y (cod t))

theorem goodProbe (b) {x} (u : Closed x) : Closed (probe b x) :=
  tagGood _ (closedAbs (constFin _) fun _ _ =>
    closedAbs (innerFin _) fun _ g => closedAbs (constFin _) fun _ _ =>
      pairClosed u (closedAp g _))

theorem goodTrial (b c x) : Closed (trial b c x) :=
  tagGood _ (closedAbs (finAp finId (constFin _)) fun _ h => closedAp h (probe b x))

theorem response {b i : Ty} {x f g l} (u : Closed f) (v : Closed g) (w : Closed l) :
    ap (ap (ap (ap (probe b x) (code i)) f) g) l =
      if i = b then pair x (ap g bot) else bot := by
  rw [probe,atTag,atCode]
  split
  · rw [eval (constFin _) u,eval (innerFin _) v,inner,eval (constFin _) w]
  rw [Tags.apBot,Tags.apBot,Tags.apBot]

def Q (l : Ty) :=
  Ty.all (.arr (.arr (.var 0) (.var 1)) (.arr (.arr (.var 1) (.var 0)) (.arr l (.var 1))))
def N (l : Ty) := Ty.all (.arr (.arr (Q l) (.var 0)) (.var 0))

theorem detects {W : Policy} {b c x} (o : Ty.ok 0 c) (k : separates W c)
    (r : Ty.ok 0 b) (u : Closed x) (l) :
    J W (N l) (trial b c x) ↔ ¬ covers W b x := by
  constructor
  · rintro t ⟨q,a,y⟩
    let g := absD fun _ => x
    have v : Closed g := closedAbs (constFin _) (fun _ _ => u)
    have d : Closed (absD (ask b g)) := closedAbs (askFin b g)
      (fun _ z => closedAp (closedAp (closedAp (closedAp z _) _) _) _)
    have f := t c o unequal ((k _).mpr rfl) _ d
    have j : unequal.holds (ap (ap (trial b c x) (code c)) (absD (ask b g))) := by
      apply f
      intro h z p
      rw [eval (askFin _ _) z]
      apply p b r q a bot cb (basic _ _ _) g v _ bot cb (basic _ _ _)
      intro m e _
      rw [show g = absD (fun _ => x) from rfl,eval (constFin _) e]
      exact y
    rw [trial,atTag,atCode,if_pos rfl,eval (finAp finId (constFin _)) d,
      eval (askFin _ _) (goodProbe b u),ask,response cb v cb,if_pos rfl,
      show g = absD (fun _ => x) from rfl,eval (constFin _) cb] at j
    exact (checked _ _).mp j rfl
  intro s i _ a y h z p
  rw [trial,atTag,atCode]
  split
  next eq =>
    subst i
    rw [eval (finAp finId (constFin _)) z]
    apply p _ (goodProbe b u)
    intro m _ q a' f cf _ g cg v t ct _
    rw [response cf cg ct]
    change a.holds _
    rw [(k _).mp y]
    split
    next eq =>
      subst m
      rw [checked]
      intro q'
      exact s ⟨q,a',by rw [q']; exact v bot cb (basic _ _ _)⟩
    exact unequal.base
  rw [Tags.apBot]
  exact a.base

end F17.MenuDiagonal.Field
