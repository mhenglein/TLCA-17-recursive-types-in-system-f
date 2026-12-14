import FrontierResearch.SwappedModels.Control
import FrontierResearch.SharedIteration.Example
import FrontierResearch.FiniteSpecialisation.Joint

/-! The two-way fields in both recovery and iteration examples can
already use arbitrary jumps when the earlier observations are forgotten. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

open FiniteSpecialisation (a)

def field (l : Ty) := Ty.all (.arr (.arr a (.var 1))
  (.arr (.arr (.var 1) a) (.arr l (.var 1))))

def get := absD fun g => absD fun _ => ap g bot
def signal := gate (absD fun _ => get)
def signalRow := fill zero 0 signal

theorem getFin : Tags.Fin (fun g => absD fun _ => ap g bot) :=
  fun x t => finAp finId (constFin _) x (cod t)
theorem getClosed : Closed get := closedAbs getFin fun _ c =>
  closedAbs (constFin _) fun _ _ => closedAp c _
theorem validSignal : valid signalRow :=
  fillValid vz _ (gateClosed (closedAbs (constFin _) (fun _ _ => getClosed)))

theorem on {x f g z} (cx : valid x) (s : same 1 x (lit 0))
    (cf : valid f) (cg : valid g) (cz : valid z) :
    run 0 signal x f g z = ap (g 0) bot := by
  rw [run,signal,gateOn _ cx s]
  simp only [feed,eval (constFin _) (cf 0),get,eval getFin (cg 0),eval (constFin _) (cz 0)]

theorem accepts (t e l n b) :
    pass n (ladder t e n b) (field l) (assign n b) signalRow := by
  induction n generalizing b with
  | zero =>
    apply isolated
    intro x q cx w f cf _ g cg h z cz _
    rcases w with s|⟨s,rfl⟩
    · rw [signal,gateOff _ cx s,feedBot,feedBot,feedBot]
      exact Can.base _
    change (assign 0 b 0 []).holds (run 0 signal x f g z)
    rw [on cx s cf cg cz]
    have v := root h zero vz (allZero _ _ _ _)
    cases b <;> exact v
  | succ n ih =>
    apply together
    · rw [show signalRow (n+1) = bot by simp [signalRow,fill,zero]]
      exact Can.base _
    intro j
    rw [profileStep]
    exact ih j

theorem refuses (l) (σ : Assign) (u : σ 0 [] = Tags.tiny) :
    ¬ top 0 (leaf true) (field l) σ signal := by
  intro h
  let g := fill zero 0 (const 0 (codes.get 1))
  have cg : valid g := fillValid vz 0 (constClosed 0 (codes.valid 1))
  have pg : pass 0 (leaf true) (.arr (.var 1) a) (front (leaf true []) σ) g :=
    isolated (fun _ _ _ => trivial)
  have k := h _ _ (litValid _) (yes _ _) zero vz (allZero _ _ _ _) _ cg pg zero vz (allZero _ _ _ _)
  change (σ 0 []).holds (run 0 signal (lit 0) zero g zero) at k
  rw [u,on (litValid 0) (fun _ _ => rfl) vz cg vz,
    show g 0 = const 0 (codes.get 1) by simp [g,fill],const,bind,eval (constFin _) cb] at k
  exact nonzero k


def package (l) := Ty.all (.arr (.arr (field l) a) a)

theorem packageRoute (t e m l) : route t e (m+1) (package l) (fun _ => False) := by
  let n := m+1
  apply route.bind (n := n+1) (x := zero) vz
  apply route.domain
  apply route.stop
  let A := extend zero (n+1) (fun _ => False)
  let σ := exchange (assign (n+1) false)
  have q : quiet σ A := by
    rintro (_|i) k
    · exact (k (show A 0 from fun _ _ => rfl)).elim
    exact fun _ _ => rfl
  obtain ⟨p,h,r⟩ := finalTrue n true
  have bad : ¬ atPath t e (n+1) true (field l) σ signalRow p := by
    unfold atPath
    rw [reached _ _ _ _ _ h,r,h,Nat.sub_self]
    apply refuses
    change profile (n+1) (!true) (flip (p++[])) = Tags.tiny
    rw [List.append_nil,profile,if_neg (by rw [lastFlip true p,r]; simp)]
  apply corner q (Nat.succ_pos _) validSignal _ (Nat.le_of_eq h) (by omega) bad
  unfold σ
  rw [reversible]
  exact accepts _ _ _ _ _

open FiniteSpecialisation in
theorem readers (t e m) :
    route t e (m+1) Joint.N (fun _ => False) ∧
    route t e (m+1) Binary.N (fun _ => False) :=
  ⟨packageRoute t e m (Joint.L a),packageRoute t e m (Binary.L a)⟩

end F17.SwappedModels
