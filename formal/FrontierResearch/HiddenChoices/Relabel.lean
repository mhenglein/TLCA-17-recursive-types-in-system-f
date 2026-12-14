import FrontierResearch.HiddenChoices.Controls
import FrontierResearch.ContinuumRequests.Field

/-! A genuine obstruction to treating arbitrary consumers of K.
The same input can be relabelled by any index in the signature,
even one absent from the set of output indices. -/
namespace F17.HiddenChoices.Counter
open Pure.Model ContinuumRequests
open Diagonal (code key vv)
open Tags (ap absD bot cb cp finAp constFin closedAbs closedAp eval)
open Tags.Boundary (finId)
open PositiveRequests (atCode atBot)
open Classical

def keepBase (y : D) : D := fun t => mark src y ∧ base t
def repaint (r : Index) (y : D) := ap (fill r) (Square.obs y 1 bot)
def replace (r : Index) (y : D) : Slot → D
  | .main => repaint r y
  | .bit _ => wild
  | .flag i => if i = nil then keepBase y else repaint r y

def rename (r : Index) : Row := fun j => absD fun y => replace r y j

theorem replaceFin (r j) : Tags.Fin (fun y => replace r y j) := by
  have u : Tags.Fin (repaint r) := finAp (constFin _) (Halving.seeFin _)
  cases j with
  | main => exact u
  | bit => exact constFin _
  | flag i =>
    by_cases h : i = nil
    · simp only [replace,if_pos h]
      exact fun y t => both (Halving.seeFin 1 y _) (constFin base y t)
    simp only [replace,if_neg h]; exact u

theorem repaintGood (r x) : Closed (repaint r x) := closedAp (fillGood r) _
theorem renameGood (r) : good (rename r) := by
  intro j
  apply closedAbs (replaceFin _ _)
  intro x _
  cases j with
  | main => exact repaintGood _ _
  | bit => exact cp _
  | flag =>
    simp only [replace]; split
    · exact fun _ _ e h => ⟨h.1,boxClosed _ cb e h.2⟩
    exact repaintGood _ _

@[simp] theorem repaintNull (r) : repaint r bot = bot := by
  simp only [repaint,Square.obs,Tags.apBot,fill,atBot]
@[simp] theorem repaintPin (r i x) : repaint r (pin i x) = pin i r.val := by
  simp only [repaint,fill,pin,box,Halving.readPack _ _ _ cb,if_true,atCode]

variable {s u : Palette} {r : Index} {x : Row}

theorem formula (r) (c : good x) (j) : act (rename r) x j = replace r (x j) j :=
  eval (replaceFin _ _) (c _)

theorem baseOn (r) (c : good x) (v : mark src (x guard)) :
    act (rename r) x guard = base := by
  rw [formula _ c]
  funext t
  simp only [guard,replace,if_true,keepBase,show mark src (x (.flag nil)) from v,true_and]

theorem preserves (c : good x) (a : Accepts s u x) (v : s r) :
    Accepts s u (act (rename r) x) := by
  by_cases b : mark src (x guard)
  · have e := baseOn r c b
    refine ⟨fun _ => ?_,fun h => False.elim (doneSafe ((e.symm.trans h) ▸ baseline)),
      fun h => wrapSafe _ ((e.symm.trans h.1) ▸ baseline)⟩
    constructor
    · intro i
      rw [formula _ c,formula _ c,(a.data b).1]
      simp only [aux,replace,if_neg (other _)]
    rw [formula _ c]
    simp only [replace]
    rcases (a.data b).2 with n|⟨i,y,h,_⟩
    · exact Or.inl (by rw [n,repaintNull])
    rw [h,repaintPin]
    exact Or.inr ⟨i,r,rfl,Or.inl ⟨formula _ c _,v⟩⟩
  have e : act (rename r) x guard = bot := by
    rw [formula _ c]
    funext t
    simp [guard,replace,keepBase,show ¬ mark src (x (.flag nil)) from b,bot]
  exact ⟨fun h => False.elim (noMark _ (e ▸ h)),
    fun h => False.elim (doneBot (h.symm.trans e)),fun h => alarmBot (h.1.symm.trans e)⟩

end F17.HiddenChoices.Counter
