import FrontierResearch.ReplacementValues.Agreement
import FrontierResearch.CapturedIdentity.Result

/-! Restore only the identity. The first field of the replacement
pair is bottom. The same replacement works in every assignment. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)
open CapturedIdentity
open FiniteSpecialisation.Relative (a b)


def fieldType := Ty.arr a Y
def supply (i) := const i (put zero i)

def pad : Rule where
  atGap t r i _ := if t = fieldType ∧ r = 2 then supply i else bot
  closed t r i {_} _ := by
    split
    · exact constClosed _ (putValid _ _)
    exact cb
  small _ _ _ {_} _ := Tags.constFin _

theorem supplied (i W σ) : top i W fieldType σ (supply i) := by
  have u : allowed i W σ empty := fun _ => any _ _ _
  have v : pass i W (.arr B Y) σ (raw pack) :=
    typed pairHas clean clean u (by intro j a h; simp at h)
  intro x cx _
  rw [supply,constAt _ _ cx]
  exact root (applyAt v vz (allZero _ _ _ _))

theorem accepted (W m n) : admissible pad W m n := by
  intro u r i _ _ b σ x _ _
  simp only [pad]
  split
  · rename_i h
    rw [h.1]
    exact supplied _ _ _
  exact Tags.Can.base _

theorem inactive {r i x} {w : Window} (l : ¬ ErasedArguments.on w r i)
    (e : r = 2) : trans pad w fieldType r i x = supply i := by
  subst r
  rw [dormant _ _ _ _ _ _ l]
  simp [pad]

theorem further : lowerBlank pad 2 := by
  intro t s i x l
  simp [pad,show s ≠ 2 by omega]

def bundle (w : Window) (n : Nat) : Row := fun i =>
  if ErasedArguments.on w 2 i then mask w 2 Y (put (sample n)) i else put zero i

theorem bundleValid (w n) : valid (bundle w n) := by
  intro i
  unfold bundle; split
  · exact masked _ _ _ _ _
  exact putValid _ _

theorem suppliedMap (w n) :
    act (change pad w fieldType 2 (incoming n)) zero = bundle w n := by
  funext i
  unfold bundle
  split
  · rename_i l
    rw [act,change,activeEq _ _ _ further i l _ (incomingValid _)]
    change act (mask w 2 fieldType (incoming n)) zero i = _
    rw [fieldType,maskArr _ _ _ _ (incomingValid _) vz,incomingAt _ (masked _ _ _ _)]
  rename_i l
  rw [act,change,inactive l rfl,supply,constAt _ _ vz]

theorem leftPart (w n) :
    CapturedIdentity.first (bundle w n) = keep w 2 (mask w 4 B (sample n)) := by
  funext i
  unfold CapturedIdentity.first
  by_cases h : ErasedArguments.on w 2 i
  · exact (actHere _ (x := bundle w n) (y := mask w 2 Y (put (sample n)))
      (by simp [bundle,h]) zero (raw fst)).trans
        (congrFun (firstMask w (sampleValid n)) i)
  rw [actHere _ (x := bundle w n) (y := put zero) (by simp [bundle,h]),
    take _ _ vz vz (validRaw _),fstAt vz (validRaw _),keep,if_neg h]
  rfl

theorem rightPart (w n) : second (bundle w n) = raw CapturedIdentity.ident := by
  funext i
  unfold second
  by_cases h : ErasedArguments.on w 2 i
  · exact (actHere _ (x := bundle w n) (y := mask w 2 Y (put (sample n)))
      (by simp [bundle,h]) zero (raw snd)).trans
        ((congrFun (secondMask w (sampleValid n)) i).trans (keepHere h _))
  rw [actHere _ (x := bundle w n) (y := put zero) (by simp [bundle,h]),
    take _ _ vz vz (validRaw _),sndAt vz (validRaw _)]

end F17.ReplacementValues
