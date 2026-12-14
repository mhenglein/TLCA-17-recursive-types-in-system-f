import FrontierResearch.ReplacementValues.Delay

/-! On a passing X→O the observed application below is always
bottom. A raw constant first map used in the experiment can return
a nontrivial pair there. -/
namespace F17.ReplacementValues
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb)
open CapturedIdentity
open FiniteSpecialisation.Relative (a b)


def toO := Ty.arr a O
def watchAt (i : Nat) (f : D) := feed (i+1) (feed (i+1) f zero) zero
def retry (i f) := const i (const i (watchAt i f))

theorem always {i f W σ} (h : top i W toO σ f) : watchAt i f = bot :=
  h zero vz (allZero _ _ _ _) zero (fun _ => Tags.tiny) vz (any _ _ _)

theorem retryZero (i) {f} (h : watchAt i f = bot) : retry i f = bot := by
  have z : const i bot = bot :=
    (bindEq (f := fun _ => bot) (g := feed (i+1) bot)
      (fun _ _ => (feedBot _ _).symm) _).trans (eta cb _)
  rw [retry,h,z,z]

def patch : Rule where
  atGap t r i x := if t = toO ∧ r = 6 then retry i x else pad.atGap t r i x
  closed t r i {x} cx := by
    split
    · exact constClosed _ (constClosed _ (feedClosed (feedClosed cx _ _) _ _))
    exact pad.closed _ _ _ cx
  small t r i {x} cx := by
    by_cases e : t = toO ∧ r = 6
    · simp only [e]
      exact constFinR (constFinR (feedFin (feedFin cx (copy _) _) (copy _) _) i) i
    simp only [e,if_false]
    exact pad.small _ _ _ cx

theorem legal {i u W σ x} (r) (h : top i W u σ x) :
    patch.atGap u r i x = pad.atGap u r i x := by
  simp only [patch]
  split
  · rename_i e
    obtain ⟨rfl,rfl⟩ := e
    rw [retryZero i (always h)]
    simp [pad]
  rfl

theorem passes (W m n) : admissible patch W m n := by
  intro t r i h l b σ x c v
  rw [legal _ v]
  exact accepted W m n t r i h l b σ x c v

theorem noMore : lowerBlank patch 6 := by
  intro t s i x l
  simp [patch,pad,show s ≠ 2 by omega,show s ≠ 6 by omega]

theorem constantTag (i) {x} (cx : valid x) :
    const i (act (put x) zero i) = put x i := by
  apply Eq.trans _ (eta (putValid x i) (i+1))
  apply bindEq
  intro t ct
  change act (put x) zero i = act (put x) t i
  have eval (t) (v : valid t) :
      act (put x) t = val (.lam (.arr B (.arr CapturedIdentity.I a))
        (.app (.app (.var 0) (.var 1)) CapturedIdentity.ident)) (front t empty) (front x empty) := by
    rw [put,raw,pack,lam _ _ _ _ cx,gen _ _ _ v]
  rw [eval _ vz,eval _ ct]
  rfl

theorem freshMap (w n) :
    act (change patch w toO 6 (incoming n)) zero = put (sample n) := by
  funext i
  by_cases h : on w 6 i
  · rw [act,change,activeEq _ _ _ noMore i h _ (incomingValid _)]
    change act (mask w 6 toO (incoming n)) zero i = _
    rw [toO,maskArr _ _ _ _ (incomingValid _) vz,incomingAt _ (masked _ _ _ _),
      maskO _ _ (putValid _),keepHere h]
  rw [act,change,dormant _ _ _ _ _ _ h]
  have e : patch.atGap toO 6 i (incoming n i) = retry i (incoming n i) := by simp [patch]
  rw [e,retry,constAt _ _ vz]
  change const i (act (act (incoming n) zero) zero i) = _
  rw [incomingAt n vz,constantTag _ (sampleValid _)]

end F17.ReplacementValues
