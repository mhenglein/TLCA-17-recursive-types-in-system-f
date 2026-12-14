import FrontierResearch.ErasedArguments.Change

/-! The observation is fixed before changing a value. It uses the
actual encoded rows and puts only the returned top graph into the
next row. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open Tags (codes)
open FiniteSpecialisation.Relative (T)

def endTest : Ty → D → D
  | .var _, z => z
  | .arr _ b, z => endTest b (feed 1 z zero)
  | .all b, z => endTest b (feed 1 z (lit 0))

theorem initLive (t) : endTest t (start t) = codes.get 1 := by
  induction t with
  | var _ => rfl
  | arr _ b _ h => rw [endTest,start,constAt _ _ vz,h]
  | all b h => rw [endTest,start,gateOn _ (litValid 0) (fun _ _ => rfl),h]

theorem initDark {t : Ty} {k} (o : t.ok k) {σ}
    (hσ : ∀ i, i < k → σ i [] = Tags.tiny) {z}
    (h : top 0 (leaf false) t σ z) : endTest t z = bot := by
  induction t generalizing k σ z with
  | var j => rw [endTest]; change (σ j []).holds z at h; rwa [hσ j o] at h
  | arr a b _ ih => exact ih o.2 hσ (h zero vz (allZero _ _ _ _))
  | all b ih =>
    refine ih o ?_ (h _ _ (litValid 0) (yes 0 _))
    rintro (_|i) l
    · rfl
    exact hσ i (by omega)

/-- The C112 input and its full encoding. -/
def input (n) := fill zero (n+1) (probe n)
def coded (e n) := mapTerm e (input n)
def fixedD (d n) := val d empty (front (input n) empty)
def fixedK (n) := fill zero n (handler n)
def fixedJ (t e n) := fill zero n (const n (value t e n))

theorem vi (n) : valid (input n) := fillValid vz _ (probeClosed _)
theorem vc (e n) : valid (coded e n) := mappedValid _ (vi n)
theorem vd (d n) : valid (fixedD d n) := validVal _ clean (clean.ext (vi n))
theorem vk (n) : valid (fixedK n) := fillValid vz _ (handlerClosed _)
theorem vj (t e n) : valid (fixedJ t e n) :=
  fillValid vz _ (constClosed _ (valueClosed t e n))

def recover (d : Tm) (n : Nat) (x : Row) : D :=
  act (act (act (fixedD d n) x) (lit (n+1))) (fixedK n) (n+1)

def response (e d n) (z : D) := recover d n (fill (coded e n) (n+1) z)

def attempt (t e n) (r : D) := run n r zero (fixedJ t e n) zero zero

def checkAt (t : Ty) (e d : Tm) : Nat → D → D
  | 0, z => endTest t z
  | n+1, z => checkAt t e d n (attempt t e n (response e d n z))

def remaining (t e d n) (r : D) := checkAt t e d n (attempt t e n r)

theorem rawResponse {t e d} (s : Embeds 0 (T t) t e d) (n) :
    recover d n (coded e n) = handler n := by
  have a : act (fixedD d n) (coded e n) = input n := inverse s (vi n)
  rw [recover,a]
  change feed (n+2) (feed (n+2) (input n (n+1)) (lit (n+1))) (fixedK n) = _
  rw [show input n (n+1) = probe n by simp [input,fill],
    opens n (litValid _) (fun _ _ => rfl) (vk n)]
  simp [fixedK,fill]

theorem recovered {t e d} (s : Embeds 0 (T t) t e d) (n) :
    response e d n (value t e (n+1)) = handler n := by
  have eq : fill (coded e n) (n+1) (value t e (n+1)) = coded e n := by
    funext i
    unfold fill
    split
    · subst i; rfl
    rfl
  rw [response,eq,rawResponse s]

theorem fixedResult (t e n) : attempt t e n (handler n) = value t e n := by
  rw [attempt,action n vz (vj _ _ _) vz vz,use]
  rw [show fixedJ t e n n = const n (value t e n) by simp [fixedJ,fill],
    constAt _ _ vz]

theorem unchanged {t e d} (s : Embeds 0 (T t) t e d) (n) :
    checkAt t e d n (value t e n) = codes.get 1 := by
  induction n with
  | zero => exact initLive t
  | succ n ih => rw [checkAt,recovered s,fixedResult,ih]

theorem attemptBot (t e n) : attempt t e n bot = bot := by
  simp only [attempt,run,feedBot]

end F17.ErasedArguments
