import FrontierResearch.CapturedIdentity.Handler

/-! Reduce the existing C113 experiment. Replacing only the top
in an encoded row is justified separately for this decoder. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)


def nextValue (s n x) := attempt T enc n (response enc (dec s) n x)
def finish (s n) := checkAt T enc (dec s) n

theorem step (s n x) :
    finish s (n+1) x = finish s n (nextValue s n x) := rfl

theorem responseAt (s n) {y} (v : valid y) :
    response enc (dec s) n (y (n+1)) =
      act (act y (lit (n+1))) (installed s n) (n+1) := by
  rw [response,recover,fixedD,skip (decHas s)]
  rw [show val (dec s) empty empty = raw (send Y B (unpack s)) by rfl,
    sendAt (readHas s) _ _ (fillValid (vc enc n) _ (v _)) (litValid _) (vk n)]
  simp only [act,fill,if_pos,installed]

theorem encodeAt (n) {y k} (eq : y (n+1) = value T enc (n+1)) (v : valid k) :
    act (act y (lit (n+1))) k (n+1) = flow (raw pack) k n := by
  have m : act (act y (lit (n+1))) k (n+1) = act (act (coded enc n) (lit (n+1))) k (n+1) := by
    simp only [act,eq]; rfl
  rw [m,coded,mapTerm,skip encHas,
    show val enc empty empty = raw (send B Y pack) by rfl,
    sendAt pairHas _ _ (vi n) (litValid _) v]
  change feed (n+2) (feed (n+2) (input n (n+1)) _) _ = _
  rw [show input n (n+1) = probe n by simp [input,fill],
    opens n (litValid _) (fun _ _ => rfl) (vFlow (validRaw _) v)]

theorem atNext (s n x) {k} (h : response enc (dec s) n x = flow (raw pack) k n) :
    nextValue s n x = invoke k zero (incoming n) zero zero n := by
  rw [nextValue,h]
  change invoke (flow _ _) zero _ zero zero n = _
  rw [flowAt _ _ vz (vj T enc n) vz vz]; rfl

theorem sampleEq (n) : sample n n = value T enc n := by simp [sample,fill]

theorem actHere (n) {x y : Row} (h : x n = y n) (t k) :
    act (act x t) k n = act (act y t) k n := by simp only [act,h]

theorem plainStep (s n) :
    nextValue s n (value T enc (n+1)) = value T enc n := by
  have p := CapturedIdentity.split s
  have h : act (fixedD (dec s) n) (coded enc n) = input n := inverse p (vi n)
  have eq : fill (coded enc n) (n+1) (value T enc (n+1)) = coded enc n := by
    funext i
    unfold fill; split
    · subst i; rfl
    rfl
  have r : response enc (dec s) n (value T enc (n+1)) = handler n := by
    rw [response,eq,recover,h]
    change feed (n+2) (feed (n+2) (input n (n+1)) _) _ = _
    rw [show input n (n+1) = probe n by simp [input,fill],
      opens n (litValid _) (fun _ _ => rfl) (vk n)]
    simp [fixedK,fill]
  rw [nextValue,r,fixedResult]

theorem noChange (s n) : finish s n (value T enc n) = codes.get 1 := by
  induction n with
  | zero => exact initLive T
  | succ n h => rw [step,plainStep,h]

theorem bottomEnd (s n) : finish s n bot = bot := by
  induction n with
  | zero =>
    change feed 1 (feed 1 bot _) _ = _
    rw [feedBot,feedBot]
  | succ n h =>
    have q := responseAt s n vz
    change response enc (dec s) n bot = _ at q
    rw [applyZero,applyZero] at q
    change response enc (dec s) n bot = bot at q
    rw [step,nextValue,q,attemptBot,h]

end F17.CapturedIdentity
