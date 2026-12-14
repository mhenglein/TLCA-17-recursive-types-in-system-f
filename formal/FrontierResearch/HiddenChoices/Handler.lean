import FrontierResearch.HiddenChoices.Observe

/-! A successful guard test forces the genuinely hidden choice.
Consequently there is one common center on the entire lineup. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code key hit)
open Tags (ap absD bot cb cp eval finAp constFin closedAbs)
open Tags.Boundary (finId)
open Positions (big)
open Growth (letter)
open FiniteSpecialisation.Relative
open Classical

def activeAt (t j f : D) := t (key (letter 2)) ∧ ap j big .ground ∧ mark src (ap f bot)
def testGuard (t j f : D) : D := fun a => activeAt t j f ∧ done a
def reply (t j f : D) : Slot → D
  | .main => observe f
  | .flag i => if i = nil then testGuard t j f else observe f
  | .bit _ => bot

def call (i) (t j f : D) := absD (fun _ => reply t j f i)
def handler : Row := fun i => absD fun t => absD fun j => absD (call i t j)

theorem responseFin {t j f} (a : Tags.Fin t) (b : Tags.Fin j) (c : Tags.Fin f) (i) :
    Tags.Fin (fun x => reply (t x) (j x) (f x) i) := by
  cases i with
  | main => exact observeFin c
  | bit => exact constFin _
  | flag r =>
    by_cases h : r = nil
    · subst r; simp only [reply,if_true]
      exact fun x u => both (both (a x _) (both (finAp b (constFin _) x _)
        (see (finAp c (constFin _)) 1 x _))) (constFin done x u)
    simp only [reply,if_neg h]
    exact observeFin c

theorem replyGood {f} (c : Closed f) (t j i) : Closed (reply t j f i) := by
  cases i with
  | main => exact observeClosed c
  | bit => exact cb
  | flag =>
    simp only [reply]; split
    · exact fun _ _ e h => ⟨h.1,boxClosed _ cb e h.2⟩
    exact observeClosed c

theorem f1 (i) : Tags.Fin (fun t => absD fun j => absD (call i t j)) :=
  fun x u => responseFin finId (constFin _) (constFin _) i x (cod (cod (cod u)))
theorem f2 (i t) : Tags.Fin (fun j => absD (call i t j)) :=
  fun x u => responseFin (constFin _) finId (constFin _) i x (cod (cod u))
theorem f3 (i t j) : Tags.Fin (call i t j) :=
  fun x u => responseFin (constFin _) (constFin _) finId i x (cod u)

theorem goodHandler : good handler :=
  fun i => closedAbs (f1 i) fun _ _ => closedAbs (f2 _ _) fun _ _ =>
    closedAbs (f3 _ _ _) fun _ c => closedAbs (constFin _) fun _ _ => replyGood c _ _ _

def invoke (h : Row) (i : Ty) (j f p : Row) :=
  act (act (act (act h (diag (code i))) j) f) p

theorem formula (i) {j f p} (a : good j) (b : good f) (c : good p) (l) :
    invoke handler i j f p l = reply (code i) (j l) (f l) l := by
  simp only [invoke,act,handler,diag]
  rw [eval (f1 _) (show Closed (code i) from cp _),eval (f2 _ _) (a l),
    eval (f3 _ _ _) (b l),call,eval (constFin _) (c l)]

theorem guardOn {t j f} (v : activeAt t j f) : testGuard t j f = done := by
  funext u; simp [testGuard,v]

theorem guardOff {t j f} (v : ¬ activeAt t j f) : testGuard t j f = bot := by
  funext u; simp [testGuard,v,bot]

theorem allPins {f s} (h : related hidden f s s) (v : mark src (ap (f guard) bot)) :
    uniform (fun l => observe (f l)) ∧ lineup s (f .main) (ap (f centre) bot) := by
  have g (i) := (h _ (edgeGood i) (Or.inr ⟨i,rfl⟩)).data
    (by simpa only [act,edgeGuard] using v)
  constructor
  · intro r
    apply observeEq
    intro i
    simpa only [act,edgeAux,show edge i .main = code (tag i) from rfl,pick] using (g i).1 r
  intro i
  exact (g i).2

end F17.HiddenChoices
