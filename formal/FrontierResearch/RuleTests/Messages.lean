import FrontierResearch.LimitChoices.Iteration

/-! Each conclusion has its own header. The first map evaluates the
second component of each message on the entire state function. -/
namespace F17.RuleTests
open Pure.Model Diagonal
open Tags (Can ap absD closedAbs closedAp constFin finAp eval bot cb cp)
open Tags.Boundary (finId)
open Halving (pack packFin packClosed readPack)
open Square (obs)

abbrev SetD := D → Prop
abbrev Table := D → SetD → SetD → Prop

def fst (x : D) := obs x 1 bot
def snd (x : D) := obs x 2 bot
theorem left (x y) : fst (pack x y) = x := readPack x y 1 cb
theorem right (x y) : snd (pack x y) = y := readPack x y 2 cb

def header (s : D) := pack (pack (code vv) s) bot
def child (t : D) := pack bot (absD fun g => ap g t)
def value (v : D) := pack bot (absD fun _ => v)

theorem headerClosed {s} (h : Closed s) : Closed (header s) :=
  packClosed (packClosed (cp _) h) cb
theorem childClosed (t) : Closed (child t) :=
  packClosed cb (closedAbs (finAp finId (constFin _)) fun _ h => closedAp h _)
theorem valueClosed {v} (h : Closed v) : Closed (value v) :=
  packClosed cb (closedAbs (constFin _) fun _ _ => h)

def message (s : D) (N E : SetD) : Can where
  holds x := x = bot ∨ x = header s ∨ (∃ t, Closed t ∧ N t ∧ x = child t) ∨
    (∃ v, Closed v ∧ E v ∧ x = value v)
  base := .inl rfl

theorem keyEq {s u N E} (h : (message u N E).holds (header s)) : s = u := by
  have p : pack (code vv) s ≠ bot := by
    intro e
    have k := congrArg fst e
    rw [left] at k
    have z : fst bot = bot := by simp [fst,obs,Tags.apBot]
    rw [z] at k
    exact (show bot (key vv) from k ▸ (show code vv (key vv) from Ent.refl))
  rcases h with e|e|⟨_,_,_,e⟩|⟨_,_,_,e⟩
  · apply False.elim ∘ p
    have z := congrArg fst e
    rw [header,left] at z
    exact z.trans (by simp [fst,obs,Tags.apBot])
  · exact (ExactStep.unpack (ExactStep.unpack e).1).2
  · exact False.elim (p (ExactStep.unpack e).1)
  · exact False.elim (p (ExactStep.unpack e).1)

def act (g : D) := absD fun x => ap (snd x) g

theorem sndFin {x} (h : Tags.Fin x) : Tags.Fin fun y => snd (x y) :=
  finAp (finAp h (constFin _)) (constFin _)
theorem fstFin {x} (h : Tags.Fin x) : Tags.Fin fun y => fst (x y) :=
  finAp (finAp h (constFin _)) (constFin _)
theorem actFin {g} (h : Tags.Fin g) : Tags.Fin fun y => act (g y) :=
  fun x a => finAp (constFin (snd (hull (dom a)))) h x (cod a)
theorem actClosed (g) : Closed (act g) :=
  closedAbs (finAp (sndFin finId) (constFin _)) fun _ h =>
    closedAp (closedAp (closedAp h _) _) _
theorem onMessage (g) {x} (h : Closed x) : ap (act g) x = ap (snd x) g :=
  eval (finAp (sndFin finId) (constFin _)) h
theorem onBot (g) : ap (act g) bot = bot := by
  simp [onMessage g cb,snd,obs,Tags.apBot]
theorem onHeader (g) {s} (h : Closed s) : ap (act g) (header s) = bot := by
  rw [onMessage g (headerClosed h),header,right,Tags.apBot]
theorem onChild {g} (h : Closed g) (t) : ap (act g) (child t) = ap g t := by
  rw [onMessage g (childClosed t),child,right,eval (finAp finId (constFin _)) h]
theorem onValue {g v} (h : Closed g) (k : Closed v) : ap (act g) (value v) = v := by
  rw [onMessage g (valueClosed k),value,right,eval (constFin _) h]

def encodes (W : Policy) (b : Ty) (R : Table) :=
  ∀ q, W b q ↔ ∃ s N E, R s N E ∧ q = message s N E

end F17.RuleTests
