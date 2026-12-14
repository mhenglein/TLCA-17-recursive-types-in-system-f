import FrontierResearch.RigidAnswer.Reflection

/-! The free parameter is a single candidate. Four distinct headers
separate the game, its replies, a negative query and a monotone table. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (Can bot cb ap cp absD closedAbs constFin closedAp eval)
open Tags.Boundary (finId)
open ExactStep (record fields present)
open Halving (packClosed)

abbrev Rule := D → D → D → Prop
abbrev Table := Can → Ty → D → Prop
def sub (a b : Can) := ∀ x, a.holds x → b.holds x
def increasing (L : Table) := ∀ {a b}, sub a b → ∀ t x, L a t x → L b t x

def ask (z k : D) := record (code (.var 0)) z k bot
def move (z y x : D) := record (code (.var 1)) z y x
def neg (z k : D) := record (code (.var 2)) z k bot
def cell (t : Ty) (x : D) := record (code (.var 3)) (code t) x bot
def reply (z y) := absD (move z y)
def constD (z : D) := absD fun _ => z

inductive Bad (R : Rule) (L : Table) (a : Can) : D → Prop where
  | askBad (z y) : Closed y → Bad R L a (ask z (reply z y))
  | moveBad (z y x) : R z y x → Bad R L a (move z y x)
  | negBad (z) : Bad R L a (neg z (constD z))
  | cellBad (t x) : ¬ L a t x → Bad R L a (cell t x)

def step (R : Rule) (L : Table) (a : Can) : Can where
  holds z := ¬ Bad R L a z
  base := by
    intro h
    generalize eq : bot = z at h
    cases h <;> exact present _ _ _ _ eq.symm

theorem mono {L : Table} (R) (m : increasing L) {a b} (h : sub a b) :
    sub (step R L a) (step R L b) := by
  intro z pass bad
  apply pass
  cases bad with
  | askBad _ _ c => exact .askBad _ _ c
  | moveBad _ _ _ v => exact .moveBad _ _ _ v
  | negBad _ => exact .negBad _
  | cellBad _ _ u => exact .cellBad _ _ (fun v => u (m h _ _ v))

def answer (R : Rule) (L : Table) : Can where
  holds x := ∀ a, sub (step R L a) a → a.holds x
  base a _ := a.base

theorem unfoldAnswer {L : Table} (R) (m : increasing L) (x) :
    (answer R L).holds x ↔ ¬ Bad R L (answer R L) x := by
  have h : sub (step R L (answer R L)) (answer R L) := by
    intro y hy a ha
    exact ha y (mono R m (a := answer R L) (b := a) (fun _ p => p a ha) y hy)
  exact ⟨fun u => u _ (mono R m h), h x⟩

theorem codeEq {s t} (e : code s = code t) : s = t :=
  (hit s t).mp (by rw [e]; exact Ent.refl)

theorem distinct {i j : Nat} {x y z u v w}
    (e : record (code (.var i)) x y z = record (code (.var j)) u v w) : i = j :=
  Ty.var.inj (codeEq (fields e).1)

variable {R : Rule} {L : Table} {a : Can}

theorem askView (z k) :
    Bad R L a (ask z k) ↔ ∃ y, Closed y ∧ k = reply z y := by
  refine ⟨fun h => ?_, by rintro ⟨y,c,rfl⟩; exact .askBad _ _ c⟩
  generalize eq : ask z k = t at h
  cases h with
  | askBad b y c =>
    obtain ⟨_,rfl,e,_⟩ := fields eq
    exact ⟨y,c,e⟩
  | _ => have := distinct eq; contradiction

theorem moveView (z y x) : Bad R L a (move z y x) ↔ R z y x := by
  refine ⟨fun h => ?_, fun u => .moveBad _ _ _ u⟩
  generalize eq : move z y x = t at h
  cases h with
  | moveBad _ _ _ u =>
    obtain ⟨_,rfl,rfl,rfl⟩ := fields eq
    exact u
  | _ => have := distinct eq; contradiction

theorem negView (z k) : Bad R L a (neg z k) ↔ k = constD z := by
  refine ⟨fun h => ?_, by rintro rfl; exact .negBad _⟩
  generalize eq : neg z k = t at h
  cases h with
  | negBad _ =>
    obtain ⟨_,rfl,e,_⟩ := fields eq
    exact e
  | _ => have := distinct eq; contradiction

theorem cellView (t x) : Bad R L a (cell t x) ↔ ¬ L a t x := by
  refine ⟨fun h => ?_, fun u => .cellBad _ _ u⟩
  generalize eq : cell t x = z at h
  cases h with
  | cellBad _ _ u =>
    obtain ⟨_,e,rfl,_⟩ := fields eq
    rw [codeEq e]
    exact u
  | _ => have := distinct eq; contradiction

theorem lookup (R) (m : increasing L) (t x) :
    (answer R L).holds (cell t x) ↔ L (answer R L) t x := by
  rw [unfoldAnswer R m, cellView, Classical.not_not]

end F17.RigidAnswer
