import FrontierResearch.HiddenChoices.Slots

/-! The center supplies one omission for the entire call.
Output membership is recognizable just at main and guard. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code key hit)
open Tags (bot)

def skip (i : Colour) := code (.arr I (tag i))
def wild := code I

theorem skipEq {i j} (h : skip i = skip j) : i = j := by
  have v : skip i (key (.arr I (tag j))) :=
    h.symm ▸ (show skip j (key (.arr I (tag j))) from Ent.refl)
  simpa [skip,tag,Fin.val_inj] using v

theorem skipNe (i) : skip i ≠ wild := by
  intro h
  have v : skip i (key I) := h.symm ▸ (show wild (key I) from Ent.refl)
  simp [skip,I] at v

def allows (s : Palette) (z : D) (i : Colour) (r : Index) :=
  (z = wild ∧ s r) ∨ ∃ j, z = skip j ∧ j ≠ i

def pins (s : Palette) (x : Row) := uniform x ∧
  (x .main = bot ∨ ∃ i, ∃ r : Index, x .main = pin i r.val ∧ allows s (x centre) i r)
def answers (u : Palette) (x : Row) := uniform x ∧
  (x .main = bot ∨ ∃ r : Index, u r ∧ x .main = result r.val)
def complete (s : Palette) (x : Row) :=
  x guard = wrap done ∧ (∀ r, x (bit r) = paint s r) ∧
  ∀ r, s r → x (aux r) = result r.val

structure Accepts (s u : Palette) (x : Row) : Prop where
  data : mark src (x guard) → pins s x
  output : x guard = done → answers u x
  alarm : ¬ complete s x

theorem baseline : mark src base := (marked _ _ _).mpr rfl
theorem doneSafe : ¬ mark src done := by simp [done,src,tgt]
theorem wrapSafe (x) : ¬ mark src (wrap x) := by simp [wrap,src,alarm]
theorem different (x) : wrap x ≠ done := fun h => by have := (sameBox h).1; contradiction

theorem doneBot : done ≠ bot := apartBox _ _
theorem alarmBot : wrap done ≠ bot := apartBox _ _

def V (s u : Palette) : Can := ⟨Accepts s u,by
  refine ⟨fun h => False.elim (noMark _ h),fun h => False.elim (doneBot h.symm),?_⟩
  exact fun h => alarmBot h.1.symm⟩
def allOf (s) := V s s

def shows (r : Index) (x : Row) := x guard = done ∧ x .main = result r.val

variable {s t u : Palette} {r : Index} {x : Row}

theorem present (h : Accepts s u x) (o : shows r x) : u r := by
  rcases (h.output o.1).2 with a|⟨i,v,b⟩
  · exact False.elim (apartBox _ _ (o.2.symm.trans a))
  exact sameResult (b.symm.trans o.2) ▸ v

theorem detected (h : Accepts s u x) (o : x guard = done)
    (p : x (aux r) = result r.val) : u r :=
  present h ⟨o,((h.output o).1 r).symm.trans p⟩

theorem keep (h : Accepts s s x) (o : ∀ i, shows i x → u i) : Accepts s u x := by
  refine ⟨h.data,fun b => ⟨(h.output b).1,?_⟩,h.alarm⟩
  rcases (h.output b).2 with a|⟨i,v,w⟩
  · exact Or.inl a
  exact Or.inr ⟨i,o i ⟨b,w⟩,w⟩

theorem enlarge (g : contains u t) (h : Accepts s u x) : Accepts s t x := by
  refine ⟨h.data,fun b => ⟨(h.output b).1,?_⟩,h.alarm⟩
  rcases (h.output b).2 with a|⟨i,v,w⟩
  · exact Or.inl a
  exact Or.inr ⟨i,g _ v,w⟩

open Classical
def output (r : Index) : Row
  | .main => result r.val
  | .flag i => if i = nil then done else result r.val
  | .bit _ => bot

@[simp] theorem outputGuard (r) : output r guard = done := by simp [guard,output]
@[simp] theorem outputAux (r i) : output r (aux i) = result r.val := by simp [aux,output,other]

theorem selects : (V s u).holds (output r) ↔ u r := by
  refine ⟨fun h => present h ⟨outputGuard _,rfl⟩,fun a => ?_⟩
  refine ⟨?_,fun _ => ⟨fun i => outputAux _ _,.inr ⟨r,a,rfl⟩⟩,?_⟩
  · rw [outputGuard]
    exact fun p => False.elim (doneSafe p)
  exact fun h => different _ (h.1.symm.trans (outputGuard _))

theorem sameSet {j} (e : V s u = V j t) : u = t := by
  funext r
  have a : (V s u).holds (output r) ↔ (V j t).holds (output r) := by rw [e]
  exact propext (selects.symm.trans (a.trans selects))

end F17.HiddenChoices
