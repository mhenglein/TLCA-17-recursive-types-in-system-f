import FrontierResearch.Rows.Exclusion

/-! The simultaneous deletion lemma fails one order higher. These
are semantic functions. We make no claim they are definable terms. -/
namespace F17.Rows
open Pure.Model
open Diagonal (key code)
open Tags (bot ap absD cb cp apBot eval closedAbs finAp constFin)
open Tags.Boundary (finId)

def endo (q : Can) (g : Row) := ∀ x, good x → q.holds x → q.holds (act g x)
def higher (q : Can) (f : Row) := ∀ g, good g → endo q g → q.holds (act f g)

def detect (i : Ty) (x : D) : D := fun _ => x (key i)
def alarm (g : D) : D := fun _ => ∃ i, ap g (code i) .ground

theorem detectFin (i) : Tags.Fin (detect i) := fun x _ => finId x (key i)
theorem alarmFin : Tags.Fin alarm := by
  rintro g _ ⟨i,v⟩
  obtain ⟨u,h,s⟩ := finAp finId (constFin (code i)) g .ground v
  exact ⟨u,h,fun y e => ⟨i,s y e⟩⟩

theorem applySolo {f} (h : Tags.Fin f) {x} (v : good x) :
    act (solo (absD f)) x = solo (f (x none)) := by
  funext j; cases j with
  | none => exact eval h (v none)
  | some => exact apBot _

theorem painted (i) : good (paint i) := by
  intro j; cases j with
  | none => exact cp _
  | some t => rw [paint];split
              · exact cp _
              · exact cb

theorem noAlarm : higher palette (solo (absD alarm)) := by
  intro g c h
  rw [applySolo alarmFin c]
  suffices solo (alarm (g none)) = diag bot by rw [this]; exact palette.base
  funext j; cases j with
  | some => rfl
  | none =>
    funext u
    apply propext
    refine ⟨?_,fun e => False.elim e⟩
    rintro ⟨i,b⟩
    exact low (h _ (painted i) (.inr ⟨i,rfl⟩)) b

theorem allowedAfter (i) : endo (omitOne i) (solo (absD (detect i))) := by
  intro x c h
  rw [applySolo (detectFin i) c]
  suffices solo (detect i (x none)) = diag bot by rw [this]; exact (omitOne i).base
  funext j; cases j with
  | some => rfl
  | none => exact funext fun _ => propext ⟨absentKey h,fun e => False.elim e⟩

theorem failure (i) : ¬ higher (omitOne i) (solo (absD alarm)) := by
  intro p
  have h : good (solo (absD (detect i))) :=
    soloGood (closedAbs (detectFin i) (fun _ _ => fun _ _ _ v => v))
  have u := p _ h (allowedAfter _)
  rw [applySolo alarmFin h] at u
  apply low u.1
  refine ⟨i,?_⟩
  change ap (absD (detect i)) (code i) .ground
  rw [eval (detectFin i) (show Closed (code i) from cp _)]
  exact Ent.refl

theorem boundary : ∃ f, good f ∧ higher palette f ∧ ∀ i, ¬ higher (omitOne i) f :=
  ⟨_,soloGood (closedAbs alarmFin (fun _ _ => fun _ _ _ h => h)),noAlarm,failure⟩

end F17.Rows
