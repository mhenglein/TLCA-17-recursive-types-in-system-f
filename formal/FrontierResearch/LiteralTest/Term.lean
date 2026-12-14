import FrontierResearch.CombinedCalls.Admission

namespace F17.Layered.LiteralTest
open Pure.Model
open Tags (Can ap absD bot cb cp codes initial constFin closedAbs eval)
open Diagonal (code key other differs base)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint (N closedN)
open F17.Layered.Rows

/-- A closed β-normal instance of q at the literal carrier. -/
def arg := Ty.all (.arr (.arr a (.var 2)) (.var 1))
def ty := Ty.all (.all (.arr arg (.arr (.arr N (.var 1)) a)))
def term := Tm.gen (.gen (.lam arg (.lam (.arr N (.var 1))
  (.app (.inst (.var 1) N) (.var 0)))))

theorem typed : Has 0 [] term ty := FiniteSpecialisation.Check.sound rfl

/-- A single token of the structural code enables the upper identity. -/
def gate (x : D) : D := fun z => x (key N) ∧ identUp z
def selectN := absD fun _ => absD gate

theorem finite : Tags.Fin gate := by
  intro x z h
  obtain ⟨l,r,f⟩ := Tags.Boundary.finId x _ h.1
  exact ⟨l,r,fun y p => ⟨f y p,h.2⟩⟩

theorem closedSelect : Closed selectN :=
  closedAbs (constFin _) fun _ _ => closedAbs finite fun _ _ _ _ e h =>
    ⟨h.1,ci e h.2⟩

theorem select (i t) :
    run selectN (codes.get i) (code t) = if t = N then identUp else bot := by
  rw [run,selectN,eval (constFin _) (codes.valid _),eval finite (show Closed (code t) from cp _)]
  funext z
  unfold gate
  split
  · next e => subst t; exact propext ⟨And.right,fun h => ⟨Ent.refl,h⟩⟩
  · next e => exact propext ⟨fun h => False.elim (e ((Diagonal.hit t N).mp h.1)),
      fun h => False.elim h⟩

theorem nonempty : bot ≠ identUp := by
  intro e
  have h := idAt cb (show Closed (code N) from cp _)
  rw [← e,run,Tags.apBot,Tags.apBot] at h
  exact (show bot (key N) from h.symm ▸ (show code N (key N) from Ent.refl))

def omitId : Can := ⟨fun x => x ≠ identUp,nonempty⟩

theorem computed :
    run (run (run (run (raw N term) bot (code (other N))) bot (code (other N)))
      bot selectN) bot identUp = identUp := by
  have c : Closed (code (other N)) := cp _
  rw [raw,term,gen _ _ _ _ _ cb c,gen _ _ _ _ _ cb c,lam _ _ _ _ _ _ cb closedSelect,
    lam _ _ _ _ _ _ cb ci,val,val,val,val,Diagonal.envEq,Diagonal.envEq]
  have ok : Diagonal.legal (Diagonal.extend (other N) (Diagonal.extend (other N) (base N))) := by
    rintro (_|(_|j))
    · exact (differs N).1
    · exact (differs N).1
    exact Diagonal.legalBase N j
  rw [Diagonal.packed ok,Diagonal.literal closedN]
  change run (run selectN (codes.get 0) (code N)) bot identUp = identUp
  rw [select,if_pos rfl,idAt cb ci]
end F17.Layered.LiteralTest
