import FrontierResearch.OpenQueries.Escape

/-! Unlike the pulses of #70, these values are silent at the bottom
handler. To detect one we must supply an explicit passing handler. -/
namespace F17.FiniteSpecialisation.Joint.Active
open Diagonal ProperSubtree Pure.Model
open Tags (ap absD cb cp bot closedAp closedAbs tiny finAp constFin initial eval)
open Tags.Boundary (finId)
open Joins (Observation identity ci)
open Fibre (hi hiAp)
open OpenQueries (visit keyTy pointOk finVisit closedVisit idAt good)

def force := absD fun k => ap k hi
def listen (i : Ty) (t : Pure.Model.D) : Pure.Model.D := fun a => t (key i) ∧ force a
def beacon (i) := absD (listen i)
theorem finite (i) : Tags.Fin (listen i) := by
  intro x a h
  obtain ⟨us,u,v⟩ := finId x (key i) h.1
  exact ⟨us,u,fun _ r => ⟨v _ r,h.2⟩⟩
theorem closedForce : Closed force :=
  closedAbs (finAp finId (constFin _)) fun _ h => closedAp h _
theorem closedBeacon (i) : Closed (beacon i) :=
  closedAbs (finite i) fun _ _ _ _ e h => ⟨h.1,closedForce e h.2⟩

theorem listens (i) : ap (beacon i) (code i) = force := by
  rw [beacon,eval (finite _) (show Closed (code i) from cp _)]
  exact funext fun _ => propext ⟨And.right,fun h => ⟨Ent.refl,h⟩⟩
theorem quiet {i t} (d : t ≠ i) : ap (beacon i) (code t) = bot := by
  rw [beacon,eval (finite _) (show Closed (code t) from cp _)]
  exact funext fun _ => propext ⟨fun h => False.elim (d ((hit t i).mp h.1)),fun h => False.elim h⟩
theorem run {k} (c : Closed k) : ap force k = ap k hi := eval (finAp finId (constFin _)) c
theorem silent (i) : ap (ap (beacon i) (code i)) bot = bot := by
  rw [listens,run cb,Tags.apBot]

def inspect := absD fun q => visit q keyTy bot
theorem closedInspect : Closed inspect :=
  closedAbs (finVisit _ _) fun _ h => closedVisit h _ _

def W (l : List Ty) (w : Pure.Model.D) : Policy :=
  fun t q => t = N → q.holds w ∨ ∃ i ∈ l, q.holds (beacon i)

theorem inspectPass (l w) : holds (W l w) (H a) (Tags.extendAt 0 tiny initial) inspect := by
  intro q h p
  rw [inspect,eval (finVisit _ _) h]
  have idTiny (x) (c : Closed x) (u : tiny.holds x) : tiny.holds (ap identity x) := by
    rw [idAt c]
    exact u
  exact p keyTy pointOk tiny (fun e => False.elim ((differs N).2 e))
    _ ci idTiny _ ci idTiny bot cb (basic _ _ _)

def lit (i x) := ap (ap x (code i)) inspect .ground
theorem signal (i) : lit i (beacon i) := by
  rw [lit,listens,run closedInspect,inspect,eval (finVisit _ _) (show Closed hi from cp _),
    visit,hiAp (show Closed (code keyTy) from cp _),hiAp ci,hiAp ci,hiAp cb]
  exact Ent.refl

def observe (l : List Ty) : Observation where
  test j := ∀ i ∈ l, lit i (ap j (beacon i))
  finite := by
    intro f p x
    exact Joins.every l (fun i y => lit i (ap (f y) (beacon i)))
      (fun i => finAp (finAp (finAp p (constFin (beacon i))) (constFin (code i)))
        (constFin inspect) x .ground)

theorem signals (l) : (observe l).test identity := by
  intro i _
  rw [idAt (closedBeacon _)]
  exact signal i

theorem complete {l w} (p : holds (W l w) N initial w) : accepts (W l w) (W l w) := by
  intro τ σ legalτ h t e
  by_cases v : ∃ j, t = Ty.var j
  · obtain ⟨j,rfl⟩ := v
    exact h j e
  rw [rigidN t ⟨v,τ,legalτ,e⟩]
  left
  change holds (W l w) N σ w
  rw [fixed closedN _ _ initial]
  exact p

theorem separates {l w} (a : good l) : (observe l).separates (W l w) N w := by
  intro q b j _ test m
  rcases b rfl with z|⟨i,u,z⟩
  · exact z
  obtain ⟨o,d⟩ := a i u
  have e : ap (ap (ap j (beacon i)) (code i)) inspect = bot :=
    m _ (closedBeacon i) z i o tiny (fun t => False.elim (d t))
      inspect closedInspect (inspectPass _ _)
  have out := test i u
  rw [lit,e] at out
  exact False.elim out

theorem necessary {l c r f} (a : good l)
    (hr : Has 0 [] r (Interaction.recursion N f)) (law : Algebra.Law N c r) :
    ¬ holds (W l (start N c)) N initial (start N c) := by
  intro p
  have avail : ∀ q, W l (start N c) (other N) q := fun _ e => False.elim ((differs _).2 e)
  exact (observe l).criterion closedN (avail _) p
    (ProperSubtree.typed (complete p) (avail tiny) hr)
    (signals l) (separates a) law

end F17.FiniteSpecialisation.Joint.Active
