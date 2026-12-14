import FrontierResearch.ContinuumRequests.Relation

/-! One encoded request at b detects whether a single permitted
relation maps into the interpretation of the whole carrier. -/
namespace F17.ContinuumRequests
open Pure.Model FiniteSpecialisation.Relative
open Diagonal (code vv validVV closedRaw hit key)
open StagedRequests (program)
open Tags (bot cb cp closedAp eval)
open Joins (identity ci)

def free (W : Policy) := (∀ q, W vv q) ∧ ∀ q, W I q
theorem ready {W} (a : free W) : Ready vv W :=
  ⟨by simpa [Diagonal.other] using a.2,a.1 _⟩

def encode (e : Tm) (x : Row) := act (diag (program e)) x
theorem closed (e x) : good (encode e x) := fun _ => closedAp (closedRaw _ _) _
theorem goodBot : good (diag bot) := fun _ => cb
theorem goodId : good (diag identity) := fun _ => ci

theorem applied {x} (h : good x) : act (diag identity) x = x :=
  funext fun j => eval Tags.Boundary.finId (h j)

variable {n b : Ty} {e d : Tm} {W : Policy}
theorem reflect {x} (h : Embeds 0 (T n) n e d) (a : free W) (hx : good x) :
    holds W n initial (encode e x) ↔ holds W (T n) initial x := by
  constructor
  · intro v
    have u := typed validVV (ready a) h.decode _ (closed e x) v
    have eq : act (diag (program d)) (encode e x) = x :=
      funext fun j => StagedRequests.inverse h (hx j)
    rwa [← eq]
  · exact typed validVV (ready a) h.code x hx

def query (b) := diag (CarrierAmplification.request b identity bot)
def refuse (b : Ty) : Can :=
  ⟨fun y => y ≠ diag (ExactStep.record (code b) identity bot bot),
    fun h => (ExactStep.present _ _ _ _).symm (congrFun h Slot.main)⟩

def fits (W : Policy) (n b : Ty) :=
  ∃ q, W b q ∧ ∀ x, good x → q.holds x → holds W n initial x

theorem run (b i) {s} (c : good s) :
    act (act (query b) (diag (code i))) s =
      act (act (act (act s (diag (code b))) (diag identity)) (diag bot)) (diag bot) :=
  funext fun j => CarrierAmplification.run _ _ _ _ (c j)

theorem exactChoice (h : Embeds 0 (T n) n e d) (o : b.ok 0) (a : free W) :
    holds W n initial (encode e (query b)) ↔ fits W n b := by
  rw [reflect h a (show good (query b) from fun _ => CarrierAmplification.closedRequest _ _ _)]
  constructor
  · intro u
    apply Classical.byContradiction
    intro bad
    have c : good (diag ExactStep.step) := fun _ => ExactStep.closedStep
    have t : (refuse b).holds (act (act (query b) (diag (code vv))) (diag ExactStep.step)) := by
      apply u vv validVV _ (a.1 _) _ c
      intro i _ q v f cf hf r cr _ p c' _ eq
      have k j := ExactStep.fields
        ((ExactStep.run (show Closed (code i) from cp _) (cf j) (cr j) (c' j)).symm.trans
          (congrFun eq j))
      have m : i = b := (hit _ _).mp
        ((k Slot.main).1.symm ▸ (show code b (key b) from Ent.refl))
      have z : f = diag identity := funext fun j => (k j).2.1
      subst i f
      apply bad
      refine ⟨q,v,?_⟩
      intro x cx hx
      have y := hf _ cx hx
      rwa [weaken,weaken,applied cx] at y
    rw [run _ _ c] at t
    exact t (funext fun _ => ExactStep.run (show Closed (code b) from cp _) ci cb cb)
  · rintro ⟨q,v,k⟩ i _ r _ s c u
    rw [run _ _ c]
    apply u b o q v _ goodId _ _ goodBot (basic _ _ _) _ goodBot (basic _ _ _)
    intro x cx hx
    rw [weaken,weaken,applied cx]
    exact k x cx hx

end F17.ContinuumRequests
