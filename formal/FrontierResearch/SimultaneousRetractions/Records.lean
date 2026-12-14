import FrontierResearch.SimultaneousRetractions.Package
import FrontierResearch.MenuDiagonal.Test

/-! Give each answer exactly one forbidden handler record.
The test never compares graphs inside a term. -/
namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (ap absD bot cb cp closedAbs closedAp eval constFin finAp)
open Tags.Boundary (finId)
open Diagonal (code key)
open Halving (packClosed packFin)
open ArbitraryCarrier (label injective)

def signature (i : Colour) : D := fun t => ∃ n, i n ∧ code (label n) t

theorem sigClosed (i) : Closed (signature i) := by
  rintro _ _ e ⟨n,p,k⟩
  exact ⟨n,p,cp _ e k⟩

theorem sigEq {i j} (e : signature i = signature j) : i = j := by
  have atKey (s n) : signature s (key (label n)) ↔ s n := by
    constructor
    · rintro ⟨m,p,k⟩
      exact injective ((Diagonal.hit _ _).mp k) ▸ p
    exact fun p => ⟨n,p,Ent.refl⟩
  funext n
  exact propext (by rw [← atKey i,e,atKey])

def message (i : Colour) (k : Row) : Row := fun j => record (signature i) (k j)

theorem unpack {i j k u} (e : message i k = message j u) : i = j ∧ k = u := by
  have g s := ExactStep.unpack (ExactStep.unpack (congrFun e s)).2
  exact ⟨sigEq (g .main).1,funext (fun s => (g s).2)⟩

theorem header i k : shows 3 (message i k .main) := by
  simp [message,shows,record,inspect]

def candidate (i : Colour) (h : Row) : Can where
  holds v := v = diag bot ∨
    (∃ k, k < 3 ∧ ∃ n, v = triple k n (operation i k n)) ∨
    (∃ j r, v = message j r ∧ (j ≠ i ∨ r ≠ h))
  base := Or.inl rfl

theorem presents (i h) : Presents i (candidate i h) := by
  refine ⟨fun k hk n => Or.inr (.inl ⟨k,hk,n,rfl⟩),?_⟩
  rintro _ (rfl|⟨k,_,n,rfl⟩|⟨j,r,rfl,_⟩) l hl p
  · exact False.elim (absent _ p)
  · obtain rfl := (marked _ _).mp p
    exact ⟨n,rfl,rfl⟩
  · have := recorded p
    omega

theorem accepts {i j h k} :
    (candidate i h).holds (message j k) ↔ (j ≠ i ∨ k ≠ h) := by
  constructor
  · rintro (e|⟨l,p,n,e⟩|⟨a,u,e,q⟩)
    · exact False.elim (absent _ (show shows 3 bot from
        (congrArg (fun v : Row => shows 3 (v .main)) e).mp (header j k)))
    · have r := header j k
      rw [e] at r
      have := (marked 3 l).mp r
      omega
    obtain ⟨rfl,rfl⟩ := unpack e
    exact q
  exact fun t => Or.inr (.inr ⟨_,_,rfl,t⟩)

def trial (c : Ty) (i : Colour) : Row :=
  diag (MenuDiagonal.atTag c (absD (record (signature i))))

theorem recordFin (i) : Tags.Fin (record (signature i)) :=
  packFin (constFin _) (packFin (constFin _) finId)
theorem goodTrial (c i) : good (trial c i) := fun _ =>
  MenuDiagonal.tagGood _ (closedAbs (recordFin i) (fun _ h =>
    packClosed (cp _) (packClosed (sigClosed _) h)))

theorem trialAt (c i t) {k} (g : good k) :
    act (act (trial c i) (diag (code t))) k =
    if t = c then message i k else diag bot := by
  funext j
  simp only [act,trial,diag,MenuDiagonal.atTag,PositiveRequests.atCode]
  split
  · exact eval (recordFin i) (g j)
  exact Tags.apBot _

end F17.SimultaneousRetractions
