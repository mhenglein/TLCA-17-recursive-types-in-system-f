import FrontierResearch.ArbitraryCarrier.Cut
import FrontierResearch.Probes.Supply

/-! Countably many independently chosen replies in one semantic reader.
Each observed token uses one key, even on noncanonical tag arguments. -/
namespace F17.ArbitraryCarrier
open Pure.Model Diagonal ProperSubtree
open Tags (Can ap absD bot cb cp closedAbs closedAp constFin eval initial extendAt)

def label (i : Nat) := Ty.all (Probes.line i)
theorem legalLabel (i) : (label i).ok 0 := (Probes.shape i).1

theorem injective {i j} (h : label i = label j) : i = j := by
  have e := congrArg Probes.width h
  simpa only [label,Probes.width,(Probes.shape _).2.2.2] using e

def lookup (xs : Nat → D) (t : D) : D := fun a => ∃ i, t (key (label i)) ∧ xs i a
def reader (xs : Nat → D) := absD fun t => absD fun _ => lookup xs t

theorem lookupFin (xs) : Tags.Fin (lookup xs) := by
  rintro x a ⟨i,h,g⟩
  exact ⟨[key (label i)], by simpa [Fits] using h, fun _ k => ⟨i,k _ (by simp),g⟩⟩

theorem readerFin (xs) : Tags.Fin (fun t => absD fun _ => lookup xs t) :=
  fun x a => lookupFin xs x (cod a)

theorem readerClosed {xs} (h : ∀ i, Closed (xs i)) : Closed (reader xs) := by
  apply closedAbs (readerFin _)
  intro _ _
  apply closedAbs (constFin _)
  rintro _ _ _ _ e ⟨i,k,b⟩
  exact ⟨i,k,h i e b⟩

theorem read (xs i) {z} (hz : Closed z) :
    ap (ap (reader xs) (code i)) z = lookup xs (code i) := by
  rw [reader,eval (readerFin _) (show Closed (code i) from cp _),eval (constFin _) hz]

theorem select (xs i) : ap (ap (reader xs) (code (label i))) bot = xs i := by
  rw [read _ _ cb]
  funext a
  apply propext
  constructor
  · rintro ⟨k,h,b⟩
    exact injective ((hit _ _).mp h) ▸ b
  · exact fun b => ⟨i,(hit _ _).mpr rfl,b⟩

theorem miss (xs i) (h : ¬ ∃ k, i = label k) : lookup xs (code i) = bot := by
  funext a
  exact propext ⟨fun ⟨k,e,_⟩ => False.elim (h ⟨k,(hit _ _).mp e⟩),fun e => False.elim e⟩

variable {W : Policy} {n : Ty} {c r : Tm} {xs : Nat → D}

theorem passes (h : ∀ i, carrier W n (xs i)) : holds W (P n) initial (reader xs) := by
  intro i _ q _ z cz _
  rw [weaken]
  by_cases t : ∃ k, i = label k
  · obtain ⟨k,rfl⟩ := t
    rw [read _ _ cz,← read _ _ cb,select]
    exact (h k).2
  · rw [read _ _ cz,miss _ _ t]
    exact basic _ _ _

/-- Only the displayed answer choice is needed. The initial assignment
can be changed after typing a closed term. -/
structure Ready (W : Policy) (n : Ty) : Prop where
  accepts : ProperSubtree.accepts W W
  permit : W (other n) answer

theorem Ready.typed {m t} (a : Ready W n) (ot : Ty.ok 0 t)
    (hm : Has 0 [] m t) : holds W t initial (raw n m) := by
  rw [fixed ot W initial (fun _ => answer)]
  exact ProperSubtree.typed a.accepts a.permit hm

theorem Ready.labelChoice (a : Ready W n) (i : Nat) : ∃ d, W (label i) d := by
  have perm := a.accepts (legalBase n) (σ := fun _ => answer) (fun _ => a.permit) (label i)
  rw [literal (legalLabel i)] at perm
  exact ⟨_,perm⟩

def parent (n c xs) := ap (raw n c) (reader xs)

theorem passesParent (o : n.ok 0) (a : Ready W n) (hc : Has 0 [] c (.arr (P n) n))
    (h : ∀ i, carrier W n (xs i)) : carrier W n (parent n c xs) :=
  ⟨closedAp (closedRaw n c) _,a.typed (show Ty.ok 0 (.arr (P n) n) from ⟨Pok o,o⟩) hc _
    (readerClosed (fun i => (h i).1)) (passes h)⟩

theorem containsAll {w q} (a : Ready W n)
    (cut : Cut W n (P (.var 0)) (reader xs) w q) : ∀ i, q.holds (xs i) := by
  intro i
  obtain ⟨d,hd⟩ := a.labelChoice i
  have h := cut.shape _ (legalLabel i) _ hd bot cb d.base
  rw [select] at h
  exact h

end F17.ArbitraryCarrier
