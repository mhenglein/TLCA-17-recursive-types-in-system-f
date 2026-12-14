import FrontierResearch.MarkedObservations.Probe

/-! The same actual token must detect whether every one of the
selected heads is live. Change only the answer at zero. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}
open FiniteSpecialisation.Relative (T a b)


abbrev SetN := Nat → Prop

def bit (H : Heads) (s : SetN) (v : Bool) : Menu H where
  live := s
  privateBit p := ¬ s (H.name p) ∨ (H.name p = 0 ∧ v = true)
  outside _ k := Or.inl k

def differs (x y : Prop) := ¬ (x ↔ y)
def critical (H : Heads) (t : Ty) (p) (s : SetN) :=
  differs (interp (bit H s false) t (origin H) p) (interp (bit H s true) t (origin H) p)

theorem logical (x y a b : Prop) :
    differs ((x → a) → b) ((y → a) → b) ↔ (differs x y ∧ ¬ a ∧ ¬ b) := by
  by_cases ha : a
  · simp [ha,differs]
  by_cases hb : b <;> simp [ha,hb,differs]

theorem newBit (H : Heads) (s : SetN) (b : Bool) {i : Nat} (h : 0 < i) :
    (bit H s b).privateBit (atom H i) ↔ ¬ s i := by
  simp [bit,named,Nat.ne_of_gt h]

theorem active (H : Heads) (s : SetN) (n) :
    differs (play (bit H s false) n) (play (bit H s true) n) ↔ (∀ i, i ≤ 2*n → s i) := by
  induction n with
  | zero => simp [play,differs,bit,named]
  | succ n ih =>
    rw [play,play,newBit _ _ _ (by omega),newBit _ _ _ (by omega),newBit _ _ _ (by omega),
      newBit _ _ _ (by omega),logical,ih,Classical.not_not,Classical.not_not]
    constructor
    · rintro ⟨h,a,b⟩ i l
      by_cases k : i ≤ 2*n
      · exact h _ k
      rcases (show i = 2*n+1 ∨ i = 2*n+2 by omega) with rfl|rfl <;> assumption
    intro h
    exact ⟨fun i k => h _ (by omega),h _ (by omega),h _ (by omega)⟩

theorem detects {t e d} (l : Embeds 0 (T t) t e d)
    {f : H.w.D → H.w.D} (k : ∀ p, trace H.w e d p (f p)) (s : SetN) (n) :
    critical H t (iterate H t f n) s ↔ (∀ i, i ≤ 2*n → s i) := by
  unfold critical differs
  rw [actual l k,actual l k]
  exact active H s n

end F17.MarkedObservations
