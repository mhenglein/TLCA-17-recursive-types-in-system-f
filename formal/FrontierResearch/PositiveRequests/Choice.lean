import FrontierResearch.CarrierAmplification.Full

/-! A single request distributes over a family of alternatives,
with no assumption that the number of alternatives is finite. -/
namespace F17.PositiveRequests
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (Can initial ap bot cb cp absD closedAbs closedAp eval)

/-- An auxiliary tag can demand that a candidate accept a chosen
code. The least such candidate is sufficient for the converse. -/
def one (i : Ty) : Can := ⟨fun x => x = bot ∨ x = code i,Or.inl rfl⟩
def chooses (W : Policy) (b : Ty) (s : Ty → Prop) :=
  (∀ q, W b q → ∃ i, s i ∧ q.holds (code i)) ∧ (∀ i, s i → W b (one i))

def table (f : Ty → D) (x : D) : D := fun t => ∃ i, x (key i) ∧ f i t
def dispatch (f) := absD (table f)

theorem supported (f) : Tags.Fin (table f) := by
  rintro x t ⟨i,h,k⟩
  exact ⟨[key i],by simpa [Fits] using h,fun _ u => ⟨i,u _ (by simp),k⟩⟩

theorem closed {f} (h : ∀ i, Closed (f i)) : Closed (dispatch f) :=
  closedAbs (supported _) fun _ _ _ _ k ⟨i,u,v⟩ => ⟨i,u,h i k v⟩

theorem atCode (f i) : ap (dispatch f) (code i) = f i := by
  rw [dispatch,eval (supported _) (show Closed (code i) from cp _)]
  funext t
  exact propext ⟨fun ⟨j,u,v⟩ => (hit _ _).mp u ▸ v,fun v => ⟨i,Ent.refl,v⟩⟩

theorem atBot (f) : ap (dispatch f) bot = bot := by
  rw [dispatch,eval (supported _) cb]
  funext t
  exact propext ⟨fun ⟨_,h,_⟩ => False.elim h,fun e => False.elim e⟩

def choose (e b f) := ap (raw I e) (request b (dispatch f) bot)

theorem anyPass {n e d b W s f} (h : Embeds 0 (T n) n e d)
    (hb : wide e d b) (m : menu W e d) (a : chooses W b s) (hf : ∀ i, Closed (f i)) :
    holds W n initial (choose e b f) ↔ ∃ i, s i ∧ holds W n initial (f i) := by
  rw [choose,exactChoice h hb m (closed hf) cb]
  constructor
  · rintro ⟨q,hq,j,_⟩
    obtain ⟨i,v,k⟩ := a.1 q hq
    have y := j (code i) (cp _) k
    rw [atCode] at y
    exact ⟨i,v,y⟩
  · rintro ⟨i,v,y⟩
    refine ⟨one i,a.2 i v,?_,?_⟩
    · rintro _ _ (rfl|rfl)
      · rw [atBot]
        exact basic _ _ _
      · rwa [atCode]
    · intro _ _ _ _ _ _ _
      rw [Tags.apBot,Tags.apBot]
      exact (one _).base

end F17.PositiveRequests
