import FrontierResearch.SwappedModels.Reflect

/-! Any closed finite type detects the input bit at a single leaf. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

def leaf (b : Bool) : Plan := fun _ _ => if b then total else Tags.tiny

def guard (f : D) (x : D) : D := fun t => x (Tags.token 0) ∧ f t
theorem gateFin (f) : Tags.Fin (guard f) := by
  intro x t h
  obtain ⟨l,k,e⟩ := finId x _ h.1
  exact ⟨l,k,fun _ v => ⟨e _ v,h.2⟩⟩
def gate (f) := absD (guard f)
theorem gateClosed {f} (c : Closed f) : Closed (gate f) :=
  closedAbs (gateFin f) (fun _ _ _ _ e h => ⟨h.1,c e h.2⟩)

theorem gateOff (f) {x} (c : valid x) (h : same 1 x zero) : feed 1 (gate f) x = bot := by
  rw [feed,feed,gate,eval (gateFin _) (c _),h _ (by decide)]
  funext t
  exact propext ⟨fun k => k.1,fun k => False.elim k⟩
theorem gateOn (f) {x} (c : valid x) (h : same 1 x (lit 0)) : feed 1 (gate f) x = f := by
  rw [feed,feed,gate,eval (gateFin _) (c _),h _ (by decide)]
  funext t
  exact propext ⟨fun k => k.2,fun k => ⟨Ent.refl,k⟩⟩

def start : Ty → D
  | .var _ => codes.get 1
  | .arr _ b => const 0 (start b)
  | .all b => gate (start b)

theorem startClosed (t) : Closed (start t) := by
  induction t with
  | var i => exact codes.valid _
  | arr _ _ _ h => exact constClosed _ h
  | all _ h => exact gateClosed h

theorem starts (t : Ty) {k} (o : t.ok k) (b : Bool) (σ : Assign)
    (u : ∀ i, i < k → σ i [] = leaf b [] []) :
    top 0 (leaf b) t σ (start t) ↔ b = true := by
  induction t generalizing k σ with
  | var i =>
    simp only [top,atRoot,start,u i o]
    cases b with
    | true => exact ⟨fun _ => rfl,fun _ => trivial⟩
    | false =>
      exact ⟨fun (h : codes.get 1 = bot) => (show bot (Tags.token 0) from
        h ▸ (show codes.get 1 (Tags.token 0) from Ent.refl)).elim,by simp⟩
  | arr a t _ ih =>
    rw [← ih o.2 σ u]
    constructor
    · intro h
      have p := h zero vz (allZero _ _ _ _)
      rw [start,constAt 0 _ vz] at p
      exact p
    intro h x cx _
    rw [start,constAt 0 _ cx]
    exact h
  | all t ih =>
    have r := ih o (front (leaf b []) σ) (by
      rintro (_|i) l
      · rfl
      exact u i (by omega))
    rw [← r]
    constructor
    · intro h
      have p := h _ _ (litValid 0) (yes _ _)
      rw [start,gateOn _ (litValid _) (fun _ _ => rfl)] at p
      exact p
    intro h x q c hq
    rw [start]
    rcases hq with v|⟨v,rfl⟩
    · rw [gateOff _ c v]
      exact Can.base _
    rw [gateOn _ c v]
    exact h

theorem bitAt {t : Ty} (o : t.ok 0) (b) : J 0 (leaf b) t (start t) ↔ b = true :=
  starts t o b _ (by intro i l; omega)

end F17.SwappedModels
