import FrontierResearch.FamilyTraces.Site

/-! One coordinate can distinguish the tracked label and the two answers. All other coordinates may coincide. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

abbrev Names (w : ι → Web) := ∀ i, (w i).L

def pin (w : ι → Web) (k : Names w) : Labels w := fun i z => z = k i
def keeps (K : Labels w) (k : Names w) := ∀ i, K i (k i)
def avoids (w : ι → Web) (o : ι) (stop : (w o).L) : Labels w :=
  fun i z => ∀ e : i = o, e ▸ z ≠ stop

theorem safe {o stop} {k : Names w} (h : k o ≠ stop) : keeps (avoids w o stop) k := by
  rintro i rfl
  exact h

variable (o : ι) (stop : (w o).L) (k : Names w) (x y : Terms w)

def menu : Menu w where
  permits K P := ¬K o stop ∧
    ((∃ i, K i = nothing _ ) ∧ (∀ i z, K i z → z = k i) ∨
     (K = pin w k ∧ (P x → P y)) ∨ P = fun _ => False)
  all _ := ⟨id,.inl ⟨⟨o,rfl⟩,fun _ _ a => False.elim a⟩⟩

theorem loose (ok : k o ≠ stop) : openAtEmpty (menu (w := w) o stop k x y) (pin w k) := by
  intro K P j a l
  exact ⟨fun h => ok (l o stop h).symm,.inl ⟨⟨j,a⟩,l⟩⟩

theorem exactPin {P : Test w} {K : Labels w}
    (h : (menu o stop k x y).permits K P) (r : Names w) (a : keeps K r) :
    (r = k ∧ (P x → P y)) ∨ P = fun _ => False := by
  rcases h.2 with ⟨⟨i,e⟩,_⟩|⟨rfl,b⟩|b
  · have q := a i
    rw [e] at q
    exact False.elim q
  · exact .inl ⟨funext a,b⟩
  exact .inr b

def paired (w : ι → Web) (k : Names w) (x y : Terms w) :=
  Site w (pin w k) (fun t p => Visit w x false 0 t p ∧ Visit w y true 0 t p) true

theorem capture (ok : k o ≠ stop) (t : Ty) (σ) (q : Terms w)
    (a : test (menu o stop k x y) t σ q)
    (b : ¬test (extra (menu o stop k x y) (pin w k) (fun z => z = x)) t σ q) :
    paired w k x y t q := by
  apply locate _ _ (loose o stop k x y ok) (fun z => z = x) _ _ t σ q true ⟨a,b⟩
  intro c τ p v f
  have allow (P) (r : P x → P y) := v P
    ⟨fun h => ok (Eq.symm h),.inr (.inl ⟨rfl,r⟩)⟩
  constructor
  · apply walk (menu o stop k x y) (σ := front (fun z => z = x) τ)
      (τ := front (fun _ => False) τ) _ _ c p false ⟨allow (fun _ => False) id,f⟩
    · rintro (_|i) z g n
      · exact ⟨rfl,g⟩
      exact False.elim (n g)
    rintro (_|i) z g
    · exact False.elim g
    exact g
  · apply walk (menu o stop k x y) (σ := front (fun z => z = x ∨ z = y) τ)
      (τ := front (fun z => z = x) τ) _ _ c p true ⟨allow (fun z => z = x ∨ z = y) (fun _ => Or.inr rfl),f⟩
    · rintro (_|i) z g n
      · exact ⟨rfl,Or.resolve_left g n⟩
      exact False.elim (n g)
    rintro (_|i) z g
    · exact Or.inl g
    exact g

end F17.FamilyTraces
