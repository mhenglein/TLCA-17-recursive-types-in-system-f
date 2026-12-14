import FrontierResearch.FamilyTraces.Apply

/-! The programs are shared. Environments, witnesses and costs are local. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

def allows (m : Menu w) (σ : Nat → Test w) (ξ : ∀ i, Env (w i).L (R i)) :=
  ∀ j, m.permits (fun i => present (ξ i j)) (σ j)

def good (m : Menu w) (σ : Nat → Test w) (Γ : List Ty) (ρ : ∀ i, Env (w i).D (R i)) :=
  ∀ j t, Γ[j]? = some t → together (test m t σ) (fun i => ρ i j)

theorem missing (A R) : present (noneV A R) = nothing A := by
  funext x
  simp [present,noneV,nothing]

omit [∀ i, Cost (R i)] in
theorem allowedAt {m : Menu w} {σ} {ξ : ∀ i, Env (w i).L (R i)}
    (k : allows m σ ξ) (a : Ty) :
    m.permits (fun i => present (tag a (ξ i))) (test m a σ) := by
  cases a with
  | var i => exact k i
  | _ => simp only [tag,missing]; exact m.all _

theorem typed {m : Menu w} {n Γ t a} (h : Has n Γ t a) {σ}
    {ξ : ∀ i, Env (w i).L (R i)} {ρ : ∀ i, Env (w i).D (R i)}
    (k : allows m σ ξ) (v : good m σ Γ ρ) :
    together (test m a σ) (fun i => val (w i) t (ξ i) (ρ i)) := by
  induction h generalizing σ ξ ρ with
  | var h => exact v _ _ h
  | app _ _ f x => exact arrows m (f k v) (x k v)
  | @inst _ _ _ t b _ _ ih =>
    rw [substTy]
    exact poly m (ih k v) (allowedAt k t)
  | @lam _ Γ a b t _ _ ih =>
    intro p h q
    let x i := showBag (R i) ((w i).tm.arg (p i))
    have gx : good m σ (a::Γ) (fun i => front (x i) (ρ i)) := by
      rintro (_|j) c e
      · simp at e
        subst c
        intro y r
        exact q y fun i => (r i).choose_spec.1
      exact v j c e
    apply ih k gx
    intro i
    dsimp only
    rw [← ExactResources.lam (w i) (ξ i) (ρ i) a t (x i)]
    exact offered (w i).tm (h i) (vivid _ _)
  | @gen _ Γ t b _ ih =>
    intro p h L P u q
    let x i := offer (R i) (L i)
    have kx : allows m (front P σ) (fun i => front (x i) (ξ i)) := by
      rintro (_|j)
      · simp only [head,x,presented]
        exact u
      exact k j
    have gv : good m (front P σ) (Γ.map (Ty.liftAt 0)) ρ := by
      intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨c,l,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      exact v j c l
    apply ih kx gv
    intro i
    dsimp only
    rw [← ExactResources.gen (w i) (ξ i) (ρ i) t (x i)]
    exact offered (w i).ty (h i) (provided (q i) _)

end F17.FamilyTraces
