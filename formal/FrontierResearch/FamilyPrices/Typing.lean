import FrontierResearch.FamilyPrices.Test

/-! Term and type application use the same tuples of witnesses. At abstraction offer the full intersection of the demands. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]

variable {S : ι → Type} [∀ i, Cost (S i)]

def together (P : Rate V w R) (x : Value V.D R) (y : ∀ i, Value (w i).D (S i)) :=
  ∀ a c, x a c → ∀ b, (∀ i, present (y i) (b i)) → P a b c

def allows (m : Menu V w R) (σ : Nat → Rate V w R) (ξ : Env V.L R)
    (η : ∀ i, Env (w i).L (S i)) :=
  ∀ j, m.permits (ξ j) (fun i => present (η i j)) (σ j)

def good (m : Menu V w R) (σ : Nat → Rate V w R) (Γ : List Ty) (ρ : Env V.D R)
    (ψ : ∀ i, Env (w i).D (S i)) :=
  ∀ j t, Γ[j]? = some t → together (test m t σ) (ρ j) (fun i => ψ i j)

omit [∀ i, Cost (S i)] in
theorem allowedAt {m : Menu V w R} {σ ξ} {η : ∀ i, Env (w i).L (S i)}
    (k : allows m σ ξ η) (a : Ty) :
    m.permits (tag a ξ) (fun i => present (tag a (η i))) (test m a σ) := by
  cases a with
  | var i => exact k i
  | _ => simp only [tag,FamilyTraces.missing]; exact m.all _

theorem typed {m : Menu V w R} {n Γ t a} (h : Has n Γ t a) {σ ξ ρ}
    {η : ∀ i, Env (w i).L (S i)} {ψ : ∀ i, Env (w i).D (S i)}
    (k : allows m σ ξ η) (v : good m σ Γ ρ ψ) :
    together (test m a σ) (val V t ξ ρ) (fun i => val (w i) t (η i) (ψ i)) := by
  induction h generalizing σ ξ η ρ ψ with
  | var h => exact v _ _ h
  | app _ _ f x =>
    rintro p _ ⟨l,u,t,e,g,rfl⟩ q b
    obtain ⟨ls,j⟩ := Classical.skolem.mp fun i => FamilyTraces.request (w i).tm (b i)
    have y := f k v _ _ e (fun i => (w i).tm.code (ls i) (q i)) fun i => (j i).1
    simp only [test,Slot.left,Slot.right] at y
    apply y t
    apply ChargedTests.widen _ g
    exact fun a r h z o => x k v a r h z fun i => (fitsMembers _ _).mp (j i).2 _ (o i)
  | @inst _ _ _ t _ _ _ ih =>
    rintro p _ ⟨l,u,r,e,g,rfl⟩ q b
    obtain ⟨ls,j⟩ := Classical.skolem.mp fun i => FamilyTraces.request (w i).ty (b i)
    have y := ih k v _ _ e (fun i => (w i).ty.code (ls i) (q i)) fun i => (j i).1
    simp only [test,Slot.left,Slot.right] at y
    rw [substTy]
    exact y _ _ _ (allowedAt k t) (fun i => (j i).2) r g
  | @lam _ Γ a b t _ _ ih =>
    intro p r c q h u y
    let x := across (test m a σ) (fun i => (w i).tm.arg (q i))
    let z i := showBag (S i) ((w i).tm.arg (q i))
    have gx : good m σ (a::Γ) (front x ρ) (fun i => front (z i) (ψ i)) := by
      rintro (_|j) d e
      · simp at e
        subst d
        intro a r b t f
        exact b t fun i => (f i).choose_spec.1
      exact v j d e
    have j := ih k gx
    rw [← ExactResources.lam V ξ ρ a t x] at j
    apply j _ _ ⟨V.tm.arg p,r,u,by rwa [V.tm.eta],y,rfl⟩
    intro i
    dsimp only
    rw [← ExactResources.lam (w i) (η i) (ψ i) a t (z i)]
    exact FamilyTraces.offered (w i).tm (h i) (vivid _ _)
  | @gen _ Γ t b _ ih =>
    intro p r c q h L K P d l u y
    let z i := offer (S i) (K i)
    have kx : allows m (front P σ) (front L ξ) (fun i => front (z i) (η i)) := by
      rintro (_|j)
      · simp only [head,z,presented]
        exact d
      exact k j
    have gv : good m (front P σ) (Γ.map (Ty.liftAt 0)) ρ ψ := by
      intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨o,f,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      exact v j o f
    have j := ih kx gv
    rw [← ExactResources.gen V ξ ρ t L] at j
    apply j _ _ ⟨V.ty.arg p,r,u,by rwa [V.ty.eta],y,rfl⟩
    intro i
    dsimp only
    rw [← ExactResources.gen (w i) (η i) (ψ i) t (z i)]
    exact FamilyTraces.offered (w i).ty (h i) (provided (l i) _)

end F17.FamilyPrices
