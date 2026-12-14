import FrontierResearch.EarlierChoice.Before

/-! Full System F typing at the predecessor, together with the existing star at all later tests. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

def allowed (σ : EnvV) (ξ : Env forest.L R) := ∀ i, permit (present (ξ i)) (σ i)
def good (p : Pair) (σ : EnvV) (Γ : List Ty) (ρ : Env Node R) :=
  ∀ n t, Γ[n]? = some t → supports (ρ n) (early p t σ)

omit [Cost R] in
theorem freshTy {σ : EnvV} {ξ : Env forest.L R} (k : allowed σ ξ) (p a) :
    permit (present (tag a ξ)) (see p a σ) := by
  have e : present (noneV forest.L R) = nothing forest.L := by
    funext i; simp [present,noneV,nothing]
  have h := atStar (fun n => permitLive (k n)) p a
  cases a with
  | var i => exact k i
  | _ => exact .inl ⟨e,h⟩

theorem oldTyped {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env Node R}
    (k : allowed σ ξ) (v : good p σ Γ ρ) : supports (val forest t ξ ρ) (old p a σ none) := by
  apply ChoiceUnions.typed h (σ := high σ) (m := policy p) (i := none)
    (fun i => remains p (k i))
  intro i b l z r w
  exact (atStar (fun j => permitLive (k j)) p b).2 z (v i b l z r w)

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env Node R}
    (k : allowed σ ξ) (v : good p σ Γ ρ) : supports (val forest t ξ ρ) (early p a σ) := by
  induction h generalizing σ ξ ρ with
  | var h => exact v _ _ h
  | app _ _ f g =>
    rintro z r ⟨l,x,y,h,b,_⟩
    have o := f k v _ _ h
    rw [early,ExactResources.Slot.left,ExactResources.Slot.right] at o
    exact o.2 (provides (g k v) b)
  | @inst _ _ _ t b _ _ ih =>
    rintro z r ⟨l,x,y,h,c,_⟩
    have o := ih k v _ _ h
    rw [early,ExactResources.Slot.left,ExactResources.Slot.right] at o
    rw [substTy]
    exact o.2 _ _ (freshTy k p t) (provides (presentSupports _) c)
  | @lam _ Γ a b t w f ih =>
    intro z r c
    refine ⟨oldTyped (.lam w f) k v z r c,?_⟩
    intro q
    let x := offer R (early p a σ)
    have gx : good p σ (a::Γ) (front x ρ) := by
      rintro (_|s) l e
      · simp at e; subst l;exact offerSupport _
      exact v s l e
    have g := ih k gx
    rw [← ExactResources.lam forest ξ ρ a t x] at g
    exact g _ _ ⟨forest.tm.arg z,r,0,by rwa [ExactResources.Slot.eta],provided q R,addZero _⟩
  | @gen _ Γ t b h ih =>
    intro z r c
    refine ⟨oldTyped (.gen h) k v z r c,?_⟩
    intro L P u q
    let x := offer R L
    have kx : allowed (front P σ) (front x ξ) := by
      rintro (_|s)
      · rw [head,head,show x = offer R L from rfl,presented]; exact u
      exact k s
    have gv : good p (front P σ) (Γ.map (Ty.liftAt 0)) ρ := by
      intro s j e
      rw [List.getElem?_map] at e
      obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      exact v s a l
    have g := ih kx gv
    rw [← ExactResources.gen forest ξ ρ t x] at g
    exact g _ _ ⟨forest.ty.arg z,r,0,by rwa [ExactResources.Slot.eta],provided q R,addZero _⟩

theorem baseOK : ∀ i, Live (emptyV i) :=
  fun _ => ⟨fun _ _ h => h,fun _ h => h⟩

theorem program {t e} (c : Has 0 [] e t) (p : Pair) : supports (raw forest e) (sees p t) := by
  have b : allowed emptyV (empty _ (Bag Node)) := by
    intro n
    exact .inl ⟨by funext j; simp [empty,present,noneV,nothing],baseOK n⟩
  exact typed c b (ρ := empty _ _) (by intro i j e;simp at e)

theorem transfer {s t e z k} (c : Has 0 [] e (.arr s t)) (p : Pair)
    (u : table forest e z k) (v : fits (sees p s) k) : sees p t z := by
  have h := program c p _ _ u
  rw [sees,early,ExactResources.Slot.left,ExactResources.Slot.right] at h
  exact h.2 v

end F17.EarlierChoice
