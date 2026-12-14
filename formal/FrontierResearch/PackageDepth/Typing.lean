import FrontierResearch.PackageDepth.Forms

/-! Both abstractions must pass in every later world. A single row of an open split preserves each test. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {m : Nat} {i j : A.W} {U B X Y : V A}

variable {R : Type} [Cost R]

def allowed (A : Frame) (m : Nat) (i : A.W) (σ : Ctx A) (ξ : Env forest.L R) :=
  ∀ n, A.permits m i (present (ξ n)) (σ n)
def good (A : Frame) (m : Nat) (i : A.W) (σ : Ctx A) (Γ : List Ty) (ρ : Env Node R) :=
  ∀ n t, Γ[n]? = some t → supports (ρ n) (interp A m t σ i)

omit [Cost R] in
theorem allowedAt {σ} {ξ : Env forest.L R} (k : allowed A m i σ ξ) (a) :
    A.permits m i (present (tag a ξ)) (interp A m a σ) := by
  have e : present (noneV forest.L R) = nothing forest.L := by
    funext i; simp [present,noneV,nothing]
  have h := valid (A := A) (σ := σ) (fun i => A.valid (k i)) m a
  cases a with
  | var i => exact k i
  | _ => simp only [tag,e]; exact A.any h

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env Node R}
    (k : allowed A m i σ ξ) (v : good A m i σ Γ ρ) :
    supports (val forest t ξ ρ) (interp A m a σ i) := by
  induction h generalizing σ ξ ρ i with
  | var h => exact v _ _ h
  | app _ _ f g =>
    rintro p r ⟨l,x,y,h,b,_⟩
    have o := f k v _ _ h
    rw [interp,arr,Slot.left,Slot.right] at o
    exact o i (A.refl _) (provides (g k v) b)
  | @inst _ _ _ t b _ _ ih =>
    rintro p r ⟨l,x,y,h,c,_⟩
    have o := ih k v _ _ h
    rw [interp,allT,Slot.left,Slot.right] at o
    rw [substTy]
    exact o i (A.refl _) _ _ (allowedAt k t) (provides (presentSupports _) c)
  | @lam _ Γ a b t _ _ ih =>
    intro p r c j d q
    let x := offer R (interp A m a σ j)
    have gx : good A m j σ (a::Γ) (front x ρ) := by
      rintro (_|s) l e
      · simp at e; subst l;exact offerSupport _
      intro z u v'
      exact valid (A := A) (σ := σ) (fun n => A.valid (k n)) m l d _ (v s l e z u v')
    have g := ih (ξ := ξ) (fun n => A.later (k n) d) gx
    rw [← ExactResources.lam forest ξ ρ a t x] at g
    exact g _ _ ⟨forest.tm.arg p,r,0,by rwa [Slot.eta],provided q R,addZero _⟩
  | @gen _ Γ t b _ ih =>
    intro p r c j d L P u q
    let x := offer R L
    have kx : allowed A m j (front P σ) (front x ξ) := by
      rintro (_|s)
      · rw [head,head,show x = offer R L from rfl,presented]; exact u
      exact A.later (k s) d
    have gv : good A m j (front P σ) (Γ.map (Ty.liftAt 0)) ρ := by
      intro s l e
      rw [List.getElem?_map] at e
      obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      intro z w h'
      exact valid (A := A) (σ := σ) (fun n => A.valid (k n)) m a d _ (v s a l z w h')
    have g := ih kx gv
    rw [← ExactResources.gen forest ξ ρ t x] at g
    exact g _ _ ⟨forest.ty.arg p,r,0,by rwa [Slot.eta],provided q R,addZero _⟩

theorem transfer {s t e p k} (c : Has 0 [] e (.arr s t)) (A : Frame) (m)
    (u : table forest e p k) (a : fits (sees A m s) k) : sees A m t p := by
  have b : allowed A m A.root (base A) (empty _ (Bag Node)) := by
    intro n
    have o : present (noneV forest.L (Bag Node)) = nothing forest.L := by
      funext j; simp [present,noneV,nothing]
    rw [empty,o]
    exact A.any (baseOK A n)
  have v := typed c b (ρ := empty _ _) (by intro i j e;simp at e) _ _ u
  rw [interp,arr,Slot.left,Slot.right] at v
  exact v _ (A.refl _) a

theorem through {s t e d p q} (l : Embeds 0 s t e d) (u : trace forest e d p q)
    (A : Frame) (m) : sees A m s p ↔ sees A m t q := by
  constructor
  · exact fun h => transfer l.code A m u.1 ((fitsOne _ _).mpr h)
  intro h
  obtain ⟨k,b,z⟩ := u.2
  apply transfer l.decode A m b
  have y := ExactResources.suppliesZero (fun _ g => transfer l.code A m g (fitsEmpty _)) z
  exact (addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩

end F17.PackageDepth
