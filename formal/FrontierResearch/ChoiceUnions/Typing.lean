import FrontierResearch.ChoiceUnions.World

/-! Type and term arguments have the same multiset semantics
as in C117. A lambda tests the argument at any later world. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

variable {m : Policy w}

def allowed (m : Policy w) (σ : Assignment w) (ξ : Env w.L R) :=
  ∀ i, m.permits (present (ξ i)) (σ i)
def good (m : Policy w) (i : World) (σ : Assignment w) (Γ : List Ty) (ρ : Env w.D R) :=
  ∀ n t, Γ[n]? = some t → supports (ρ n) (interp m t σ i)

omit [Cost R] in
theorem allowedAt {σ} {ξ : Env w.L R} (k : allowed m σ ξ) (a) :
    m.permits (present (tag a ξ)) (interp m a σ) := by
  have e : present (noneV w.L R) = nothing w.L := by
    funext i; simp [present,noneV,nothing]
  have h : persistent (interp m a σ) := later m a (σ := σ) (fun i => m.legal (k i))
  cases a with
  | var i => exact k i
  | _ => simp only [tag,e]; exact m.all _ h

theorem typed {n Γ t a} (h : Has n Γ t a) {σ ξ} {ρ : Env w.D R} {i}
    (k : allowed m σ ξ) (v : good m i σ Γ ρ) :
    supports (val w t ξ ρ) (interp m a σ i) := by
  induction h generalizing σ ξ ρ i with
  | var h => exact v _ _ h
  | app _ _ f g =>
    rintro p r ⟨l,x,y,h,b,_⟩
    have o := f k v _ _ h
    rw [interp,w.tm.left,w.tm.right] at o
    exact o i (here _) (provides (g k v) b)
  | @inst _ _ _ t b _ _ ih =>
    rintro p r ⟨l,x,y,h,c,_⟩
    have o := ih k v _ _ h
    rw [interp,w.ty.left,w.ty.right] at o
    rw [substTy]
    exact o _ _ (allowedAt k t) (provides (presentSupports _) c)
  | @lam _ Γ a b t _ _ ih =>
    intro p r c j d q
    let x := offer R (interp m a σ j)
    have gx : good m j σ (a::Γ) (front x ρ) := by
      rintro (_|s) l e
      · simp at e; subst l;exact offerSupport _
      intro z u m'
      exact later m _ (fun a => m.legal (k a)) d _ (v s l e z u m')
    have g := ih k gx
    rw [← ExactResources.lam w ξ ρ a t x] at g
    exact g _ _ ⟨w.tm.arg p,r,0,by rwa [w.tm.eta],provided q R,addZero _⟩
  | @gen _ Γ t b _ ih =>
    intro p r c L P u q
    let x := offer R L
    have kx : allowed m (front P σ) (front x ξ) := by
      rintro (_|s)
      · rw [head,head,show x = offer R L from rfl,presented]; exact u
      exact k s
    have gv : good m i (front P σ) (Γ.map (Ty.liftAt 0)) ρ := by
      intro s j e
      rw [List.getElem?_map] at e
      obtain ⟨a,l,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [front,weak]
      exact v s a l
    have g := ih kx gv
    rw [← ExactResources.gen w ξ ρ t x] at g
    exact g _ _ ⟨w.ty.arg p,r,0,by rwa [w.ty.eta],provided q R,addZero _⟩

def init (w : Web) : Assignment w := fun _ _ _ => False
def test (m : Policy w) (t : Ty) := interp m t (init w)

theorem initOK (w : Web) : ready (init w) := fun _ _ _ _ _ v => v

theorem transfer (w : Web) {s t e p k} (c : Has 0 [] e (.arr s t)) (m : Policy w)
    (i) (u : table w e p k) (a : fits (test m s i) k) : test m t i p := by
  have b : allowed m (init w) (empty _ (Bag w.D)) := by
    intro n
    have o : present (noneV w.L (Bag w.D)) = nothing w.L := by
      funext j; simp [present,noneV,nothing]
    rw [empty,o]
    exact m.all _ (initOK w n)
  have v := typed c b (i := i) (ρ := empty _ _) (by intro i j e;simp at e) _ _ u
  rw [interp,w.tm.left,w.tm.right] at v
  exact v i (here _) a

theorem through {s t e d p q} (l : Embeds 0 s t e d) (u : trace w e d p q)
    (m : Policy w) (i) : test m s i p ↔ test m t i q := by
  constructor
  · exact fun h => transfer w l.code m i u.1 ((fitsOne _ _).mpr h)
  intro h
  obtain ⟨k,b,z⟩ := u.2
  apply transfer w l.decode m i b
  have y : fits (test m t i) k :=
    ExactResources.suppliesZero (fun _ g => transfer w l.code m i g (fitsEmpty _)) z
  exact (addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩

end F17.ChoiceUnions
