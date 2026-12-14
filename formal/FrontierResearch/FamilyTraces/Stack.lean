import FrontierResearch.FamilyTraces.Layer

/-! Only the distinguished coordinate needs a reserved final label or separate answers. The other terminal tokens are arbitrary. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open FiniteSpecialisation.Relative (T)
open BinderPrices (initial)
variable {t : Ty} {e d : Tm} {o : ι} {stop : (w o).L} {s : Row w}
  {f : ∀ i, (w i).D → (w i).D}

def stack (w : ι → Web) (f : ∀ i, (w i).D → (w i).D) (p : Terms w) :
    List (Row w) → Terms w
  | [] => p
  | r::l => fun i => f i (layer r (stack w f p l) i)

def legal (o : ι) (stop : (w o).L) (s r : Row w) :=
  r.k o ≠ stop ∧ r.u o ≠ stop ∧ (r.k = s.k → r = s)

def base (o : ι) (stop : (w o).L) (s : Row w) := menu o stop s.k s.x s.y
def changed (o : ι) (stop : (w o).L) (s : Row w) :=
  extra (base o stop s) (pin w s.k) (fun z => z = s.x)

theorem terminal (s : Row w) {p : Terms w} {z} (ok : t.ok 0)
    (h : p o = initial (w o) stop z t) (σ) : test (base o stop s) t σ p := by
  induction t generalizing p with
  | var j => exact False.elim (Nat.not_lt_zero j ok)
  | arr a b _ g =>
    intro _
    apply g ok.2
    rw [h,initial,TraceRelabeling.skip,Slot.right]
  | all b =>
    intro K P u r
    have a := r o
    rw [h,initial,TraceRelabeling.require,Slot.left,fitsOne] at a
    exact False.elim (u.1 a)

theorem changeLevel (o : ι) (stop : (w o).L) (h : Embeds 0 (T t) t e d)
    (v : ∀ i p, trace (w i) e d p (f i p)) (p : Terms w) (σ) (l : List (Row w))
    (g : ∀ r ∈ l, legal o stop s r) (a : test (base o stop s) t σ p)
    (xy : s.x o ≠ s.y o) :
    test (base o stop s) t σ (stack w f p l) ∧
      (s ∈ l → ¬ test (changed o stop s) t σ (stack w f p l)) := by
  letI : Nonempty ι := ⟨o⟩
  have none : ¬ avoids w o stop o stop := fun k => k rfl rfl
  have b : (base o stop s).permits (avoids w o stop) (fun _ => False) :=
    ⟨none,.inr (.inr rfl)⟩
  induction l with
  | nil => exact ⟨a,by simp⟩
  | cons r l ih =>
    obtain ⟨k,u,key⟩ := g r List.mem_cons_self
    obtain ⟨y,n⟩ := ih fun c i => g c (List.mem_cons_of_mem _ i)
    have trans (m : Menu w) : test m t σ (stack w f p (r::l)) ↔
        test m (T t) σ (layer r (stack w f p l)) :=
      (compare h.code h.decode (p := layer r (stack w f p l)) (w := w)
        (fun i => v i _) m σ).symm
    rw [trans,trans]
    constructor
    · apply passes _ _ _ _ _ y ⟨_,_,b,safe u⟩
      intro K P e kr
      rcases exactPin o stop s.k s.x s.y e r.k kr with ⟨j,c⟩|rfl
      · rw [key j]
        exact c
      exact id
    intro i
    rcases List.mem_cons.mp i with rfl|i
    · intro c
      apply xy
      have w' := (unfoldLayer _ _ _ _ _).mp c (pin w s.k) (fun z => z = s.x)
        (.inr ⟨rfl,rfl⟩) (fun _ => rfl) (fun _ _ _ _ _ => rfl)
      exact (congrFun w' o).symm
    exact fails _ _ _ _ _ ⟨_,fun _ => False,.inl b,safe k,id⟩ (n i)

end F17.FamilyTraces
