import FrontierResearch.TraceRelabeling.Link

/-! Transport whole trace witnesses, including all auxiliary
requests and their supplies at zero input cost. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}

theorem term (m : Link w v) (t : Tm) (f : Hom R S)
    {ξ η ρ σ} (k : ∀ i, Offers m.label f (ξ i) (η i))
    (s : ∀ i, Sends m.term f (ρ i) (σ i)) :
    Sends m.term f (val w t ξ ρ) (val v t η σ) := by
  induction t generalizing R S ξ η ρ σ with
  | var i => exact s i
  | app t u g h =>
    rw [val,val]
    exact applied (g := fun q => single (m.term q)) m.arrow (g f k s) (singleOffers (h f k s))
  | inst t a g =>
    rw [val,val]
    apply applied m.poly (g f k s)
    cases a with
    | var i => exact k i
    | _ => exact fun _ _ d => False.elim d
  | lam a t g =>
    rw [val,val]
    apply bound (g := fun q => single (m.term q)) m.arrow
    apply g
    · exact fun i => lifted (k i) _
    rintro (_|i)
    · rintro q _ rfl
      exact Prod.ext f.empty (flatOne _ _)
    exact under (s i) _
  | gen t g =>
    rw [val,val]
    apply bound m.poly
    apply g
    · rintro (_|i)
      · exact introduced m.label f
      exact lifted (k i) _
    exact fun i => under (s i) _

def induced (m : Link w v) : Hom (Bag w.D) (Bag v.D) := many (fun q => single (m.term q))

theorem entries (m : Link w v) (t) : Sends m.term (induced m) (table w t) (table v t) := by
  intro q r h
  have a := term m t (induced m) (ξ := empty _ _) (η := empty _ _) (ρ := empty _ _)
    (σ := empty _ _) (fun _ _ _ e => False.elim e) (fun _ _ _ e => False.elim e) _ _ h
  rw [m.arrow,(induced m).empty] at a
  exact a

theorem maps (m : Link w v) {e d p q} (h : trace w e d p q) :
    trace v e d (m.term p) (m.term q) := by
  obtain ⟨a,l,b,c⟩ := h
  have f := entries m e _ _ a
  have g := entries m d _ _ b
  have u := suppliesOne (entries m e) c
  change table v e (m.term q) (image m.term (single p)) at f
  change table v d (m.term p) (image m.term (single q+l)) at g
  rw [imageOne] at f
  rw [imageAdd,imageOne] at g
  rw [(induced m).empty] at u
  exact ⟨f,_,g,u⟩

theorem separates {s t e d} (a : Embeds 0 s t e d) {p q}
    (h : trace w e d p q) (m n : Link w v) (k : m.term q = n.term q) :
    m.term p = n.term p := by
  have c := (maps m h).1
  rw [k] at c
  exact ExactResources.singleEq ((ExactResources.costOnly a (maps n h) _).mp c)

end F17.TraceRelabeling
