import FrontierResearch.ChurchDepth.Action
import FrontierResearch.ChurchDepth.Transfer
import FrontierResearch.FamilyPrices.Mirror

/-! The encoder stores one request of its own and the inherited requests. The decoder supplies both. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

theorem putAt {P : Pred W.D} {p z k} (h : event W (child W P) p z k) (out : W.D) :
    FamilyTraces.sends W enc p (pack W out z k) := by
  intro R _ ξ ρ
  rw [enc,val,ask,unroll,pack,endAt,val,unroll,val,unroll,val,val,val,val,val]
  let top := single (ask W z out)
  refine makes (p := z) (i := (0,top)) (j := (((0,single p),0),k)) rfl ?_
    (Prod.ext (zeroAdd _) rfl)
  refine makes (p := p) (i := (0,k)) (j := (((0,single p),0),0))
    ?_ ?_ (Prod.ext (zeroAdd _) (addZero _))
  · exact action _ _ _ _ (FamilyPrices.Fold.openChild W P _ _) _ _ _ h
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem put {P : Pred W.D} {p z k} (h : event W (child W P) p z k) :
    FamilyTraces.sends W enc p (pack W p z k) := putAt h p

def ready (W : Web) (q : W.D) :=
  ∀ l p, q = endAt W l p →
    FamilyTraces.sends W enc p q ∧
    ∀ (R : Type) [Cost R] (ξ : Env W.L R) (ρ : Env W.D R), supply (val W builder ξ ρ) l 0

theorem returnsReady (W : Web) {P : Pred W.D} (h : ∀ a, P a → ready W a)
    (ξ : Env W.L R) (ρ : Env W.D R) :
    returns W (child W P) (inverse W (child W P)) (val W builder ξ ρ) :=
  fun a b k v => ⟨v,(h a v.2 k b v.1).2 R ξ ρ⟩

theorem readsReady (W : Web) {P : Pred W.D} (h : ∀ a, P a → ready W a)
    (ξ : Env W.L R) (ρ : Env W.D R) :
    fires W (inverse W (child W P)) (free W R) (val W enc ξ ρ) :=
  fun a b k v => (h b v.2 k a v.1).1 R ξ ρ

theorem retEvent {P Q : Event W} {f : Value W.D R} (v : returns W P Q f) :
    returns W (event W P) (event W Q) f :=
  retB (retD (retC (retD (retH v))))

variable {P : Pred W.D} {p z : W.D} {k : Bag W.D}

theorem close (h : ∀ a, P a → ready W a) (v : event W (child W P) p z k) :
    ready W (pack W p z k) := by
  intro l x e
  have j := congrArg (fun a => W.tm.arg (W.ty.result a)) e
  have b := congrArg (fun a => W.tm.result (W.ty.result a)) e
  simp only [pack,endAt,Slot.right,Slot.left] at j b
  subst x l
  refine ⟨put v,?_⟩
  intro R _ ξ ρ
  obtain ⟨r,s⟩ := retEvent (returnsReady _ h ξ ρ) _ _ _ v
  have u := action (D church) church ξ ρ (readsReady _ h ξ ρ) _ _ _ r
  rw [addSupply]
  exact ⟨0,0,(oneSupply _ _ _).mpr u,s,addZero _⟩

theorem readBack {l} (h : ready W (endAt W l p)) :
    table W dec p (single (endAt W l p)) := by
  rw [table,raw,dec,val,unroll,val,val,val]
  exact ⟨l,(0,single (endAt W l p)),0,⟨0,_,0,rfl,rfl,addZero _⟩,
    (h l p rfl).2 _ _ _,addZero _⟩


theorem roundTrip {u v : Node} {j}
    (h : event forest (child forest (ready forest)) u v j) :
    ready forest (pack forest u v j) ∧ Link enc dec u (pack forest u v j) := by
  have a := close (fun _ => id) h
  exact ⟨a,put h _ _ _,readBack a⟩

end F17.ChurchDepth
