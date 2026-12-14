import FrontierResearch.ChurchDepth.Projection

/-! Invert the last two applications of the constructor. Only the last return address remains free. -/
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

abbrev Ledger (W : Web) := ((Bag W.D × Bag W.D) × Bag W.L) × Bag W.D

def limited (W : Web) (V : Value W.D (Ledger W)) :=
  ∀ q r, V q r → ∃ a b k, q = ask W a b ∧ r = (bill W (Bag W.D × Bag W.D)).act k ∧
    event W (project W) a b k

def applied (W : Web) (V : Value W.D (Ledger W)) :=
  ap W.tm V (liftV W.D (liftV W.L (fresh W.D (Bag W.D))))

def resultOf (W : Web) (z out k) :=
  W.ty.code (labels W k) (W.tm.code (single (ask W z out) + demands W k) out)

variable {V : Value W.D (Ledger W)}

theorem openMap (v : limited W V) {q r} (h : applied W V q r) :
    ∃ a k, event W (project W) a q k ∧ r = (((0,single a),labels W k),demands W k) := by
  obtain ⟨l,i,j,b,c,rfl⟩ := h
  obtain ⟨a,z,k,e,rfl,w⟩ := v _ _ b
  have u := congrArg W.tm.arg e
  have t := congrArg W.tm.result e
  simp only [ask,Slot.left,Slot.right] at u t
  subst l z
  rw [oneSupply] at c
  have y : j = (((0,single a),0),0) := Prod.ext (Prod.ext c.1.1 c.1.2) c.2
  subst j
  exact ⟨a,k,w,Prod.ext (Prod.ext (zeroAdd _) (addZero _)) (addZero _)⟩

theorem inspect (v : limited W V) {p q}
    (h : ap W.tm (fresh W.D _) (applied W V) (W.tm.result (W.ty.result q))
      (((0,single p),W.ty.arg q),W.tm.arg (W.ty.result q))) :
    ∃ z k out, event W (project W) p z k ∧ q = resultOf W z out k := by
  obtain ⟨l,i,j,b,c,e⟩ := h
  let out := W.tm.result (W.ty.result q)
  change i = (0,single (W.tm.code l out)) at b
  subst i
  let g : Ledger W → Bag W.D := fun r => r.1.1.2
  have each : ∀ z r, applied W V z r → ∃ a, g r = single a := by
    intro z r w
    obtain ⟨a,_,_,rfl⟩ := openMap v w
    exact ⟨a,rfl⟩
  have u := congrArg g e
  change 0 + g j = single p at u
  rw [zeroAdd] at u
  obtain ⟨z,rfl,f⟩ := (oneUse (W := W) (g := g) rfl (fun _ _ => rfl) each c).2 p u
  obtain ⟨a,k,h,rfl⟩ := openMap v f
  have m : a = p := ExactResources.singleEq u
  subst a
  obtain ⟨y,r⟩ := Prod.mk.inj e
  obtain ⟨_,w⟩ := Prod.mk.inj y
  change 0 + labels W k = W.ty.arg q at w
  rw [zeroAdd] at w
  change single (ask W z out) + demands W k = W.tm.arg (W.ty.result q) at r
  refine ⟨z,k,out,h,?_⟩
  rw [resultOf,w,r]
  have o : W.tm.code (W.tm.arg (W.ty.result q)) out = W.ty.result q := W.tm.eta _
  rw [o,W.ty.eta]

end F17.ChurchDepth
