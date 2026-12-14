import FrontierResearch.MarkerChanges.Members

/-! The first visible change occurs on the distinguished
token, even if earlier hidden changes visited auxiliaries. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

open ExactResources (weight weightOne weightZero weightSum)
open scoped ChargedTests
open ChargedTests (rigid price Rates Plan standard amount bill freeRates market test)
variable {s t : Ty} {e d : Tm} {u' v' : Node} {k l : Bag Node}

variable {start : Bag Node}

open ExactResources (fits fitsOne fitsEmpty fitsAt sumZero sumOne)
open ChargedTests (transfers other equalBill)
open ChildChoices (sumFits)

theorem weightBlank {a : A → Nat} {b : A → Int} (h : ∀ z, a z = 0 → b z = 0)
    {l} (g : mass a l = 0) : weight b l = 0 := by
  obtain ⟨u,rfl⟩ := listRep l
  induction u with
  | nil => rfl
  | cons x u ih =>
    rw [← consB,massSum,massOne] at g
    rw [← consB,weightSum,weightOne,h x (by omega),ih (by omega),Int.add_zero]

theorem noGrade (h : count i u = 0) (t) : grade i t u = 0 := by
  induction t generalizing u with
  | var => rfl
  | arr a b ih jh =>
    have z := countApp i (forest.tm.arg u) (forest.tm.result u)
    rw [forest.tm.eta,h] at z
    rw [gradeArrow,jh (by omega),score,weightBlank (a:=count i) (fun _ r => ih r) (by omega),Int.sub_zero]
  | all b ih =>
    have z := countGen i (forest.ty.arg u) (forest.ty.result u)
    rw [forest.ty.eta,h] at z
    have c : ∀ x, hit i x = 0 → (charge i).label x = 0 := by
      intro x v
      have : x ≠ i := by rintro rfl;simp [hit] at v
      simp [charge,this]
    rw [gradePoly,ih (by omega),weightBlank c (by omega),Int.sub_zero]

theorem trackStart (a : Embeds 0 s t e d) (b : Input i j s u u') (n : count j u = 0)
    (r : trace forest e d u v) (z : supply (table forest e) k 0)
    (q : table forest d u (single v+k)) :
    fits (tracked i j t v) (single v+k) := by
  have f := ChargedTests.forces a r b.old
  have w : strict t (single v+k) := fun x =>
    (samePrice a q ((addSupply _ _ _ _).mpr
      ⟨_,_,(oneSupply _ _ _).mpr r.1,z,addZero _⟩) free x).trans (b.old x)
  have o : grade j t v = grade j s u :=
    (equalBill a r b.old (charge j) (standard _ _) (standard _ _)).symm
  rw [consFits]
  refine ⟨⟨o.trans (noGrade n _),fun _ => .refl⟩,?_⟩
  have p := zeroBag a.code z (separate w ((f _).mpr rfl) (other a.code z free)).2
  apply (MarkedObservations.fitsMembers _ _).mpr
  intro x h
  have c := (MarkedObservations.fitsMembers _ _).mp p x h
  exact ⟨c.2 (charge j) (standard _ _),fun j' => False.elim (j' (c.2 (charge i) (standard _ _)))⟩

theorem paid (a : Embeds 0 s t e d) (b : Input i j s u u') (h : grade j t v = 0)
    (w : Visible i j true t v v') (q : out e u' (single v'+k))
    (o : strict t (single v'+k)) :
    table forest e v' (single u') ∧ supply (table forest e) k 0 := by
  obtain ⟨l,r,f,y,k'⟩ := (addSupply _ _ _ _).mp q
  rw [oneSupply] at f
  rcases sumOne k' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨f,y⟩
  have g := separate o (transfers a.code f free ((zeroSupply _ _).mpr rfl))
    (funded a.code y ((b.new _).mpr rfl))
  have m : grade j t v' = 0 := (paidZero a.code f g.1).2 (charge j) (standard _ _)
  have u := pays b.fresh w
  rw [h,m,show sign true = 1 from rfl] at u
  omega

structure Bridge (i j : Nat) (s t : Ty) (e d : Tm) (u u' v x y : Node) (k : Bag Node) :
    Prop where
  previous : Hidden i j t v x
  visible : Visible i j true t x y
  decode : table forest d u (single x + k)
  encode : table forest e y (single u')
  auxiliary : supply (table forest e) k 0
  unused : fits (quiet t) k
  before : rigid forest t x
  after : rigid forest t y
  conservation : ∀ (g : Rates forest) π ρ,
    amount g t ρ x = amount g s π u ∧ amount g t ρ y = amount g s π u'

theorem connect (a : Embeds 0 s t e d) (b : Input i j s u u') (n : count j u = 0)
    (r : trace forest e d u v) : ∃ x y k, Bridge i j s t e d u u' v x y k := by
  obtain ⟨l,k,m,z,q,w⟩ := startAt a b r
  have h := prior (trackStart a b n r z q) w.prior
  obtain ⟨x,y,o,c,rfl,rfl⟩ := w.visible
  have g := (consFits.mp h).1
  obtain ⟨f,p⟩ := paid a b g.1 c w.fund w.new
  have k := transfers a.code f free ((oneSupply _ _ _).mpr ((b.new 0).mpr rfl))
  have on := other a.code p free
  obtain ⟨h',h''⟩ := separate w.new k on
  have old := (separate w.old ((preserved c _ _).mpr k) on).1
  have s₀ (r : Rates forest) (π ρ) :
      amount r t ρ x = amount r s π u ∧ amount r t ρ y = amount r s π u' := by
    have z₀ := w.bills r π ρ
    have z₁ := supplies a.code p h'' r ρ
    unfold totalBill at *
    rwa [weightSum,weightSum,weightOne,weightOne,z₁,Int.add_zero,Int.add_zero] at z₀
  have d₀ : grade i t x = grade i s u := (s₀ (charge i) (standard _ _) (standard _ _)).1
  have d₁ : grade i s u = grade i s u' + 1 := pays (Ne.symm b.fresh) (reverseVisible b.location)
  have d₂ : grade i s u' = 0 := noGrade b.gone s
  exact ⟨x,y,o,g.2 (by omega),c,w.decode,f,p,zeroBag a.code p h'',old,h',s₀⟩

end F17.MarkerChanges
