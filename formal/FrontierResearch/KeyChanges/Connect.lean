import FrontierResearch.KeyChanges.Walk

/-! Identify the actual negative terminal and the paid
member by arbitrary term tariffs, without a depth bound. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test interp rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open ChargedTests (Menu freeRates market)
variable {M : Menu forest Int} {σ : Env Node Int}

open MarkerChanges (many out consFits tracked quiet totalBill)
variable {u' v' : Node} {start : Bag Node}

open MarkerChanges (aligned matched backToInput supplied sums channel)

open MarkerChanges (separate paidZero zeroBag supplies)
open ChargedTests (transfers other)
variable {z' : Node}


theorem paid (a : Embeds 0 s t e d) (b : Request s u u' x y)
    (i : trace forest e d u v) (h : Crossing s t e d u u' v (single z+k) (single z'+k)) :
    table forest e z' (single u') ∧ supply (table forest e) k 0 := by
  obtain ⟨i,j,f,g,l⟩ := (addSupply _ _ _ _).mp h.fund
  rw [oneSupply] at f
  rcases ExactResources.sumOne l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨f,g⟩
  have e := separate h.new (transfers a.code f free ((zeroSupply _ _).mpr rfl))
    (MarkerChanges.funded a.code g ((b.new _).mpr rfl))
  have p : fee (unit y) t z' = 0 := by
    rw [feeEq];exact (paidZero a.code f e.1).2 _ _
  have n : fee (unit y) t z = 0 := by
    rcases (consFits.mp h.prior).1 with q|⟨_,q⟩
    · exact q _
    rw [← q,feeEq,← ChargedTests.equalBill a (by assumption) b.old _ (standard forest s),
      ← feeEq,b.absent]
  obtain ⟨c,d⟩ := h.bills (names (unit y)) (standard _ _) (standard _ _)
  rw [← totalEq,← feeEq,total,weightSum,weightOne,n] at c
  rw [← totalEq,← feeEq,total,weightSum,weightOne,p] at d
  exact False.elim (movement b (d.symm.trans c))

structure Delivery (s t : Ty) (e d : Tm) (u u' x y v z z' : Node)
    (k : Bag Node) (w : Bag Nat) (r : List Bool) : Prop where
  earlier : Early t v z
  atKey : End x y w true blank t z z' r
  decode : table forest d u (single z + k)
  encode : table forest e z' (single u')
  auxiliary : supply (table forest e) k 0
  unused : fits (quiet t) k
  before : rigid forest t z
  after : rigid forest t z'
  conservation : ∀ (g : Rates forest) π ρ,
    amount g t ρ z = amount g s π u ∧ amount g t ρ z' = amount g s π u'

theorem deliver (a : Embeds 0 s t e d) (b : Request s u u' x y)
    (i : trace forest e d u v) :
    ∃ z z' k w r, Delivery s t e d u u' x y v z z' k w r := by
  obtain ⟨m,n,h⟩ := walk a b i
  obtain ⟨l,j,w,p,r,_,z,z',k,rfl,rfl,c,o⟩ := different h.edit h.different
  have eq (g) : fee g t z' - fee g t z = g x - g y := by
    obtain ⟨f,e⟩ := h.bills (names g) (standard _ _) (standard _ _)
    rw [← totalEq,← feeEq,total,weightSum,weightOne] at f e
    have := b.delta g
    omega
  obtain ⟨p₀,l₀,j₀⟩ := identified c b.key (s:=p) (fun g => (difference o g).symm.trans (eq g))
  subst p;subst l;subst j
  obtain ⟨f,g⟩ := paid a b i h
  have j := transfers a.code f free ((oneSupply _ _ _).mpr ((b.new 0).mpr rfl))
  have k := other a.code g free
  obtain ⟨w',l'⟩ := separate h.new j k
  have old := (separate h.old ((unchanged o _).mpr j) k).1
  have bills (r : Rates forest) (π ρ) :
      amount r t ρ z = amount r s π u ∧ amount r t ρ z' = amount r s π u' := by
    have e := h.bills r π ρ
    have l := supplies a.code g l' r ρ
    unfold totalBill at *
    rwa [weightSum,weightSum,weightOne,weightOne,l,Int.add_zero,Int.add_zero] at e
  have v' : Early t v z := by
    rcases (consFits.mp h.prior).1 with zero|⟨v',_⟩
    · have p := (bills (names (unit x)) (standard _ _) (standard _ _)).1
      rw [← feeEq,← feeEq,zero] at p
      exact False.elim (b.initial p.symm)
    exact v'
  exact ⟨_,_,_,_,_,v',o,h.decode,f,g,zeroBag a.code g l',old,w',bills⟩

end F17.KeyChanges
