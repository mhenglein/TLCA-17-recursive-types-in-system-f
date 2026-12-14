import FrontierResearch.MarkerChanges.Count

/-! Both kinds of variable are linear in the multiset semantics.
No normalization hypothesis or type derivation is needed here. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

variable [Cost R] {H : Edit R} {x : Value A R}

open ExactResources (evaluate ap liftV push shift)
variable {w : Web} {P : Edit w.D} {L : Edit w.L}

theorem step {s : Slot A B} {y : Value B R} (u : Opens s D E)
    (v : finite D) (c : finite H) (h : Sums H) (a : Live E H y) (b : Live D H x) :
    Live E H (ap s y x) := by
  have q : ap s y x = seq (expose s y) (evaluate x).rel := by
    funext z r;apply propext
    constructor
    · rintro ⟨l,i,j,e,r,w⟩;exact ⟨(i,l),e,j,r,w⟩
    rintro ⟨⟨i,l⟩,e,j,r,w⟩;exact ⟨l,i,j,e,r,w⟩
  rw [q]
  obtain ⟨m,k⟩ := paired c (bags v)
  exact through k (outSlot u a) (pay h b)

structure Wire (w : Web) (P : Edit w.D) (L : Edit w.L) : Prop where
  tm : Opens w.tm P P
  ty : Opens w.ty L P
  term : finite P
  label : finite L

omit [Cost R] in
theorem none : Live D H (noneV A R) :=
  ⟨fun h => False.elim h,fun h => False.elim h⟩

theorem extend (ξ : Env A R) (c : ∀ i, Live D H (ξ i)) (h : Sums H) (i) :
    Live D (fork H (many D)) (push ξ i) := by
  cases i
  · exact introduce D h
  exact raise D (c _)

theorem rawTerm (k : Wire w P L) (e : Tm) (c : finite H) (h : Sums H)
    {ξ : Env w.L R} {ρ : Env w.D R} (a : ∀ i, Live L H (ξ i))
    (b : ∀ i, Live P H (ρ i)) : Live P H (val w e ξ ρ) := by
  induction e generalizing R with
  | var i => exact b i
  | app f x i j => exact step k.tm k.term c h (i c h a b) (j c h a b)
  | inst f t i =>
    have g : Live L H (tag t ξ) := by
      cases t with
      | var i => exact a i
      | _ => exact none
    exact step k.ty k.label c h (i c h a b) g
  | lam t e ih =>
    exact intoSlot k.tm (ih (paired c (bags k.term)) (forkSums h (sums P))
      (fun i => raise P (a i)) (extend ρ b h))
  | gen e ih =>
    exact intoSlot k.ty (ih (paired c (bags k.label)) (forkSums h (sums L))
      (extend ξ a h) (fun i => raise L (b i)))

theorem entry (k : Wire w P L) (e : Tm) :
    Live P (many P) (table w e) := by
  have r : Live P (many P) (raw w e) :=
    rawTerm k _ (bags k.term) (sums P) (fun _ => none) (fun _ => none)
  have f : Live P (many P) (ExactResources.coin w.D) := by
    constructor
    · rintro _ _ _ _ rfl b
      exact .inl ⟨_,one.mpr b,rfl⟩
    rintro _ _ _ _ rfl b
    obtain ⟨_,h,rfl⟩ := alone b
    exact .inl ⟨_,h,rfl⟩
  rw [← ExactResources.query]
  exact step k.tm k.term (bags k.term) (sums P) r f

end F17.MarkerChanges
