import FrontierResearch.MarkerChanges.Bag

/-! A change may land in any one of the supplied copies.
Repeated tokens do not require simultaneous replacements. -/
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

theorem manyRight {a b c : Bag A} (r : many D p a b) : many D p (c+a) (c+b) :=
  (sums _).plus.mpr (.inr ⟨_,r,rfl⟩)

theorem supplied (h : Sums H) (i : Live D H x) : Live (many D) H (supply x) := by
  constructor
  · rintro p _ r _ u ⟨a,b,l,v,rfl,rfl⟩
    obtain ⟨s,t,e,k,rfl⟩ := (addSupply _ _ _ _).mp u
    rcases i.left ((oneSupply _ _ _).mp e) v with ⟨w,c,d⟩|⟨w,c,d⟩
    · exact .inl ⟨w+t,h.plus.mpr (.inl ⟨_,c,rfl⟩),
        (addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr d,k,rfl⟩⟩
    exact .inr ⟨_,⟨_,_,_,c,rfl,rfl⟩,
      (addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr d,k,rfl⟩⟩
  intro p r k u b e
  unfold rev at *
  obtain ⟨l,rfl⟩ := listRep k
  induction l generalizing r u with
  | nil =>
    cases (zeroSupply x r).mp b
    exact False.elim (h.zero e)
  | cons a l ih =>
    simp only [← consB,addSupply,oneSupply] at b
    obtain ⟨s,t,b,c,rfl⟩ := b
    rcases h.plus.mp e with ⟨w,k,rfl⟩|⟨w,k,rfl⟩
    · rcases i.right b k with ⟨a',v,d⟩|⟨s',v,d⟩
      · exact .inl ⟨_,⟨_,_,_,v,rfl,rfl⟩,
          (addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr d,c,rfl⟩⟩
      exact .inr ⟨s'+t,h.plus.mpr (.inl ⟨_,v,rfl⟩),
        (addSupply x (single a) (bag l) _).mpr ⟨_,_,(oneSupply _ _ _).mpr d,c,rfl⟩⟩
    rcases ih k c with ⟨l',v,d⟩|⟨s',v,d⟩
    · exact .inl ⟨_,manyRight (c:=single a) v,
        (addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr b,d,rfl⟩⟩
    exact .inr ⟨s+s',h.plus.mpr (.inr ⟨_,v,rfl⟩),
      (addSupply x (single a) (bag l) _).mpr ⟨_,_,(oneSupply _ _ _).mpr b,d,rfl⟩⟩

open ExactResources (evaluate)

theorem pay (h : Sums H) (i : Live D H x) :
    Live (fork H (many D)) H (evaluate x).rel := by
  have g := supplied h i
  constructor
  · rintro p ⟨s,l⟩ _ ⟨u,k⟩ ⟨t,c,rfl⟩ e
    change (H p s u ∧ l = k ∨ s = u ∧ many D p l k) at e
    rcases e with ⟨a,rfl⟩|⟨rfl,a⟩
    · exact .inl ⟨u+t,h.plus.mpr (.inl ⟨_,a,rfl⟩),t,c,rfl⟩
    rcases g.left c a with ⟨v,b,q⟩|⟨v,b,q⟩
    · exact .inl ⟨s+v,h.plus.mpr (.inr ⟨_,b,rfl⟩),v,q,rfl⟩
    exact .inr ⟨(s,v),.inr ⟨rfl,b⟩,t,q,rfl⟩
  rintro p _ ⟨s,l⟩ w ⟨t,c,rfl⟩ e
  change H p (s+t) w at e
  rcases h.plus.mp e with ⟨u,k,rfl⟩|⟨u,k,rfl⟩
  · exact .inl ⟨(u,l),.inl ⟨k,rfl⟩,t,c,rfl⟩
  rcases g.right c k with ⟨v,b,q⟩|⟨v,b,q⟩
  · exact .inl ⟨(s,v),.inr ⟨rfl,b⟩,u,q,rfl⟩
  exact .inr ⟨s+v,h.plus.mpr (.inr ⟨_,b,rfl⟩),v,q,rfl⟩

end F17.MarkerChanges
