import FrontierResearch.LimitChoices.Move

/-! Either an auxiliary test implements the whole carrier or the
remaining checks on limit values do. The index can select different
test sets and different auxiliary predicates. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can ap absD closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)
open PredicateChoices (F subset)
open FiniteSpecialisation.Relative (a)

def relax (W : Policy) (n : Ty) (S : Ty → Prop) (K : Can) : Can :=
  ⟨fun x => view W S n x ∧ K.holds x,viewBase _ _ _,K.base⟩

variable {W : Policy} {n b : Ty} {c r : Tm} {m : Nat}

theorem reflect {S f K} (h : Moves W S f) (o : n.ok 0)
    (u : subset (J W n) K) (v : subset (relax W n S K) (J W n)) :
    reduces (J W n).holds K.holds := by
  have g := moveFin f n finId
  refine ⟨absD (move f n),closedAbs g (fun _ c => moveClosed _ _ c),?_⟩
  intro x cx
  rw [eval g cx]
  obtain ⟨e,p⟩ := moved h o cx
  exact ⟨fun t => u _ (moveClosed _ _ cx) (e.mpr t),
    fun k => e.mp (v _ (moveClosed _ _ cx) ⟨p,k⟩)⟩

theorem cost (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (S : Nat → Ty → Prop) (moves : ∀ i, ∃ f, Moves W (S i) f)
    (K : Nat → Can) (u : ∀ i, subset (J W n) (K i))
    (test : Nat → D → Prop) (extra : D → Prop)
    (localize : ∀ i p, Closed p → input W m (relax W n (S i) (K i)) p →
      test i (ap (raw n c) p))
    (detect : ∀ x, Closed x → approximable W n x → (∀ i, test i x) →
      ((J W n).holds x ↔ extra x)) :
    (∃ i, reduces (J W n).holds (K i).holds) ∨ reduces (J W n).holds extra := by
  by_cases h : ∃ i, subset (relax W n (S i) (K i)) (J W n)
  · obtain ⟨i,v⟩ := h
    obtain ⟨f,g⟩ := moves i
    exact Or.inl ⟨i,reflect g s.ok (u i) v⟩
  right
  apply residual s t law (fun i => relax W n (S i) (K i)) (fun i v => h ⟨i,v⟩)
  intro p cp v z
  exact detect _ (closedAp (closedRaw _ _) _) z (fun i => localize i p cp (v i))

theorem impossible {K : D → Prop} {d M}
    (s : Setting W n b c r m) (t : Has 0 [] r (Interaction.recursion n (F m a)))
    (law : Algebra.Law n c r) (a : PredicateChoices.exactLabels W d M)
    (k : reduces (J W n).holds K)
    (q : reduces (fun x => ¬ K x)
      (fun z => ∃ h, PredicateChoices.demand M m ⟨z,h⟩)) : False := by
  obtain ⟨f,cf,r⟩ := k
  obtain ⟨g,cg,v⟩ := q
  let body := fun x => PredicateChoices.encoded n c d m (ap g (ap f x))
  obtain ⟨cx,eq⟩ := MenuDiagonal.raw (F := body)
    (PredicateChoices.encodedFin _ _ _ _ (finAp (constFin g)
      (finAp (constFin f) (finAp finId finId)))) (fun _ => PredicateChoices.encodedGood _ _ _ _ _)
  let x := MenuDiagonal.loop body
  have p := PredicateChoices.transfer s.ok s.constructorTyped (Or.inl ⟨t,law⟩)
    s.narrow s.openAt a ⟨ap g (ap f x),closedAp cg _⟩
  have z : (J W n).holds x ↔ ¬ (J W n).holds x := by
    apply Iff.trans (iff_of_eq (congrArg (J W n).holds eq))
    apply Iff.trans p
    rw [r x cx]
    refine Iff.trans ?_ (v _ (closedAp cf _)).symm
    exact ⟨fun t => ⟨_,t⟩,fun ⟨_,t⟩ => t⟩
  exact (fun p => z.mp p p) (z.mpr (fun p => z.mp p p))

end F17.LimitChoices
