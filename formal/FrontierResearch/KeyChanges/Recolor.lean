import FrontierResearch.KeyChanges.Route

/-! Fix the special dummy at 5. Its trace can be chosen
without the raw names of either key. -/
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

open TraceRelabeling (Ranked rebuild build ty tm children size map flat flatAdd flatOne
  flatNil image imageAdd imageOne imageNil)
open MarkerChanges (fold unfoldAt countL countT hit mass massSum massOne massZero
  countApp countGen dummy gate root)
open ChildChoices (copy rename)
variable {i : Nat}


theorem imageZero {A B : Type} {f : B → Nat} {g : A → B} (k : Bag A)
    (h : ∀ q, member q k → f (g q) = 0) : mass f (image g k) = 0 := by
  obtain ⟨l,rfl⟩ := listRep k
  have e : ∀ q ∈ l, f (g q) = 0 := fun q b => h q ⟨_,rfl,b⟩
  clear h
  induction l with
  | nil => rfl
  | cons q l j =>
    rw [← consB,imageAdd,imageOne,massSum,massOne,e q List.mem_cons_self,
      j (fun q c => e q (List.mem_cons_of_mem _ c))]

theorem rawZero {A : Type} {sz : A → Nat} (r : Ranked A sz)
    (f : A → Nat → Nat) (g : A → Nat → A)
    (a : ∀ q n, f (g q n) 0 = 0)
    (b : (∀ q n i, f (g q n) i = 0) ∨ (∀ q n, sz (g q n) = n))
    (n) : fold r f (rebuild r (fun q i => single (g q i)) n) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases r.smaller n with ⟨h,l⟩|⟨_,h⟩
    · rw [build,MarkerChanges.unfoldCode,ih _ h,Nat.add_zero]
      apply imageZero (g:=fun q => g q (rebuild r (fun q i => single (g q i)) (sz q)))
      intro q d
      rcases b with u|u
      · exact u _ _ _
      rw [u,ih _ (l _ d),a]
    rw [rebuild,dif_neg (by omega),fold,dif_neg (by omega)]

noncomputable def solid := TraceRelabeling.map id (fun _ => single 5)

theorem noColor (o : i ≠ 5) (x) : count i (solid.term x) = 0 := by
  have e (n) : countL i (TraceRelabeling.names (fun _ => single 5) n) = 0 :=
    rawZero ty (fun q _ => hit i q) (fun _ _ => 5) (by simp [hit,o])
      (.inl (by simp [hit,o])) n
  have d (n) : countT i (rebuild tm (children id (fun _ => single 5)) n) = 0 :=
    rawZero tm (fun q i' => countL i q.2.1 + i')
      (fun q n => (q.1,TraceRelabeling.names (fun _ => single 5) q.2.1,n))
      (fun _ _ => by rw [e,Nat.add_zero]) (.inr (fun _ _ => rfl)) n
  change countL i (TraceRelabeling.names (fun _ => single 5) x.2.1) +
    countT i (rebuild tm (children id (fun _ => single 5)) x.2.2) = 0
  rw [e,d]

theorem sameDummy : solid.term (dummy 5) = dummy 5 := by
  unfold dummy root gate require ask skip
  rw [solid.poly,flatNil,solid.arrow,imageOne,solid.poly,flatOne,solid.arrow,imageNil,
    solid.arrow,imageNil,solid.arrow,imageNil]
  have h : solid.term (leaf 0) = leaf 0 := TraceRelabeling.replaceLeaf _ _ _
  rw [h];rfl

end F17.KeyChanges
