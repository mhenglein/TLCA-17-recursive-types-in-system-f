import FrontierResearch.NestedChoices.Church

/-! On a restricted result path every admitted choice has
a representative on each side. No fold shape is needed. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

open PairedTraces (Down)

theorem chainDown {x y z} (a : Down x y) (b : Down y z) : Down x z := by
  induction b with
  | start => exact a
  | term _ h => exact h.term
  | type _ h => exact h.type

theorem belowPath {x y} (r : restricted x) (a : Down x y) : restricted y :=
  fun _ b => r _ (chainDown a b)

theorem sameOption {p q z L R} (k : zeroOnly z) (u : (policy p).permits L R)
    (d : fits L (forest.ty.arg z)) :
    ∃ M, (policy q).permits M R ∧ fits M (forest.ty.arg z) := by
  by_cases h : forest.ty.arg z = 0
  · exact ⟨_,(policy q).all _ u.1,by rw [h];exact fitsEmpty _⟩
  obtain ⟨x,v⟩ := hasItem h
  have j := coversLabel x u ((fitsMembers _ _).mp d _ v)
  rw [k _ v] at j
  exact ⟨_,choose (i := 0) u.1 j,(fitsMembers _ _).mpr k⟩

inductive Path : Nat → Ty → Prop where
  | block {n : Nat} {t : Ty} : Block n true t → Path n t
  | arr {n : Nat} {s t : Ty} : Block n false s → Path n t → Path n (.arr s t)
  | poly {n : Nat} {t : Ty} : Path (n+1) t → Path n (.all t)

def carries (n : Nat) (t : Ty) (σ : Assignment forest) :=
  limited (fun p q => ∀ τ, Prefix σ n τ → ∀ z, restricted z → ∀ i,
    interp (policy p) t τ i z → interp (policy (combine p q)) t τ i z)

theorem onPath (h : Path n t) (σ) : carries n t σ := by
  induction h with
  | block h =>
    obtain ⟨c,k⟩ := sound h σ
    exact ⟨c,fun p q e τ m z _ i => k p q e τ m i (below _) z⟩
  | arr h _ ih =>
    obtain ⟨c,k⟩ := both (sound h σ) ih
    refine ⟨c,fun p q e τ m z r i a j b v => ?_⟩
    obtain ⟨x,y⟩ := k p q e
    exact y τ m _ (belowPath r (.term .start)) j
      (a j b (included (x τ m j (below j)) v))
  | poly _ ih =>
    obtain ⟨c,k⟩ := ih
    refine ⟨c,fun p q e τ m z r i a L P b v => ?_⟩
    obtain ⟨M,o,w⟩ := sameOption (q := p) (r z .start) b v
    exact k p q e _ (.more P m) _ (belowPath r (.type .start)) i (a M P o w)

theorem noPath {e r} (s : Embeds 0 (F t) t e r) : ¬ Path 0 t := by
  obtain ⟨z,h,v⟩ := forced s
  intro b
  obtain ⟨c,k⟩ := onPath b (init forest)
  exact noRecord naturals c fun p q x _ u =>
    (v _).mp (k p q u _ .nil z h none ((v _).mpr x))

end F17.NestedChoices
