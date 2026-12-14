import FrontierResearch.RigidAnswer.Separation

/-! Every arrow-only field of a Mendler iterator, in any type context.
An open positive example checks both iterator computations and types. -/
namespace F17.RigidAnswer.Spikes
open Diagonal Polarity
open ProperSubtree (below)
open MIterator (carrier)

def simple : Ty → Prop
  | .var _ => True
  | .arr a c => simple a ∧ simple c
  | .all _ => False

def piece (b u : Ty) := (u.ok 0 → ignores b u) ∧ holes b u

theorem varPiece (b i) : piece b (.var i) := by
  simp [piece,holes,Ty.ok,ProperSubtree.below]

theorem arrowPiece {b u v} (l : piece b u) (r : piece b v) : piece b (.arr u v) := by
  refine ⟨fun h => r.1 h.2,?_⟩
  intro t m
  simp only [ProperSubtree.below,List.mem_cons,List.mem_append] at m
  rcases m with rfl|rfl|a|a
  · exact l.1
  · exact r.1
  · exact l.2 t a
  exact r.2 t a

theorem allHoles {b t} (u : piece b t) : holes b (.all t) := by
  intro a m
  rw [ProperSubtree.below,List.mem_cons] at m
  rcases m with rfl|z
  · exact u.1
  exact u.2 _ z

theorem field {b t} (p : Atom b) (q : simple t) (d) : piece b (fill (same b) t d) := by
  induction t with
  | var i =>
    rw [fill]
    split
    · exact varPiece _ _
    refine ⟨fun _ => ?_,fun _ m o => False.elim (noInner m p.rigid o)⟩
    obtain ⟨a,rfl⟩ := p.root
    exact .inl rfl
  | arr a c l r => exact arrowPiece (l q.1) (r q.2)
  | all => exact False.elim q

theorem simpleTest {t} (q : simple t) (z d) : testable z d t := by
  induction t generalizing z with
  | var => trivial
  | arr a c l r => exact .inr ⟨l q.1 _,r q.2 _⟩
  | all => exact False.elim q

theorem parts {b t} (p : Atom b) (q : simple t) : holes b (Polarity.label b (carrier t)) := by
  have y := arrowPiece (arrowPiece (varPiece b 0) (varPiece b 1))
    (arrowPiece (field p q 2) (varPiece b 1))
  apply allHoles
  apply arrowPiece _ (varPiece b 0)
  refine ⟨fun h => False.elim ?_,allHoles y⟩
  exact Nat.lt_irrefl 1 h.2.2

/-- The types of the proposed constructor input and of the step's
last argument are arbitrary. Only the field t used to form M matters. -/
theorem noFullIterator {k c r a f t} (q : simple t)
    (hc : Has k [] c (.arr a (carrier t)))
    (hr : Has k [] r (Interaction.recursion (carrier t) f)) :
    ¬ Algebra.Law (carrier t) c r := by
  apply noRule (t := MIterator.body t) rfl _ (fun _ p => parts p q) hc hr
  exact ⟨.inr ⟨.inl rfl,.inr ⟨.inr ⟨trivial,trivial⟩,
    .inr ⟨simpleTest q _ _,trivial⟩⟩⟩,trivial⟩

namespace Example
open Tm
abbrev M := carrier payload
def call := lam (M.liftAt 0) (app (inst (var 0) (.var 0)) (var 1))
def step := Ty.all (.arr (.arr (.var 0) (.var 1)) (.arr payload (.var 1)))
def wrap := lam (body M) (gen (lam step
  (app (app (inst (var 0) (M.liftAt 0)) call) (var 1))))
def run := gen (lam step call)

theorem types : Has 1 [] wrap (.arr (body M) M) ∧
    Has 1 [] run (ArbitraryCarrier.iterator M payload) :=
  ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl⟩

theorem iterate : ArbitraryCarrier.iterLaw M wrap run := by
  let k := Algebra.foldAt run
  let l := app k (app (Algebra.under wrap) (var 0))
  let r := app (app (inst (var 1) (M.liftAt 0)) k) (var 0)
  exact (FiniteSpecialisation.Check.norm 16 l).property.trans (FiniteSpecialisation.Check.norm 16 r).property.symm

theorem distinction :
    (¬ testable true 0 M) ∧ ArbitraryCarrier.iterLaw M wrap run ∧
    (∀ c r, Has 1 [] c (.arr (body M) M) → Has 1 [] r (recTy M) → ¬ Algebra.Law M c r) :=
  ⟨iteratorActive types.1 types.2 iterate,iterate,
    fun _ _ p v => noFullIterator (t := payload) ⟨⟨trivial,trivial⟩,trivial⟩ p v⟩

end Example
end F17.RigidAnswer.Spikes
