import FrontierResearch.FiniteSpecialisation.Count
import FrontierResearch.FiniteSpecialisation.Separation
import FrontierResearch.BooleanPairing.Empty
import FrontierResearch.PolymorphicMatching.Paths
import FrontierResearch.Axes.Programs

/-! The two instances in issue 62. They pass the local tests on variables
and fail the full recursion test even if the constructor is replaced. -/
namespace F17.FiniteSpecialisation
open Tm

theorem readerSplit (p : Bool) : Embeds 0 (R p (T p)) (T p) (C p) (D p) := by
  refine ⟨?_, ?_, (typed p).1, (typed p).2, recovery p⟩ <;>
    cases p <;> exact Check.ok rfl

theorem mutualReader : Axes.Mutual 0 (P (T true)) (T true) ∧
    ¬ Axes.Isomorphic 0 (P (T true)) (T true) := by
  have h : Embeds 0 (P (T true)) (T true) (C true) (D true) := readerSplit true
  refine ⟨⟨⟨_,_,h⟩,⟨_,_,reverseEmbedding h.target⟩⟩, ?_⟩
  rintro ⟨_, _, u, e⟩
  exact Axes.noIso u e

/-- The original reader packages have a seed even at an empty telescope. -/
def seed (p : Bool) :=
  gen (lam (H p a) (app (var 0) (pack p a (app (var 3) (var 1)))))

theorem inhabited (p : Bool) : Has 0 [] (seed p) (T p) := by
  cases p <;> exact Check.sound rfl

def node := BooleanPairing.pack (T false) (C false)
def left := BooleanPairing.proj (T false) (D false) 1
def right := BooleanPairing.proj (T false) (D false) 0

theorem pairing : BooleanPairing.Pair 0 (T false) node left right :=
  BooleanPairing.toPair (t := T false) (c := C false) (d := D false) (readerSplit false)

theorem pathPair : Paths.Pair 0 (T false) node left right :=
  ⟨pairing.pair, by rintro (_|_); exact pairing.left; exact pairing.right,
    by rintro (_|_); exact pairing.fst; exact pairing.snd⟩

theorem atDepth (k) (f g : Paths.Word k → Bool) :
    Has 0 [T false, T false] (Paths.raw (T false) node k f) (T false) ∧
    (Conv (Paths.raw (T false) node k f) (Paths.raw (T false) node k g) ↔ f = g) :=
  ⟨Paths.typed pathPair pairing.ok k f,
    Paths.separate pathPair k f g, by rintro rfl; exact .refl⟩

theorem retainsFunction : ¬ Conv (app (C false) BooleanPairing.flat)
    (app (C false) (BooleanPairing.fork (T false))) :=
  BooleanPairing.noSampling (t := T false) (d := D false) (readerSplit false)

end F17.FiniteSpecialisation
