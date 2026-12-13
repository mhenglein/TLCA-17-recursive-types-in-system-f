import FrontierResearch.Arrays.Comparison

/-! A common sequence of finite alphabets. Each policy includes
the total predicate at every permitted sequence of letters. -/
namespace F17.Arrays

def over (k : Lists) (t : Letters) := ∀ m, t m ∈ k m

structure Alphabet (W : Policy) (k : Lists) : Prop where
  valid : ∀ t, over k t → validTag t
  total : ∀ t, over k t → W t top
  only : ∀ t q, W t q → over k t
  length : ∀ m, (k m).length = size m

end F17.Arrays
