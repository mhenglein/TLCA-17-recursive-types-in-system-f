import FrontierResearch.FilteredPairs.Admission
import FrontierResearch.LimitChoices.Iteration

namespace F17.Layered.IteratorH
open PairLaw

abbrev a := Ty.var 0
abbrev M := LimitChoices.Iteration.M
abbrev K := LimitChoices.Iteration.alg
abbrev H := PredicateChoices.F 0 a
abbrev S := PredicateChoices.step 0 a
def row (j : Nat) := 2*j
def special (j : Nat) : Column :=
  fun r => if r = row j then Cofinal.total else Tags.tiny

end F17.Layered.IteratorH
