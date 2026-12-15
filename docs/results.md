# Guide to the results

**Current answer.** Under the [source convention](../sources/word-transfer.md), the positive body Z excludes a general definition for all carriers. [Read the main paper](../output/pdf/word-transfer.pdf), its [formal statement](../proof/Printed.lean) and the [four-page guide](../output/pdf/current-results.pdf). [C155](../research/claims/C155.md) explains the older H, F, N and D tests. The earlier reader results below concern the separate strictly positive example P.

## The reader example

**The proposed test succeeds.** [The short article](../output/pdf/open-retractions.pdf) gives two closed witnesses, disproves three retraction conjectures and explains the missing recursive call. See [open cases](../research/claims/C046.md), [mutual retractions](../research/claims/C047.md), [reader recovery](../research/claims/C048.md) and [pairing](../research/claims/C049.md). Earlier exclusions below apply only to their stated classes.

**Later notes.** [One constructor supports open pairing and iteration](../notes/shared-iteration.md), while a [stronger split](../research/claims/C059.md) would give the full rule. See [all assumptions](../reviews/recursive-call.md) and the [verification record](../results/recursive-call.md).

[Read the working paper](../output/pdf/one-test.pdf) · [Closed components](../research/claims/C039.md) · [Child readers](../research/claims/C040.md) · [Open questions](../STATE.md#boundaries-and-remaining-questions) · [Verification](../README.md#check-the-earlier-formal-results)

[Theorem 40](../research/claims/C045.md) allows any finite set of selector arities, including zero. [Theorem 41](../research/claims/C044.md) rules out both case equations together at one fixed word carrier. The [proof inventory](../results/selectors.md) and [coverage limits](../results/direct.md) distinguish their formal status.

[Theorem 38](../research/claims/C043.md) combines the identity and two-input selector at both signs. [Theorem 39](../research/claims/C042.md) tests changed calls. Earlier additions include [negative choices](../research/claims/C038.md) and [the two-input selector alone](../research/claims/C041.md). The [edition comparison](../results/article.md) records how the article replaced the report.

This guide preserves examples from the longer README. The [claim index](../research/INDEX.md) gives the hypotheses, status, evidence and next questions.

**A partial negative result.** For the recursive type μX.∀B. B → X, any System F representation needs a positive universal quantifier inside an arrow argument whose result variable differs from the variable it binds. This excludes every prenex type, where all quantifiers come first. A [finite count of observations](../research/claims/C013.md) also excludes any combination of arrows and P below a single binder for the final answer variable. The [recursor type alone](../research/claims/C011.md) rules out every carrier that is true under even one assignment of propositions to its type variables. [Theorem 11](../research/claims/C017.md) covers every finite carrier under a restriction on type applications in the programs. [Theorem 13](../research/claims/C019.md) proves that following constructor inputs must terminate, without any restriction on the programs. [Theorem 14](../research/claims/C020.md) excludes the standard Mendler iterator carrier. The unrestricted problem remains open.

## What does the test ask?

A box holds a function. Give the function a type B and a value of that type and it returns another box. Can we pack a function and read it back unchanged, even when we know nothing about it?

Régnier and Urzyczyn propose this test. Write T for the finite System F type of a box and P(T) for ∀B. B → T. An implementation of the open Mendler computation gives two maps with no free term variables.

```text
C : P(T) → T          D : T → P(T)          D (C x) =βη x
```

The equation holds on a variable. It follows directly from [Mendler’s step](../sources/mendler.md) by using the predecessor and ignoring the recursive call. We never assume C (D y) = y.

[Spławski and Urzyczyn 1999](../sources/icfp99.md) rule out Fold and Unfold by β alone. Their translations between that system and Mendler’s recursor use βη. They state the βη obstruction as Conjecture 18. Here equality allows both term and type βη, and no extra equations.

## Which boxes can we exclude?

Start at T, follow each arrow to its result and enter each quantifier. This path is the spine. A quantifier is positive when its path enters an even number of arrow domains. Now follow the spine from that quantifier. If it binds the final variable, we can ignore it in the count. For example ∀B. B → B binds the result, while ∀B. B → A does not.

| Candidate T | Result | Reason |
| --- | --- | --- |
| ∀A. A → A | Excluded | The only quantifier is on the spine. |
| ∀A. (∀B. B → B) → A | Excluded | The inner quantifier is negative. |
| ((∀B. B → B) → A) → A | Excluded | The two-stage proof covers this nested callback. |
| ((∀B. B → A) → A) → A | Excluded | The four-input test uses the free parameter A. |
| ∀A. ((∀B. B → A) → A) → A | Excluded | The proof pairs a tag with its allowed relations. |
| ∀A. ((∀B. B → B) → A) → A | Excluded | The inner quantifier returns its own variable. |
| ∀A. ((P(P(A)) → A) → A) | Excluded | The word argument covers any finite number of calls. |
| ∀A. ((P(A → A) → A) → A) | Excluded | The finite count excludes the embedding despite [composition](../research/claims/C010.md). |
| ∀A. ((P((A → A) → A) → A) → A) | Excluded | The answer to a call can itself use a function. The count still applies. |
| ∀A. (∀X.(X → A) → P(X) → A) → A | Excluded | [This iterator](../research/claims/C020.md) has its own computation rule but no decoder. |
| ∀A. ((P(N → A) → A) → A), where N = ∀B. (B → B) → B → B | Excluded | The six-input test works for every closed N with all quantifiers first. |
| ∀A. ((P(N → (A → A) → A) → A) → A), with the same N | Open here | The second argument depends on A. |

The [proof of the bound](../formal/FrontierResearch/Returning/Bound.lean) lets C and D instantiate quantified types arbitrarily. It restricts only T. The argument compares how many different type arguments a failed test needs. [Read the proof](../notes/returning.md).

A [counterexample to the earlier counting argument](../research/claims/C004.md) explains why that argument fails in the third row. The [new count](../research/claims/C008.md) changes the permitted tests. A [second test](../research/claims/C005.md) uses the typing of the encoder to exclude that case. More generally, it excludes (K → A) → A when the free parameter A occurs only negatively in K or is absent.

The [four-input test](../research/claims/C006.md) handles the fourth row. Give each answer a bit and require the first two bits to have the same sum as the last two. A callback that respects this rule can observe at most one type tag in the test.

The [bound answer proof](../research/claims/C007.md) handles the fifth row. At a fixed A, testing ∀B. B → A only requires access to all possible term inputs at each tag. The sixth row instead follows from the new count.

The [word argument](../research/claims/C009.md) rules out ∀A. ((Pⁿ(A) → A) → A) for every finite n. A sequence of n calls cannot mention n + 1 different tags. The proof turns this count into a tag that the callback can omit. The [combined Lean theorem](../formal/FrontierResearch.lean) applies these exclusions to one open Mendler computation.

The [finite count](../notes/fibre.md) handles the eighth and ninth rows without restricting how often a callback runs. It counts the different results of a test at one type argument. An encoder with a decoder would force infinitely many such results. At the Church numeral type N in the tenth row there really are infinitely many distinct tests. The [six-input proof](../research/claims/C014.md) uses five input positions that can copy each other, plus a sixth that can vary. This lets the callback omit one of two trial tags. The last row combines an independent N with another argument that depends on A.

A second [necessary condition](../research/claims/C001.md) says that a representation would yield two maps on T whose composite is the identity in only one order. Ruling out that behavior for every T remains a conjecture.

## What must the two programs do?

In a type application such as `f[U]`, U is the type argument. [Theorem 9](../research/claims/C015.md) leaves T unrestricted. To satisfy the equation, at least one program must supply a compound type argument that does one of two things.

- It refers to a type variable introduced by a surrounding type abstraction in the program. For example, `ΛB. ... f[B → B] ...` does this.
- It has a quantifier whose bound variable occurs both positively and negatively. The fixed instance `∀B. B → B` does this.

The same condition holds for the [original constructor and recursor](../research/claims/C016.md). This matters because building D from the recursor introduces a new type application at P(T). The [direct test](../notes/algebra.md) uses only the equation with a fresh result type and a variable for the step.

[Theorem 11](../research/claims/C017.md) looks at the type of f as well. For example, if f has type ∀B. B → B, then f[A → A] works in the proof even when A is local. Some application must fail both the argument test and this more general test on the receiving quantifier.

Why not just add more tests? Let N be the Church numeral type. [Theorem 12](../research/claims/C018.md) shows that the single well-typed program `λn:N. n[P(N)]` forces the model to distinguish every count. The proof reads the two halves of each count. For example, 2 gives (1,1) and 3 gives (1,2). A finite count of observations at every type cannot handle that one application. This leaves the unrestricted maps open.

## What does the recursive call add?

Suppose that t stores p. Choose any type argument and any input, read the resulting value of p and repeat. Starting from a value that passes the carrier test in the [model](../notes/height.md), this must terminate, even if each stored value contains more information than required for a single constructor. Starting at the empty value and storing one more constant function each time gives a strictly increasing sequence. No upper bound passes the carrier type test.

The [iterator example](../formal/FrontierResearch/Height/Iterator.lean) passes this entire descent test. It still cannot recover an open input. The [Mendler iterator](../formal/FrontierResearch/MIterator/Example.lean) goes further. Its step receives the original p and the recursive function. The extra map X → T is missing. Theorem 14 rules out every pair of programs at this carrier. The [attempt to test both functions together](../notes/cast.md) remains inconclusive.

## What would suffice for the one test?

Suppose a type N has a zero, a successor and a case operation that returns the original predecessor to a branch. The rule must work even when the predecessor is an open variable. [Theorem 15](../research/claims/C021.md) uses just one result type for that operation. It stores a type and a value at the front of a sequence. The tail then goes to the original polymorphic function. If positions keep the same type N, this gives the requested pair for one carrier. [C046](../research/claims/C046.md) now meets this condition. The earlier argument also shows why the usual Church successor fails.

[Theorem 16](../research/claims/C022.md) rules out every choice of the three programs at the Church numeral type. The same proof covers N = ∀A.U when U is built from variables, arrows and P and ends at A. A case operation must preserve enough information to recover the predecessor on a variable. Testing only closed numerals would miss this condition.

[Theorem 17](../research/claims/C023.md) excludes every closed position type whose quantifiers all come first. It also covers some types with intervening arrows, such as ∀A.A→∀B.P(A)→B→A. The argument uses one marker per quantifier on the result spine. If a test misses a marker, we can drop it. If all markers occur, only finitely many different observations are needed.

[Theorem 18](../research/claims/C024.md) covers ∀A.(M→A)→A when M = ∀B.S(B) and S uses only B and arrows. Take M to be the Church numerals. A callback can read any numeral, so counting every possible observation fails. Instead, the proof compares just four observations for each step, then uses the case equation to recover the predecessor.

[Theorem 19](../research/claims/C025.md) connects these three exclusions to one open Mendler computation for G(X) = ∀A.A→(X→A)→A. A decoder must recover any variable of type G(N). At result type N it gives a predecessor p with p (s n) = n, while no s n can be zero. It also forces embeddings both ways between N and G(N). Whether mutual retractions always imply isomorphism is the separate [conjecture mentioned in Problem 21](https://tlca.di.unito.it/opltlca/problem21.pdf).

[Theorem 20](../research/claims/C026.md) proves that inverse maps preserve the number of universal binders on the result path. This [known consequence of isomorphism theory](../sources/isomorphism.md) rules out any isomorphism between T and P(T). A one-way embedding can decrease this count. Whether P(T) embeds into T remains open here.

[Theorem 21](../research/claims/C027.md) shows that even counting every binder in the target fails for a one-way embedding. One fixed inhabited type with five binders can store any finite number of independent type arguments. Different lengths use different programs. This rules out a [suggested route](../sources/packing.md) to a negative answer. It leaves the original question open.

[Theorem 22](../research/claims/C028.md) extends the fixed target to all finite layers of the Scott operator and other operations that respect identity and composition by βη. Each depth can have its own decoder. No decoder inverts this Scott constructor on an arbitrary input.

[Theorem 23](../research/claims/C029.md) separates raw recovery from typed recovery at the usual Mendler iterator. The constructor stores the original input. Reading it back with a well-typed program is impossible for a class that includes G and P. The encoding is fixed in this test.

[Theorem 24](../research/claims/C030.md) starts with any proposed implementation of the full recursion rule at G. Turning a number into the usual iterator and running it back gives two on input two. On two successors of a variable, the result must differ from the input. The rule does not require that round trip to work on a variable.

[Theorem 25](../research/claims/C031.md) applies to the full recursion rule for every body, including X itself. One of the programs must supply a compound type that can become the exact carrier by closed substitution. The binder receiving it must use its variable negatively inside one of its arguments. In the recursor, a literal copy of the carrier does not count. [Two examples](../output/pdf/one-test.pdf#page=39) show why the proof stops here.

[Theorem 26](../research/claims/C032.md) forces the recursor itself to supply a proper match for a class of carriers. It rules out every pair of programs at the usual iterator types for X and P(X). [Theorem 27](../output/pdf/one-test.pdf#page=41) adds a single argument and shows why the proof fails there. The same typed constructor can query every type in any finite list.

[Theorem 28](../research/claims/C033.md) rules out all pairs even at the mixed carrier of Theorem 27. One handler can give several different answers. [Theorem 29](../output/pdf/one-test.pdf#page=43) shows how a constructor can forward those answers if a single input B becomes a family P(B).

[Theorem 30](../research/claims/C034.md) rules out every pair at that new carrier and all finite repetitions of the extra input. One family at depth d can return at most 4ᵈ codes under the test. A single handler can give 4ᵈ⁺¹ answers by using one extra type argument. At depth one both program types have inhabitants even though the law fails. [Proof and worked example](../output/pdf/one-test.pdf#page=44).

[Theorem 31](../research/claims/C035.md) allows any finite list of arguments built from B by adding inputs of type B or fresh choices ∀Z.Z→⋯. A separate coordinate per answer limits the number of answers these functions can force the test to keep. Both program types are inhabited at the identity body for every list. The same counting step fails at (B→B)→B. [Example and limit](../output/pdf/one-test.pdf#page=48).

[Theorem 32](../research/claims/C036.md) permits any finite list of simple types over B. This includes (B→B)→B. It replaces a permanent deletion by a bound that grows with the stage. The exact [comparison](../output/pdf/one-test.pdf#page=51) works in both directions. The quantified input ∀Z.Z→B, covered separately by Theorem 31, can require unboundedly many coordinates in this model. This leaves a list containing both examples outside that proof.

[Theorem 33](../research/claims/C037.md) combines the preceding two families. At maximum depth d, the input list uses at most C·aᵈ coordinates while the handler can supply aᵈ⁺¹ answers. Here a is the alphabet size. The constant C can depend on the actual arguments. The [uniformity argument](../output/pdf/one-test.pdf#page=55) allows a different type choice in each copy. The [formal controls](../formal/FrontierResearch/Arrays/Control.lean) include the first mixed example and both earlier grammars.

[Theorem 34](../research/claims/C039.md) allows a program to build a representation by filling holes with closed types. It compares the supplied predicates at each hole. The main example is the identity type I at both signs. Two predicates agree on closed inputs by finite approximations. [Two projections](../formal/FrontierResearch/ProperSubtree/Selector.lean) show why arbitrary unions fail for the next selector type.

[Theorem 35](../research/claims/C040.md) tests a different route. A handler can call on a child and also read it as a word. Under three ways of supplying that child, the open successor equation or the two case equations together fail. [Changing the handler](../output/pdf/one-test.pdf#page=65) can work between different types. [E001](../experiments/records/E001.md) tests examples. The exact condition in this calculation is an ordinary derivation.

[Theorem 36](../research/claims/C038.md) extends Theorem 33 to arbitrary negative choices in its ordinary slots. The proof tests one failing position per copy. No extra exponent is needed. The [boundary](../formal/FrontierResearch/NegChoices/Boundary.lean) refutes unrestricted admission when a positive choice lies below two arrow domains.

[Theorem 37](../research/claims/C041.md) extends the exact predicate method of Theorem 34 to K=∀Z.Z→Z→Z. At a fixed unrestricted tag and two fixed inputs, every possible output is bottom or one of the inputs. An increasing sequence among those three choices reaches its union. This is enough for the [two-input proof](../notes/selector-unions.md) with safe negative binders and K as the only possible closed proper component.

[The word example](../notes/prefix.md) explains why recovering a variable matters. One typed encoder preserves all finite words in a particular test, yet Theorem 8 excludes every decoder at its carrier.
