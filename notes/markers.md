# 17-AC | 13 December 2026 | Multiple markers

[Issue 29](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/29) · main base 51041ed2fc21135cd37cdb888dbcb9a9eaa8c1dc · depends on the [checked single-binder proof](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e3c6ee2941eed9bdfd6a100951d48855a9390ff4) in [issue 28](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/28) · one writer on `codex/tlca-17-markers`

## Question

Take the two open equations at E in [C021](../research/claims/C021.md) with the same closed position type on both sides. Can they hold if every quantifier in N lies on its result spine? Enter each universal body, follow each arrow to its result and stop at a variable. This permits vacuous binders and arbitrary order in arrow inputs. There is no restriction on instantiation.

## Route

Let k count spine binders. Test with k distinct private tags, the first k nonzero tags of [the token model](../formal/FrontierResearch/Tags/Witness.lean). The default tag admits every binary relation containing the bottom pair. Each private tag admits only the emptiness bit. Every well-typed term preserves the relation. For a second use, pair the greatest left tag with each private right tag. Test default against default. This lets us transfer nonemptiness from a call using only greatest values to a call using private tags at type binders. At each arrow the greatest value on each side must be a legal pair.

- Call a test complete if it uses all k markers. Its k type arguments are private, so assign all variables the bit relation. A finite count for just these observations is enough. Count all tests using only private choices, including repetitions, for the initial pigeonhole step.
- Intersect a value with a condition requiring each marker somewhere along the spine. At an arrow ignore the argument. At a quantifier record whether the tag contains the marker token. Application distributes over binary intersection because requests on a single argument can be combined. At a complete test the result is unchanged. An incomplete test returns bottom.
- Start at bottom. Apply s then mask the result, repeating indefinitely. Every masked stage should pass the full test against itself. Every pair of stages should pass in every world omitting a marker. Thus incomplete tests on their unmasked successors pass by typing. This requires that the arrow inputs remain legal with fewer tags.
- If two masked stages pass the complete tests, the corresponding unmasked successors pass all tests. Apply h as in [the earlier proof](../formal/FrontierResearch/Positions/Reflect.lean), selecting any complete finite observation at a private tag of O. This recovers the predecessor observation. Rule out a repeated row by descent to a nonempty successor compared with bottom.

## Falsification and boundaries

Check that permutations can differ, that the repeat argument covers every permutation at once, that missing markers use a smaller world containing the default, and that greatest-tag detection does not silently assume a private tag is greatest. A closed type has at least one spine quantifier. Check two binders used in different orders, a vacuous binder and arrows interleaved with binders. Additional P within argument bodies would need a new check that inputs remain legal in smaller worlds and that private inputs still have finitely many rows. Keep any conclusion within the verified grammar.

## Outcome

[The orbit proof](../formal/FrontierResearch/Markers/Bound.lean) includes positive P within the domain of each spine arrow. Count signs from the root of that domain. The [restriction lemma](../formal/FrontierResearch/Markers/Shape.lean) uses precisely this polarity. [The examples](../formal/FrontierResearch/Markers/Example.lean) include an interleaved binder with a positive P input and an unused binder. At two markers, 12 and 21 both pass, while 11 and 02 fail. The checked proof uses the common binary typing lemma generalized to a pair of possibly different tags. The earlier two-tag test is a specialization. Main ba675235f90904d0ba4c9383df0140943fa40142 incorporated before the change.

The proof has two essential qualifications. The finite test restricts only the spine, retaining the whole interpretation on each input. Nonemptiness at private tags uses typing of s applied to bottom, with greatest tags on the other side. It would fail as a general property of raw values. Neither condition yet handles an independently quantified Church input.
