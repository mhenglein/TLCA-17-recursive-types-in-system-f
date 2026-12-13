# Fixed carrier with a changed handler

13 December 2026 · [issue 50](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/50) · [statement and argument](../../notes/child-transform.md) · [prior result C040](../../research/claims/C040.md)

**Ordinary proof, pending integration review.** At N(W) with a word reader, even a handler transformation using n,b,l,x cannot give both open case equations in the displayed family. A direct call through l fails the successor equation alone. The builder may change the hidden type. More generally the supplied call on fresh arguments must have the handler as its head. With an arbitrary builder, resolving that remaining case is equivalent to the question about all successors at N. This extension is also an ordinary proof. It does not decide TLCA 17.

The proof tracks a single call while the outer handler is being computed. It then transfers two uses of that same handler to a case operation at W. Both steps are on paper. The Lean endpoint allows the remaining free variable of type P(O). Internal readers challenged the treatment of copied calls and the freshness of the word test in earlier drafts. The current argument records definitions at each call and uses a fresh type for each comparison. These steps still merit review.

## Program checks

Run from the repository root. The [runner](../../experiments/child-transform/check.py) uses [E001](../../experiments/positive_encoding/check.py) for type checking before and after normalization and for named βη reduction. A separate [closure evaluator](../../experiments/child-transform/untyped.py) retains type codes and compares nameless forms after η contraction. It shares the input terms and expected answers, with its own evaluator and equality check. There is no random input or seed.

```sh
python3.12 experiments/child-transform/check.py
```

Python 3.12.5 and 3.13.14 gave byte-identical output. Both comparisons agreed on all 84 fixtures, with 61 equal pairs and 23 distinct pairs. The final JSON line was

```json
{"status": "PASS", "summary": "84 typed checks matched expected outcomes", "checks": 84, "contractions": 1528, "limit": 20000, "untyped_visits": 47087, "untyped_limit": 100000}
```

| Control | Open zero | Open successor |
| --- | --- | --- |
| Child bit and original word at a larger type, direct or repacked | Equal | Equal |
| Two prefix letters at W, direct or repacked | Equal | Distinct |
| Read the word at the result type | Equal | Distinct |
| Reader using all four inputs | Equal | Distinct |
| Builder returning the call, identity successor | Distinct | Equal |
| Follow a call returning b, changing the base, using n or running x at A→A | Equal | Distinct |

The two-letter attempt passes on three closed children. An open word in a leaf already distinguishes the results. The full recursion attempt at G takes both maps. Its computation differs on a variable and separately on each injection, including a successor with a variable child. The representation of a variable v:N→N returns v by βη. These are individual conversion checks. They do not prove the uniform exclusion.

In separate in-memory copies, setting either evaluator limit to zero gave `UNKNOWN`. Requiring 85 checks gave `FAIL`. Changing the expected bypass zero answer to equality gave `FAIL`. A timeout or an exhausted bound is inconclusive.

## Lean checks

Use Lean 4.33.1 with one worker and a separate checkout for the build. The root audit does not import these files. Run the scoped checks separately.

```sh
export LEAN_NUM_THREADS=1
./formal/check.sh
cd formal
lake build FrontierResearch.ChildTransform.Head
lake env leanchecker --fresh FrontierResearch.ChildTransform.Head
{
  echo 'import FrontierResearch.ChildTransform.Head'
  awk '/^theorem / {print "#check F17.ChildTransform."$2; print "#print axioms F17.ChildTransform."$2}' FrontierResearch/ChildTransform/*.lean
} | lake env lean --stdin
```

| File | Verified scope |
| --- | --- |
| [Direct](../../formal/FrontierResearch/ChildTransform/Direct.lean) | Typing of the family given the stated closed parameter typings. A concrete program satisfies the open zero law alone. |
| [Head](../../formal/FrontierResearch/ChildTransform/Head.lean) | At N, both equations exclude any body convertible to an application headed by the child. The successor equation alone excludes a body convertible to the base. |
| [Point](../../formal/FrontierResearch/ChildTransform/Point.lean) | Reflection implies preservation of bottom at the specified types. At a closed carrier in the C022 grammar, including W, no case operation returning that same type exists, even with extra term variables. |

I read the theorem signatures and definitions, including both conversions in `Cases`, the hidden argument order in `supply` and the hypotheses of `strictOfReflects`. Exact axiom sets for all 17 theorems in `F17.ChildTransform` follow.

| Theorems | Axioms |
| --- | --- |
| `mono` | None |
| `firstAlone` | `propext` |
| `ChildHead.empty` | `propext`, `Quot.sound` |
| `supplyTyped`, `directTyped`, `viaTyped`, `bodyAt`, `notChild`, `notBase`, `atBottom`, `strictOfReflects`, `raised`, `lower`, `higher`, `casesReflect`, `noCases`, `noWordCases` | `propext`, `Classical.choice`, `Quot.sound` |

The existing audit passed for 190 shared declarations and replayed the root. The three new files built together and passed a separate fresh replay of the head module and its imports. None of these declarations assumes a result from the Python checks.

## Reproduction and integration

The branch started at `5782edf3641cb46838b91ddbb5c8b2648a416f23` and advanced to verified main `deff940ad87dfbfa9c63485da4499af9533a0584` after #47 landed. [First proof and Lean files](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/b84445f2ad71675ed6d41da62ff8c335516b00fc) · [Complete argument and 84 checks](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/4af19799f9bb6a89c2a72639fba91937cb790c2f).

From clean commits on macOS 15.7.9 arm64, with a new output directory each time, I ran

```sh
python3.12 scripts/reproduce.py --output /tmp/child-transform-receipt
```

Both fresh clones passed the 35 infrastructure tests and the 43 registered E001 checks. The receipt has `formal: NOT_RUN`. The separate commands above cover Lean and the new runner. I repeated the scoped build, fresh kernel replay and axiom checks in a clean archive of the first commit using Lake 5.0.0-src+819816b. The complete argument commit has the identical Git tree for `formal/` (`cb17658619e3131d00bf0bee6980b8f95a6a6aca`). I ran the 84 checks again from its archived sources and compared all 67 earlier outcomes with the first commit. They were unchanged.

SHA-256 values at the complete argument commit follow. I compared the source files with the fresh clone's receipt.

| Input or output | SHA-256 |
| --- | --- |
| [experiments/child-transform/check.py](../../experiments/child-transform/check.py) | `557e19eeaaa06eb43250bcd19bf657b39e6755c85739b46cf2d5882ca2b4997a` |
| [experiments/child-transform/untyped.py](../../experiments/child-transform/untyped.py) | `27481992ab6c9b48724932b241f8f44fec998a84b1bfed1d9a558299272e792e` |
| [experiments/positive_encoding/check.py](../../experiments/positive_encoding/check.py) | `75ede02a4444ce93666e8e1f474ec50776f5f148cecd076f232c8ded5372ae79` |
| [formal/FrontierResearch/ChildTransform/Direct.lean](../../formal/FrontierResearch/ChildTransform/Direct.lean) | `bcaa95b09a1985af6059296293f02c56c7208e6b9efe88ce7d1f97585a518283` |
| [formal/FrontierResearch/ChildTransform/Head.lean](../../formal/FrontierResearch/ChildTransform/Head.lean) | `529a892419e67be11f630aed26c2971909fde09bcb54c085d78ec020834b0c09` |
| [formal/FrontierResearch/ChildTransform/Point.lean](../../formal/FrontierResearch/ChildTransform/Point.lean) | `6551296c74d06a948e36ed0663c434bc7ebb5c70666ba1daf0673e73dbc68cd4` |
| [notes/child-transform.md](../../notes/child-transform.md) | `b2bbb0222fefddc8a28534f009b0d1ca8b8784598aa9287fe86f2b2da90c1145` |
| Standard output of the 84 checks | `9e4088eba8a7162e018a18ce876a504977749f6d4959623980b9f85738ff2fb4` |

**Pending for the integrator.** Review the ordinary proof, particularly the two decodings in step 4 and the transfer to a fixed open word. Assign shared records and an experiment ID if accepted. The new runner accepts the existing manifest format with command `["{python}", "experiments/child-transform/check.py"]`, mode `acceptance` and a proposed 60-second timeout. No shared import, audit, record, manifest or paper changed on this branch.
