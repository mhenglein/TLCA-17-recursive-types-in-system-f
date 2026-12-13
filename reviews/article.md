# Independent comparison of the article

13 December 2026 · [issue 51](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/51) · [A047](../research/approaches/A047.md)

The comparison covers the article against the [80-page edition](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/deff940ad87dfbfa9c63485da4499af9533a0584/paper/one-test.tex). Its mathematical additions have separate [negative choice](negchoices.md) and [selector](selector.md) reviews. The [reproduction record](../results/article.md) gives the page map and checks.

An independent Codex reader compared the proposed 74-page source (SHA-256 `dd01214dd5c13b472926587642776aff774ea57bbacdd67efe9dc3df30c4463b`) with deff940. They reported preservation of the mathematical text, section and theorem numbering, prior credit, bibliography and original links. They checked the A4 article settings, Latin Modern, margins, theorem and proof environments, and the correspondence to the root exports. They did not run the build. Their verdict was conditional on four corrections.

| Objection | Resolution |
| --- | --- |
| Extra periods after the questions in the two declaration guide entries | Removed both, in the entries for Sections 31 and 76. |
| The word “conversion” appeared alone at the start of p. 62 | Started the sentence introducing the equations as a separate paragraph. |
| The word “that” appeared alone at the start of p. 69 | Separated the motivation from the predicate definition and reflowed the latter. |

The integrator rebuilt and inspected all affected pages. A fresh directory with just the source reproduced the PDF byte for byte. A separate check counted 394 declaration references, 391 distinct by module and display text. All targets exist. The descriptive link “semantic counterexample” reaches [Boundary.counterexample](../formal/FrontierResearch/Tags/Boundary.lean). [Iso.paired](../formal/FrontierResearch/Axes/Order.lean) is declared as paired inside the Iso namespace. The paper refers to the logical results and metatheory separately.

The first mathematical reading led to clarifications of Sections 82 and 85, recorded in the two mathematical reviews. The final article has 75 pages. The changes moved the start of the Lean guide to page 71. The integrator repeated the full text and link comparison and inspected all nine changed or added pages.
