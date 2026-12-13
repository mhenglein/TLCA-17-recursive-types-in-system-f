# Checks of the constructor descent

13 December 2026 · [proof 671ccf1](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/671ccf10f5206c2f7da336fe0773d03eca634fe1) · [issue 23](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/23)

A clean `git clone --no-local` at this proof passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 53 exact axiom checks, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including the imports passed. The checkout remained clean. Each of `constructor_descent`, `constructor_chain`, `constructor_live`, `iterator_descent_control` and `head_control` uses exactly propext, Classical.choice and Quot.sound.

| File at 671ccf1 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `e1b320b05f781e050484a4bffa3f79e6086654eb4cc46ba07fb291276f5082e2` |
| [Axiom inventory](../formal/audit.json) | `419fb731d4368df97fd1bd9b4edab785bd57fe799bad76c6570dd9cffa6c0033` |

The public theorem of descent uses just the typing of R and the open equation. Typing of C is used to make all finite stages pass. The control at [the iterator](../formal/FrontierResearch/Height/Iterator.lean) realizes the same observation equation on every closed raw input. It has no decoder. The [head control](../formal/FrontierResearch/Height/Head.lean) uses the raw equality to project the last argument, then the earlier erasure and separation lemmas. No normalization theorem for System F is assumed.

Tectonic rendered the [paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/c0672d71049fa8ab254f2bed57ac21bb5d710e30/output/pdf/one-test.pdf) with 18 pages. I checked pages 1, 2, 17 and 18 visually. Poppler found 71 URL annotations. Each of 65 links into main matched a file. The new external link points to PDF page 40 of the [Cornell scan](../sources/mendler.md), printed page 26. The other five external or historical targets are unchanged from the [previous report](halving.md).
