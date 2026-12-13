# Checks for the Church numeral instance

13 December 2026 · [proof 5057a82](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/5057a82639a90de82ea186bff37e511e1c7cde87) · [previous evidence](rectangles.md)

A clean `git clone --no-local` at the proof commit passed `LEAN_NUM_THREADS=2 ./formal/check.sh` using Lean 4.33.1. The 48 exact axiom checks, project kernel replay and `lake env leanchecker --fresh FrontierResearch` including imports passed. The checkout remained clean. The four new declarations `halving_controls`, `halving_exact`, `halving_infinite` and `halving_fails` each use exactly propext, Classical.choice and Quot.sound.

| File at 5057a82 | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `42050a5331c567c397fcc94569a6b1d5a6cd6ed632b94e7cfe9f525ce72755b6` |
| [Axiom list](../formal/audit.json) | `b8d9824319428e9c8b31abf2c1f52af0cc4a5d77ce96739b0ce33c08f88b2cef` |

The [term](../formal/FrontierResearch/Halving/Descent.lean) has empty contexts. The same proof evaluates it at the default tag. The [step](../formal/FrontierResearch/Halving/Step.lean) preserves all related inputs. In particular two equal floors cannot lose the distinct ceilings of consecutive even and odd indices. The induction compares both in either order. The positive control uses the unrestricted default tag and the negative control quantifies over every admissible list and every bound.

Tectonic rendered [the paper](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/919cc2712b4290e0423e63bfbff1d3513cf3cbaa/output/pdf/one-test.pdf) in 16 pages. Pages 1, 11, 14, 15 and 16 were visually inspected. Poppler reported 61 URL annotations. All 56 links into the main tree matched files in this checkout. The five external or historical targets are unchanged from [the previous report](algebra.md). The proof concerns the interpretation of Section 6. It gives no unrestricted answer to the [source question](../research/problem.md).
