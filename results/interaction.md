# Checking the two maps on open inputs

13 December 2026 · [issue 36](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/36) · [claim](../research/claims/C030.md) · [review](../reviews/interaction.md)

A fresh `git clone --no-local` of [283bd6c](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/283bd6cece5ee719b14b4f55b0b40ed7a873ad2a) passed `LEAN_NUM_THREADS=2 ./formal/check.sh` with Lean 4.33.1. All 110 declaration audits, kernel replay and fresh replay of the root and imports passed. The source checkout stayed clean.

| Formal file at 283bd6c | SHA-256 |
| --- | --- |
| [Public statements](../formal/FrontierResearch.lean) | `8fac99678efcfeabbfa9a1373a7980fa5672f282438efe649e45834bbbf2cb22` |
| [Exact axiom lists](../formal/audit.json) | `c1c86035638b0c75302f81086ece3862fe6bb5a5877f060d4920baa126649e77` |

Each new export uses exactly propext, Classical.choice and Quot.sound.

- `recursion_nonempty` needs the recursor type and the raw open equation for an arbitrary body. No typing of c is needed for this part.
- `recursion_scott` checks both open endpoint types and derives the specialized Scott computation and decoder.
- `recursion_misses` quantifies over all m in any extended context, and every natural depth including zero.
- `recursion_inverses` excludes both inverse equations for every closed program in the opposite direction.
- `recursion_nonunique` checks two commuting maps and their distinction by conversion.
- `recursion_data` checks both the closed numeral and the open iterated successor, with their types.
- `recursion_generated` transfers every numeral from M without assuming a recursor.
- `recursion_controls` gives an inhabited strict split with no such recursor, and the standard iterator as a concrete example of agreement on numerals alone.

Tectonic rendered [41 pages](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/16c2a590cd00712be5ff7ba2929eb71906632008/output/pdf/one-test.pdf#page=39) without warnings. Pages 1 and 39-41 were inspected visually. The 179 internal PDF links and 14 new Lean references resolve. The other ten targets are unchanged from the [prior check](hidden.md).

Manuscript SHA-256 `34f3cea59d89b0801cbd9ea2d7953f690e926e98f41ddca484d06da513251853`. PDF SHA-256 `0257a838fb0d9f79754def06f704deac0f5be01c804051bbe66025f78d4b369d`.
