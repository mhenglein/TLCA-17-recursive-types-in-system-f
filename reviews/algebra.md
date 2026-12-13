# Independent readings of the open computation proof

13 December 2026 · [issue 20](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/20)

## Paper first

A fresh reader read [the original question](https://tlca.di.unito.it/opltlca/problem17.pdf), then [the paper at e939436](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/e939436cde0179e95ca8fac2422960eab9077d14) without opening Lean. They reconstructed both arguments and found no fatal contradiction, but judged parts too compressed to check independently. They confirmed the conditional scope. Their objections and the changes in the revised paper were as follows.

- The list for the two programs must be defined before invoking stability. Section 11 now fixes the same minimal relation on every free parameter, removes only local shifts, computes the permitted arguments at the two extremes and gives the enlarged list by a formula.
- A result about the body grammar of Section 6 cannot simply be applied to arbitrary T. Section 13 now proves finiteness, inclusion of the two diagonal pairs and separation by induction for every System F type. The second lemma proves stability by variance and a second induction comparing lists. Section 11 gives the argument distinguishing the two rows on the later input.
- A failure at P(T) might initially use a smaller relation. Section 12 now explains why freshness permits replacing it by the total relation. The proof constructs both observations separately by induction on a failing pair. It uses the raw equation on the semantic step, which ignores the potentially unlisted type tag and the recursive call.

The same reader checked the revision with TeX SHA-256 `1e9cbafbfdf32b6f7ab09ad2561bf70a2fb4c04638e01d3ab4952aa905685142`. They confirmed that these changes answered the substantive objections. They asked for a general typing statement and an explicit identification of tag 0 with bottom. I added both in Sections 13 and 11. This last clarification was checked by the integrator. The final TeX SHA-256 is `5f09f4e0c79ff5f3cad46ac693f84074a7acc29ca1f6a7b45262311470443a2e`.

## Lean and definitions

A separate reader compared the question, source note, problem statement, syntax, recursor types, new modules and four public statements at [60de1bf](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/60de1bf3b747f60950c73fc8e91652b4cc00dd6c). This was a static review. They found no formal defect. They checked the shifts under Y, g and x, both endpoints at Y, raw conversion, extraction of the common list, the observation and step at every permitted candidate, reflection without membership of T or P(T), and the negative control.

They requested explicit well-scoping in [C016](../research/claims/C016.md). The negative theorem in Lean does not need a separate well-scoping premise on T. The independent check `open_rule_typed` uses it. The reader also flagged the then missing review record, supplied here. [Verification](../results/algebra.md) is separate from this reading.

The result is conditional on preserving the displayed open equation from [Geuvers, Definition 5.3](../sources/geuvers.md). Both readings leave unrestricted applications and the precise translation clauses of the 1999 text open.
