# Readback of the H iterator proof

14 December 2026 · [Argument](../notes/iterator-h.md) · [Checks](../results/iterator-h/checks.md)

Two readers checked disjoint parts and the interface at
`518afb0457fd81eb2af14dde184a537d69afeb4a`. One reviewed the two
interpretations, the open handler, row transfer and final criterion.
The other wrote Criterion and separately checked the application in
Admission, the controls and the consequences. The initial review of
the transfer left its policy hypotheses open. Both readers then
checked their discharge. No unresolved local proof defect was found.

## What the comparison proves

* [Open](../formal/FrontierResearch/IteratorH/Open.lean) checks
  `Has 1 [] term K`. The term has one free **type** parameter.
  `ordinary` holds for every choice at that parameter. `fails` is
  semantic. It uses code zero at X with two different predicates,
  reply code 1 with two equal predicates and a test payload with
  no claimed System F type. There is no claimed failure of the
  typing theorem at a compatible environment.
* [Relation](../formal/FrontierResearch/IteratorH/Relation.lean)
  requires all four lower tests on the same graph. The variable
  relation itself is unfiltered. Permission is checked using the
  filtered relation. [Typing](../formal/FrontierResearch/IteratorH/Typing.lean)
  uses the hypothesis that no permitted code is 1 for compatibility.
  It includes type application at compounds and weakening under both
  kinds of binder.
* [Rows](../formal/FrontierResearch/IteratorH/Rows.lean) permits a
  single change at an ordinary code preserving every supported pair.
  Private columns remain fixed. [Lower](../formal/FrontierResearch/IteratorH/Lower.lean)
  uses the intersection at the hidden reader type. [Step](../formal/FrontierResearch/IteratorH/Step.lean)
  also retains the old row. The inputs of both maps need this original
  restriction. [Transfer](../formal/FrontierResearch/IteratorH/Transfer.lean)
  chooses j after the outer answer and the odd row after both outer
  columns. It transfers the K handler in one direction with total
  as the refined answer predicate. It proves no general inclusion
  between the two tests at M.
* [Admission](../formal/FrontierResearch/IteratorH/Admission.lean)
  proves `accepted` using `misses`. The selected private choice
  forces the lower input to differ from w. This permits the probe
  in the second test, gives `ready` by rigidity and yields
  `member` by typing C alone. The use of `flexible` for a change
  at M checks the original supported pair in each disjunct. There
  is no dependency on the open law.
* [Criterion](../formal/FrontierResearch/IteratorH/Criterion.lean)
  proves `outside` in the first test at **every** lower partner by
  using w itself. Only after proving membership of the actual pair
  do we use it to license the literal compound M in `readyAt`.
  The two disjuncts in `criterion` use distinct fields of the same
  exact record. The recursive call contradicts exclusion of the
  record. The identity would put a probe inside the first test.

## What the source requires

The [open law](../formal/FrontierResearch/Algebra/Law.lean) has a free
result type and two independent term variables. [Layered.equation](../formal/FrontierResearch/Layered/Test.lean)
uses its conversion in one direction only. The [step type](../formal/FrontierResearch/Interaction/Live.lean)
contains both maps. The constructor domain and step payload are
arbitrary in the exclusion. The full source instance uses the
same positive H at the two specified arguments.

[Control](../formal/FrontierResearch/IteratorH/Control.lean) checks
the iterator law and separate typings. No equation about the
inhabitants follows from those typings. [Consequences](../formal/FrontierResearch/IteratorH/Consequences.lean)
uses the open H split at M to get a full **reader** law there.
The converse direction used at another N starts with the full
**H** law at N and derives the H split at N. Transport to M requires
both embeddings. Neither step identifies recovery with recursion
for one fixed body.

[Result](../formal/FrontierResearch/IteratorH/Result.lean) discharges
the witness and policy hypotheses. No syntactic form, normality or
instantiation bound on either program remains. The specific M and
the two-retraction condition for other N remain essential to the
stated theorems. No global obstruction or positive translation follows.
