# Research operating rules

## Exploration mode with Lean testing and a publication freeze

- **Use Lean to test ideas now.** Name the question first. Test a hypothesis,
  search for a counterexample or check a critical lemma. From `formal/`, use
  `lake env lean --stdin` or a temporary file outside the repository. Stop
  when the test answers the question. Record useful results, assumptions
  and limits in `notes/`. A failed proof attempt does not refute a claim.
- **Keep `.exploration-mode` in place.** Do not add exploratory `.lean` files
  to the repository, expand the formal library for side results or publish
  experiments as verified proofs. Reserve full formalization for an end-to-end
  proof sketch that survives adversarial review or a concrete counterexample
  ready for certification.
- **Keep publication frozen.** No new papers, LaTeX files or PDF builds until
  an end-to-end solution or counterexample has been verified informally.
- Use `notes/` for proof sketches and `experiments/` for search scripts.
- **Keep `STATE.md` <= 120 lines** (enforced by `scripts/check.py`): treat it
  as a 1-page Global Attack Board, not a chronological log. Archive detail to
  `notes/`.
- **Kill switch:** If an approach has not produced a complete informal proof
  sketch or decisively shrunk the global gap after 5-8 attempts, freeze it,
  record a 1-line obstruction under `Killed canyons` in `STATE.md`, and pivot.

The repository is the shared memory of the project. A chat, notebook, local
branch, or issue comment may contain useful context, but an important result is
not part of the project until it is recorded here.

## Before starting

Read these files in order:

1. `research/problem.md` for the exact question and notation.
2. `STATE.md` for the current frontier and active ownership.
3. `research/INDEX.md` and `research/registry.json` for existing records.
4. The relevant approach, claim, experiment, or conjecture record.

Use [#107](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/107)
to find the current research questions. Check the linked claims, latest comments,
open issues and recent pull requests against current `main`. A proposed question
alone does not reserve files. A quiet branch or missing assignee does not release them.

## Choosing and handing off work

- Prioritize a uniform construction or an obstruction for one fixed positive
  body across all finite System F representations. State which body, carrier
  and programs can vary. Check the full law on open terms under βη conversion.
  Separate input recovery and iteration from full recursion. If the body
  changes with the depth bound, explain what would keep it fixed.
- Before another equivalent formulation or restricted theorem, name the obstacle
  it removes and the remaining implication to the full question. If the same
  obstacle survives, record why and reconsider the approach.
- Use one issue per distinct question. Reuse an existing issue for the same
  target. Link new questions to #107 and the relevant research records.
  Keep detailed work on the question. Update the index when the priority,
  obstacle or conclusion changes.
- Claim non-trivial research, review, formalization, tooling or documentation
  work as described below. State the first test that could disprove the approach,
  the evidence needed for success and when to stop. Check for circular assumptions.
- At handoff, link the exact revision and evidence. State what changed, what
  remains open, which checks ran and which paths you release or retain.
  Distinguish local results from results on `main`. Close a scoped question
  once its answer is verified and recorded. Link any separate follow-up.
  A partial result or inconclusive search leaves the unanswered question open.

## Established problem statement

Once the user approves the problem statement, `research/problem.md` is read-only
for agents unless the user explicitly authorizes a change. Record ambiguities
and proposed corrections in a GitHub Issue. Explore variants in separate
research records, clearly distinguishing them from the approved problem.

Update `STATE.md` and research records within your assigned scope as knowledge
changes. New findings do not authorize changes to the approved research target.

## Scientific method

- Take one precise question at a time. State the target, assumptions, and acceptable outcomes.
- Write an end-to-end route before substantial implementation or formalization.
- Define every object, constructor, transition, quantifier, and boundary case.
- Test the weakest statement that would answer the question. Do not replace a missing global argument with a growing list of local lemmas.
- Try targeted falsification early. Keep a direct independent predicate or checker for important witnesses and counterexamples.
- Separate conjectures, proof sketches, ordinary proofs, formal proofs, and bounded computation.
- A bounded or interrupted search is `UNKNOWN`, not `NO`.
- Record failed, repaired, and inconclusive attempts. Preserve the old argument and link the repair.
- Finish each investigation with result, evidence, confidence or status, limitations, implications, and one next question.
- If a claim changes, inspect its dependents and record which uses were rechecked. Do not silently leave an old claim at a known entry point.

## Canonical records

`research/registry.json` is the source for record metadata. `research/INDEX.md`
is generated. Stable IDs are never reused:

- `Axxx`: approach or workstream.
- `Cxxx`: exact mathematical claim.
- `Exxx`: reproducible experiment.
- `Qxxx`: open conjecture or structural hypothesis.

Each record has `id`, `title`, `status`, `path`, `owner`, `next_step`,
`depends_on`, `evidence`, and `reviews`. Evidence and review paths are
repository-relative. The checker enforces the record shape and status rules; it
does not prove mathematics. A `C` record marked `established` or `refuted` must
name both evidence and review paths.

Keep source papers in `sources/` with provenance and checksums. Keep dated
working notes in `notes/`. Keep compact, reproducible outputs in `results/`.
Never commit credentials, scratch exports, or extracted private data.

## Collaboration and integration

Exploration may be parallel. Integration is serialized and reviewed.

- Use a named branch and separate worktree for each implementation or proof attempt, branched from current `origin/main` rather than from another unmerged worker branch. Keep branches short and flat: integrate small verified increments onto `main` frequently, and if a speculative multi-step route is not yet ready for `main`, keep pushing to the same branch instead of stacking new branch names. If a repo already has more than 5 unmerged worker branches, integrate and retire ready branches before opening new ones.
- Give each worker a base commit, exact question, allowed paths, dependencies, limits, and required evidence.
- Use one writer per path. Shared ledgers, generated indexes, import aggregators, and workflows need an explicit integrator.
- Research workers do not publish directly to `main`. An owner-authorized integrator reviews and validates the combined tree.
- Record a visible issue claim with session, base SHA, branch, write paths, excluded paths, validation plan, and local-only work.
- Release file ownership explicitly when stopping, completing, or handing off. A timestamp, missing assignee, or queued task does not release a path.
- Preserve disagreements and competing results until evidence resolves them. Do not overwrite a worker's branch or use force updates.

Before integration, re-read the current `main`, issue comments, and branch
heads. Check the actual patch and declarations, then run the relevant checks on
the combined tree. Record exact revisions and distinguish `PASS`, `FAIL`,
`PENDING`, `SKIPPED`, and `NOT RUN`. A skipped check is not a pass.

After integration into `main`, verify that the worker branch's HEAD is merged
(or its commits are fully incorporated), then delete the remote branch
immediately (`git push origin --delete <branch>`, or let GitHub delete it on PR
merge). When a stacked chain of branches is integrated or superseded by a newer
tip, retire the intermediate branches too so remote branch counts stay small.
Never delete a branch with unmerged commits or an active, unreleased owner
claim unless its contents have been explicitly archived or superseded.

## Formalization and review

Use formalization when it resolves a named semantic risk, disputed implication,
or stable critical dependency. Keep existing proof interfaces stable while an
argument is still being explored. A compiled theorem is not a complete result
until its ordinary meaning, hypotheses, imported definitions, and dependency
scope have been read back.

Independent review should check definitions, quantifiers, both directions of a
reduction, imported theorem hypotheses, and coverage or termination. A second
implementation that repeats the same optimization is not independent evidence.

## Reproducibility

Record commands, inputs, seeds, limits, tool versions, source hashes, and the
commit used. Run the repository checks after organizational changes and the
experiment commands relevant to changed files. Run `scripts/reproduce.py` from
a clean committed checkout before calling a result reproducible.
