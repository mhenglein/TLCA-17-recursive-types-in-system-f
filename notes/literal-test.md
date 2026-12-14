# A single literal instance tests the whole policy

14 December 2026 · 17-AV · [Issue 88](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/88) · [Lean](../formal/FrontierResearch/LiteralTest/Equivalence.lean)

**Theorem.** Fix the [type N](all-predicates.md#setting) and the [policy](all-predicates.md#proof-of-necessity) of #86, with any family R₀ of graph predicates indexed by graph predicates and any closed graph v as the designated output. Consider the closed System F term

    J = ΛA.ΛB.λq:∀X.(X→A)→B. q[N]
      : ∀A.∀B.(∀X.(X→A)→B) → (N→A) → B.

The following conditions are equivalent for that policy.

1. J passes the upper test at its type in the initial assignments.
2. v passes the upper test at N.
3. For every legal assignment with named primary predicates and eventual agreement of the rows, the policy permits the canonical interpretation of each compound type at tag zero. See [Rows.ready](../formal/FrontierResearch/AllPredicates/Typing.lean).
4. Every closed typed System F term passes its upper test in the initial assignments.

Here the initial assignments give every unused index the structural code of a fixed closed type different from N, lower tag zero, the tree predicate in the primary and all additional lower assignments, and the singleton bottom predicate in the upper assignment. The initial environments contain no term inputs. A closed graph is closed under entailment. It need not come from a term.

**Consequence.** A general typing lemma for terms omitting the child but allowing arbitrary literal type applications would already have to handle J. For this policy, proving it would entail exactly the admission of v that such a lemma was meant to help establish. The argument leaves open a more selective test in the [actual request](combined-calls.md).

## Proof

If v passes at N, [rigidity and substitution](../formal/FrontierResearch/AllPredicates/Policy.lean) give permission for all compound instances. Specifically they have tag zero, and a compound filling to N must already be the closed type N. Thus in this case its lower predicates are canonical, and its upper interpretation contains v. All other compounds at tag zero require only eventual agreement. The [typing lemma](../formal/FrontierResearch/AllPredicates/Typing.lean) now gives condition 4. This gives 1 by typing J. It remains to prove that 1 implies 2.

### Two arguments that expose a failed test

Suppose v fails at N. First recall a property of the policy at the **structural code of N**. Every permitted upper predicate Q there contains at least one closed value failing upper N. In the first alternative take v itself. In the other take the given trial probe. The probe fails upper N since its own mark and positive tag allow a test excluding equal records, and its chosen lower reader with upper bottom gives exactly an equal record. This uses the [passing condition on every row](../formal/FrontierResearch/AllPredicates/Policy.lean) for the reader. The failing value may depend on Q.

An upper function takes its lower argument first and its upper argument second. Write I for the upper identity, so I(x,y) = y on closed inputs. It is closed and differs from bottom since I(⊥,code(N)) = code(N) contains the key of N. Choose the two upper predicates

    A = upper membership at N in the initial assignments,
    B = all graphs except I.

Both contain bottom. For each choose the fixed structural type different from N, tag zero and the initial lower predicates. The policy puts no further restriction on these choices. A is well-defined because the [upper interpretation](../formal/FrontierResearch/AllPredicates/Rows.lean) recurses on the tested type with the policy fixed.

Use the η-expansion M of J with final body λg:N→A. q[N] g. The [conversion proof](../formal/FrontierResearch/LiteralTest/Control.lean) and soundness of βη conversion give the same graph for M and J.

For both q and g use lower bottom, which passes every row. For the upper g use I. This passes N→A since A is the upper predicate of N. With the policy fixed, N is closed, so changing the assignments for A and B leaves this predicate unchanged. For the upper q take the [following graph](../formal/FrontierResearch/LiteralTest/Term.lean). It ignores the lower tag. After the structural input it gives I if that input contains the key of N and bottom otherwise. This is a closed graph operation. Each output token needs only that one key, and when the key is present the output is closed by closure of I. On structural codes the key occurs exactly at N. Thus on closed inputs, after all four arguments,

    q(tag, code(S), f_lower, f_upper) = f_upper   if S = N,
                                      ⊥         otherwise.

The intermediate value I is the function that returns its upper argument.

To see that this q passes, consider any permitted instance for X and passing arguments for X→A. Away from the code of N the result is bottom. At that code let Q be the upper predicate of X. The supplied upper function f cannot equal I. Otherwise take a closed failing y in Q as above, and lower bottom for X. All lower tests pass and f(⊥,y) = y would have to belong to A. Hence f differs from I. The result of q on the argument pair is f itself and so belongs to B. This proves the required universal judgment for q.

Apply M to these passing inputs. Its literal type argument has tag zero and structural code N. Therefore q[N] returns I, and on lower bottom and upper I the result is I. This contradicts membership in B. It proves 1 implies 2. The argument uses no reverse inference from graph equality to conversion.

## Checks and scope

[The controls](../formal/FrontierResearch/LiteralTest/Control.lean) take R₀(X) = X. The test passes for v = ⊥ and for the actual outputs treated in #87. It fails when v is any of the trial probes used in #87. The latter are semantic counterexamples to automatic admission. They are not claimed to be outputs of typed constructors.

The term J has no β or η redex. Literal N can also survive normalization at the actual request type A. In ΓD consider

    ((p[N] (p[Z] z))[A] h).

Here p[Z] z : N. This example has upper value bottom when p is upper bottom. Thus the mere presence of the literal instance does not prove failure of an individual outside leaf. The result does not exclude any additional constructor or decide [TLCA #17](../research/problem.md).
