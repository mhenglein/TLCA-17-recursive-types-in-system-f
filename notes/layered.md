# Why the live constructor cannot give the full recursion law

14 December 2026 · 17-AV · [Issue 76](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/76) · [Original outline](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/blob/a1715c2e73cfd949bb7fdd0dc4871e61d21bda33/notes/layered.md)

**Claim.** For [the constructor C of #73](live-package.md#the-term) at N and P X = ∀Z.Z→X, there is no closed System F term R of the required recursion type satisfying the open βη equation

    R[Y] g (C p) = g[N] id (R[Y] g) p.

This is a test of the recursive rule under the [working convention](../research/problem.md#working-interpretation). The [original question](https://tlca.di.unito.it/opltlca/problem17.pdf) specifies no such carrier. The very same C admits a decoder and an iterator. The quantifier over R includes programs which ignore these two operations. The proof below does not require the [extraction argument](fresh-field.md) from #74.

**Idea.** Test a function with two arguments. The first records what a simpler interpretation sees. The second is the value in the interpretation being tested. A special input copies the first argument into its result. At one well-chosen type it can reveal a handler that reads back an arbitrary value. We show that the actual handler can never be that reader. Otherwise all functions from a given predicate T to accessible trees would fit back into T with an exact left inverse.

## Interpretation

Use [the graph model](../formal/FrontierResearch/Tags/Typing.lean) with application written by juxtaposition. All arguments below are closed semantic values, meaning closed under entailment. They need not be definable by System F terms. Every candidate is a predicate containing ⊥. The lower interpretation uses all candidates at every index and the usual [lower type tags](../formal/FrontierResearch/Tags). Only type variables can have a nonzero index. A compound type supplies the bottom tag at index zero.

For the upper interpretation, a term argument has independent lower and upper values. An upper function is applied first to the lower value and then to the upper value. At a type application use the lower tag followed by the structural code of the closed instance. At abstraction bind the two values in that order. For example, the upper identity applied to x and y returns y. Both β rules follow by substitution. Both η rules follow by abstracting the two arguments again in order, using graph extensionality. This holds in open environments, even at untyped intermediate terms of the conversion. See [Meaning](../formal/FrontierResearch/Layered/Meaning.lean) and [Sound](../formal/FrontierResearch/Layered/Sound.lean).

Name each lower candidate used for a free type variable by an ordinary type expression d. Evaluate all its free variables at the same fixed predicate of [accessible trees](../formal/FrontierResearch/Diagonal). Write T(d) for this predicate interpretation of d and d⁺ (called `large d` in Lean) for the expression d → X with X evaluated at trees. Thus T(d⁺) consists of maps from T(d) to trees. Distinct expressions can name the same predicate. In particular the equality T(e) = T(N) below is equality of candidates. Injectivity is needed only for the syntactic label stamp.

An upper arrow tests every lower argument of its lower input predicate paired with every upper argument of its upper input predicate. An upper universal tests all permitted quadruples (A,i,d,U) of closed structural instance, lower index, lower description and upper candidate. At a type variable keep precisely its assigned quadruple, even if another variable has the same assignment. A compound instance takes index zero. The lower predicate for a compound always has a name. Remove one assignment at a time by substituting a lifted name and use the lower substitution lemma. The upper substitution lemma simultaneously substitutes this lower predicate and the upper one. These facts are proved for all expressions, including negative occurrences and impredicative instances, in [Policy](../formal/FrontierResearch/Layered/Policy.lean) and [Typing](../formal/FrontierResearch/Layered/Typing.lean).

## The lower test

Use the types H A = Q A → A and Q A = ∀B.(B→A)→(A→B)→L B→A of [the live package](live-package.md#the-term). Let c(x) be the constant package returning x at every argument. The lower reader

    read(q) = q[0] id id ⊥

takes Q A to A for every candidate A. Here 0 is a lower tag, the hidden predicate is A itself and the last argument is bottom at L A. In particular read(c(x)) = x for every closed x. It follows that read ≠ ⊥.

For any d, let T = T(d) and D = T(d⁺). Suppose a maps D to T, b maps T to D and h passes H at T. In C's indirect use of its child, the lower handler passed at D is

    reply(q) = b (h (carry q))
    (carry q)[E] u v l = a (q[E] (b ∘ u) (v ∘ a) l).

On the constant package c(x), the carried package is c(a x), including for closed x outside D. Thus reply = read would imply that m(y) = b (h (c(y))) satisfies m(a x) = x for every closed x. Also m takes T to D. The graph functions used here depend on finite evidence at each output token, so we can form the following abstraction.

    z(x) = grow (m(x) x).

Then z passes D since m(x) x is accessible for x in T. Now y = a z passes T. The accessible tree z(y) equals grow (z(y)), contradicting accessibility. The argument needs only a passing lower handler h, with no restriction on the number of times h uses its package. See [Lower](../formal/FrontierResearch/Layered/Lower.lean) and [Reply](../formal/FrontierResearch/Layered/Reply.lean).

## The upper test

Let w be the upper value of C applied to the two bottom inputs. Encode each description d injectively by a closed arrow type stamp(d). The [probe](../formal/FrontierResearch/Layered/Probe.lean) X(d) checks for the private lower tag 1 and the structural tag of stamp(d). On these two tags it returns a function copying the lower argument. At any other permitted pair of tags it returns bottom. These tests ask for the presence of two tokens. They do not test equality of arbitrary semantic inputs.

The policy tests an infinite family of cases. Impose the following two restrictions on (A,i,e,U). All other choices are free.

* If i = 1, then A = stamp(d), e = d⁺ for some d, and U includes every value except possibly read.
* If A = N, then T(e) = T(N) and U contains w or some X(d).

The restrictions are disjoint because N starts with a universal. Each probe fails the upper interpretation of N. Test it at its own marker with U containing exactly the values different from read, the lower handler read and the upper handler ⊥. The result is read. Consequently **if U at N is contained in the upper interpretation of N on closed values**, it contains w. The containment hypothesis is essential. The choice {⊥, X(d)} itself need not contain w.

Compound type instantiation cannot activate index 1. If its closed structural type is N, [rigidity of N](../formal/FrontierResearch/FiniteSpecialisation/Descent.lean) forces the literal N, so its lower predicate is T(N). The corresponding upper predicate is permitted as soon as w passes N. This check is conditional so far. See [Admission](../formal/FrontierResearch/Layered/Admission.lean).

## Why w passes

Fix the outer instance (A,i,d,U) and both passing handlers. Unfold C at bottom. Its reader field returns bottom. In the iterator field k[N] j ⊥, use **the upper candidate {⊥, X(d)}** and the lower T(N). This is allowed at N independently of the membership we are proving. The lower view j passes by ordinary typing. For the upper view, let its upper argument n be either bottom or X(d), and its lower argument be any passing value.

* The direct use n[A] h returns bottom. Even if i = 1 and A = stamp(d), the restriction at index 1 and injectivity would give d = d⁺, impossible by size. This handles coincident markers without any assumption of freshness.
* In the request sent back to h, the indirect use n[D] reply is at an arbitrary legal instance D. A miss gives bottom. A hit forces the lower predicate there to be T(d⁺) and returns the lower reply. The lower test above shows that this reply differs from read. Hence the upper candidate at D contains it.

The remaining applications use the arrow clauses with the actual lower subterms. In particular the arbitrary outer handler receives a passing request. This proves membership of w directly, without applying the upper typing theorem to C under an unproved policy. See [Environment](../formal/FrontierResearch/Layered/Environment.lean), [View](../formal/FrontierResearch/Layered/View.lean) and [Exclusion](../formal/FrontierResearch/Layered/Exclusion.lean).

## Use the open equation

At a closed answer tag distinct from N with index zero take the lower step and both inputs p to be bottom. The upper step records the structural tag, upper carrier map, upper recursive map and upper input, as in [#75](exact-step.md). Give the upper answer predicate every value except the exact record on the right of the equation. This is allowed because the record is nonempty.

The upper step passes. If some permitted arguments produced the excluded record, projection would give the tag of N, the actual upper identity and the actual upper recursive call. Applying the identity with a bottom lower argument forces containment of the chosen upper domain in N on closed values. By the probe test this domain must contain w. Its lower predicate is T(N), which contains the lower constructor output by ordinary typing. The recursive map must therefore give an allowed result on these two values. The assumed open equation says it is the excluded record, a contradiction.

Finally the upper typing theorem for R itself says its result on these same constructor values is allowed, contradicting the equation. [Test](../formal/FrontierResearch/Layered/Test.lean) and [Criterion](../formal/FrontierResearch/Layered/Criterion.lean) give this last argument. No parametric or observational equality is used as conversion.

**Limit.** The proof uses the exact reply, its action on constant packages and the location of the two child calls. A different constructor at the same N could supply another handler. The next question is whether every such handler has to factor through an earlier predicate on constant packages or admit another separating test.
