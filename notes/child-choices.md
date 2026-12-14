# Can one result test read the entire carrier judgment?

14 December 2026 · 17-ARBITRARY · A134 · [Issue 105](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/105#issuecomment-7711567261) · base 25a7909a7297c1909c0d35fa60fbbfa28c694a3c

## Route before implementation

Keep the exact H of C100, the whole-set tests of C128, the selectors, constant outputs Z and result paths of C129. At a closed T use any base policy m. Write J for its test. Copy tokens at T by a type-directed map κ which doubles type labels, maps demand bags pointwise at the domain type and preserves variable tokens literally. At even labels use m on the undoubled label set. Independent of these, give each token x its own odd marker c(x). Allow all incomplete marker sets. If all markers occur require the candidate X to admit at least one set S failing J. The definition uses J only in the original policy. Check that for every type and assignment, passage at the double of a whole set is equivalent to the original test. In particular all choices at the empty label set are free. Check that no unrepresented token can cause interference at arrows.

For each pair x,y use the input p(x,y) with empty answer guard, one handler demand and result the leaf a(x) with private head for x. The demand requires marker c(x) and returns a(x). Of the three arguments it reads only the first, asking for κ(y) at singleton x. The family p(x,x) should fail H. For an answer missing at least one a(x), test with the handler containing all these demands. An output containing every leaf would require the full marker set and a first map sending a bad S to a set covering κ[S]. Every deletion of one slot passes using a proper marker set and the least candidate. Also try every set of pairs i→Y together with identity outside a bad S, for any passing Y. The principal candidate of subsets of S at the full marker set should justify this.

Assume the open split e,d and use any actual selector f to retain just Z and q(x)=f(p(x,x)). On any failing result test D every q(x) must return its own token b(x), absent from the other returns including Z. Put

    Φ(Y) = {x | D on e({p(i,y) | any i, y in Y}) returns b(x)}.

Use the actual encoder on the right, including all its other outputs. This operation contains Y. If Φ(Y) fails but Y passes, add all identity slots outside Φ(Y) to that encoder input. The added slots should supply every remaining return, contradicting that the enlarged input passes H. Test whether this forces every bad set, including limits of good fragments, to be reflected on a proper domain of T. The marker menu knows J. A claim reducing J to the legality of that test alone could therefore be circular.

Check the two actual recovery examples, the first-map-free variation, dependence on the assignment and the roles of Z and of mixed uses of the input. In particular check whether a drive opening all children at just one common answer can satisfy this condition.
