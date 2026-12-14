# Testing all replies in the fixed constructor

14 December 2026 · 17-AV · [Issue 86](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/86) · [Base f283909](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/commit/f283909738ef3293c1305f478cd2571fdcdadfd6)

## Exact question

Use [the open law at Cₘ](reply-functions.md#statement) with P X = ∀Z.Z→X. Can any typed reply m:H D in the stated ΓD support this law? Keep the surrounding constructor syntax fixed. The target is an exclusion of every such m. It would still allow arbitrary other constructors and carriers. Neither parametricity nor observations replace βη conversion.

## Route

1. Strengthen [the two lower tests](bottom-child.md). Use a family of extra lower assignments indexed by a natural number i and predicate X. At a binder require them to equal the ordinary named predicate for every sufficiently large i, uniformly in X. Verify shared graph arguments, upper substitution, rigid N and the open step. At a positive mark j+1 vary assignment j over a given family R(X). At k[N] require bottom at one extra index. Prove a necessary condition for a trial passing H at both the ordinary target and every R(X). Take j beyond the earlier bounds. At the hit only positions 0,1,2 require special inspection. The later description of Z can vary.
2. Try R(X)=X and a handler selecting one positive tag with two identities. Separately take R constant total and F from [#80](reply-finite.md). This should force a copy of F with n,p bottom, the old passing environment and the map a sending every closed graph into A.
3. Define a lower refinement test. Keep ordinary membership and require preservation of refined inputs, with equal predicates at only one fresh positive tag. Prove full substitution including universal types. Take D ordinary total and refined S→trees. A,B,Z retain their original predicates. Check the earlier inputs, both maps, the reader, K and l' separately.
4. Apply the [#82 signal package](cofinal.md) at the fresh tag. At a hit g(top) should pass the hidden predicate and bound every g output. Show the signal is accessible for passing maps. F on that package still fails at the two identity maps. Combine the contradiction with step 2.

## Falsification and review

Test the earlier copy without the map condition. The bound must use the ordinary input to g, not its refined one. Check fresh tags after Z, the case of an empty input, the order of choices and the typed controls. Use single-worker Lean 4.33.1 and separate ordinary and technical reviews. This is a proof plan only.
