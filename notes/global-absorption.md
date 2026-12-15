# Can a proper domain absorb the whole existential?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7723754921) · local aaa7f2a7e2ba0abf7f1641ad3e786502104dbc92, main f523ee1.

## Route

The [residual condition](global-residual.md) requires an instance of a proper positive domain to contain the whole carrier. Test a sufficient condition in which this happens twice. Keep the second argument hidden on the side using the decoded term. Check the open answer with free p and the actual reader controls. Look for a general obstruction using dependence on the first and second arguments separately. Check the hidden-index case, a repeated sign, ample unrelated components and what remains if one variable is vacuous. Pivot after the exploration limit. A positive example here would address a single necessary split. It would still need the full law or a uniform construction to answer TLCA 17.

## A sufficient equation

Write ∃C.M for ∀R.(∀C.M→R)→R with R fresh. Use any finite W(C,B) with no other free variables, and put

    F(B) = ∃C.W(C,B)             T = ∃B.F(B).

Seek a closed type P₀ and terms

    e : ∀B.F(B)→W(B,P₀)
    d : ∀P B.W(B,P)→F(B)
    d[P₀][B] (e[B] x) =βη x.                                  (1)

Use a free B and a free x. One can also ask for (1) with b:O. The first positive domain of T to try is F(B). The decoder there will have to work with B abstract.

Indeed define

    i z [A] k = z[A] (ΛB.λu.k[B] (e[B] u))
    j[P] v [A] k = v[A] (ΛB.λw.k[B] (d[P][B] w)).

Here i:T→F(P₀) and j:∀P.F(P)→T. At open z:T the equation j[P₀] (i z)=z follows by (1), using both η laws. Now at open p:Z(T) use

    E p [A] h = p[A] (λz.h[P₀] (i z))
    D t [Y] f = t[Y] (ΛP.λv.f (j[P] v)).

Then D(E p)[Y] f gives p[Y] f. In particular the proper non-atomic domain F(B) in T would realize exactly the kind of retraction in the residual condition. This calculation makes no parametricity assumption.

## Obstructions with both parameters visible

Let aᵢ⁺,aᵢ⁻ be the [relative depths](global-relative.md#a-relative-rank) at argument i of W. If both arguments occur free then (1) requires

    a₁⁺ ≥ 1           a₁⁻ = a₁⁺ + 1          a₂⁺ ≤ a₁⁺       a₂⁻ ≤ a₁⁻.   (2)

Indeed F(B) has relative pair at B

    max(1,a₁⁺,a₂⁺),              max(1+a₁⁺,a₁⁻,a₂⁻).

The outer positive group is reached since the handler contains B and the answer. It has no edge to the negative C group, since that answer occurs only as the handler result. The C group is reached from B in their common child. It reaches everything attached to the first argument of W, adding a negative prefix to each positive-start path from that argument. All affected groups of W are reached from its first or second argument. This gives the formula. In W(B,P₀) the closed graft cannot activate anything from B. The retraction therefore bounds both displayed maxima by the corresponding first-argument counts. Removing one run bounds the excess by one.

There is a second test suggested in review. At a fixed B, expose x[A] K in the composite and open K with fresh C and z:W(C,B). The next ordinary head must be the external handler h[C] J with J=βη z. The side of e supplies the new C and z, and that of d has h. Apply the [menu game](global-menu-game.md#one-necessary-edge) just between these heads with W(B,P) as the public type. The actual P₀ is a private type of the e side. Its predicate is fixed before the fresh choices. The private matching argument starts with that assignment for P on the public tree and uses the private view of P₀ on the supplying side. Earlier public openings are also fixed. The game now has the e side winning exactly on passage of z and signs **agreeing** with W, since the winning side is the one supplying at negative public positions. The same varying-menu comparison therefore requires an edge ending at each sign reached from C in W(C,B), in the public W after removing the earlier openings. In particular in (2) both signs of endpoint are required away from the already used leading spine. There is also an actual negative universal conveying the fresh C.

For example, writing W with formal arguments X,P, take

    ∀A.P→(∀D.(∀E.(E→D)→X)→((∀G.(G→D)→X)→D)→A)→A.

The pairs are (1,2) and (0,0). The edges D to E and D to G give both endpoint signs. This passes these numerical and endpoint tests only.

## When the next content has a rigid result

Suppose W(C,B)=∃X.R(X,C,B) and the final atom of R is X,C or B, with any intervening arrows or universals. Then (1) is impossible. The arguments of R can be arbitrary. No nonvacuity condition is needed.

Take long forms in the context with b, with all other term parameters defaulted. A tempting proof assumes that the head y of d[P][B] y[A] k must be applied at A. The expression y[I→A] H i, where I=∀L.L→L and i is its identity, illustrates why the typing alone does not justify this. An analogous issue arises at x. Here is the repaired argument.

In e[B] x[D] h the head must be x or h since b would survive. For the latter case the body is h[L] t at the rigid atom D. Use the [graph model](global-dependence.md#a-finite-graph-of-choices) with all candidates containing bottom allowed at every tag. Give B the total candidate. In the typing of d give P the **tag** of P₀ and the total candidate, independently of the ordinary interpretation of P₀. For every raw x, the result e[B] x would pass W(B,P) at these assignments. Indeed for any answer and passing h, use the actual tag of L with the total predicate at X. Then R is total since its terminal variable is total. Thus t passes whatever its raw value. The graph of e here is its ordinary interpretation with the concrete P₀. No typing of that expression at the altered P predicate is presumed.

By typing d and using the open equation, every raw x would then pass F(B). This is false, for example for greatest at the bottom-only answer and the bottom handler. Hence the head of e must be x.

Now the head of d[P][B] y[A] k must be y. Any k or b head would survive. Write its application y[J] H followed by a possible tail, and the body of e as x[L] G followed by a possible tail. Both tails would survive substitution on the resulting neutral x. The required answer at A is x[A] k, so both tails are empty. Typing gives J=A and L=D already in the original terms.

Write H=ΛX.λr.N. In N at A the head r is impossible since R(X,B,P) has terminal X,B or P, all rigid and distinct from A **before** P=P₀. To see why this particular H must be used, open the argument G to the surviving x at a fresh C,w:W(C,B). The result must be k[C] w. In G the head x, b or w could only persist, so the head is h, which becomes H. Each y encountered in N exposes x, even under further eliminations. Thus N=k[M] Q. The instance of Q would have to return w at W(C,B).

Open Q at fresh answer D′ and handler l. At goal D′ the head r is still impossible. A y head again exposes x, while b, k or l would remain neutral. None yields the required w[D′] l. This proves the exclusion. Independent review identified the rigid-result case and checked the total-predicate repair. The proof uses uniformity in P critically.

## Checks and boundary

On local aaa7f2a plus these additions with Python 3.13.13, `python3 -B experiments/global-projection/absorption.py` (SHA-256 `b47ef3029aa68f5f0ea6017b671604388b164015ae669891ab1c7beb87c94bfb`) passed 11 open checks with 238 cached contractions. The 20,000 contraction limit did not intervene. These include the typed template with free e,d, verifying exactly the composite that still needs (1), its failure when no equation is imposed, and typed overapplications in all three rigid-result cases. Joint and Binary give their actual reader recovery and iteration equations. Neither provides the abstract P of (1).

The same run checked the rank formulas at all 2,720 bodies with both variables free through eight nodes (one per variable occurrence, arrow or universal). None passed (2). The displayed larger example passed the rank and endpoint tests. There is no search through all terms in either test. These are ordinary arguments and bounded calculations.

The question remains **open**. Even a universal failure of (1) would leave other ways of using a proper positive domain. When its own result can be instantiated afresh, which uses of that result allow the domain to receive the whole source?
