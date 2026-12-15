# Descending with an open answer variable

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7725549242) · local 4dec3ff997016bfcab1dacc17e17b072f3e13f49, main 1d39ddc.

## Route

The [consumer argument](global-deep.md) treats positive and negative positions differently. Can one reverse them by starting from the identity S→Y ≤ S→Y and keeping the output variable free? From Z(S) ≤ S get Z(S)→Y ≤ S→Y and inspect two successive neutral heads. The second must give back the argument at S→L for a fresh L. Try separating all uses before this point in order and allowing exactly the transfers of L to stay bare. After the second head use the previous argument on the remaining equation and check if the new open target starts the same problem again. Test the actual recovery and iteration controls, and a calculation with two visits to the same closure. Pivot on the exploration limit if the fresh variable defeats separation.

## A claim with the signs reversed

Write C for the [two conditions of the consumer argument](global-deep.md#one-restriction-on-each-sign). Apply C to open types as well, counting only bound occurrences. Thus a mixed binder on a positive spine has only immediate terminal uses of positive sign in its domains. On a negative spine it has only direct input uses of negative sign there, at most one such input altogether in each domain, counting all mixed binders of that spine.

Suppose Z(S) ≤ S for a finite closed S. Allow b:O. Then for Y free **S→Y cannot retract into any finite V(Y) satisfying C**. Extra fixed variables can be set to O. In particular V(Y)=S→Y has the identity retraction. Thus S itself cannot have the two conditions with the signs of the spines reversed. The signs within the term domains in each condition are unchanged. As before this is necessary for the full Z and H laws.

### Two neutral heads

Fix i:Z(S)→S and d:S→Z(S) with d(i p)=βη p. Given e:(S→Y)→V(Y) and r:V(Y)→S→Y with r(e h)=βη h, take an open j:Z(S)→Y and p:Z(S). Then

    r (e (λs.j(d s))) (i p) =βη j p.                            (1)

Use the term e (λs.j(d s)) as the supplying side E of a public value v:V(Y). The other side D starts with r v (i p). Keep j permanent on E, p and v permanent on D, and Y fixed on both. The original assignment of v uses j and Y alone besides fixed assumptions. In particular v is not an input depending on the **new** request below.

1. At the first neutral j the argument is convertible to p. Supply a new type L and g:S→L to this argument. These are the introductions on E in the long answer. Keep g and L as local bindings of this occurrence, not global variables in the original program.
2. At the next neutral the answer must be p[L] G, with G=βη g. The p head is D syntax. In the lexical context of G the operand giving L may be a D variable supplied earlier. It has to give exactly L after the assignments, not a term-level simulation of that type.

From the second cut we will obtain S→L ≤ V′(L), where V′(O) is a step from V(O) in the [closed descent](global-deep.md#are-the-resulting-types-smaller). This explains why the same assumption Z(S) ≤ S remains useful at every stage.

### More than two versions before cutting

Use [symbolic generation with separate lookup times](global-phases.md#two-copies-of-each-public-term-slot). Repeated uses of v restart the public type. The part before the cut includes both computations above up to the head p. It is not enough merely to recognize a lexical bare type operand in this part. A bare variable can have actual value L at one visit and a closed compound at another.

Instead give every public argument one version per possible visit **before the second cut**, and one for the rest. Choose a common number of early copies greater than the number of positions in the original finite head traversal up to this cut, counting variable lookups. Use the same number of versions of the permanent v. Each application supplies the whole list recursively. Variables copied into tuples retain the whole list. This includes variable-domain slots for this preliminary expansion. Give each ordinary public lookup before the cut a distinct early entry, across all aliases. Count repeated dynamic lookups even of atomic variables. No sharing of those computations is needed yet. On entering supplied code generate its body in that entry at this visit. Branches of earlier cases are generated at the cases, with the appropriate tuples of references. No ordinary computation starting in an early entry needs two different decisions at the same head occurrence. It executes once, including in a branch reached from that occurrence. A suspension saves the private code with its environment. At a join use the phase of the caller. The initial path has only one continuation at each of j and p. There is no need to evaluate either of two unused copies to arrange this allocation.

At a type application on a public head in this part of the path use the following rule.

* If its ordinary actual type is L, keep the bare operand. It really is bare because a compound type cannot become a variable on substitution. In the formal calculation it also gives L. Induct along the path of variable assignments starting with the fresh L. Private substitutions on one side and public bare choices retain that assignment. Identifications across stored tuples identify equal actual formal types.
* Otherwise use a fresh family, including for a bare operand. A compound private type involving L is in this second class. In the part after the cut the public choices follow the usual rule with bare operands left bare.

At the outside head p its required L is available by the first rule. No family introduced early can erase to L, and after p all type arguments in the external η expansion are fresh at that later point. At the first head j the formal result is the fixed Y. Thus, as in [the check for two times](global-phases.md#checking-the-generation), no case is pending across either head. In particular a formal choice with bare image Y cannot still be waiting on an ordinary neutral j at its own fresh formal result. A private suspension at an early choice with bare image needs no extra eliminations at a join. It can never erase to a required *type operand* at the head p or in the final expansion. This verifies the use of the generation procedure up to and after the two heads.

### The remaining equation

Perform caller omission on the symbolic trace and stop at p[L] G. There is a residual calculation to g. Give erased choices fresh opaque symbols throughout symbolic sharing, with O at implementation. Take the remaining delayed closures **with their environments** before deleting any early version. An assignment can point into an early argument. Retain this actual subclosure even if the enclosing application is discarded. Use the deletion of earlier versions from [the consumer calculation](global-deep.md#removing-the-first-copies). All references needed for later applications are present. Keep Y and L as distinct atoms through symbolic sharing and allocating the guards. No family of an earlier transfer at a nonmixed binder needs to be kept. Either it lacks one sign, or its only possible case was at the early application itself.

Keep the D variables of G as separate inputs with their assignments. The only new point about the permanent context is v. Its assigned post-cut version has no g. Indeed its original syntax was specified before the introduction of L,g at the first j. Later execution of the program for v can receive data from this introduction, through its actual arguments and through a case. A branch using a variable from such a tuple is supplied that variable at the case. Omission of a caller reference substitutes another variable already available in the code at that case. It does not give access to a free g in the fixed initial declaration of v. A copy of v used after p cannot itself execute the surviving first j. In generating the post-cut version, the v closures start in the original fixed context. This applies also if the sole surviving j was under a public call far inside the original term.

Give p,j defaults after stripping the two heads, leaving g free in the residual equation. The new outside term variable g was introduced on E. Apart from v and the fixed terms the variables on D can still come only from the positive proper domains of V. In particular D has no new term input associated with a surviving argument of p before G. The input v can be treated separately from these fields. In the further specialization by copies of public domains, make the appropriate copies of v as well, each in its original fixed context. Its expanded type is free of the D parameters for received choices. After implementing records, substitute its g-free assignments into the decoder itself. They need no information about those D parameters. Equivalently leave v as an additional fully positive input throughout the list calculation. The action on its type is identity, so it cannot contain the surviving g.

For the implemented list equation assign Y=O. At the received D parameters giving L, substitute L also in the lexical code, including at the result of G. Do the analogous substitution for choices defaulted at O. Keep as abstract parameters only the other received mixed choices. The ordinary list equation now has source S→L. The other arguments and terms can use L. All typing here is before any specialization of L. The [strict list proof](global-deep.md#a-sufficient-condition-for-the-consumer-calculation) applies unchanged to this open source. Its required short answer g has no type applications. A type operand involving a new parameter on specialization becomes a compound or a type free in L. It cannot disappear by η shortening. The strict guards are on the remaining received families and use their actual constructed inputs as before.

In detail the signs and direct input counts are read at the original slots. A transfer of L in place of a compound cannot add a negative use of one of the abstract parameters. All nontrivial dependence on those parameters is through earlier declarations and immediate D signatures at their own positions. An input from a retained E family at an exceptional position is still an atomic formal input in the sharing step. The presence of a fixed atom L does not give it any additional eliminations. The interlocutors at a formal case are still on the same side. Thus the specialization of repeated uses, forcing or ignoring and the product replay apply to these fields.

Separation of g gives S→L ≤ V′(L) at a positive field or reduced consumer. On putting L=O **in the types for the comparison**, every formerly bare L now uses the allowed O filling. The earlier choices on the same spine still have their own stages. Every insertion of a variable from the fixed context or the external transfer of L is now O. An expansion leaving such a variable-domain slot single is allowed also if the comparison now has O there. This gives the required step V(O) to V′(O). The open V′(L) continues to satisfy C, since substituting a free variable at these slots introduces no new binder occurrences. In particular this does not require using a split at the closed specialization to obtain a new free result variable. The open retraction itself is what is iterated.

This would give an infinite sequence of steps between closed types, which is impossible. The initial identity gives the claimed reversed sign test.

## Replay on an open argument

Use I=∀A.A→A, i its identity, s=I and

    K = ∀B.Z(s)→(s→B)→B,            run[B] q h = q[B] h
    V(Y) = K→Z(s)→Y
    E j r q = r[Y] (pure i) (λ_.j (ΛL.λg.r[L] q g))
    D v p = v run p.

This checks (1) at the smaller source Z(s)→Y directly. The one site q[B] is called both before and after j. In the second call replacing the body by

    r[I→L] q (λx.λ_.g x) i

fails for p free even though it passes at p=pure z for arbitrary z. With distinct copies one may give the first visit the implementation h (q[I] id) and the second the original run. Using the first for both fails. At the second head p the residual g is supplied at the positive proper domain s→L.

On 4dec3ff plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/reverse.py` (SHA-256 `aedf9c6a8b940280ee650f22576661c6608a5a67654fce6438b025d6d1632657`) passed 14 checks with 284 cached contractions, within the 20,000 limit. These include both reader recovery and iteration controls. Neither reader type meets the reversed conditions. The two syntax checks agreed on 173,442 closed expressions through twelve nodes, with 153,821 meeting the reversed conditions and 729 of these outside the forward class. For example ∀X.Z(X)→(X→I)→X has a deep positive occurrence within a domain and only one direct negative input there. These are concrete checks. No self-split is assumed for I and no general generation algorithm is tested.

Two independent reviews checked allocation across aliases and permanent v, the images of the marked types, retention of subclosures needed at the cut, and the strict test at an open source. These are ordinary arguments conditional on the preceding generation, replay and consumer lemmas.

**Open.** The two orientations impose separate necessary conditions. A single binder with deep uses of both signs can fail both tests. Can the successive neutral heads be used to follow the transfer of a newly bound variable through such a binder, while excluding a return via an older closure?
