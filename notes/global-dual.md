# Eliminating the written type operands on both sides of a split

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7723323304) · local c34543f38578a70519471ecf1986ddcea298c130, main 10c5306.

## Route

The [specialization of the list equation](global-specialization.md) still starts with fields that contain type choices of one party. Try generating **both** parties from their interaction on a variable. Check whether choices have to be shared across the boundary, whether endpoint terms of the whole source or target have to be stored, and which positions can give fields on the different sides. The aim is to bound a retraction using only the two types themselves. Test the unmodified identity, a crossing in each direction and simultaneous private choices inside one another. In particular check that a private continuation can call another private continuation without requiring access to the other party's constructors. Try to force a loss on the repeated type. Pivot after the exploration limit if the resulting bound has no route to arbitrary representations.

## Two separate families

Let S and T be finite System F types. Allow fixed free type variables. Suppose there are terms E(x):T and D(h):S on x:S and h:T respectively, with D(E(x))=βη x at arbitrary x. Allow fixed extra term assumptions, supplying them from b:O if necessary. The following change of programs is in this auxiliary context. Apply it to S=Z(T) or H(T) for the recursion question.

Use signs of occurrences in each whole type separately, reversing at each arrow domain. A term slot is an arrow domain, with the sign of that **domain**. A type slot is a quantifier, with the sign of the quantifier itself.

There is such a pair given by two finite symbolic terms of the following form. Each has its **own** record families as in the [list calculation](global-specialization.md#a-public-description-of-the-records). There are no initially prescribed families or substitutions. Use only variables, the ordinary System F operations, defaults, making a record and eliminating one by its named branches. Terms can be generated with these restrictions.

| Side | Term slots allowed in records | Type slots giving local parameters or local type binders | Slots for creating families |
| --- | --- | --- | --- |
| E | negative T, positive S | positive T, negative S | negative T |
| D | positive T, negative S | negative T, positive S | positive T |

* Neither x nor h nor the fixed assumptions need a record field. Each term slot is a **proper** subexpression. In T insert variables or this side's own family symbols applied to lists of distinct in-scope type variables at free local slots. In S use only variables.
* At ordinary type applications use bare variables or such applications of families. Only type slots in the last column need a nonvariable choice. Defaults, and the eventual implementation of the record operations, are excluded from these restrictions on ordinary applications.
* Each record stores just variables in scope. A case may open a record with extra type and term binders. Its body is ordinary generated code subject to the same restrictions. After implementing the families by sufficiently many finite layers the ordinary System F programs still have the open equation.

In particular the finite records required by this description have no term field copied from a private type operand, even at an impredicative application inside another such operand. The number and arities of the families and the necessary number of layers are not bounded here.

### Proof by following the open equation

Start with long forms. Regard T as the type at the cut between h and E. Start on D with goal S and with h available as a head at T. Start the code on E at T with x available at S. These are permanent variables in the respective code. They can be used again inside any generated branch of that code. The runtime binding of h to E is the ordinary substitution in the equation.

On each side use the [generation instructions](global-specialization.md#symbolic-computation) for the supplier of the list. The ordinary private type assigned to a new family uses the local variables of that side, including any received at public type binders. There is no instruction generating code inside an operand of the other side. A received type is represented by the bound variable, even when a runtime assignment to it is a family or contains a family of the other party.

Follow these two kinds of spines.

1. Along T the first introductions are by E and the eliminations by D. Each term argument exchanges the roles for the domain. Universals add a local variable to the introducing side. The eliminating side keeps a bare instance or introduces its own formal family for a compound, after private substitution. A public arrow domain is therefore received by E at a negative slot and by D at a positive slot. If the supplied argument is itself used as a head by the receiver, the same rule continues in that domain. This gives the T columns, including the new families. Repeated calls to h can restart at the root.
2. Along S the first introductions are by D. For an argument of the surviving head x they start on E. For a binder introduced in such a surviving argument its own use as an output head in turn has its arguments supplied by its original side. Inductively this gives the reversed S columns. These are the external binders of the long answer. If an external head is encountered, its type applications can only be bare. Indeed a compound in the lexical context would remain compound in the answer. No elimination discards an argument of a surviving neutral head. This applies to the entire spine even when more eliminations are waiting from an earlier call.

As in the [one-sided proof](global-specialization.md#following-just-the-needed-calculation), an introduction of a lexical compound goal is present in the original argument at the corresponding slot. This uses the whole original public prefix at a head occurrence, classifying each compound substitution as an atom for this purpose. Copying a binder into a case preserves its declaration and side. Private β steps follow closures. Even if a received variable eventually names an opponent's compound, no operation is generated on that compound by treating the variable as an arrow or universal.

For clarity about cases, suppose the side E has read a prefix whose lexical result is qⱼ(α) for one of **its own** families. It saves the suffix and cases on this prefix. The computation can move to D, open any number of other calls and cases, and return through a variable which D sees as an atom. A case can be answered only by a record of its own family. The symbols of the two parties are disjoint and comparison is by the actual symbolic types **before** erasing to private types. Thus the case here will combine two E contexts, identifying only the type parameters. The same holds for D. An ordinary surviving neutral head is excluded at the pending case by the compound-operand argument. These assertions also follow by keeping the prefix and suffix on a stack. A pending case marks an opaque result type on the stack. Its caller keeps the private suffix and its lexical assignments, while the calculation of the prefix has that formal result type and no access to the suffix. Erasing the annotation gives the original stack.

This establishes the same finite traversal on the composite as before. All accesses to a generated label are by its own party. Fill the unvisited holes and unencountered branches with defaults. Each family signature and the code in each operand now refer only to their own side's symbols. The two sets of [level changes](global-specialization.md#implementing-the-cases) can therefore be constructed separately. Use a common N greater than the total number of cases visited. During the composite reduction one family may have as actual arguments expressions involving the other families. At a change of level **all** such arguments keep their full N interpretation. The transport is on the marked outer occurrences of a declared field. A substitution into an unmarked parameter does not create new marked occurrences. Hence the same path proof works for the two sets together. The result is the original η expansion at S.

Nothing here requires tests on all pairs of possible branches. Conversely any such well-typed pair whose symbolic composite reaches that long answer by a finite sequence of β and constructor-case steps implements a split in the auxiliary context. Here a case on the matching constructor substitutes the stored tuple, using only its declared parameters. There are no other symbolic primitives, tests on types or intermediate η contractions in this criterion. The argument in this direction uses just the record implementation. It does not require known private interpretations of the family symbols.

## Open tests

Write I=∀A.A→A, i for its polymorphic identity, Z(A)=∀R.(A→R)→R and pure a=ΛR.λk.k a. In the following examples each record has a single field and no recursive dependence, so its positive layers are all the same. They test the equations of the specialized code.

### An index itself containing a record

Let K(A)=∀C.(C→A)→C→A. Use S=I and

    T = ∀U A.K(A)→A→(A→U)→U.

Initially take E(x)[U][A] k a m to be

    x[U] (m (k[I→A] (λr.r i) (λ_.a))).

For D(h)[U] y take h[U][I→U] l (λ_.y) (λr.r i), where l[C] f c=f c. For the E replacement use k[Z(A)] (λr.r[A] id) (pure a) inside the same m. For D use h[U][Z(U)] l (pure y) (λr.r[U] id). All four combinations give x on the open input. With both replacements the actual type supplied to k is Z(Z(U)). At E the term field is a:A of negative T, and at D it is y:U of negative S. E can construct its own record under A when the actual parameter is a D record. It need not know this fact.

### A type operand that has to stay bare

Use

    S = ∀X.Z(X)→X
    T = ∀X P.(∀Y B.(X→B)→(B→Y)→P→Y)→P→X.

For E(x)[X][P] m r take

    x[X] (ΛY.λk.m[Y][I→Y] (λz.λ_.k z) (λw.w i) r).

For D(h)[X] v take h[X][I→Z(X)] m (λ_.v), with m[Y][B] l n r=(r i)[Y] (λz.n(l z)). This gives x by both η laws. At E the private choice I→Y can be changed to Z(X), with first function z↦pure z and second w↦w[Y] k. The saved z:X comes from a negative T position. At D use Z(Z(X)) storing v:Z(X), a negative S slot, and read r at Z(X) with identity. Again all four combinations work. But in that last use of m replace g[Y] j by (g[I→Y] (λz.λ_.j z)) i with g the recovered v and j=λz.n(l z). The result has a different normal form at the free input. Substitution of a compound at an external Y cannot be justified merely by providing a section and projection at the chosen type.

## Checks and limit

At c34543f plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/dual.py` (SHA-256 `8e4c48e208575d1988948581cf7b0a296948bcec50a7db923c3a0ee23d69b523`) passed 19 checks with 440 cached contractions. These include the four combinations and separate failures on dropping each side in both examples, the wrong instance, and both Joint and Binary tests for recovery, iteration and the late-slot condition on a separate H candidate. The checker verifies these particular terms, with a 20,000 contraction limit. Independent review checked the signs at S, the matching and nesting of cases, and the restriction of the converse to the stated reductions. These are ordinary proofs.

The two programs have been restricted simultaneously, including the types used at their term arguments. The restrictions apply in the lexical contexts. They do not assert that all runtime operands are literal subexpressions. At S=Z(T), for example, an E record may still carry **all of T** as a positive proper domain of S. A D record may store a fresh term at any leading domain of T. Families with parameters can also create new links between quantifiers. This is why the result alone is not a numerical bound on predicate dependence.

The original question is **open**. Is it possible to remove the extra fields coming from the two outside copies of T by looking only at the part of the calculation *after* the fresh requests, without letting an earlier hidden type depend on those requests?
