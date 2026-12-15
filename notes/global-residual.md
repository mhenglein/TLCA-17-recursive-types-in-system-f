# One positive domain after the first continuation

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7723475623) · local 907f3e1868d83b6c49bd389936006c0f989f2a80, main f523ee1.

## Route

The [two-sided specialization](global-dual.md) of Z(S) ≤ T still allows storing an arbitrary S in one record. For the recursion problem S=T. First isolate one use at arbitrary p, then specialize the continuation to one sending z:S to its handler. For this one equation z can be a permanent variable on its own side. Look at the first surviving use of the handler on the opposite side. Ask whether its entire input comes through one proper positive domain of T with records of proper domains on both sides. Check the possibility of a case consuming a result overapplied at a private type, and the adjustments to stored functions needed at a lower level. Check both actual reader computations. Pivot if no loss can be obtained from the finite description.

## The separate equation

Let S,T be arbitrary finite closed types and Z(S)=∀A.(S→A)→A. A split Z(S) ≤ T implies, in a context with b:O, the following equation at independent Y, f:S→Y and z:S.

    t(z) · Ω(f)  =βη  f z.                                        (1)

Here t(z):T is independent of Y,f. The single elimination list Ω on T is independent of z. Indeed [isolate the application](global-cps.md#route) on **open** p:Z(S) first, replace auxiliary terms by defaults, and then take p=ΛA.λk.k z. This order is essential. A decoder allowed to apply f to a whole value at T would not give (1).

Write the leading slots of T as type variables A and term variables k with their domains, in order, up to result Aᵣ. Read t in long form and start under those introductions at a term with goal Aᵣ. Side E has permanent variables z,A,k. Side D has permanent Y,f and supplies the actual leading arguments. There may be a tail of eliminations after the last leading argument. All fixed auxiliary assumptions are shared and can be given defaults.

### Result

If (1) holds, **S retracts into one positive proper arrow domain of T at an actual instance**. With signs from the root, such a domain is at least two arrow domains down. More precisely, take that subexpression V with the variables bound above it free. Fill these by Y or by finite record families applied to previously filled arguments. The filling is fixed before any argument of the resulting S is introduced. In addition to the type variables of the current declaration one may use Y on D and the leading A on E. The following restrictions apply to the fields of all records, with signs read separately in S and T.

| Owner | Domains from T | Domains from S |
| --- | --- | --- |
| E | negative, **excluding leading slots** | proper positive |
| D | proper positive | negative |

Use the [same lexical convention](global-dual.md#two-separate-families) for substitutions. In particular a negative T field on E is at least three arrow domains down. There is no field at the whole S, at S→Y or at a whole leading term slot of the public T by reason of that slot. At S=T a negative external S slot can still have that last type. The bound concerns origin.

### Keeping the leading assignments out of the records

Generate the two sides of (1) by [the two-sided procedure](global-dual.md#proof-by-following-the-open-equation). At each leading type slot D supplies Y for a bare operand, otherwise a new family with private interpretation that operand in Y. In the latter case at the result, begin with a D case on the application to the leading slots, with the actual tail as saved suffix. At result Y there is no tail. The proper public interactions still to generate start with the bodies of the leading term arguments on D and the body of t on E.

Use the permanent variables also inside every branch of their own side, omitting them from the stored tuples. In particular the leading A and k are available in every E branch since we started under all those binders. For passing from one piece of generated E code to another identify the same global context, in addition to the declared family parameters. The required private type at a join is still identical. The E declarations can use the A as extra parameters fixed throughout this generation. In the composite their actual assignments only involve Y and D's leading choices. A level change of an E family leaves those parameters untouched.

Only proper internal T slots can now introduce new variables. After exposing the surviving f on D, its argument has goal S. Its leading introductions are on D, while the first occurrence of z is on E. Their further spines obey the ordinary external signs for S. Every occurrence of f or z reached as an ordinary neutral survives. An operand containing a family cannot occur in those neutral spines. Thus the finite-trace argument applies at the short result f z, giving the indicated record signatures and a symbolic calculation to its long form. In particular the result is still available if the leading result operand was compound and f was originally in the tail.

### Extracting the domain

Stop at the head f with its single argument J, without reducing inside J. This is a D head in generated code. Its lexical term variables other than the permanent ones can only come from positive domains of T. Indeed no introduction inside the output S has been visited. Each binder freshly received on D therefore comes from a public arrow below the leading slots, and a variable in a D case branch is a copy of such a binder. For the latter assertion follow the actual constructor occurrence. Even when a label can be used again later with external binders, all entries received **on this visit** were available before f. The same observation for type entries shows that the actual substitutions are made from Y and applications of families to earlier choices.

Now implement the symbolic calculation at a common sufficiently large level N, budgeting also the steps after f. Keep the path decorations from the [finite replay](global-specialization.md#implementing-the-cases) on the part up to f. Each term slot in the lexical context of J receives an actual term at the declared type with its actual substitutions at N. A map acquired by the field on reopening a case is part of that term. Both ends of every such map are at N. No inverse law on unknown inputs or projection from an arbitrary Church element is needed.

More explicitly, use delayed substitutions on the generated code before the first f. Each β step gives an assignment to the entering binder, possibly with a map pushed onto its argument. Each opening of a record likewise gives one assignment for each tuple variable, with the shifted maps and final increase to N. A stored entry is a variable, so copying it this way needs no inspection of the value to which it was previously assigned. Unvisited syntax in a lexical body is unchanged apart from its assignments. In particular there is no new reference to z in the D text of J. The level changes themselves do not use z or f. Since the head f has family-free type, there is no nontrivial decoration remaining on that head. Continuing the replay now proves

    J[actual assignments] =βη z.

For instance this follows also by comparing normal forms under the free neutral f. Set f to a default afterwards. Separate the copies of z by the assigned term slots of J. Only one free name can survive in the short answer. Supply defaults for the others, and abstract the selected input of J. The term assigned to it encodes z and the abstraction decodes it. This proves the result at V, allowing the remaining parameter Y or specializing it to O.

## A field with a public introduction

One can require the selected V to start with an arrow or a universal **before substitution**. This needs a different choice of the domain. It need not be one of the variables already in scope at f. Follow the calculation into its argument J by supplying the full fresh list Σ of S. It reaches a head z with arguments convertible to Σ entry by entry. In particular at least one type operand at that z is a fresh type variable, since S is closed. Throughout this part keep the pending list, even when the head at which a term is entered has a compound private result.

Consider the literal occurrence of z reached in **generated E syntax**. Track its lexical ancestors in that dynamic instance, keeping the environments of the supplying code. At a lookup trace the selected closure in its old environment. At a case on a constructor, the selected branch is code of the caller with the appropriate tuple added to its environment. A variable coming from the tuple is still traced to its own supply. In particular one does not identify all the code used to compute a case argument with code lexically surrounding the selected branch.

Say an assignment is independent if, on unfolding it with its own assignments, it is free of the fresh variables of Σ. Count dependencies in types too, excluding the pending stack. The global E assignments are independent. The final operand at z is not. Consider the first binder on this lexical path with a dependent assignment.

* It cannot be an entry opened by a case. With independent assignments up to this point, the scrutinee has no fresh variable. The computation of that scrutinee down to its constructor takes place without using the pending continuation of the case. All entries of the constructor after unfolding are therefore independent. Keeping unused **stored** variables as actual arguments of the constructor here matters.
* No binder supplying an outside argument of a surviving z has yet been entered. D's own outside introductions in J are not introductions of E. Private binders have been removed from the generated code.

Consequently it is an E introduction on a positive public domain. Take the beginning of the spine of this domain in that instance. Its entire supplied closure G(z), including the assignments at its formation, is independent. This need not say it was evaluated before the call to f. In the replay, actual level changes within the assignments can use only their type parameters, the fixed context and b. One can carry the independence test on the decorated assignments including all map annotations. At a case with these assignments independent, the additional maps and the increase of level for the resulting tuple use only the same independent data.

Stop immediately before using this closure as the head, with all earlier substitutions made and any outer transport kept on the stack. Its actual type is the stated V instance. The calculation on its pending list yields z applied to Σ up to conversion. Factor this equation by keeping z inside the head closure, and replacing the other occurrences in the pending continuation by a different name. The head z selected by the computation is the one in this closure, by the lexical choice. Identifying the two names cannot create a redex in short normal form. Hence on abstracting Σ the result before identification was already the first name. Default the second, and abstract the entire independent head closure as a single input. This gives the required retraction. In this argument a pending continuation can include cases before the final implementation. After implementation they are ordinary lists of eliminations with branch handlers as arguments.

In fact stop just before the first dependent binder itself. This gives a retraction even into the remaining **suffix** of the domain beginning there, with earlier independent assignments already made. As pointed out in review the first dependence may be a term argument. A term can bring a record containing a type.

## A term that carries the first fresh type

Use I=∀C.C→C and

    S = ∀B C.B→C→C
    R = ∀A.(∀B.B→A)→A
    K(A) = ∀P.(∀B.B→P)→(P→I)→A
    T = ∀A.K(A)→A.

Define the two operations

    store[B] y = ΛA.λk.k[B] y
    run(z) w   = w[I] (ΛB.λy.ΛC.λv.z[B][C] y v).

The encoder and the argument of the decoder are

    E(p)[A] k = p[A] (λz.k[R] store (run(z)))
    d[P] s r  = f (ΛB C.λy v.r(s[B] y)[C] v).

Then E(p)[Y] d gives p[Y] f. In the separate calculation the selected positive domain is P→I at P=R. Its first binder w receives store[B] y, which carries both the fresh B and its value y. On opening this tuple one obtains the missing B. In particular a retraction through R→I is given by run and the argument of f in d specialized at R and store. Replacing the tuple by the default at R fails.

A failed variant checks the boundary of (1). Instantiate E at I→Y with an argument returning a constant function of type I→Y around the same f application. Finally supply the identity term of I. This **does** give f z for the specialized input, but fails the open equation since the original p is now applied at I→Y. To test an actual tail on a split instead, send E(p) into Z(T) by pure. Open this extra layer at I→Y with the function on u:T returning the constant function with value u[Y] d, and supply the identity. Both equations now hold. An arbitrary observer allowed to use the whole result without such a list would not justify the proof.

## Checks and limits

On local 907f3e1 plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/residual.py` (SHA-256 `b5e634a7122ae623eab43597c1b227402a230dfaf96c01b0c31992cb8123593f`) passed 14 checks with 367 cached contractions. They include the specialized and open equations in all three cases with the stated failure, the extracted retraction and its negative control. Joint and Binary still pass their actual reader equations for recovery and iteration, and the separate H candidates meet the late-slot test. Observing a constant reader at an arbitrary carrier handler gives a **z** head on E. It gives no equation with a free **f** head on D as required here. The normalizer limit is 20,000 contractions with a timeout inconclusive.

Independent review checked the pre-f assignments including level adjustments. A separate review checked the first dependence proof and suggested the suffix formulation. These are ordinary arguments. There are two conclusions, one about an actual term available before f, and one about an independent closure which may only be entered afterwards. They need not select the same domain.

The original question remains **open**. For Z(T) ≤ T this is a retraction of the entire T through an instance of a non-atomic positive proper domain of T. All record fields are proper domains as well. An instance can still contain large linked families, and the later calls can still require record fields from the external copy of T. Can a positive domain absorb the entire source when the two sides have different knowledge of its enclosing type choices?
