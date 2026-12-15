# Using a public argument before and after the answer head

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7724817506) · local 64d1991f869e7ccbb8e37345ac2a4df4e133c846, main 12a416e.

## Route

Use the [terminating relation](global-nesting.md#a-simpler-termination-proof-from-review) with either sign for a mixed binder. An earlier choice can currently be passed as a bare variable at an unrelated position. Before reaching f that variable cannot possibly be one of the fresh operands in the eventual η expansion. Try to give it a new family with its **own** public position. After f a transfer at the very same site can require a fresh variable. Give each public argument two versions for these two times, following a suggestion in review to separate lookups. Test storage through a second case and the need for both copies. Check the terminal result of a sum introduced by the change of programs, arbitrary nesting, and Joint and Binary. If this gives descent, look at what happens when the positive occurrence is deeper than an immediate terminal. Pivot on the exploration limit if reuse still prevents it.

## Statement

Use [mixing in the arguments](global-mixed.md#first-unbounded-exclusion), ignoring the terminal of the spine itself. Consider the following condition on the entire type.

> For each variable mixed in the arguments, all its positive occurrences measured **within the term domains** of its own spine are at terminals of those domains.

Equivalently, count the number of arrow inputs between each binder and each use it binds. If both parities occur at **strictly positive** distances, every odd distance is one. Allow either sign at the binder and arbitrary nesting.

**Claim.** Under a fixed split Z(S) ≤ S there is no Z(S) ≤ T for closed T satisfying this condition. Allow b:O. In particular an arbitrary carrier for the full Z or H law needs a binder with an even distance at least two and an odd distance at least three.

## Two copies of each public term slot

Start with the [separate equation](global-residual.md#the-separate-equation) at Y, f:S→Y and z:S. In head evaluation let time 0 last until the first neutral f is exposed, and time 1 cover traversal of its argument to the long answer z. There is no pending case or elimination on the result Y of this f. A case pending before f would have to finish before this head could be exposed. Keep the initial application, including possible overapplication.

Modify [two-sided generation](global-dual.md#proof-by-following-the-open-equation) as follows. In the public T type alone replace each arrow U→V recursively by

    U* → U* → V*,

where star keeps variables and commutes with universal quantification. This is a change of the public interface in the one calculation. It asserts no conversion between a general type and its doubled type. In particular S and the private operands are not doubled.

* For a received public variable bind two variables x₀ and x₁ with the same declaration after doubling. At a head lookup of x in a piece of code for time i use xᵢ. Supply both copies at every arrow. For each original argument, generate its first version for entry at time 0 and the second for entry at time 1. They start at the same original argument in the same original context. All further public arguments are doubled in each version. Use typed defaults at unvisited positions.
* At a public type application in a piece of code for time 0 create a **fresh family even for an operand which is a bare variable**. Thus every ordinary public choice in this part of the code has its own lexical origin. Include the leading operands. When necessary suspend the private expression at this formal goal and resume it in a case with an empty private suffix. At time 1 use the original rule, retaining bare operands. This applies to choices on the public T interface. At outside heads of the long answer the original rule requiring bare operands remains in force.
* Preserve both references of each public term variable in a tuple. Use the time of the caller for the code resuming a case. Inside the argument of the surviving f start time 1. All arguments of surviving outside heads are handled in time 1. Fixed variables on either side have the same convention as before, with both copies of the leading term variables permanent on E.

### Checking the generation

In the correspondence with the original head machine, both assigned argument closures of a public pair represent the **same original delayed closure**. They can have different generated syntax. This agreement refers to the original syntax and its original assignments. At an introduction consume the two arguments together and retain the pair. At an application push the two closures made from a single original argument. On reopening a tuple keep each pair intact. When the machine needs an original variable as a head, it is now in exactly one of the two parts of the calculation. Thus only the corresponding piece of code is entered. This is an invariant about the two typed derivations along the trace. There is no erasure on arbitrary unmarked System F types that contracts two equal domains.

Every entry into an ordinary supplied term argument is by a lookup of its receiving variable or a copy of that reference. A copied variable is passed through a tuple as a reference with no evaluation of its own. Public results are read to the end of the original spine before any private suffix. A public argument can wait across the first f, with both entries available. The supplying call has already determined every type choice of the prefix. In a private join we follow the private closure with its original assignments. A case resumes in the time of its own site because a pending case cannot straddle the transition at f. No decision in reusing generated code depends on whether the visit has different dynamic type assignments.

The new bare choices require checking the argument about surviving neutrals. Every type choice actually supplied before f has an ordinary image with no free variables other than Y. This includes every execution of a time 0 family, with its own actual parameters. After f the type operands of the required η expansion are variables freshly bound in that expansion. A surviving use of a time 0 family as a type operand, either directly or through a bare variable, cannot give one of them. A compound cannot do so either. As in the original proof this argument is made successively at surviving heads, whose arguments then have the prescribed external types. The first f itself has fixed bare answer Y, distinct in the formal syntax from a family even if its private image is Y. Thus no surviving outside head can leave a case unanswered.

At a literal goal with bare private image, suspension does not require an original introduction. Save the private term as it stands. On selecting its branch use the stored expression with the caller's empty suffix. Identifying the type parameters suffices. A case with empty suffix can be joined without any private β step, but pushing it required a public head visit. Each such public visit follows an original visit to a variable with its closure, or the initial application. There are finitely many, including when private variables are followed without any elimination. Duplicating a supplied closure does not cause a lookup of the unused member. This gives a finite generation by the same traversal argument. Defaulted branches can be left out of the trace. An application in one of the two parts may be used many times.

The [mark argument](global-mixed.md#tracking-one-execution) applies to the doubled public prefixes. It does not use nontriviality of the private suffix. Perform caller omission on the whole marked symbolic trace, retaining both references until this substitution is completed. This keeps the inherited references on the way to f. The next step cuts the resulting calculation.

## Stop before implementing the records

The following simplification came from independent review. The first attempt was to project one-sided result choices to the caller's answer as in [the mixed test](global-mixed.md#moving-a-case-to-the-constructor). This risks passing an unrelated actual type to a slot. It would also require treating some deep positive occurrences even when that binder had just one sign in its term domains.

Instead stop the symbolic calculation exactly at f J, keeping delayed assignments. Consider just the remaining calculation

    J[assignments]    →*    the long answer z.

There is no need to implement the part before f. In particular we already have the assignments that resulted from each earlier record elimination. This does not require representing a tuple by its fields on arbitrary inputs. It uses only the finitely many actual constructor steps in the symbolic calculation.

A time 0 family at a binder **not** mixed in the arguments has no matching step in this remaining calculation. If one sign is missing in the whole body this follows from [the two signs](global-mixed.md#one-origin-for-both-signs). Otherwise the only positive occurrence in the body is the terminal of the very spine making this choice. Its only possible case is the one on that application itself. Each execution of this site is in time 0. No such case is pending when we expose f. In particular a time 1 constructor argument of this application cannot be forced by a later execution of the same case site.

Replace all such families by O simultaneously in the residual calculation, with constructors and cases defaulted at the translated types. Use the same change at all families without a matching step in this calculation. The retained steps still give the answer. In doing this keep the lexical assignments, make the uniform type substitution in both code and assignments, and leave the substitutions for omitted entries in place. Every remaining time 0 family therefore originates at a binder mixed in the arguments.

The remaining time 0 families have the following property. Each literal constructor site is immediately after the introductions of one term argument of the very application creating the family. This follows from the sign argument and the bound on positive occurrences, with separate positions for both copies. After omission its tuple is just the telescope of this argument. This holds even for an argument entered only in time 1. Its outer choices and the declaration of the head were fixed by the time 0 call. Entering the argument needs only introductions before the literal goal, without executing any time 1 application inside it. The tuple has no field from the outside S.

The time 1 families need no such restriction. Implement all remaining families by [finite replay](global-specialization.md#implementing-the-cases) starting at the residual equation, at a level exceeding the remaining number of case steps. The path proof starts with empty decorations. In particular we have ordinary assignments to the lexical variables of J at full level. On D only these assignments can mention z. A stored term reference received in time 0 is still a reference to an original public binder. No type choice made exclusively in time 1 was used as an assignment before f. Separate z by term assignment in the resulting equation, as in [the first extraction](global-residual.md#extracting-the-domain), giving S ≤ V[W] for a positive proper domain V of the doubled public type. Specialize Y=O.

## The fillings and the decrease

Use the [allowed sets](global-nesting.md#a-relation-on-closed-types) on T*. The W have the allowed types, at their **own** slots.

* In a declaration at an introduction the free slots were determined by the earlier public prefix assignments. When a public variable is used as a head its original declaration is retained. Newly supplied choices are assigned to the corresponding type slots of that subexpression. A copied declaration through a tuple retains its original positions. The identifications at a case equate only parameters with the same actual symbolic arguments, preserving their actual assignments. When reading these assignments in a lexical view, variables can stand for choices of the opposite side. At time 0 **every new transfer**, even of a variable, got its own symbol.
* In a retained time 0 signature all the fields were determined by the head declaration and the choices on that prefix. Earlier local parameters used at free positions in the fields represent choices at strictly enclosing spines. A choice on the current prefix itself was given a literal symbol. A parameter listed in the caller context but unused at these positions contributes nothing to the field types. No literal in these declarations takes an index newly bound by this particular telescope. All actual earlier parameter types at this site were assigned before f. A time 1 choice cannot be a dependency of the signature merely by entering a time 1 argument of the prefix.
* Induct down spines for inherited assignments, simultaneously on level for literals on one spine. At level zero O is allowed. At a positive level the sum has at most one handler per doubled producer. Its telescope keeps its own binders, with earlier free positions filled by O, by the inherited allowed types or by literal choices at the preceding level. In particular the parameters may keep full level when the latter changes. The finite stage rule admits this type. This proves the assertion for the full-level variables in J. A time 0 choice given O after cutting at f also meets its rule.

Here are details of termination with doubling. Allow a step from any closed type to first make any finite positive number of copies of each term domain, expanding the copies independently inside, and then take a filled proper domain as in [the simplified termination proof](global-nesting.md#a-simpler-termination-proof-from-review). Permit either sign for that domain for this termination argument. A good closed type remains good on expansion alone because expansion is transitive. Expanding an arrow into siblings preserves maximum depth counted in arrow inputs.

Use induction on that depth for a schema with arbitrary good closed insertions at free occurrences. After expansion this is the expanded schema with good expanded insertions. For a new sum the terminal R is nonmixed. If that sum is expanded before a step, each expanded handler with R replaced by O is an expansion of a good type by the smaller-depth induction applied to the original handler with the earlier choices and terminal O. The stage and enclosing-spine inductions give these earlier choices just as without copying. Every step selects such a handler or makes a step inside one. A closed insertion joining a spine stays independent of all prefix choices, and conversely, even after expansion. This establishes the same induction and proves termination.

The actual step selects a positive proper domain. The condition of the statement is preserved. All existing bindings retain their use distances on passage to domains, duplication of sibling domains and insertion of closed types. At a joined spine the insertions are closed in both directions as far as binder occurrences are concerned. In a new sum the answer has just distances zero and one. In each handler the terminal that has been replaced was free in the handler. Its local binders keep their uses. Induction on the formation of the allowed fillings therefore proves preservation.

Composing the fixed Z(S) ≤ S with S ≤ V[W] would give another split, into the type reached by this step. Iterating contradicts termination. This proves the claim.

## Tests and status

For the first test use I=∀A.A→A and s=∀B.I→B→B. Take T=∀A.(s→s→A)→A,

    w[B] r x = r[B] x
    E p[A] k = p[A] (λz.k w z)
    d v j = v[Y] id (f (ΛB.λr x.j[B] (ΛC.λy.v[C] r y) x)).

The list Y,d gives p[Y] f. The single site r[B] in w is used both at Y and at a fresh C. To check the two copies explicitly put I*=∀B.B→B→B. In the first version of w use r₀[I] id id and open that at B with x₀. In the second version use r₁[B] x₀ x₁. At the first visit use I for the outer choice too, with both I* arguments the first projection and both values id. Open the result at Y and the application of f. At the second visit supply the function ΛB.λv₀ v₁.r[B] v₁ for both r slots. Supply y in both value slots. The required answer holds before and after cutting at f. Using the first version for the second visit leaves the free r instantiated at I instead of C, which fails both equations.

A separate mixed example takes s=I→I and the public type

    ∀A P.(I→P)→(P→I)→(∀Q.(I→Q)→(Q→I)→A)→A.

On g,h,k of the indicated types the encoder sends p[A] the function λz.k[P] g (λq.z(h q)). The decoder chooses P=I with both identities and k[Q] l r = f (λx.r(l x)). This recovers p[Y] f. Here the bare choice P at the negative Q can also be implemented by Z(I), sending pure as the first argument and using q[I] (λa.z(h(g a))) for the second. Dropping the field fails.

On 64d1991 plus these additions, Python 3.13.13, `python3 -B experiments/global-projection/phases.py` (SHA-256 `60a6989e266f1cf9114ea3b963bca97d6fb7fec277bd6910c714560f6a04ed49`) passed 14 checks with 321 cached contractions. The 20,000 limit did not intervene. The concrete checks are on these examples, not a generator for the proof. Joint and Binary pass their actual reader recovery and iteration equations. Neither reader type belongs to this syntactic class. The [menu](global-menu-game.md) and [return](global-fresh-result.md) exclusions for Z still apply to them.

Two independent syntax checks agreed through twelve nodes on 173,442 closed types. Of these, 166,389 satisfy this condition, including 90 outside both preceding mixed classes. The test of preservation under doubling was made through ten nodes and on the nested and packet examples. Independent reviews suggested separating the uses and cutting the symbolic trace, and checked phase selection at lookup, the paired environments, the empty suffix, and the decrease. The argument is an ordinary proof conditional on the preceding generation and implementation lemmas.

**Open.** With a positive use deeper in a term domain, a surviving constructor can lie inside a second call. A stored declaration can then come from another part of T or even from the new exterior inputs of S. Does the position of the **consuming** case limit the declarations that actually have to cross?
