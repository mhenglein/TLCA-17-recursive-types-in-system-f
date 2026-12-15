# Waiting for the caller of a private value

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7723036013) · local 9cf212180d221f1ec89b6b906fdc605827d02628, main 10c5306.

## Route

The [private function counterexample](global-environments.md#where-the-cost-moves) puts arbitrarily large types into records by storing arguments of private functions. Open a stored expression only when its caller has been determined. Use the open equation to avoid implementing anything outside the calls needed to normalize the answer. The aim is to bound what can be stored by types already visible in the problem. At an arbitrary carrier one would need to prevent reusing this information to reproduce a whole type.

Check actual term and type substitutions first. A private type chosen inside a callback can have different meanings on different calls. Test private polymorphism, reuse at distinct types, the expensive private function and the reader controls. Stop or pivot on the exploration limit if the only bound is on a single attempted implementation.

## A public description of the records

Take the [list equation](global-environments.md#a-change-of-the-hidden-types) for arbitrary finite types and programs. Side D supplies aᵢ(x):Fᵢ(W) and side E has c(P,h):U. The result c(W,a(x)) is βη equal to the free x:U. First substitute any Wⱼ that are bare type variables into c and F. Keep fixed type variables free. Use b:O as needed.

For the remaining P take a finite family of formal symbols qⱼ of finite arities, initially one nullary symbol per Pⱼ. Additional symbols will be introduced at particular type applications. A record for qⱼ has this specification.

* Use its distinct type parameters α and a telescope Γ of further type and term variables. A term variable can use fixed types, the parameters and earlier type variables of Γ. Allow a finite choice of such records per symbol.
* Each term type in Γ comes from an arrow domain of a field Fᵢ or inside U. Replace free local type variables there by variables or applications qₗ(β) to **distinct variables** already available. The original free P become the nullary symbols. Use subexpressions before substituting any compound private operands. No q application occurs inside an argument of another in these declarations.

Set L₀,ⱼ(α)=O. Let Lₙ₊₁,ⱼ(α) be the Church sum of the indicated tuples Γ with qₗ(β) replaced by Lₙ,ₗ(β). For zero records use O. This is finite simultaneous recursion on n. Each family is just a type template with ordinary substitution, without quantification over type functions.

**Ordinary result.** For some specification and N the conclusion is

    c(L_N,a′(x)) =βη x,           a′ᵢ(x) : Fᵢ(L_N).                (1)

Supply only the original coordinates to c. Thus U retracts through **one** Fᵢ(L_N), by [separation of input copies](global-environments.md#layers-with-functions-in-both-directions). No type in the new signature has to be copied from the body of a private function.

## Symbolic computation

Use β-normal η-long starting programs with distinct bound names. Follow head evaluation to the long answer x, continuing into its arguments. At compound goals expose introductions and at atoms the neutral head with its arguments. Delay substitutions by recording the original supplied closures in environments.

Side D has a private view Wⱼ(α) of qⱼ(α), a compound type with only parameters and fixed variables free. Erasing q by these expressions gives the private types. Each generated piece has public target T, private expression t at its erasure and an environment of public binders. Their type variables are distinct indeterminates, with actual assignments held separately. In particular a lexical goal which is a bare variable stays bare for generation, even if the runtime assignment is an arrow. Initially use the given fields with just x and fixed assumptions.

1. If T is qⱼ(α), stop immediately. Give this occurrence a label s. Save t as the private code for s. Take as Γₛ the whole public environment excluding x, fixed assumptions and the type parameters α. Output a constructor with these arguments and formal result qⱼ(α). Do not descend through any private introductions of t.
2. At an ordinary arrow or universal of T copy the introduction of t. Put its binder in the environment with the public type and continue.
3. At an ordinary atom A perform private head reductions with public variables left abstract. At a public head y read its eliminations along its public spine. At a type slot keep a bare operand unchanged. For a compound operand B create a new symbol qₗ with parameters the current public type variables and private interpretation B. Apply y at qₗ with these parameters. Generate its term arguments at the successive public domains from the corresponding private arguments. If the public result is A this gives the answer.
4. If the prefix ends at qⱼ(α), the remaining eliminations δ are private. Case on the public prefix, with answer A. For an encountered constructor s from step 1 identify **only its type parameters** with the arguments α here. Add all its other stored variables to the current environment, renamed apart. Continue at A with the private expression

       tₛ · δ.                                                    (2)

   Use the saved environment for tₛ and the caller's for δ. Perform all private head reductions in (2) before any further decision to store a value inside this computation. The private types agree at Wⱼ(α). No test of the index at runtime is needed.
5. At x and the binders of its surviving arguments, only the bare type operands of an η expansion can occur. Process the term arguments at the indicated subdomains of U, treating their new binders in the same way. Other free heads cannot occur in the answer. At any unused goal one can supply a default from b.

Keep E unchanged at the formal symbols. E cannot itself open the records. It can instantiate a universal with an expression involving abstract symbols it has received.

A variable y received in a field or a public argument has an arrow domain from a field with enclosing substitutions. Across a case keep its **declaration at the introduction**, with the stated renaming. Free parameters of a new B are public type variables or fixed variables because private bindings have already been substituted. Reading subsequent public domains inserts these applications or bare variables. At a binder of an argument of x the declaration comes from U with bare substitutions. This verifies the shapes claimed for the records, provided the computation can be followed as stated.

### Following just the needed calculation

Use an ordinary typed head machine with delayed substitutions, and generate the new syntax on demand. A term argument can be left as a typed hole in its lexical context until looked up. A case needs a branch only when reached on the corresponding label. When two copies visit the same hole generate its body once, in the original lexical context. Keep the actual runtime arguments separate from this code.

Here are details of the correspondence.

* In private code, maintain the original long occurrence with its private substitutions, plus any additional pending eliminations. A private substitution can be kept in an environment until use. Its free public variables retain their own declarations. Erasing the public variables by their actual assignments recovers the original closure. Each copied introduction and each private head operation is then the original operation. Applied at the head, an introduction binds the corresponding argument with its old environment.
* Entry to a D field is at its original long expression. For an entered public arrow or universal, the constructor is **already in the original goal**, so the introduction at step 2 is present. This assertion propagates down its result spine up to a variable. At an occurrence of a public variable, its original long eliminations include every position of the public prefix. Indeed its declaration came from the corresponding original introduction. A bare variable of the public type can become a compound private type, and this can add eliminations **after** the prefix. At each type application within the prefix use the operand **after private substitution**. A compound now gives a formal atom. Consequently a compound public domain on the prefix still has its constructor in the original domain of that occurrence. Its term argument is an original long expression there. This proves the introduction assertion at the next entry. In particular no general preservation of long form under impredicative type substitution is needed.
* Head movement through private variables follows the supplied closure, which keeps its own original long occurrence. At a private join the two types agree by ordinary private typing. At a public join the symbolic types agree as well, by the public application and introduction rules. Stepping through E is just ordinary typed computation with the q symbols as opaque type constructors. Thus a pending private suffix δ at a public result qⱼ is held exactly where step 4 put its case, while the actual computation continues on the public prefix. Several such suffixes can be pending, in stack order.
* More explicitly, erase the symbols at their private interpretations, erase a constructor with its arguments to the saved private expression at those assignments, and erase a case on a term to that term followed by the saved δ at the caller's assignments. In this description keep the saved code in D holes until expanded. The erasure of a generated public head with a case is the original application. When the prefix produces a constructor, its formal result and the expected formal result are equal **before erasure**. A family name has no reduction rules, so the two indices are equal argument by argument. Step 4 resumes exactly the two pieces of the original computation. The parameters that are identified are distinct variables on each side before taking actual assignments. Actual assignments can identify further variables or be compound, which requires no identification in the generated branch.
* No other answer can intervene at a pending case. The formal atom excludes an introduction. After following all bound values a neutral ordinary head would be free or introduced in the surviving output. Its type there is free of q, since the required answer is the η expansion at U. To return a q it would therefore need a type argument containing q. After erasure this argument is compound. An ordinary neutral head keeps that argument even on applying further pending suffixes and normalizing its term arguments. This contradicts the required answer. Equivalently, work from the root of the answer down. At the first neutral output, erasure must give exactly the head and type arguments of the corresponding η expansion. None of its type arguments can contain q. Hence all its term arguments have q-free expected types for the induction. The same argument forces the bare instances of step 5. Each compound domain at such an occurrence already had its outer constructor before the type applications, since their operands remain bare. It has the long argument required in step 2.
* Whenever step 3 reaches y its application is processed **once** in that piece of code, also if the same prefix must later serve different assignments. Deciding what to do uses only the private substitutions and the lexical public types. At a case the continuation code is fixed for the pair of that case and the encountered label. The merged environment has a separate entry for each nonparameter binder of the label, even when both pieces actually use the same value. This permits reuse without testing any run-dependent equality of arguments.

The actual computation is finite by strong normalization, including the traversal of the finite long answer. Only finitely many delayed lookups separate contractions, since bindings point to earlier environments. Private contractions, public applications, introductions and argument visits above follow this computation. Pushing a case occurs at the visit to a public variable with private suffix. Stopping at a constructor and joining it consumes such a case. These extra operations cannot give an infinite sequence between machine steps. In particular a constructor does not recursively visit its own stored code. There is no need to explore the closure of **all** compatible case and label pairs.

This gives a finite symbolic expression. Retain the visited branches and fill the remaining holes and branches with defaults at their public types. All the symbols and lexical contexts are now fixed. This expression has a finite β and constructor-case calculation to the required long answer. Every use of a previously unexpanded hole has the same calculation available after it is filled, by substitution. One may trace the visits with a fresh argument for every surviving introduction, so that no reduction inside a discarded argument is needed.

### Implementing the cases

For each family define the two adjacent changes of level dᵢ and eᵢ at its own parameters, just as in the [mixed replay](global-environments.md#layers-with-functions-in-both-directions). Use b at zero. At positive levels eliminate on a constructor and transport its fields one level below, preserving its label. At each qₗ(β) use the corresponding maps for l at β. Keep all type arguments intact.

Choose N strictly greater than the number of case steps of the finite calculation. Implement each constructor by building its tuple at level N+1 from the arguments at N, then applying d_N. Implement a case at N by Church elimination on the result type of the case. In each branch raise the fields from N−1 to N by e with d as reverse, then run the generated branch at N. This is structural recursion on the finite syntax of generated code. A saved private function is not needed at runtime.

To justify the open equation, use [per-occurrence paths](global-environments.md#why-a-level-change-need-not-cancel) of level changes. A decoration acts structurally at the marked q applications, with paths from N back to N and reversal on arrow inputs. A type substitution gives empty support to everything in the inserted operand. In particular the parameters of a marked q are left intact, at their level N interpretation even when the surrounding family changes level. Every new transport on a record field comes from a declaration in which the q applications have only variable arguments. Thus no transport ever needs to act **inside** a q application, even when an actual supplied parameter itself contains such applications.

Push maps past ordinary eliminations and perform the original β steps with these decorations. At a case on a constructor, that constructor travels from N+1 down by d_N and then through any paths on the scrutinee to N. The same label is exposed throughout. Its fields acquire paths shifted one level down followed by the increase from N−1 to N for the branch. After r previous case steps the minimum on every path is at least N−r, so no trip to be eliminated can lose the constructor. The new paths have minimum at least N−r−1. In the final long answer the typing uses no formal symbols and every residual map acts as identity. This proves (1), without any equation for arbitrary Church elements.

## Tests at the two kinds of type substitution

In concrete instances one can omit unused binders from a record when its body and the new implementations of its branches do not need them. The following checks give the resulting types and terms directly. They do not implement the general generator.

### A private substitution can turn a bare operand into a compound

This example came from independent review. Write I=∀Z.Z→Z, i for its identity term, T=I→X and W=∀B.(B→X)→B→X. Use fields W→P and P→X, x:X, and c=h₂(h₁ l) with l[B] g r=g r. At P=W use

    a₁ y = ΛB.λg r.y[B] g r
    a₂ w = w[T] (λr.r i) (λ_.x).

After the outer case the application of y is at **T**. Keeping the original bare B here would miss a new private choice. The outer record stores y, so P can be Z(W). The inner record needs no argument, since the only surviving variable of the stored code λ_.x is x. It can use I with value i, with branch on this value returning x. Explicitly, use a₁ y=pure y and a₂ w=w[X] (λy.y[I] (λ_.x) i). The apparent elimination of the nullary record has been evaluated on its actual constructor.

### The same code at different parameters

Use x:I. Let V(A)=∀T.(T→A)→(T→A)→T→A and take one field ∀A.V(A)→A→A. Use the field

    h[A] l y = l[I→A] (λr.x[A](r i)) (λr.r i) (λ_.y).

Let l₁ and l₂ select respectively the first and second functions, applying it to the last argument. The consumer returns

    ΛB.λz.h[B] l₁ ((h[I→B] l₂ (λ_.z)) i).

This is x by βη. The inner private type can be replaced by Z(A), storing y and changing both uses r i to r[A] id. The same record template is used at B and I→B. No identification of these two actual types is admissible.

There is also a reason to keep bare forwarding. In the simpler consumer ΛB.λy.h[B] (pure y) with h:∀B.Z(B)→B one can use h[B] g=x[B] (g[B] id). Every implementation of this consumer's equation has to use a type mentioning B somewhere in a call to g, after local substitutions. Specialize x to i and give each use of the supplied pure y on the head path a different fresh input yⱼ. Identifying them recovers the original head path. One of them survives as the final head. At the generating call g[R] t its own yⱼ was absent from t and the remaining pending arguments. Therefore B retracts into R by yⱼ↦t yⱼ and that remaining list. Supply defaults for earlier names and remaining uses of g, which preserves the head calculation. If B were absent from R, assigning first total then bottom-only at B with the raw graph fixed would contradict the retraction. This last observation, also suggested in review, does not force compound choices.

### Opening the expensive private function

In the [countertest](global-environments.md#where-the-cost-moves) the outer stored expression only needs m:P→X. When opened, s has the actual argument i(y), so the inner site needs only y:X. At the next opening e(i(y)) receives its two private arguments and returns y. Thus for **all** the displayed depths use the layers

    L₀ = O             Lₙ₊₁ = ∀B.((Lₙ→X)→B)→(X→B)→B.

The branches at level N return x applied to the raised m on a record storing y, and the stored y respectively. The file tests the actual d and e maps here. In particular the ability to increase a level matters even though no complicated type is left.

## Checks and boundary

On Python 3.13.13 at local 9cf2121 plus these additions, `python3 -B experiments/global-projection/specialization.py` (SHA-256 `09daa5f58b488a465c1b63d27b5f1f9527a6aa1101ee7af44cd8a2968e8f4873`) passed 21 checks with 475 cached contractions. The first two examples agree on their open targets and lose them when the inner case or stored argument is dropped. The expensive example was checked with private depths two through six and with the uniform replacement at depths one through three. Two and three work. One fails, as does discarding on ascent at three. The Joint and Binary controls pass open recovery and iteration at their actual bodies. Their separate H candidates pass the late-slot test only. No full law is inferred. A normalization limit of 20,000 contractions would be inconclusive.

Two independent reviews checked private substitution, introduction coverage, the pending cases and the finite trace. The review of the level changes emphasized keeping parameters at their full interpretations. These are ordinary arguments.

The problem remains **open**. For the [application to carriers](global-crossings.md#a-list-with-just-the-incoming-public-arguments), the original F can still include E's type operands. Even for fixed F, the new declarations can include subdomains of U. Also a family with parameters can depend on another family through a variable bound by the record itself. The earlier argument for independent predicate grafts therefore cannot simply be repeated. Can we perform the change on **both** sides of the original split and bound the linked choices in these families?
