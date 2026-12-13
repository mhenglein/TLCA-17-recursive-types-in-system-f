# A finite test for a class of carriers

Write P(T) = ∀B. B → T. Follow the right spine of T through arrows and universal binders to a variable. Let n count the universal binders on this path. Suppose every other universal in T has negative polarity, meaning an odd number of arrow domains on its path from the root. Under these hypotheses P(T) cannot be embedded into T.

## A model with type arguments

Use [the filter model](../formal/FrontierResearch/Model.lean). Its elements are sets of tokens closed under entailment. Bottom is empty. A function f applied to x contains a if f contains U → a for some finite list U drawn from x. Write [a] for the consequences of a. Thus [U → a] applied to x is [a] if x supplies every member of U, and bottom otherwise. This follows in both directions from the arrow inversion lemma view. The ground token o behaves like [] → o. In particular [o] applied to anything is [o]. Bottom applied to anything is bottom.

Interpret a type variable in a type application by the tag assigned to it. Interpret every nonvariable type expression by the bottom tag. This commutes with substitution since substituting inside an arrow or universal leaves its outside constructor intact. Interpret type abstraction by ordinary abstraction of the extra tag argument. Ignore lambda annotations. This syntax interpretation in the untyped model respects both β rules by substitution and both η rules by extensionality. Interpretations of terms depend only on their environments. They do not depend on any restriction on tags in the following typing argument.

## A family of predicates

Fix a set W of allowed tags containing bottom. Independently give each type variable an allowed tag and a candidate, meaning any subset of the model containing bottom. Interpret a variable by its candidate. Interpret A → B by functions sending every member of the first predicate to a member of the second. Interpret ∀A.B by functions that, for each tag w in W and *every* candidate Q, send w to a member of B interpreted with A assigned Q. This defines candidates by structural recursion. In particular the interpretation of every type contains bottom. The predicate is independent of the tags assigned to variables.

Every typing derivation sends environments satisfying its assumptions to the result predicate. For type abstraction extend the tag and candidate environments. For instantiation at U take the syntactic tag of U and the predicate of U. These are admissible even if U contains quantifiers. The predicate substitution lemma follows by structural induction. The term cases are ordinary application and abstraction. This argument uses no reflection of semantic equality into syntax.

## An input that fails exactly one test

Choose n+1 tags with private tokens. For i from 0 to n let qᵢ be [o] → o as a token (here the input list is the singleton o), preceded by i empty-input arrows. Take tag i to be the consequences of qᵢ. Inversion cancels a common empty prefix. With unequal lengths, one remaining first list is empty and the other a singleton, so one direction fails there. The opposite direction fails at the later singleton since o unfolds to an empty input indefinitely. Thus a tag supplies only its own private token. The bottom tag supplies none.

Let W consist of these tags and bottom. The n+1 requests count the outer P binder and the n binders in T. Build a single model element x as the consequences of this curried token. Walk down the spine of P(T). For each arrow demand the empty list. For each universal demand its own singleton qᵢ in order. End in o.

For any proper subset V of W containing bottom, x satisfies P(T) interpreted over V with every free variable assigned the singleton candidate containing bottom. Indeed the complete test must miss at least one required token, after which the value stays bottom. This also works for any choices of candidates for bound variables. In contrast x fails over W. Supply the matching tags, choose the singleton candidate containing bottom at every binder and use bottom as every term argument. At the final variable the result [o] is nonempty.

## Why T cannot keep the distinction

For a positive-only type A (every universal positive in A), membership at W implies membership at every smaller V containing bottom. For negative-only types the implication reverses. Prove both together by induction. Arrow domains swap directions. A universal at the root of a positive-only type simply has fewer tests at V, with the induction hypothesis applied at each candidate.

Suppose C and D are as stated, with all free type parameters assigned the bottom tag and singleton bottom candidate. C x belongs to T over every proper V. Test C x at T over W along any complete right-spine path, including arbitrary candidate choices and legal term inputs. At most n nonbottom tags are used on this path. Choose V to contain exactly those and bottom. Each arrow domain is positive-only relative to itself, so every supplied term argument still qualifies over V. The terminal variable has the same candidate. Hence this test passes. Since all tests pass, C x belongs to T over W. The typing lemma for D puts D(C x) in P(T) over W. This contradicts conversion to x. The open conversion holds under every model assignment, including an x outside the typing predicate at W.

## Limit

A positive universal under two domains breaks the shrinking step. Such a domain can accept a callback that behaves well only on the smaller tag set. The [evaluation witness](../research/approaches/A006.md) proves this obstruction to the method. We have not excluded these carriers.
