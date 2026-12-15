# Can the method transmit the next package's own choice?

15 December 2026 · 17-ARBITRARY · [scope](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117#issuecomment-7726988391) · local 3bb287cb5734f5ffd6019bf9604aa22c3f884402, main 1a14036.

## Route

The [nested test](global-projection-simultaneous.md) keeps the visits but uses a type inherited from the wrong copy. Let the receiving method take a state on which it can open the next actual package. Expose that package's hidden choice in the next call. Test whether this retains the earlier activations while passing the new one, tracking also the exact transformation on open inputs. Try moving the method between two fields and the state, with a different initial observation when necessary. Seek either an actual split with identity at the last variable, or an obstruction applying to every such attempt. Test Joint and Binary, review the general argument and pivot at the exploration limit.

## Exact replacement of visits

Here is a stronger consequence of the [pass comparison](global-composition.md#replaying-one-pass-inside-the-next-iterate) for any fixed open split Z(S) ≤ S. Use precisely that unshared delayed traversal, with the two wrappers, and the [origin markings](global-projection-simultaneous.md#where-the-chosen-operand-came-from) from the outside starting at one. The exterior names L₁,L₂,… occur at successive levels starting at one. Each spine address is a letter, including the root. A term domain determines the next index in an address. Each visit except the root also has a parent visit, the particular use of the preceding address that supplied this term reference.

For each address a take the **whole word** σ(a) of visits in its pass at the interface between J and x in the one-layer calculation. Include case scrutinees and their answers. These words are finite, nonempty and of odd length. At every clock t+2 the word is **exactly** σ applied by concatenation to the word at t. In each block σ(a) the type operands are obtained by substitution in fixed finite type expressions formed from

* constructors of copy one and the outer answer name L₁,
* parameters for whole actual type operands at the visit of a or any of its parent visits back to the root, shifted one copy and one exterior level inwards.

Unneeded parameters may be dropped. Keep **all** operands on each ancestral prefix, even those after the term argument in question.

Indeed the pass replay replaces an ordinary lookup with the complete list of ordinary public lookups until its prescribed neutral. It leaves the actual closures of all the arguments in place, mediated by their own child expressions. All private head steps between such lookups in the inner evaluation are still private. A call of an intervening child expression would itself be an old lookup. No fresh outside lookup is needed at an introduction or to leave a pass. The only available accesses to the outer boundary in the inner evaluation are through these mediating closures. This gives equality of the words, independently of how often any particular reference is called. A public lookup changes side. Private steps, including resumption in the owner of a private case, do not add a side change to the ordinary evaluation. The beginnings and ends of a pass are on opposite sides. Equivalently count the steps on the surface walk, adding even excursions for the scrutinees.

Run each pass once on the fresh names of the η tree before supplying inner operands. A private type application uses only the outer written syntax, L₁, and type parameters introduced on this branch. The earlier two exterior heads give just L₁. No child of a sibling head is executed in this environment. All internal substitutions preserve this description. In particular the type variables of a stored reference retain the assignments they had at its formation. The only new names on the branch are the fresh inputs at the spines from the root to a. The replay instantiates them by the old actual operands with the indicated shift. The saved reference determines which parent invocation to use. This does not prohibit an actual imported operand from depending on a sibling in the inner computation itself. A delayed private suffix beyond a written prefix cannot alter the earlier type applications. The wrappers use the changing types of their arguments in term annotations only. No term annotation can be inspected to manufacture a type operand.

### Equality of supports

Collect the **set** of all decorated whole public operands through clock t. Shift every copy number and exterior level by one. This is exactly the set through clock t+2 after discarding operands rooted in copy one or equal to L₁. For one inclusion use the first transfer for every old assignment. For the reverse inclusion, every element retained is a parameter substituted for an entire expression in the preceding description. A type constructor in the expression itself would have copy number one at the root. The parent executions all occurred by the old clock. The first two clocks have only copy one and L₁. In particular having an operand as a proper subexpression of some other operand is insufficient.

Inductively the copy numbers on every path of constructors in each operand are nondecreasing. At a leaf Lᵢ every enclosing number is at most i. Indeed inserting shifted whole operands under constructors of copy one preserves both conditions. One may remember the lexical sites of those constructors as well. This gives a test in the direction opposite to retaining earlier observations. A later copy can only introduce a whole type at the public boundary if the shifted-back type was already present.

## First attempts

Write I=∀L.L→L, i for its identity, Z for the continuation type and ∃ for the ordinary Church telescope. A package at hidden A with fields m,x,… acts at R,k by k[A] m x …. In the following examples outer letters V and W denote closed types local to each example. Use the iterates Eₙ,Dₙ of [the fixed pair](global-successive.md#the-same-execution-must-return). These are explicit System F terms. There is no use of equality at a type variable by parametricity.

1. Put F(A)=∃Q.Q×(Q→A) and V=∃A.(A→F(A))×F(A). Let J_A(m,x) be the package at A with fields m and m x. The method m₀:V→F(V) opens a package at A with fields m,b and opens b at Q with fields y,u. It repackages Q,y with the function s↦J_A(m,u s). To encode p:Z(V) package V,m₀ with the field acting at R,k by p[R] (λz.k[V] z id). The observation d at R,g opens both packages at R as above and returns g(J_A(m,u y)). Put j z=J_V(m₀,z). Substitution gives d e=Z(j) and d j=Z(j)d. In the second equation the method repackages the same Q,y, changing u by postcomposition with J_A(m,−), precisely the old observation before applying g. Thus Dₙ Eₙ=Zⁿ(jⁿ). The first A has origin one and no successor at clock two. The Q at clock 2r−1 really comes from encoder r but is used only at 2r, at distances two and one. At each step the observation passes u y into the old method and the old Q is gone.
2. Move to V=∃A.(A→F(A))×A. Now J_A(m,x) opens m x and at Q,y,u returns the package A,m,u y. Define m₀ z by opening z at A,m,x and returning Q=A,y=x,u(s)=J_A(m,s). Encode p at R,k by p[R] (λz.k[V] m₀ z). Observe A,m,x at R,g by g(J_A(m,x)). Again j z=J_V(m₀,z) gives both equations. Indeed opening j z at R,k opens z at R and then calls k[V] m₀ (J_A(m,x)). Its next observation therefore applies g to j(J_A(m,x)). Here all callback choices Q after the original A come from the **second** encoder. Opening J_A keeps A, even after evaluating m x, so the next use of m₀ still sees that same A. Even j z at an arbitrary z is wrong at the input to the handler, since the fresh A has become V.
3. In the first version add a field t:Q→I to F(A), and choose Q=W=I×V when encoding, with fields ⟨i,z⟩, second, first. Retain t in m₀. In d return g(J_A(m′,u y)) where m′ v=(t y)[F(A)](m v). The new guard is the identity on these supplied pairs. The Q at 2r−1 from encoder r now has both visits at **each** subsequent even clock, twice at 2r. The wrappers around m force the older observations each time. A still has no successor. Also the commutation equation for arbitrary z fails. At d(j z) the guard modifies the outer method, whereas Z(j)(d z) modifies the inner one, with t y neutral. This difference survives at the method field.

## Two stored observations

The following pair survives the **entire ordered injection with copy numbers**. It fails equality of supports. The construction of the two lists was suggested in independent review.

    F(A) = ∀R.(∀Q.Q→(Q→A)→(Q→I)→Bool→R)→R
    V    = ∀R.(∀A.(A→F(A))→A→(A→I)→Bool→R)→R
    W    = I×V                       h z = ⟨i,z⟩
    c_A  = λ_:A.i                    J_A(m,x) = pack_A(m,x,c_A,true).

The product W is a Church pair, with projections fst,snd. Take Bool=∀R.R→R→R. A hidden Boolean controls whether one directly forwards the state or invokes the method. To compute m₀ w [R] k at m₀:W→F(W), open snd w at R. At fields A,m,x,s,b take b[R] with these branches.

* On false return k[A] x (λv.h(J_A(m,v))) s b.
* On true open m x at R. At Q,y,u,t,b′ return k[Q] y (λv.h(J_A(m,u v))) t b′.

Then use

    e p [R] k = p[R] (λz.k[W] m₀ (h z) fst false)
    j z       = J_W(m₀,h z).

For d v [R] g open v at R, and at A,m,x,s,b use b[R] again. On false take g(J_A(m,x)). On true open m ((s x)[A] x) at R. At Q,y,u,t,b′ form

    a    = (t y)[I] i
    m′ v = m (a[A] v)
    s′ v = ΛL.λw:L.a[L] ((s v)[L] w)
    H    = g (pack_A(m′,u y,s′,true)).

Return b′[R] H H. Identical arms still force the Boolean on this traversal.

### Open equation that does hold

For n,k≥0 the identity here is

    Dₙ(jᵏ(Eₙ p)) = Zⁿ(jⁿ⁺ᵏ) p.

In particular the base after n positive layers is a true package, even when the input there is an arbitrary variable.

To verify the equation take any p:Z(V). In m₀(h(e p)) the method opens the false package and offers Q=W, y=h z, t=fst, b′=false and u v=h(J_W(m₀,v)) under the head p[R] with argument z. For m₀(h(jʳ(e p))) the r true packages each call the preceding method and postcompose u with v↦h(J_W(m₀,v)). Thus u y=h(jʳ⁺¹ z). None changes t,y,b′. In d(jᵏ(e p)), k>0, the first s is c_W and the method calculation has r=k−1. This gives a=i so m′=m₀ and s′=c_W by βη. Applying g to the new package gives g(jᵏ⁺¹ z). For k=0 the false branch gives the same formula. Substituting the lifted encoder in p and iterating gives the displayed identity, also at n=0 with both iterates identity. This does not use d j=Z(j)d. That equation actually fails on a free z. After opening z the Boolean in m₀ is still neutral, with the false branch supplying the callback Boolean and guard to the outer update. On the other side the false branch directly repackages under j. The branches differ already at the Boolean application.

An intermediate failed version omitted the Boolean in F, left s unchanged throughout (including in J) and used fst in j. On each branch of d it stored only m′ v=stamp[F(A)](m v) with stamp=s x on false and t y on true. On true it opened m x. In m₀ the false branch retained s and the true branch passed t. The same n,k formula follows since all stamps in this calculation reduce to i. The same proof for the third attempt above uses m₀ opening a field instead of a Boolean, carrying y,u,t with u postcomposed by J_A(m,−). On e p this gives t y=i, preserved at each j. The intermediate Boolean version lacks a successor for its initial Boolean. Even on just the state types, writing Pⱼ for a pair of opposite visits at the j-th chosen state, the word at 2r for r>1 is

    Pᵣ … P₁ P₁ Pᵣ.

The guards are invoked newest first, then the original method needs the state and the latest u needs its argument. There are two occurrences of P₁ at four but just one P₂ at six. Moreover stamp[F(A)] uses a method field type written in a later decoder around the original A from the first encoder, violating the constructor order.

### All visits for the two lists

Name the Q choice made at 2r−1 by Qᵣ, including the first A as Q₁. It receives W from encoder r. Call the assignment receiving the fresh answer at 2r−2 Lᵣ as well, at V for the first and at the original method for the rest. Let Bᵣ be the Boolean's assignment at 2r−1, also receiving Lᵣ. At clock 2r there are two new guard assignments U for each j=2,…,r, one at each evaluation of the j-th stored a. Both receive the **literal I of decoder j**. Distinguish them by the clock and list. Set

    Pⱼ = Qⱼ+ Qⱼ−                 Gⱼ = U+ Pⱼ U−

with the U for the corresponding invocation. Here + and − count even and odd distances. The whole words are

    0              L₁+
    2r−1  (r≥1)    Lᵣ− Bᵣ+ Bᵣ−
    2              L₂+ Q₁+ Q₁−
    2r    (r≥2)    Lᵣ₊₁+ Q₁+ G₂ … Gᵣ Gᵣ … G₂ Q₁− Pᵣ.

To see this, the first lookup enters e. After p the handler supplies Q₁ and forces the false Boolean. Every further D opening is private and on true. The successive m′ call the same m₀ with accumulated wrappers. Its entry at the public method gives Lᵣ₊₁+. Forcing the state there gives Q₁+ at distance two. With the updates at 2 through r installed, the actual delayed input to m₀ is

    a₂[W] (…(aᵣ[W] ((sᵣ xᵣ)[W] xᵣ))…)
    sᵣ xᵣ [W] xᵣ = aᵣ[W] (…(a₂[W] xᵣ)…).

The equality here describes the successive head calls, keeping actual argument references and omitting the constant identity at the end. Each aⱼ first enters t at I, then forces its Qⱼ argument through fst, then uses the identity argument i. These are the four visits Gⱼ with distances 0,2,1,1. The first return of the state is Q₁− at distance one. Later xᵣ=uᵣ yᵣ gives Q₁− at distance three followed by Pᵣ at distances two and one as the supplied uᵣ forces its argument. This forcing reaches the next encoder through the intervening true packages as in the method calculation above. Those openings are private on E. After the next exterior head the callback at Lᵣ₊₁− brings Qᵣ₊₁ and the Boolean. These are all the public crossings. The L and B signs indicate distances zero and one.

Send every subscript to its successor, taking the same list at the clock two later for U. The signs of the slots agree, and so do the shifted exterior names, type operands and constructor origins, including lexical sites if the stamp has a single written binding. In the last word use Q₂+ in the first new G₂ for Q₁+ and Q₂− in the last new G₂ for Q₁−, taking all the shifted G blocks between them. The tail Pᵣ shifts intact. From two to four the two Q₁ visits can also use the two G₂ blocks. Thus the whole subsequence requirement holds.

Nevertheless at four the guard operands are I from decoder two. At or before two the only operands were fresh exterior variables and W from encoder one. There was **no whole I**. In particular the I inside W could not help. The reverse inclusion for supports fails already at this prefix.

## Checks and boundary

On local 53118fb plus these additions with Python 3.13.13, `python3 -B experiments/global-projection/origins.py` (SHA-256 `e452041f65b3b574ba6037a66f9685c8730b8fe4b56dacd4d154e5ebf129338e`) passed 52 open checks, 3,326 cached contractions with limit 20,000. The five experiments check the indicated n-layer equations for k=0 and failure at the last variable at n=1,…,4, then the actual Joint and Binary reader recovery and iteration controls and their separate late-slot tests. The delayed traversal uses n=1,2,3,4,8,12. It checks the specific state assignments for the first four and all words and their marked shifts for the fifth. The largest run took 9,305 steps with limit 50,000. Copy tags in that run distinguish the bound names on W and I, leaving ordinary typing up to α. No typecase is used.

Independent readbacks checked the whole-block rule including all earlier type arguments, the nondecreasing numbers, the weak equations, the visit order of both lists and the missing I. The calculations about arbitrary programs are ordinary arguments conditional on the fixed delayed pass comparison. The finite tests are on individual terms. TLCA 17 remains **open**. Can the exact substitution of each visit by its pass, including the parent it needs to access, force a loss on every choice of the finite carrier?
