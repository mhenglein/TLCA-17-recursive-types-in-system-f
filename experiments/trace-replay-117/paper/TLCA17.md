# paper/TLCA17.tex · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````latex
\documentclass[11pt,a4paper]{article}
\usepackage[margin=29mm,top=27mm,bottom=28mm,headheight=14pt]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools,xcolor,fancyhdr}
\usepackage[colorlinks=true,linkcolor=black,citecolor=teal,urlcolor=teal]{hyperref}
\definecolor{ink}{RGB}{28,72,90}
\pagestyle{fancy}\fancyhf{}\fancyhead[L]{\small\scshape Retractions in System F}
\fancyhead[R]{\small\color{ink}TLCA 17 \enspace / \enspace Review draft}
\fancyfoot[C]{\thepage}\renewcommand{\headrulewidth}{0.35pt}
\newtheorem{thm}{Theorem}
\newtheorem{lem}[thm]{Lemma}
\newtheorem{prop}[thm]{Proposition}
\newcommand{\pr}{\preccurlyeq}
\newcommand{\id}{\mathrm{id}}
\newcommand{\eqb}{=_{\beta\eta}}
\newcommand{\htg}{\operatorname{ht}}
\newcommand{\tog}{\mathbin{\oplus}}
\newcommand{\cC}{\mathcal C}
\setlength{\emergencystretch}{1.5em}
\raggedbottom
\begin{document}
\thispagestyle{plain}
\begin{center}
{\small\color{ink}\scshape TLCA Problem 17 \quad / \quad Private review draft \quad / \quad 15 December 2026}\\[13pt]
{\LARGE\bfseries A proposed obstruction to recursive types\\[4pt] in System F}\\[10pt]
{\large Marcus Henglein}\\[3pt]
\end{center}
\begin{abstract}
We study whether a finite type $S$ can recover every input to a constructor at the positive body $Z(X)=\forall A.(X\to A)\to A$. We assign a word of positive integers to a type. The continuation construction strictly increases this word. We give a proposed proof that a definable retraction cannot decrease it. The key comparison follows one type argument through copies of a computation, with one bit recording which boundaries it crosses. The reduction and the final contradiction have been checked in Lean. The argument connecting them is presented for mathematical review.
\end{abstract}

\section{The open equation}
Urzyczyn's question \cite{tlca} concerns recursion in the sense of Mendler \cite{mendler,su}. Work in explicit System F with finite types and both term and type $\beta\eta$ conversion. Write $U\pr V$ if there are closed maps $e:U\to V$ and $d:V\to U$ with $d(e\,p)\eqb p$ at a fresh variable $p:U$. We require a definition to preserve the System F fragment, typing and the computation rule on open terms. We use no observational equality.

The body $Z$ is positive. Its variable lies in two arrow domains. For $\mu X.Z(X)$ an interpretation at $S$ must supply
\[
 c:Z(S)\to S,\qquad
 R:\forall B.(\forall X.(X\to S)\to(X\to B)\to Z(X)\to B)\to S\to B
\]
and satisfy $R[B]\,g\,(c\,p)\eqb g[S]\,\id_S\,(R[B]\,g)\,p$. This is stronger than iteration since the step also receives a map into the carrier.

\begin{prop}
Such an interpretation implies $Z(S)\pr S$.
\end{prop}
\begin{proof}
Set $B=Z(S)$, $d=R[B]\,g$ and use the step
\[
 g=\Lambda X.\lambda j:X\to S.\lambda r:X\to B.\lambda z:Z(X).
 \Lambda A.\lambda f:S\to A.\ z[A](\lambda x:X.f(j\,x)).
\]
The law and $\beta$ give $d(c\,p)\eqb\Lambda A.\lambda f:S\to A.\,p[A](\lambda x:S.f\,x)$. Contract the two term $\eta$ redexes and the type $\eta$ redex. The result is $p$. No law for $c\circ d$ is required.
\end{proof}

This argument uses a positive body that is not strictly positive. It leaves the special body $\forall B.B\to X$ undecided.

\section{A word on written types}
Follow arrows to the right and universals into their bodies until reaching a variable. This is a \emph{spine}. Its children are the domains of those arrows, in order. Repeat on each child. Work with distinct bound names. Join two local type binders when both occur free in the same child. Take connected components, including isolated and vacuous binders. Call these \emph{groups}. A child mentioning a local binder belongs to its unique group.

Group $H$ contains $G$ when $G$ lies anywhere in a child belonging to $H$. Draw $H\to G$ if $H$ is on a strict ancestor spine and a member of $H$ occurs free in a child belonging to $G$. Every such edge implies containment. Write $\htg(H)$ for the number of groups on a longest directed path starting at $H$, including $H$ itself.

For a containment chain $G_1,\ldots,G_k$ in outside-to-inside order, take
\[
 (\htg(G_k),\ldots,\htg(G_1)).
\]
Let $w(T)$ be the greatest such word, allowing the empty chain. Use lexicographic order, with a proper prefix smaller. All choices here are finite.

\begin{lem}\label{growth}
For any closed $S$, $w(Z(S))>w(S)$.
\end{lem}
\begin{proof}
The new binder $A$ owns $S\to A$. It occurs only at that child's result and has height one. The old groups have unchanged heights. Adjoin the new binder outside a maximizing chain of $S$. Its word is $w(S)$ followed by $1$.
\end{proof}

For instance $I=\forall X.X\to X$ has word $(1)$ and $Z(I)$ has word $(1,1)$. Counting only directed edges misses this increase.

\begin{thm}[Conditional obstruction]\label{main}
Suppose each definable retraction $U\pr V$ transfers every containment chain in $U$ to a chain in $V$ with a lexicographically greater or equal word. Then no finite $S$ supports the open recursion law above.
\end{thm}
\begin{proof}
The retraction from Proposition 1 would give $w(Z(S))\leq w(S)$, contradicting Lemma~\ref{growth}.
\end{proof}

The rest of the paper gives the proposed proof of the transfer hypothesis. Two issues require care. Copying a piece of a term can duplicate a use of a binder without creating a deeper written type. Instantiating a type variable with a compound can expose an arbitrarily large private type. We count only events attached to the written spines.

\section{Following a fresh input}
\paragraph{A pass.}
Apply $d(e\,p)$ and the reference $p$ to the fresh arguments prescribed by the spine of $U$. Use distinct type variables at universals and distinct term variables at arrows. Compute to the head at the final atom, keeping arguments unevaluated. For each term argument compare the surviving expression to its corresponding fresh variable by repeating the operation at the child type. Follow one branch at a time. A parent computation is fixed before selecting a child.

\begin{lem}\label{head}
Each pass reaches the required free head with all the specified arguments. Each required type operand is literally the fresh variable, even at a vacuous quantifier. The term operands pass their respective child tests.
\end{lem}
\begin{proof}
Typed $\beta$ normalization \cite{sn} exposes a neutral at the atom. For the comparison, remove annotations and translate both sorts of abstraction and application to untyped abstraction and application. Encode type variables by variables, arrows by $a\,X\,Y$ and universals by $b\,(\lambda X.c\,Y\,a)$, recursively encoding the subtypes and taking $a,b,c$ distinct inert names. This commutes with substitution and respects both $\eta$ rules. By untyped $\beta\eta$ confluence \cite{sel}, the neutral and its reference have a common reduct. The reference head and its arguments are fresh. A variable-headed spine can reduce only inside its arguments. Its declaration fixes the order of type and term operands. No compound code reduces to a fresh name. Each term argument therefore has the required conversion in the coding, which suffices to repeat this comparison at a smaller written domain.
\end{proof}

In particular the test at $\forall X.I$ is $p[X][R]\,z$. The first application carries $X$ even though $X$ does not appear in $I$.

\paragraph{An annotated machine.}
Put $p,e$ on one side and $d$ on the other. Place a delayed boundary, called a gate, at the occurrence of $e\,p$ in $d(e\,p)$. Its written type is $V$. A gate stores its written subdomain, the two environments for its free slots, and the enclosed argument. An opening is a demand of a gate. Follow its entire written spine.
\begin{enumerate}
\item At a universal the destination supplies $A_i$. The source receives a fresh opaque atom $t_i$ with saved assignment $A_i$. Allocate a new index $i$ on every reception.
\item At an arrow, put a reverse gate around the pending argument at the written domain. Save both current environments and exchange their roles.
\item At the terminal variable the two views coincide or are $t_i$ and $A_i$. In the second case record a boundary frame for this index. Cancel opposite matching frames on contact. These are administrative stack transitions. They add no term or equation to System F.
\end{enumerate}

\begin{lem}\label{machine}
Erasing gates and frames and recursively expanding $t_i$ to $A_i$ gives the ordinary pass. At a child, the argument and both environments can be taken from the same final stack.
\end{lem}
\begin{proof}
A waiting frame from the opaque side requires a term at its own atom. An outgoing frame producing that atom admits no ordinary elimination. A matching waiting frame must use that same index by freshness. If no matching frame follows, the remaining outgoing frames end at the result atom. Their erased types are all that atom. A written arrow or universal cannot meet a waiting atom or such an end. Hence each opening can consume its written prefix. Beyond a compound return the untouched private tail waits outside the matching frames.

Ordinary applications push arguments on their own side. An opening supplies new type names there and wraps each term argument in reverse. Cancellation restores the side of the pending tail. This proves the side assignment by induction. A local step projects to an ordinary step or to lookup of an already stored expression. An opening leaves the erased computation unchanged and removes one head gate, placing new gates only on arguments. Repeated head openings terminate before the next local step. A variable lookup restores the stored environment. Expanding saved bindings newest first realizes the corresponding capture-avoiding substitutions, since all references are to earlier bindings. This gives the asserted execution by induction on the ordinary pass. At its terminal any remaining frames surround the answer. No frame changes a surviving argument.
\end{proof}

For an exterior type variable $X$ introduced by a pass, trace its required operand back to the fresh input. Only bare names occur on this route since a compound remains compound. Let $P_X$ be the list of reception indices in forward order. The introducer and required head are on opposite sides, initially by the root boundary and then by exchange at each child. Each transmission of a bare atom changes sides. Thus $|P_X|$ is odd. All these receptions occur in the introducing pass by freshness. In a later child mentioning $X$, the two endpoints use the original name and the last name on this list, in either order. This follows by the actual substitutions at the head and then by restriction to successive domains.

\section{One bit at a cut}
Keep a consecutive suffix of passes ending at a given head. Its vertices are all reception indices allocated in that suffix. Join two vertices if both interpret free slots of the same written domain at creation of a gate. Only public written gates create graph edges. Private compound subexpressions never become parents. Keep edges after deletion of the gate. Fix one connected component $\cC$ and put $\chi(i)=1$ for $i\in\cC$ and zero otherwise.

At the cut take a surviving term argument $t$ compared with the fresh variable $f$ at written domain $\Delta$ of $U$. Split the argument at every gate, including nested ones. Colour the outer region $0$. Flip the colour on crossing a gate exactly when its slots meet $\cC$. Its retained slots have one bit, since they are a clique. With no retained slot keep the colour. Distinguish occurrences of free terms before replay. Write $Q$ for the region colour of the occurrence of $f$ that supplies the head.

\begin{lem}[Old names]\label{old}
For every suffix variable $X$ free in $\Delta$,
\[
                  \bigoplus_{i\in P_X}\chi(i)=Q .
\]
\end{lem}
\begin{proof}
In a region of colour $q$ rename each such exterior name to $X^q$, leaving earlier exterior names alone. Expand assignments in decreasing creation order by
\[
 E_q(t_i)=E_{q\tog\chi(i)}(A_i).
\]
The recursion terminates since $A_i$ uses earlier names. Give each free term occurrence its expanded declaration. At a gate the two instances of every retained slot now agree. An omitted slot predates the suffix. Neither its saved operand nor any earlier assignment can contain a name introduced in that suffix. Thus it too has equal instances. An already stored gate contains a closure over earlier bindings. Substitution under a later local binder does not capture its free slots. Erasing the gates therefore gives a typed residual.

Merge the copies of each free name. This recovers the ordinary residual. A renaming of free names preserves every head contraction and the position of each lookup. Before merging, the first required head is consequently a particular copy of $f$. Later inputs are fresh. Compare its declaration and the root type at every terminal of $\Delta$ by descending through the surviving arguments as in Lemma~\ref{head}. Their structures agree, since the exterior substitutions in $\Delta$ are bare names. Typing equates the terminal atoms, with the roles exchanged on passing to a child. At an occurrence of $X$ one endpoint is the bare copy and the other has been expanded along $P_X$. Their initial colours are $0$ and $Q$ in some order. Equality gives the formula.
\end{proof}

Now retain the whole prefix. Label each old gate by its incidence with $\cC$. Future openings give their gate bit to every new choice and every newly created gate, including those with no free slot. A previously stored nested gate keeps its own colour when copied. Write $\widehat\chi$ for the resulting assignment of bits.

\begin{lem}[Later names]\label{new}
For any binder $Y$ written in $\Delta$, follow the branch to its introducing pass. Then
\[
                \bigoplus_{i\in P_Y}\widehat\chi(i)=Q .
\]
\end{lem}
\begin{proof}
Label the written universal and type abstraction binders in each region by the region bit. A bound type name carries its binder bit. Treat old exterior copies as neutral, retaining their separate names. Later fresh names carry their introducing bit. The extra typing rule says that a bare non-neutral operand must have the bit of the universal it consumes. Compounds and neutral names are unrestricted.

Initially each region is uniformly marked. Expand the old opaque assignments just once. The expanded operand is neutral or compound. At a gate with endpoint colours $p,q$ the two slot views agree as complete labelled trees by the expansion identity, since $q=p\tog\chi(i)$ for a visible slot. The written shells still carry their own colours. Maintain the following invariant in subsequent openings. Paired slots are identical labelled trees or copies of one later atom at the two endpoint colours.

An arrow restricts the template and exchanges the endpoints. At a universal send a neutral or compound operand verbatim. For a bare later name send its copy with the receiving bit. In each case the two new slot instances satisfy the invariant. At a written terminal with identical views retain the entire pending list. With two copies of one atom there is no ordinary elimination left. The administrative frames disappear on erasure. Term substitution respects the labelled declaration. In type substitution a replaced bare variable has exactly the bit required at each of its uses. Other names are unchanged, compounds remain compound, and freshening avoids capture. Earlier stored gates keep both saved environments. This proves preservation of the labelled typing rules.

For example, if a private slot receives $\forall R.R\to X$, the label of the inner $R$ travels with the tree. The occurrence of $X$ cannot be extracted as a type operand by inspecting this slot. If its owner later instantiates the returned universal, that application belongs to the pending computation. It creates no public child at the old terminal.

It remains to check that the labelled execution follows the same occurrences. Number child gates in written order at each demand. Restore those numbers and the saved environments on lookup. Allocate fresh numbers on a new demand of a copy. Retain all gates, their written slots, application and binder kinds, and the ordinary stack. Suppress annotations and conversion frames. In type operands keep a bound index, a later bare name with its transfer list, or one inert symbol for everything else. Use a common table along the branch. A new reception copies the operand's entry, appending its index only for a tracked bare name. An alias for the extended list is separate from the name used for type equality.

The initial projections agree because no old expansion contains a later name. Term substitution copies the projected data. Type substitution can expose a tracked name only by replacing a bare variable. Opening a gate consumes the same written prefix, allocates the same numbers and preserves the same projected tail. Thus the next projected step is determined. The labelled typing argument supplies that step. Induction to the head and then on the selected child gives the same distinguished occurrence, arguments and transfer lists in both executions.

The written binders of $\Delta$ begin with bits $0$ at the root and $Q$ in the contributing declaration. The two roles exchange down each child. A future $Y$ therefore begins and ends with these two bits in some order. By Lemma~\ref{head} its required operand is bare even if $Y$ is vacuous. Its bit changes exactly on the indicated transmissions.
\end{proof}

\section{From components to words}
\begin{lem}[Ancestry]\label{forest}
For a prefix or any suffix, extending the computation cannot join distinct old components. Each component has a unique shallowest opening with one group $H$ there. That group reaches all groups of the component by directed paths, allowing the empty path. Each incident gate lies in a child owned by $H$ or below such a child.
\end{lem}
\begin{proof}
Give a demand its own event number. Its parent is the earlier demand that created the gate, even after copying. A copied root starts another root event with no inherited slots. A child gate has the position of its parent followed by its written domain index. This defines a forest of events and a projection to written positions of $V$.

At one opening all older slots occurring in newly emitted gates were free in the entering written type. Induct along its spine. An arrow restricts free slots to a subexpression and a universal introduces only its own fresh index. A terminal supplies no children, even if the private operand is an impredicative instance of $V$. Substitution copies an old gate with its position and slot list. A closure lookup is a sequence of those substitutions. A closure can store gates from different roots, but storing them adds no edge.

All retained old slots appearing anywhere in the opening were thus already a clique at the entering gate's creation. The same argument holds when ignoring all pre-suffix slots. A path among old choices through newly allocated choices cannot join different old components. The new local components before attachment are exactly the written groups. A new group touching an old component is reached by a directed edge from an old group through the witnessing child. A group with no old attachment starts its own component. Induction proves the root and incidence assertions.
\end{proof}

\paragraph{Selecting a chain.}
Follow a containment chain $G_1,\ldots,G_k$ of $U$. For the first group pick a component contributing odd parity to $P_X$ for a member $X$. Such a component exists by odd total length. Lemma~\ref{old} propagates this parity across every common child and hence through the group. Record its shallowest target group $H_1$.

At each step pick a member free in the child containing the next group and a binder $Y$ of that group. Apply Lemmas~\ref{old} and~\ref{new} at the child. The total for $P_Y$ on bit-one choices is odd. Every extended component has a single bit. Indeed, an old slot in a new gate came from its entering gate, and all newly allocated slots receive that gate's bit. Thus some whole bit-one component has odd contribution.

If the component extends the selected one, its root is unchanged. Otherwise follow event parents to the first post-cut event. Its entering gate was present at the cut and carried a selected slot. It lies within a child owned by the previous root by Lemma~\ref{forest}. An old gate inside another retains its own bit. In particular an unentered root has bit zero. Consequently the new root projects strictly inside the previous group. Distinct copies projecting to the same written position cannot arise in this second case.

\paragraph{The height bound.}
Fix one selected $G,H$ at its pass. Independently continue from that head down a longest directed path starting at $G$. Restrict to the suffix beginning at this pass. The transfers of the selected name all remain, so some refined component inside the selected extension still contributes odd parity. Lemma~\ref{old} propagates the odd count along each group link and each directed edge using the common child witnessing it. Restriction back to the witnessing pass is valid because old components never merge and later choices cannot occur in an earlier list.

Start the suffix again at the next group's pass. Its transfers are retained. Splitting a component with odd total leaves an odd part. Repeat down the path. The root of each selected part is born in its first retained pass, since it is an ancestor of a counted event in that pass. Each next root is strictly later and is reached inside the preceding component by a nonempty directed path. Every such step projects to a strict descent of written spines. The original $H$ reaches the first suffix root, strictly if $H$ predates this pass. Hence
\[
 \htg(H)\geq\htg(G),\qquad
 \htg(H)>\htg(G)\quad\text{if the root predates the pass.}
\]

\paragraph{Reading in reverse.}
Collapse consecutive repetitions of selected roots. In reverse order a repeated block first compares the last source member of that block. Its root already existed at the previous pass. Thus its target height wins strictly before a letter is dropped. For an unrepeated member the pointwise bound suffices. This gives the proposed chain transfer in Theorem~\ref{main}.

\clearpage
\section{Verification boundary}
\paragraph{What is checked.}
Lean 4.33.1 checks the open-law specialization, the derivation of the recorded traversal from raw conversion, and the final comparison from chain and suffix witnesses. Separate checks cover old-slot inheritance, preservation through copying, and extension of consistent colours through saved environments. The two implementations of the type word agree on 10,180 closed types through size ten. The traversal experiments check 1,510 open equations.

\paragraph{What remains.}
In Lean, \texttt{Cut17.conditional} assumes \texttt{Cut17.TraceChains}. To discharge it one must connect the recorded closure execution to both numbered replays, preserve the contributing occurrence through the two retypings, and build the chain and suffix witnesses. This draft offers the mathematical argument for review. The finite checks do not prove that universal implication.

\paragraph{A test for the missing implication.}
For an arbitrary recorded pass fix the head and its final stack before choosing a child. Index free occurrences by their positions after unfolding the saved environments at this cut. A reconstruction should give a numbered replay in which the map forgetting the indices is exactly the original run. The two histories for any selected operand $x$ must have the same projection, using one table shared by parent and child.
\[
   \operatorname{project}\bigl(\operatorname{replayHistory}(x)\bigr)
     =\operatorname{project}\bigl(\operatorname{unfoldedHistory}(x)\bigr).
\]
Here projection retains the occurrence name, the ordered list of bare transmissions and all written gate addresses. Equality after merely merging the free names would lose the common colour in Lemmas~\ref{old} and~\ref{new}. A test involving a copied delayed argument must distinguish those two conditions.

\paragraph{Reproducibility.}
The accompanying archive records the \href{https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/tree/8d16281293f59523da3f0012b9b4bb73c59ddb6a}{source revision}, the \href{https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117}{traversal experiments} and the exact theorem signatures. The formal dependency check reports only propositional extensionality, classical choice and quotient soundness for the conditional result. This check does not discharge a premise. The mathematical argument and its exposition have undergone internal AI-assisted review. No external referee verdict is claimed.

\begin{thebibliography}{9}\small
\bibitem{tlca} P. Urzyczyn. \href{https://tlca.di.unito.it/opltlca/problem17.pdf}{Recursive types in System F}. TLCA Problem 17, submitted 1999.
\bibitem{mendler} P. F. Mendler. \href{https://nuprl-web.cs.cornell.edu/documents/Mendler/InductiveDefinition.pdf}{\emph{Inductive Definition in Type Theory}}. Cornell University, 1987, Chapter 3, pp.~24--28.
\bibitem{su} Z. Sp{\l}awski and P. Urzyczyn. \href{https://doi.org/10.1145/317636.317789}{Type Fixpoints: Iteration vs. Recursion}. ICFP, 1999, pp.~102--113.
\bibitem{sn} A. F. Ramos, D. B. Hulak and R. J. G. B. de Queiroz. \href{https://isa-afp.org/entries/System_F_Normalization.html}{Strong Normalization for Church-Style System F}. Archive of Formal Proofs, 2026.
\bibitem{sel} P. Selinger. \href{https://arxiv.org/abs/0804.3434}{Lecture Notes on the Lambda Calculus}. Sections 4.2--4.4.
\end{thebibliography}
\end{document}


````
