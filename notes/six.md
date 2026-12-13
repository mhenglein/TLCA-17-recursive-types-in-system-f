# Six inputs and one independent argument

13 December 2026 · 17-P · A016 · base a3ab9b9 · proof outline

Use the open embedding from P(T) to T of C002. Here P(X) = ∀B. B → X. Fix N = ∀B. S(B), where S is any simple arrow expression on B, including B itself. Take T = ∀A. ((P(N → A) → A) → A).

## Tests

Use six copies of the tag model. At tag zero allow every relation containing the all-bottom row. At every tag 0,1,2,3 include the total relation. At 3 also include Q, exact equality of coordinates b through f with a unrestricted. The full policy adds balance at 3. This means the ground bits satisfy a + b + c = d + e + f. The typing lemma permits arbitrary instances at zero including quantified ones. The full and reduced policies always keep zero and 3.

Test N in the full policy. At zero and 3, taking Q forces the six responses in positions b through f to be equal. Induct on simple arrows. A function satisfying the test sends identical protected arguments to identical protected results and extensionality gives equality. Conversely identical protected functions preserve equality. At 1 and 2, total imposes no condition. Hence a related argument row stays related if any one of the five protected entries is replaced by another. All actual tests at zero and 3 still see exactly the same values. Deleting 1 or 2 does not change the test of N. Removing balance can only enlarge it.

## The omission

In the balance case, a related p of type P(N → A) gives balanced bits on every available tag, independent term arguments and related N arguments. Vary one protected argument and one term input at a time. Its bit must stay fixed. Thus for a fixed protected component of p the observations are equal at all five protected positions of a related N row, on arbitrary term inputs. This is a property of each component separately. No uniformity over different N rows is required.

For an arbitrary related callback k, compare its answer on four functions with that property, placed in b,c,d,e with bottom in a,f. Whenever their observed bits satisfy b + c = d + e on each tag and related N row the output satisfies the same equality after subtracting each coordinate's response to bottom. Copying a function on opposite sides transfers its change to any protected coordinate, including f. Therefore one common change function suffices. It is either zero or one by monotonicity.

Consider the two spikes for tags 1,2, ignoring both term inputs. Their sum of changes is the change on their union by disjointness. Choose q in 1,2 whose spike has zero change. Suppose a row p passes without q. Form a lower row L by redirecting q to default. All other tested tags are unchanged. This is a model function below p. At an arbitrary tag value retain only the principal private tags other than q that it supplies. An upper row U joins p with the spike at q. Both pass the full test. L sees default at q, and U gives six ones. Five protected coordinates of each have the equality property just proved.

In a protected coordinate compare L and the spike with U and the default response restricted to q. These balance pointwise. The last response lies below the spike, so its change is zero. Hence L and U give equal output bits in each protected coordinate. Both output rows balance, so the remaining bit agrees as well. By monotonicity the original output lies between them and balances. This proves omission for an arbitrary argument relation with the specified copying property.

## Contradiction

At P(T) guard on tag 1, ignore the term input and guard on answer tag 3. On success supply the callback with the tag 2 spike in coordinate a, bottom elsewhere. Without balance this passes, since Q ignores a. For any default answer the test of N can only shrink when balance is added. Thus P(N → A) can only enlarge, its callbacks can only shrink and the final arrow can only enlarge. This transfers baseline success of the code for all non-balance answers. At balance, omit q for the callback under test. The input now passes because the guard or spike is absent. Typing the code there completes the full test. Decoding contradicts the failed full input, witnessed by evaluating at tag 2 and bottom arguments.

## Falsification and scope

A related N row may differ in the unprotected position. The proof needs no copying there. The two unused entries of the six-place equation permit a comparison of four protected inputs with an independent unprotected witness. The composition obstruction C010 uses functions on A, whereas here the argument relation is independent of A. Check the entire typing interface, the default response, the equality test at every tag that constrains N, and the polarity of the three changes before using the result.
