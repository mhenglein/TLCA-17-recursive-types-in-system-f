# Binding the answer

13 December 2026 · 17-I · exploratory proof outline · base a878ba2 after 473aa83

At each universal use a set of allowed pairs of a tag and a four-place candidate. The default tag accepts every candidate. Each available tag accepts the total candidate. At tag 3 we may additionally allow the balance relation from A008. The tag of a variable and its assigned candidate must form an allowed pair. For a compound instance use the default tag and its entire interpreted relation. Check substitution, including a type variable used as an instance.

Let T = ∀A. (P(A) → A) → A. The input at P(T) asks for tag 1, ignores the term input, then asks for tag 3. It gives the callback a spike on tag 2 in the first coordinate and bottom elsewhere. On either missing guard it gives bottom. In the world with all three private tags and balance at 3, use the callback that evaluates at 2 and bottom. The input fails.

Remove just the balance choice at 3. The input now passes. On the only two matching tags the answer has the total relation. Thus the proposed encoder gives a T that passes here. The test at a fixed default answer is identical in both worlds, since P(A) ranges over arbitrary term inputs already by the total candidate at each tag. Private total answers also pass automatically.

It remains to check the balanced answer at 3. A callback preserving the sum of bits depends on at most one private tag. Indeed the three single spikes have changes summing to that for their union, by pairing disjoint partial unions with bottom. If one has change 1, keep it. If none has change 1, keep the default. The same bounds as in A008 use the union of the other spikes as the upper test. Always keep tag 3 too. One of tags 1 and 2 may therefore be omitted. The input passes the smaller test even with balance at 3. Use the encoder in that world and apply it to the very same callback. This gives the remaining balanced answer. The decoder and open conversion contradict failure of the input.

The proof needs each full callback to work in some smaller world. It does not require one smaller world to work for all callbacks.
