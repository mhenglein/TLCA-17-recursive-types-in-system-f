# TLCA 17 · portable check

Draft for independent review. Use Python 3.12 and Lean 4.33.1 including `leanchecker`. In this directory run

```sh
python3.12 -B verify.py
```

The checker uses only these sources, the Python standard library and the Lean toolchain. It prints the location of a new temporary directory used for compilation and logs. The final step replays Audit and all dependencies in a fresh kernel. Compare the declarations and their hypotheses in `Audit.log` to the theorem statements in `Printed.lean`, `OpenTarget.lean`, `Ambient.lean`, `Flexible.lean`, `RuleTyping.lean`, `Target.lean` and `Descent.lean`. This checks the indicated System F specifications. The interpretation of the original question is a separate mathematical judgment. No claim of priority.

Generated from the TLCA 17 repository, issue 117. Source, provenance and research discussion are available at [the repository](https://github.com/mhenglein/TLCA-17-recursive-types-in-system-f/issues/117).
