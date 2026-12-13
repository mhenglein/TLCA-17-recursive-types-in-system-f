# TLCA 17 · Recursive types in System F

**Open here.** Can System F express Mendler’s recursive types using only βη conversion?

[Question](https://tlca.di.unito.it/opltlca/problem17.pdf) · [Working specification](research/problem.md) · [Source audit](sources/README.md) · [State](STATE.md) · [Index](research/INDEX.md)

Suppose a box holds a function that accepts an arbitrary type B and a value of that type, then returns another box. Can we pack the function into a box and get the original function back, even when we know nothing about it?

Régnier and Urzyczyn propose exactly this test. Write T for the box type and P(T) for `∀B. B → T`. A definition needs two System F terms

```text
pack   : P(T) → T
unpack : T → P(T)
```

with `unpack (pack x) =βη x` for a variable x. Ruling out every finite T would suffice for a negative answer. Finding one T would settle only this test.

The [plan](research/PLAN.md) separates this question from the known β-only result. Run `python3.12 scripts/check.py` for the ledger and local link checks. The initial template smoke test has no mathematical content.
