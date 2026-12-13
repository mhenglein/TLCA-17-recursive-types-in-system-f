# Geuvers 1992 source note

Source: Herman Geuvers, “Inductive and Coinductive Types with Iteration and
Recursion”, July 1992, [PDF](https://www.cs.ru.nl/~herman/PUBS/BRABasInf_RecTyp.pdf).

The checked source has SHA-256
`ddf138b12da59cb15ee0821f96dad1a2461e8f986002ee3f52c3fb83f7eb9c40`.

## Definition 5.3, printed pages 20–21

For a positive type scheme `Φ(α)`, write `μ = μα.Φ(α)` and
`ν = να.Φ(α)`. Geuvers defines Mendler’s system `F(CO)REC` by adding

```text
inμ  : Φ(μ) → μ
Rμ   : ∀β. (∀γ. (γ → μ) → (γ → β) → Φ(γ) → β) → μ → β

outν : ν → Φ(ν)
Ων   : ∀β. (∀γ. (ν → γ) → (β → γ) → β → Φ(γ)) → β → ν
```

with computation rules

```text
Rμ τ g (inμ x)  → gμ (idμ) (Rμ τ g) x
outν (Ων τ g x) → gν (idν) (Ων τ g) x.
```

`FREC` keeps only the `μ`, `in`, and `R` part. `FCOREC` keeps only the
`ν`, `out`, and `Ω` part. The paper attributes strong normalization and
confluence of this system to Mendler 1987.

## Scope for issue 4

The formal file uses the strictly positive scheme
`P(X) = ∀B. B → X`. Its `RAlg t y` is the Church-style type

```text
∀X. (X → t) → (X → y) → P(X) → y
```

and `RType t` is `∀y. RAlg t y → t → y`. The step used in the direct
derivation is

```text
ΛX. λup. λrec. λx. ΛB. λb. up (x[B] b),
```

which ignores the second recursive-result argument `rec`. The Mendler law is
assumed on an open term and is instantiated at result type `P(t)`. The Lean
proof then reduces the right-hand side by type β, term β, term η, and type η.

This source note records the syntax and equations only. It does not claim that
the local `P` derivation resolves the full compositional System F question.
