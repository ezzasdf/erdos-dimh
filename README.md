# ErdosDimH — Exact Hausdorff Dimensions of Cantor Multiplier Intersections

Palomar submission repository. Contains a `Challenge`/`Solution` pair for three
unconditional Mathlib `MeasureTheory.dimH` results about the Cantor multiplier
intersections `C(1, M) = { x in C : M * x in C }`:

| Declaration | Statement |
| --- | --- |
| `ErdosDimH.multiplierFour_dimH_eq` | `dimH C(1, 4) = log_3(phi) ~= 0.43801788` |
| `ErdosDimH.multiplierSeven_dimH_eq` | `dimH C(1, 7) = log_3(phi) ~= 0.43801788` |
| `ErdosDimH.multiplierNineteen_dimH_le` | `dimH C(1, 19) <= log_3(25 / 17) ~= 0.351045` |

Here `phi = (1 + sqrt 5) / 2` is the golden ratio. The `M = 4` and `M = 7`
equalities identify the golden mean shift as the extremal structure of both
intersections; the `M = 19` bound comes from a width-3 fractional
carry-automaton Collatz-Wielandt certificate.

- `Challenge.lean` states the results and carries literal copies of every
  supporting definition, so its transitive closure depends only on Lean core
  and Mathlib.
- `Solution.lean` restates them with the proofs, reached via `import all`
  from `ErdosTernary.WP3_Automata.*`.
- `comparator.json` fixes the three compared declarations and the permitted
  axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` records provenance, sources and classification.

## Source

Statements and proofs are taken from the author's Lean 4 development in
[`ezzasdf/erdos-problem-engine`](https://github.com/ezzasdf/erdos-problem-engine)
and from the preprint *The Extremal Hausdorff Dimension of Cantor Multiplier
Intersections and the Golden Mean Shift*
([doi:10.5281/zenodo.24595631](https://doi.org/10.5281/zenodo.24595631)).

## Building

```sh
lake exe cache get   # Mathlib cache
lake build           # Challenge, Solution, ErdosDimH
```

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## License

Apache License 2.0 — see `LICENSE`.
