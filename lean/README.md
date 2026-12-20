# The sharp entropy constant on a multislice

This Lean package proves the equality in Bristiel and Caputo, *Entropy inequalities for random walks and permutations*, Remark 4.2, formula (4.19), with at least two blocks retained.

## Statement

[Multislice.exact_constant_on_words](Multislice/Main.lean) takes a profile `r : Fin m → ℕ` with `2 ≤ m`, `∀ i, 0 < r i`, and `∑ i, r i = n`. It proves the existence of a real number that is simultaneously

* the greatest admissible coefficient in the entropy inequality for every nonnegative function on the word space, and
* the least value among all nonterminal colour mergers.

The two order predicates are `IsGreatest` and `IsLeast`, so the proof includes attainment on both sides. The companion theorem `Multislice.exact_constant` permits unused labels and arbitrary finite colour types with at least two active colours.

[Basic](Multislice/Basic.lean) defines the uniform mean, entropy, the two-point kernel `psi`, and the fixed-multiplicity set `words`. All logarithms are natural. The definition `phi x = x * Real.log x` gives zero at zero. [Domain](Multislice/Domain.lean) takes the subtype `Omega` of those words. Its energy `Q` sums the means of `psi` over `i < j`, once per pair, with no further normalization. Theorem `Q_restrict` identifies this energy with the half-sum over ordered pairs used in the induction. Theorem `admissible_iff_feasible` justifies using functions defined on all words in the intermediate lemmas.

## Mergers and proof

Each map $p$ from the colours to themselves specifies a partition by its nonempty fibres. Conversely, labelling every block by one of its members gives such a map for every partition. The identity map includes the original profile. The condition on `active` excludes the one-block case. Unused labels contribute $0!=1$ to the factorial product and zero to the degree.

For $v_j=\sum_{p(i)=j}r_i$, [Candidates](Multislice/Candidates.lean) uses

$$
\operatorname{ratio}(n,v)=
\log 2\,\frac{\tfrac12\sum_j v_j(n-v_j)}{\log(n!/\prod_j v_j!)}.
$$

The factor one-half belongs to the degree. [Words](Multislice/Words.lean) proves the multinomial count and the uniformity of refinements. [Average](Multislice/Average.lean) decomposes entropy. [Projection](Multislice/Projection.lean) uses [Jensen](Multislice/Jensen.lean) to compare projected edge contributions. [Split](Multislice/Split.lean) applies a binary bound on each fibre, [Greedy](Multislice/Greedy.lean) proves the successive-merger estimate, and [Upper](Multislice/Upper.lean) pulls back point indicators.

[Reduction](Multislice/Reduction.lean) exposes the conditional theorem `exact_constant_of_binary`. Its hypothesis is discharged by [binary_bound](Multislice/Binary.lean), proved in this package by induction on the finite set of sites. [Sym](Multislice/Sym.lean) proves the two-point comparison by the mean value theorem.

## Build and audit

Use Lean and Lake from `leanprover/lean4:v4.33.1`. The direct dependency is mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The supplied manifest pins its transitive dependencies. From the directory containing this file, with Elan installed, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Multislice
lake env lean Audit.lean
sha256sum -c SHA256SUMS
```

The cache command fetches precompiled dependencies and can be omitted if they are already present. [Audit.lean](Audit.lean) prints the signatures of the reduction and both unconditional theorems. It also prints the axiom dependencies of these three results and of the binary bound. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.
