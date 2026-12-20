# The sharp pair entropy constant on every multislice

Siyuan Li

The [paper](main.pdf) ([single-file LaTeX source](main.tex)) proves the formula proposed in [Bristiel and Caputo, Remark 4.2, equation (4.19)](https://arxiv.org/pdf/2109.06009v3#page=27) for all positive colour multiplicities. Every unordered pair of positions has weight one. The inequality holds for every nonnegative function, including functions with zeros.

For a partition of the colours into at least two blocks, let $v_1,\ldots,v_\ell$ be the resulting multiplicities and $n=\sum_i v_i$. The sharp constant is the minimum over such partitions of
$$
 \frac{(\log 2)\sum_{i<j}v_i v_j}{\log(n!/\prod_i v_i!)}.
$$
An extremizer is the indicator of all refinements of a single word for a minimizing partition.

## Proof

At every step, merge the two blocks with the least original exchange energy per pair of sites. A merger replaces the two values against any third block by their weighted mean. Consequently the successive minima are nondecreasing. Summation by parts then combines the exact binary inequalities along this chain with the bounds for the intermediate partitions. Section 4 includes a proof of the binary theorem of Bristiel and Caputo.

Section 3 separately shows how to compute the minimum. Sort the multiplicities in decreasing order and test the $m-1$ profiles obtained by merging the first $k$ colours for $1\le k<m$. Ties can be ordered arbitrarily. For example, $(4,4,1)$ gives a better upper bound after merging to $(8,1)$.

## Formal scope

The [Lean 4 project](lean/README.md) uses Lean 4.33.1 and the [pinned Mathlib dependency](lean/lakefile.toml). The main result [`Multislice.exact_constant_on_words`](lean/Multislice/Main.lean) gives a single real number that is both the greatest admissible constant and the least coarsening ratio. The [word-space definition](lean/Multislice/Domain.lean) quantifies over all nonnegative real-valued functions on the multislice and sums over positions $i<j$. The proof also verifies equivalence to the [ambient-space formulation](lean/Multislice/Basic.lean), where the sum over ordered pairs carries a factor $1/2$.

Coarsenings are represented by maps from the original finite colour type to itself. Each nonempty fibre is one block, and labels outside the image have zero count. Every partition occurs by taking one representative per block. The formula requires at least two active labels. The shorter list of tests in Section 3 is proved only on paper.

The [multicolour reduction](lean/Multislice/Reduction.lean) isolates the binary estimate as a hypothesis. The [binary proof](lean/Multislice/Binary.lean) supplies that estimate, so the main result assumes no entropy inequality. The greedy step is implemented by [induction on the number of active colours](lean/Multislice/Greedy.lean), keeping a lower bound for all the current ratios of energy to site-pair count.

## Reproduction

Check the distribution first. A rebuilt PDF may differ in metadata.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

With elan and network access for the pinned dependencies and caches, run

~~~sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Multislice
lake env lean Audit.lean
~~~

[Audit.lean](lean/Audit.lean) prints the theorem statements and axiom dependencies. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, wrote the Lean code and performed internal AI reviews. No independent human peer review is claimed.
