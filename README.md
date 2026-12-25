# The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)

This repository contains the preprint *The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension* by A. Todorov. The current version is included as
[`manuscript/zilber-pink-drinfeld-modules-low-dimension.pdf`](manuscript/zilber-pink-drinfeld-modules-low-dimension.pdf).
A Lean 4 formalization of the main theorem is planned and will be added to this repository.

## Abstract

We prove the Zilber-Pink conjecture for products of Drinfeld $`\mathbb{F}_q[T]`$-modules of
generic characteristic whose dimension is at most four, defined over the algebraic closure of
$`\mathbb{F}_q(\theta)`$. More generally, in a product of any dimension, every subvariety
contained in a special subvariety of dimension at most four has only finitely many maximal
atypical subvarieties. The proof follows the strategy of Pila and Zannier. It combines the weak
Zilber-Pink theorem for these products with a bounded height theorem, lower bounds for Galois
orbits, the rigid analytic counting theorem of Binyamini and Kato, and a Mordell-Lang theorem for
curves.

## Main result

Let $`G`$ be a product of Drinfeld $`\mathbb{F}_q[T]`$-modules of generic characteristic with
coefficients in the algebraic closure $`\bar k`$ of $`k`$, and let $`\Omega \supseteq \bar k`$ be an
algebraically closed field.

- **Theorem.** Every irreducible closed subvariety $`V \subseteq G_\Omega`$ whose special closure
  $`\langle V \rangle`$ has dimension at most four has only finitely many optimal subvarieties.
- **Corollary.** The Zilber-Pink conjecture holds for every such product $`G`$ with
  $`\dim G \le 4`$.

The proof uses the weak Zilber-Pink theorem of Todorov, *Uniform Ax-Schanuel and Weak
Zilber-Pink for Drinfeld Modules*, Hexagon preprint
[hexagon:2612.07175](https://hexagonmath.org/2612.07175) (2026).

## Citation and license

The contents of this repository are released under the Apache License 2.0 (see
[`LICENSE`](LICENSE)). Citation metadata is in [`CITATION.cff`](CITATION.cff).
