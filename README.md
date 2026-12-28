# The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-lightblue.svg)](https://opensource.org/licenses/Apache-2.0)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)

This repository contains the preprint *The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension* by A. Todorov, Hexagon preprint
[hexagon:2612.07890](https://hexagonmath.org/2612.07890) (2026), included as
[`manuscript/zilber-pink-drinfeld-modules-low-dimension.pdf`](manuscript/zilber-pink-drinfeld-modules-low-dimension.pdf),
and a formalization of its main results in the Lean 4 proof assistant with the Mathlib library.
Theorem 1.1 and Corollary 1.2 are formalized, with no `sorry` and only the standard axioms. The
proofs use eight results that are not available in Lean, and these enter the Lean statements as
hypotheses (see [Hypotheses](#hypotheses)). Seven are published theorems. The eighth is the form
of the counting theorem of Binyamini and Kato that the paper derives in Theorem 7.1, and this
derivation is not formalized.

## Abstract

We prove the Zilber-Pink conjecture for products of Drinfeld $`\mathbb{F}_q[T]`$-modules of
generic characteristic whose dimension is at most four, defined over the algebraic closure of
$`\mathbb{F}_q(\theta)`$. More generally, in a product of any dimension, every subvariety
contained in a special subvariety of dimension at most four has only finitely many maximal
atypical subvarieties. The proof follows the strategy of Pila and Zannier. It combines the weak
Zilber-Pink theorem for these products with a bounded height theorem, lower bounds for Galois
orbits, the rigid analytic counting theorem of Binyamini and Kato, and a Mordell-Lang theorem for
curves. The results of this paper are formally verified in the Lean 4 proof assistant.

## Main results

Let $`k = \mathbb{F}_q(\theta)`$ with algebraic closure $`\bar k`$, let $`G`$ be a product of
Drinfeld $`\mathbb{F}_q[T]`$-modules of generic characteristic with coefficients in $`\bar k`$,
and let $`\Omega \supseteq \bar k`$ be an algebraically closed field. A special subvariety of
$`G_\Omega`$ is a torsion translate of a special subgroup in the sense of Todorov,
[hexagon:2612.07175](https://hexagonmath.org/2612.07175), and $`\langle V \rangle`$ denotes the
smallest special subvariety containing $`V`$.

- **Theorem 1.1.** Let $`V \subseteq G_\Omega`$ be an irreducible subvariety with
  $`\dim \langle V \rangle \le 4`$. Then for every special subvariety $`Q \supseteq V`$, the
  subvariety $`V`$ has only finitely many maximal atypical subvarieties in $`Q`$.
- **Corollary 1.2.** The Zilber-Pink conjecture holds for every such product $`G`$ with
  $`\dim G \le 4`$.

## Lean statements

Both statements are in [`DrinfeldZilberPinkLowDim/Main.lean`](DrinfeldZilberPinkLowDim/Main.lean),
in namespace `ZilberPinkLowDim`, and both are checked by Comparator against
[`Challenge.lean`](Challenge.lean).

| Result | Lean |
|---|---|
| Theorem 1.1 | `ZilberPinkLowDim.main` |
| Corollary 1.2 | `ZilberPinkLowDim.cor_main` |

`Challenge.lean` imports Mathlib and the Tau Ceti modules on function fields that the definition
of the height uses, restates every definition that the two statements use, and states them with
`sorry`. The 37 auxiliary lemmas that these definitions need are stated there with `sorry` as
well and are listed in [`comparator.json`](comparator.json) next to the two theorems, so Comparator
checks that the development proves them. The conjecture in Corollary 1.2 is `ZilberPink.ZPConj`, the relative form in which
$`V`$ has finitely many maximal atypical subvarieties in every special subvariety containing it.
The field $`\bar k`$ is any algebraically closed algebraic extension of $`k`$, and $`\Omega`$
ranges over the algebraically closed $`\bar k`$-algebras in one universe. Varieties are sets of
points cut out by ideals of polynomials, as in the formalization of the weak Zilber-Pink theorem.

### Hypotheses

Both statements assume the following results as hypotheses. Each one was checked against its
source, in the exact form used, by AI agent sessions, which also confirmed that each is applied
only within the hypotheses of its source. No human review independent of the author has been
performed.

| Lean | Source |
|---|---|
| `H_Pink` | Pink's open image theorem, Pink 1997, Theorem 0.2 |
| `H_Tate` | The Tate conjecture for Drinfeld modules (Taguchi, Tamagawa), in the form of Pink and Rütsche 2009a, Theorem 1.1 |
| `H_PinkRutsche` | Adelic openness, Pink and Rütsche 2009b, Theorem 0.2, stated at finite level |
| `H_BosserGalateau` | Lower bound for the canonical height, Bosser and Galateau 2019, Theorem 1.8 |
| `H_BinyaminiKato` | Rigid analytic counting, Binyamini and Kato 2025, Theorem 5.1.3, in the structural form of Theorem 7.1 of the paper |
| `H_Zywina` | Open image at infinity and Frobenius norms, Zywina 2016, Theorems 1.1 and 1.2, Lemmas 2.2 and 2.3 |
| `H_Poonen` | Finite rank submodules are finitely generated, Poonen 1995, Lemma 4 |
| `SiuHyp.H_Siu` | Siu's inequality, Cutkosky 2015, Proposition 5.4, with Lazarsfeld and Mustață 2009, Theorem A, specialised to the graph models of Section 5 of the paper |

`H_Pink` and `H_Tate` are the hypotheses of the formalizations of the companion papers and enter
in the same form as in
[unified-drinfeld-schanuel](https://github.com/atodorov284/unified-drinfeld-schanuel) and
[drinfeld-weak-zilber-pink](https://github.com/atodorov284/drinfeld-weak-zilber-pink). The form
of `H_BinyaminiKato` is not stated verbatim by Binyamini and Kato. It follows from their Theorem
5.1.3 and two results of their paper on which its proof rests, and the paper gives this
derivation after Theorem 7.1.

## Repository layout

| Path | Contents |
|---|---|
| [`DrinfeldZilberPinkLowDim/Main.lean`](DrinfeldZilberPinkLowDim/Main.lean) | Theorem 1.1 and Corollary 1.2 |
| [`DrinfeldZilberPinkLowDim/Spec.lean`](DrinfeldZilberPinkLowDim/Spec.lean) | Every definition in the two statements, including the external hypotheses, with the same text as in `Challenge.lean` |
| [`DrinfeldZilberPinkLowDim/Defs.lean`](DrinfeldZilberPinkLowDim/Defs.lean) | The further definitions of the paper |
| [`DrinfeldZilberPinkLowDim/Proofs/`](DrinfeldZilberPinkLowDim/Proofs), [`Infra/`](DrinfeldZilberPinkLowDim/Infra) | The proofs: special subvarieties, optimal points, bounded height, Galois orbits, the rigid count, Manin-Mumford and Mordell-Lang |
| [`DrinfeldZilberPinkLowDim/WeakZilberPink/`](DrinfeldZilberPinkLowDim/WeakZilberPink), [`ZilberPink/`](DrinfeldZilberPinkLowDim/ZilberPink), [`Unified/`](DrinfeldZilberPinkLowDim/Unified) | The parts of the formalizations of the companion papers that the proofs use |
| [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json) | The statements checked by Comparator |
| [`formalization.yaml`](formalization.yaml) | Metadata for the Palomar registry |

## Verification

The toolchain (Lean v4.36.0) and dependencies (Mathlib and
[Tau Ceti](https://github.com/TauCetiProject/TauCeti)) are pinned in
[`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json).
Run from the repository root:

```bash
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
```

The last command prints the axioms of every theorem in `comparator.json`. Both main theorems give

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

and the auxiliary lemmas use at most these three axioms.

To check that the development proves exactly the statements in `Challenge.lean`:

```bash
lake build Challenge Solution
scripts/check-challenge.sh
```

This script is a quick local stand-in for Comparator. The authoritative sandboxed
Comparator run is in the [Palomar workflow](.github/workflows/palomar.yml).

## References

- Binyamini, G., Kato, F. (2025). Rational points of rigid-analytic sets: a Pila-Wilkie-type theorem. *Algebra Number Theory* 19, 1581-1619. [doi:10.2140/ant.2025.19.1581](https://doi.org/10.2140/ant.2025.19.1581)
- Bosser, V., Galateau, A. (2019). Lower bounds for the canonical height on Drinfeld modules. *Int. Math. Res. Not. IMRN* 2019, 165-200. [doi:10.1093/imrn/rnx112](https://doi.org/10.1093/imrn/rnx112)
- Cutkosky, S. D. (2015). Teissier's problem on inequalities of nef divisors. *J. Algebra Appl.* 14, 1540002. [doi:10.1142/S0219498815400022](https://doi.org/10.1142/S0219498815400022)
- Lazarsfeld, R., Mustață, M. (2009). Convex bodies associated to linear series. *Ann. Sci. Éc. Norm. Supér.* 42, 783-835. [doi:10.24033/asens.2109](https://doi.org/10.24033/asens.2109)
- Pink, R. (1997). The Mumford-Tate conjecture for Drinfeld-modules. *Publ. Res. Inst. Math. Sci.* 33, 393-425.
- Pink, R., Rütsche, E. (2009a). Image of the group ring of the Galois representation associated to Drinfeld modules. *J. Number Theory* 129, 866-881.
- Pink, R., Rütsche, E. (2009b). Adelic openness for Drinfeld modules in generic characteristic. *J. Number Theory* 129, 882-907.
- Poonen, B. (1995). Local height functions and the Mordell-Weil theorem for Drinfeld modules. *Compositio Math.* 97, 349-368.
- Todorov, A. (2026a). *A Unified Schanuel Inequality for Drinfeld Modules* [Preprint]. [Hexagon 2612.05993](https://hexagonmath.org/2612.05993). Lean formalization: [doi:10.5281/zenodo.25572795](https://doi.org/10.5281/zenodo.25572795)
- Todorov, A. (2026b). *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules* [Preprint]. [Hexagon 2612.07175](https://hexagonmath.org/2612.07175). Lean formalization: [doi:10.5281/zenodo.25611998](https://doi.org/10.5281/zenodo.25611998)
- Zywina, D. (2016). The Sato-Tate law for Drinfeld modules. *Trans. Amer. Math. Soc.* 368, 2185-2222. [doi:10.1090/tran/6577](https://doi.org/10.1090/tran/6577)

## Citation and license

The contents of this repository are released under the Apache License 2.0 (see
[`LICENSE`](LICENSE)). Citation metadata is in [`CITATION.cff`](CITATION.cff).
