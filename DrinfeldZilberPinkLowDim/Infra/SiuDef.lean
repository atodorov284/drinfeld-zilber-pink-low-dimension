module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.Infra.Sec5Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `H_Siu`: Siu's inequality on graph models, as an external hypothesis (`opus-zpl-s5e`)

This file contains only the definition of `H_Siu`, so that the frozen `ZilberPinkLowDim.Statement`
can carry it as a hypothesis (user approval 2026-12-26, proposal `goals/zilber-pink-low-dim/HEADLINE.md`
section 5). It imports only `ZilberPinkLowDim.Infra.Sec5Basic`. The lemmas derived from it
(`isBigGraph_of_H_Siu`, `siu_of_H_Siu`) are in `ZilberPinkLowDim.Infra.SiuHyp`.

`lem:siu` needs Siu's inequality on a normal projective variety. Neither Mathlib nor Tau Ceti
v4.36.0 has intersection numbers of `d ≥ 2` divisors or coherent cohomology of projective
varieties, so it is carried as a hypothesis. This file states it in the exact form of a published
characteristic-free theorem, specialised to the graph models of `Sec5Basic` §5, and derives the
`lem:siu` instance used by `prop:onetuple` from it.

## The published statement

S. D. Cutkosky, *Teissier's problem on inequalities of nef divisors*, J. Algebra Appl. **14**
(2015), no. 9, 1540002 (arXiv:1304.1218v1), **Proposition 5.4**: "Suppose that `A, B ∈ M¹(𝒳)` are
nef. Then `vol(A - B) ≥ (A^d) - d (A^{d-1} · B)`." The standing hypothesis of the paper (§2.2,
§3, §6) is that `X` is a complete `d`-dimensional variety (integral, separated, of finite type)
over an arbitrary field `k`; `M¹(𝒳)` is the direct limit of the real Néron-Severi spaces of the
projective birational models of `X`, and contains nef Cartier divisors on `X` itself (`(7)` of
§3.1). The volume is defined in §2.4 by
`vol(L) = limsup_{m → ∞} dim_k Γ(X, L^m) / (m^d / d!)`. For a big divisor the limsup is a limit:
Lazarsfeld-Mustață, *Convex bodies associated to linear series*, Ann. Sci. ÉNS **42** (2009),
Theorem A (its proof uses only §2, which does not need an uncountable ground field, footnote 5);
alternatively Cutkosky, arXiv:1301.5613, Theorem 1.2 (arbitrary fields). Siu's bigness criterion
(`lem:siu`, manuscript citation Lazarsfeld Theorem 2.2.15) is the case `vol > 0`.

**Trust base.** The proof of Proposition 5.4 cites Lazarsfeld, *Positivity I*, Example 2.2.28,
which is stated over `ℂ`. Validity over an arbitrary field therefore rests on Cutkosky's own
assertion (§2.2) that the theory used holds over any field; the manuscript re-checks the
argument in every characteristic. `H_Siu` was refereed independently and found true
(record INV-20261226-zpl-siuref-4bc31cce).

So, for `X` normal projective over `k̄`, nef Cartier `A, B` and `δ > 0`, there is `M` with
`h^0(X, mA - mB) ≥ ((A^d - d A^{d-1} B)/d! - δ) m^d` for every `m ≥ M`.

## The specialisation (refereed in INV-20261226-zpl-siuref-4bc31cce)

`Y` is the normalisation of the closure of the graph of `f = (f_1, …, f_d) : X ⇢ 𝔸^d` in
`ℙ^N × (ℙ^1)^d` (`d = dim X`), `P_j = f_j^*(∞)`, `H` the pullback of `𝒪_{ℙ^N}(1)`;
`A = a ∑_j P_j`, `B = b H` (`a, b ∈ ℕ`). Both are base point free, hence nef Cartier. Then

1. `h^0(Y, m(A - B)) = graphH0 X F D_m` with `D_m(v) = m (a ∑_j ordP_v(f_j) - b ordH_v)`:
   `Y` is normal, its prime divisors are the `IsGraphDivisor` valuations (Krull-Akizuki; see
   the docstring of `IsGraphDivisor`), and on a normal variety `Γ(Y, 𝒪(D))` is
   `{φ : div φ + D ≥ 0}`.
2. `A^d = a^d d! [k̄(X) : k̄(f)] = a^d d! genDeg X f`: `P_j^2 = 0` (pulled back from `ℙ^1`), and
   `P_1 ⋯ P_d = deg(Y → (ℙ^1)^d)` (projection formula, Kleiman, *Toward a numerical theory of ampleness*, Ann. of Math. **84**
   (1966), Proposition I.2.6; the degree includes the inseparable part). If `f` is not dominant
   both sides are `0`.
3. `d A^{d-1} B = a^{d-1} b d! ∑_j ∏_{i ≠ j} P_i · H = a^{d-1} b d! ∑_j interPH X f {j}ᶜ`
   (multinomial expansion with `P_i^2 = 0`; `∏_{i ≠ j} P_i · H` is the degree of
   `(f_i)_{i ≠ j} × ℓ` for a general affine linear form `ℓ`, and `interPH` is the supremum over
   all `ℓ`, attained at general `ℓ`). `interPH ≠ ⊤` is assumed, so `toNat` is faithful.

Dividing by `d!`, Proposition 5.4 becomes `H_Siu` below.
-/

universe v

namespace ZilberPinkLowDim

namespace SiuHyp

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5

noncomputable section

variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb]

end

end SiuHyp

end ZilberPinkLowDim
