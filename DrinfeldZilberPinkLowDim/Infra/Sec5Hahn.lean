module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Basic
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.PowerSeries

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 5 infrastructure: kernels of regular matrices, `ε_X`, `Θ` and Hahn series

Task ZL-19 preparation, for `lem:hahn`, `lem:twoineq` and `thm:posn1` of manuscript Section 5
("Positivity for points of codimension `n-1`"). See `ZilberPinkLowDim.Infra.Sec5Basic` for the
conventions (block data `β : Fin N → Fin ℓ`, completions `Einf`, `δ_X`).

## Contents

1. `coeEHom`: the embedding `E_λ → E_{λ,∞}` as a ring homomorphism.
2. Blockwise vectors `g = (g_λ)` over the `E_{λ,∞}` (the manuscript's `g = (g_{λ_0}, 0)`), their
   annihilator relation system `kerRel g` (`R_g` is its orthogonal: the smallest `E`-rational
   subspace containing `g`, so `H_{R_g} = (kerRel g).specialSet`), and the same subgroup on a
   sub-product, `HRgSet`; `betaVec g = β ⊙ g`, so that `H_{R_g}` is `(kerRel (betaVec g)).specialSet`.
3. `IsKernelMat`, `minorNorm`, `epsX`: the function `ε_X(g)` of a hypersurface.
4. Twisted Laurent series: `twInv` (inverse in `k̄((τ^{-1}))`), `thetaE` (`c ↦ ψ_c` on `E_λ`),
   `thetaCoeff` (the continuous extension `Θ : E_{λ,∞} → k̄((τ^{-1}))`, coefficientwise; each
   coefficient of `Θ(c_N)` is eventually constant along `c_N → x`).
5. Hahn series `𝓗 = κ((Y^ℚ))` with support having a maximum in every nonempty subset, written as
   `HahnSeries ℚᵒᵈ κ` (so `HahnSeries.order` is the largest exponent and `v = -order`), with
   `κ = k̄(p_1, …, p_N)`. (The manuscript takes the perfect closure of `k̄(p)`; the series
   `F(p + Θ(g)(Y))` has coefficients in `k̄[p]`, and `E_X(g)` is unchanged under this field
   extension. The perfect closure is only needed for the substitution `σ` inside the proof.)
   `thetaSeries x = Θ(x)(Y) = ∑_k Θ(x)_k Y^{q^k}`, and `EX F g = -v(F(p + Θ(g)(Y)))`.

All definitions; no `sorry`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-! ## 1. The embedding `E_λ → E_{λ,∞}` -/

/-- `coeE` as a ring homomorphism. -/
def coeEHom (lam : Fin G.cd.ℓ) : G.E lam →+* Einf G lam where
  toFun := coeE G
  map_one' := AbsoluteValue.Completion.coe_one
  map_mul' x y := AbsoluteValue.Completion.coe_mul (WithAbs.toAbs _ x) (WithAbs.toAbs _ y)
  map_zero' := AbsoluteValue.Completion.coe_zero
  map_add' x y := AbsoluteValue.Completion.coe_add (WithAbs.toAbs _ x) (WithAbs.toAbs _ y)

/-! ## 2. Blockwise vectors, `R_g` and `H_{R_g}` -/

/-- A blockwise vector over the `E_{λ,∞}`, `g = (g_λ)`, `g_λ ∈ E_{λ,∞}^{n_λ}`. -/
abbrev BVec {N : ℕ} (β : Fin N → Fin G.cd.ℓ) : Type v := ∀ lam, BIdx G β lam → Einf G lam

/-- The `E_λ`-rational linear forms of block `λ` vanishing at `g_λ`. -/
def annSub (lam : Fin G.cd.ℓ) (g : G.Idx lam → Einf G lam) :
    Submodule (G.E lam) (G.Idx lam → G.E lam) where
  carrier := {c | ∑ i, coeEHom G lam (c i) * g i = 0}
  add_mem' {c c'} hc hc' := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] at *
    rw [hc, hc', add_zero]
  zero_mem' := by simp
  smul_mem' a c hc := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc] at *
    rw [← Finset.mul_sum, hc, mul_zero]

/-- **The relation system of `R_g`**: the `E`-rational forms vanishing at `g`. Its orthogonal is
the smallest `E`-rational subspace `R_g` containing `g`, so `(kerRel g).specialSet = H_{R_g}`. For
`g = (g_{λ_0}, 0)` the relations of the blocks `λ ≠ λ_0` are all forms, so `H_{R_g}` lies in block
`λ_0` (`lem:hahn`(c)). -/
def kerRel (g : BVec G G.cd.cls) : G.RelSys := ⟨fun lam => annSub G lam (g lam)⟩

open Classical in
/-- `β ⊙ g`: the vector `ν(g) = (β_i g_i)_i`. Relation systems act on `ν(x) = (β_i x_i)_i` while
the kernel vector `g` of a blockwise matrix of rows acts on differentials, so the manuscript's
`H_{R_g}` is `(kerRel G (betaVec G g)).specialSet`. Uses `β_i ∈ E_λ` (true for normalized `G`,
`PointClosureProof.beta_mem_E`); junk value `g_i` otherwise. -/
def betaVec (g : BVec G G.cd.cls) : BVec G G.cd.cls :=
  fun lam i => if h : G.β i.1 ∈ G.E lam then coeEHom G lam ⟨G.β i.1, h⟩ * g lam i else g lam i

/-- `H_{R_g}` on a sub-product with block map `β`: the identity component of the common zero set
of the `f_c` for the rows `c` over `R_λ` with `c · g_λ = 0` (`lem:hahn`(c), `H_{R_g} = e(R_g)` in
block `λ_0`). -/
def HRgSet {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) : Set (Fin N → Kb) :=
  idComp {y | ∀ (lam : Fin G.cd.ℓ) (c : BIdx G β lam → G.E lam),
    (∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) → ∑ i, coeEHom G lam (c i) * g lam i = 0 →
      rowEvalB G β (fun i => (c i : Kb)) y = 0}

/-- The entry `ι(B_{i', i}) ∈ E_{λ,∞}` of a blockwise integral matrix `B` (rows indexed by the
target coordinates `i'`, row `i'` of block `β' i'` over `R_{β' i'}`), for `i'` and `i` in block
`λ`. -/
def bEntry {N N' : ℕ} {β : Fin N → Fin G.cd.ℓ} {β' : Fin N' → Fin G.cd.ℓ}
    (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')) :
    ∀ {lam : Fin G.cd.ℓ}, BIdx G β' lam → BIdx G β lam → Einf G lam
  | _, ⟨i', rfl⟩, i => coeE G (B i' i)

/-- The rows `Ψ' B` (`lem:twoineq`(b)): `(Ψ' B)_j = ∑_{i'} Ψ'_{j i'} B_{i'}`. -/
def composeRows {N N' : ℕ} {β : Fin N → Fin G.cd.ℓ} {β' : Fin N' → Fin G.cd.ℓ}
    (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')) {ι : Type*} {blk : ι → Fin G.cd.ℓ}
    (Ψ' : ∀ j, BIdx G β' (blk j) → Einf G (blk j)) : ∀ j, BIdx G β (blk j) → Einf G (blk j) :=
  fun j i => ∑ i', Ψ' j i' * bEntry G B i' i

/-- The rows `C Ψ` (`lem:twoineq`(a)): row `j` of block `λ(j)` is `∑_a C_{j a} Ψ_{λ(j), a}`. -/
def mulRows {N : ℕ} {β : Fin N → Fin G.cd.ℓ} {S : Fin G.cd.ℓ → ℕ} {ι : Type*}
    {blk : ι → Fin G.cd.ℓ} (C : ∀ j, Fin (S (blk j)) → Einf G (blk j)) (Ψ : BMat G β S) :
    ∀ j, BIdx G β (blk j) → Einf G (blk j) :=
  fun j i => ∑ a, C j a * Ψ (blk j) a i

/-! ## 3. Kernels of blockwise matrices and `ε_X` -/

/-- The largest norm of a maximal (`s × s`) minor of an `s × I` matrix: `|ω(Ψ)|` for `s = #I - 1`
and `|det Ψ|` for `s = #I`. -/
def minorNorm {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*} [Fintype ι] (Ψ : Fin s → ι → Einf G lam) :
    ℝ :=
  ⨆ e : Fin s ↪ ι, ‖(Matrix.of fun a b => Ψ a (e b)).det‖

/-- `Ψ` is a blockwise matrix of full rank of a split of `N - 1` with kernel the line of `g`:
one block `λ_0` has `s_{λ_0} = n_{λ_0} - 1`, the others `s_λ = n_λ`, every block has a nonzero
maximal minor, and `Ψ g = 0`. -/
def IsKernelMat {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) {S : Fin G.cd.ℓ → ℕ}
    (Ψ : BMat G β S) (g : BVec G β) : Prop :=
  S lam0 + 1 = Fintype.card (BIdx G β lam0) ∧
    (∀ lam, lam ≠ lam0 → S lam = Fintype.card (BIdx G β lam)) ∧
    (∀ lam, minorNorm G (Ψ lam) ≠ 0) ∧ ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0

/-- All rows of a blockwise matrix, as a tuple of rows. -/
def allRows {N : ℕ} {β : Fin N → Fin G.cd.ℓ} {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G β S) :
    ∀ j : (Σ lam, Fin (S lam)), BIdx G β j.1 → Einf G j.1 :=
  fun j => Ψ j.1 j.2

/-- `ε_X(g) = δ_X(Ψ) / (|ω(Ψ_{λ_0})|^r ∏_{λ ≠ λ_0} |det Ψ_λ|^{r_λ})` for a full-rank blockwise `Ψ`
with kernel `E_{λ_0,∞} g` (`sec:height`, before "Hahn series"); independent of `Ψ`. The
normalizing factor is `∏_λ minorNorm(Ψ_λ)^{r_λ}`. Junk (`0`) if no such `Ψ` exists. -/
def epsX {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (lam0 : Fin G.cd.ℓ)
    (g : BVec G β) : ℝ :=
  open Classical in
  if h : ∃ S : Fin G.cd.ℓ → ℕ, ∃ Ψ : BMat G β S, IsKernelMat G β lam0 Ψ g then
    deltaExt G β X (fun j : (Σ lam, Fin (h.choose lam)) => j.1)
        (allRows G h.choose_spec.choose) /
      ∏ lam, minorNorm G (h.choose_spec.choose lam) ^ (G.cd.ψ lam).r
  else 0

/-! ## 4. Twisted Laurent series and `Θ` -/

/-- Coefficients of the inverse of `P = ∑_{k ≤ k₀} a_k τ^k` (`a_{k₀} ≠ 0`) in `k̄((τ^{-1}))`:
`Q = ∑_{j ≥ 0} b_j τ^{-k₀ - j}` with `Q P = 1`, i.e.
`b_j a_{k₀}^{q^{-k₀-j}} = [j = 0] - ∑_{i < j} b_i a_{k₀ + i - j}^{q^{-k₀-i}}`. -/
def twInvAux (P : ℤ → Kb) (k₀ : ℤ) : ℕ → Kb
  | j => ((if j = 0 then 1 else 0) -
      ∑ i : Fin j, twInvAux P k₀ i.1 * twistPow Fq (-k₀ - i.1) (P (k₀ + i.1 - j))) /
      twistPow Fq (-k₀ - j) (P k₀)
  decreasing_by exact i.2

variable (Fq) in
/-- The inverse `P^{-1}` in `k̄((τ^{-1}))` of a twisted Laurent series with top degree `k₀`
(`0` if the support is not bounded above or `P = 0`). -/
def twInv (P : ℤ → Kb) : ℤ → Kb :=
  open Classical in
  if h : BddAbove (Function.support P) ∧ (Function.support P).Nonempty then
    let k₀ := sSup (Function.support P)
    fun m => if m ≤ -k₀ then twInvAux (Fq := Fq) P k₀ (-k₀ - m).toNat else 0
  else 0

/-- `Θ` on `E_λ` (`sec:height`, "Hahn series"): `Θ(c) = ψ_a^{-1} ψ_{ac}` for `a ∈ A ∖ 0` with
`ac ∈ R_λ`, the unique extension of `c ↦ ψ_c` from `R_λ` to a ring embedding of `E_λ`. -/
def thetaE (lam : Fin G.cd.ℓ) (c : G.E lam) : ℤ → Kb :=
  let a := Classical.epsilon fun a : Polynomial Fq =>
    a ≠ 0 ∧ polyToK a * (c : Kb) ∈ endDiffs (G.cd.ψ lam)
  twMul Fq (twInv Fq (twOfAdd (phiAG (G.cd.ψ lam) a)))
    (twOfAdd (endoOf G lam (polyToK a * (c : Kb))))

/-- **`Θ : E_{λ,∞} → k̄((τ^{-1}))`**, coefficientwise: the `k`-th coefficient of `Θ(x)` is the
eventual value of the `k`-th coefficient of `Θ(c)` as `c → x` in `E_λ` (limit for the discrete
topology on `k̄`; `Θ` is isometric up to the factor `r`, so these coefficients stabilize). -/
def thetaCoeff {lam : Fin G.cd.ℓ} (x : Einf G lam) (k : ℤ) : Kb :=
  letI : TopologicalSpace Kb := ⊥
  Filter.limUnder (Filter.comap (coeE G) (nhds x)) fun c => thetaE G lam c k

/-! ## 5. Hahn series and `E_X` -/

/-- `κ = k̄(p_1, …, p_N)`, the field of the generic point `p`. -/
abbrev kappa (N : ℕ) (Kb : Type v) [Field Kb] : Type v := FractionRing (MvPolynomial (Fin N) Kb)

/-- The exponent embedding `j ↦ q^{k₀ - j}` of `ℕ` into `ℚᵒᵈ` (order preserving because larger
`j` gives a smaller exponent). -/
def expEmb (k₀ : ℤ) : ℕ ↪o ℚᵒᵈ :=
  OrderEmbedding.ofStrictMono (fun j => OrderDual.toDual ((Fintype.card Fq : ℚ) ^ (k₀ - j)))
    (fun j j' hjj' => by
      change ((Fintype.card Fq : ℚ) ^ (k₀ - j')) < (Fintype.card Fq : ℚ) ^ (k₀ - j)
      have hq : (1 : ℚ) < Fintype.card Fq := by
        exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
      exact zpow_lt_zpow_right₀ hq (by omega))

variable (Fq) in
/-- The Hahn series `∑_{k ≤ k₀} a_k Y^{q^k}` of a twisted Laurent series `a` whose support is
bounded above by `k₀` (`0` if the support is unbounded), over a field `κ ⊇ k̄`. -/
def twSeriesHahn (κ : Type*) [Field κ] [Algebra Kb κ] (a : ℤ → Kb) : HahnSeries ℚᵒᵈ κ :=
  open Classical in
  if h : BddAbove (Function.support a) then
    HahnSeries.embDomain (expEmb (Fq := Fq) h.choose)
      (HahnSeries.toPowerSeries.symm
        (PowerSeries.mk fun j => algebraMap Kb κ (a (h.choose - j))))
  else 0

/-- **`Θ(x)(Y)`** for `x ∈ E_{λ,∞}`. -/
def thetaSeries (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ} (x : Einf G lam) :
    HahnSeries ℚᵒᵈ κ :=
  twSeriesHahn Fq κ (thetaCoeff G x)

/-- **`E_X(g) = -v(F(p + Θ(g)(Y)))`** (`sec:height`, "Hahn series"), for `X = {F = 0}` in a
sub-product with block map `β` and a blockwise vector `g` (coordinate `i` gets `Θ(g_{β i, i})(Y)`;
for `g = (g_{λ_0}, 0)` this is the manuscript's `Θ(g)(Y)`). `-v` is the largest exponent. -/
def EX {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) (g : BVec G β) : ℚ :=
  OrderDual.ofDual <| HahnSeries.order <|
    MvPolynomial.eval₂ ((HahnSeries.C : kappa N Kb →+* HahnSeries ℚᵒᵈ (kappa N Kb)).comp
        (algebraMap Kb (kappa N Kb)))
      (fun i => HahnSeries.C (algebraMap (MvPolynomial (Fin N) Kb) (kappa N Kb)
          (MvPolynomial.X i)) + thetaSeries G (kappa N Kb) (g (β i) ⟨i, rfl⟩)) F

end

end ZilberPinkLowDim.Sec5
