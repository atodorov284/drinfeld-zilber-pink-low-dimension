module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnEps
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnTheta
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnC
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnA
public import DrinfeldZilberPinkLowDim.Unified.Varieties.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `lem:hahn` (statement split)

Task ZL-19, label `lem:hahn` of `ZilberPinkLowDim.Sec5Draft` (frozen 2026-12-26). The three parts
are stated separately and `hahn_proof` combines them. `hahn_a` is proved in `Proofs/Sec5HahnA.lean`
(`opus-zpl-f5b`, modulo the open geometric core `HahnA.normDeg_kmat`), `hahn_c` is open. `hahn_b` is
proved (`opus-zpl-s5n`) from `hahn_a` and four helpers, all proved (`opus-zpl-s5q`) modulo
helpers in other files: `EX_tsmul` (homogeneity, `Proofs/Sec5HahnTheta.lean`, open helper
`exists_sigma`), `EX_approx` (ultrametric bound, `Proofs/Sec5HahnShift.lean`,
`Proofs/Sec5HahnTheta.lean`), `epsX_tsmul` (line invariance) and `epsX_tendsto` (continuity,
`Proofs/Sec5HahnEps.lean`, open helper `deltaExt_lmul`). The `Θ` facts they use are in
`Infra/ThetaFacts.lean` (open: four finite-level facts about `thetaE`).

## Proof route (manuscript, `lem:hahn`)

(a) For integral `g_{λ_0}`: `M_0` integral with rows spanning `g^⊥`, `ω(M_0) = β g`; the index of
`H_g = (ker f_{M_0})^0 = f_g(ψ_{λ_0})` in `ker f_{M_0}` is `#(O/𝔞)^{n'} |β|^r` (Fitting ideals over
the Dedekind domain `O`, torsion of `ψ`), `E_X(g) = #ψ[𝔞] ℓ` (length of the generic fibre of
`F(p + f_g(y))`, using `Θ(g)(Y) = f_g(Y)`), and `Δ(M) = [ker f_M : H_g] ℓ`.
(b) Homogeneity `E_X(cg) = |c|^r E_X(g)` (the substitution `σ : Y ↦ Θ(c)(Y)` on Hahn series,
Neumann's lemma), approximation `T^N g = g_N + h` (`lem:approx`, `approx_proof`), the ultrametric
bound `|E_X(T^N g) - E_X(g_N)| ≤ D_F max(1, ρ^r)`, (a), and continuity of `ε_X`
(`prop:continuity`, which is needed for the block data `(N, β)` of the sub-product).
(c) The stabilizer `S_A = ⋂_a Φ_a^{-1}(S)` of `X`, its reduced identity component is special
(`lem:normalized`(b), `prop:quotient`, using `H_Pink`, `H_Tate`), and the component group is finite
étale.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

/-- **`lem:hahn`(a)** (`HahnA.hahn_a_proof`, `Proofs/Sec5HahnA.lean`). -/
theorem hahn_a {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    (_hβ : ∃ i, β i = lam0) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb))
    (_hX : IsIrred X) (_hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    (_hdim : vdim X + 1 = N) :
    ∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (∀ i, ∃ c ∈ intE G lam0, g lam0 i = coeE G c) →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g :=
  HahnA.hahn_a_proof G _hG _hmax β lam0 F X _hX _hXF _hdim

/-! ### Helpers for (b) (`opus-zpl-s5n`)

`hahn_b` is proved from `hahn_a` and four helpers with exact statements: homogeneity of `E_X`
under `T^n` (`EX_tsmul`, the substitution `σ` and Neumann's lemma, open), the ultrametric bound
`EX_approx` (open), the line invariance `epsX_tsmul` (proved) and the continuity `epsX_tendsto` of
`ε_X` (open). -/

section HahnB

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
  [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

/-- `t g` for `t ∈ 𝔽_q(T)`, acting on every block. -/
def tsmul {N : ℕ} {β : Fin N → Fin G.cd.ℓ} (t : RatFunc Fq) (g : BVec G β) : BVec G β :=
  fun lam i => coeE G (algebraMap (RatFunc Fq) (G.E lam) t) * g lam i

/-- `g = (g_{λ_0}, 0)`. -/
def SuppIn {N : ℕ} {β : Fin N → Fin G.cd.ℓ} (lam0 : Fin G.cd.ℓ) (g : BVec G β) : Prop :=
  ∀ lam, lam ≠ lam0 → g lam = 0

/-- **Homogeneity** `E_X(T^n g) = |T^n|^r E_X(g)` (`HahnTheta.EX_tsmul_of`: the substitution
`σ : Y ↦ Θ(T^n)(Y)` on Hahn series, Neumann's lemma). -/
theorem EX_tsmul (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) (hdim : vdim X + 1 = N)
    (g : BVec G β) (hg : SuppIn G lam0 g) (hg0 : g lam0 ≠ 0) (n : ℕ) :
    (EX G β F (tsmul G (RatFunc.X ^ n) g) : ℝ) =
      ((Fintype.card Fq : ℝ) ^ n) ^ (G.cd.ψ lam0).r * EX G β F g :=
  HahnTheta.EX_tsmul_of G hG hmax β lam0 F g hg n

/-- **The ultrametric bound** `|E_X(g) - E_X(g')| ≤ D_F max(1, R^r)` for `|g - g'| ≤ R`
(`HahnTheta.EX_approx_of`:
`F(p + Θ(g)(Y)) = Q(p + Θ(g - g')(Y), Y)` with `Q(p, Y) = F(p + Θ(g')(Y))`, additivity of `Θ`, and
`v(Θ(h)(Y)) = -|h|^r`). -/
theorem EX_approx (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) (hdim : vdim X + 1 = N)
    (g g' : BVec G β) (hg : SuppIn G lam0 g) (hg' : SuppIn G lam0 g') (R : ℝ) (hR : 0 ≤ R)
    (hgg' : ∀ i, ‖g lam0 i - g' lam0 i‖ ≤ R) :
    |(EX G β F g : ℝ) - EX G β F g'| ≤ F.totalDegree * max 1 (R ^ (G.cd.ψ lam0).r) :=
  HahnTheta.EX_approx_of G hG hmax β lam0 F g g' hg hg' R hR hgg'

/-- `epsX` through its kernel-matrix predicate. -/
def epsAux {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb))
    (P : ∀ S : Fin G.cd.ℓ → ℕ, BMat G β S → Prop) : ℝ :=
  open Classical in
  if h : ∃ S : Fin G.cd.ℓ → ℕ, ∃ Ψ : BMat G β S, P S Ψ then
    deltaExt G β X (fun j : (Σ lam, Fin (h.choose lam)) => j.1)
        (allRows G h.choose_spec.choose) /
      ∏ lam, minorNorm G (h.choose_spec.choose lam) ^ (G.cd.ψ lam).r
  else 0

theorem epsX_eq_epsAux {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb))
    (lam0 : Fin G.cd.ℓ) (g : BVec G β) :
    epsX G β X lam0 g = epsAux G β X (fun S Ψ => IsKernelMat G β lam0 (S := S) Ψ g) := rfl

theorem coeE_algebraMap_ne_zero (lam : Fin G.cd.ℓ) {t : RatFunc Fq} (ht : t ≠ 0) :
    coeE G (algebraMap (RatFunc Fq) (G.E lam) t) ≠ 0 := by
  rw [← norm_pos_iff, norm_coeE]
  have h0 : ((algebraMap (RatFunc Fq) (G.E lam) t : G.E lam) : Kb) ≠ 0 := by
    rw [Ne, ZeroMemClass.coe_eq_zero]
    exact (map_ne_zero _).2 ht
  exact lt_of_le_of_ne (absE_nonneg _ _) (Ne.symm ((absE_eq_zero_iff _ _).not.2 (by
    intro h; exact h0 (by exact_mod_cast congrArg Subtype.val h))))

/-- **`ε_X` depends only on the line of `g`** (for scalars `t ∈ 𝔽_q(T)^×`: the kernel matrices of
`t g` and `g` coincide). -/
theorem epsX_tsmul (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hdim : vdim X + 1 = N) (g : BVec G β) (hg : SuppIn G lam0 g) (hg0 : g lam0 ≠ 0)
    (t : RatFunc Fq) (ht : t ≠ 0) :
    epsX G β X lam0 (tsmul G t g) = epsX G β X lam0 g := by
  rw [epsX_eq_epsAux, epsX_eq_epsAux]
  congr 1
  funext S Ψ
  apply propext
  unfold IsKernelMat
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun lam => forall_congr' fun a => ?_
  have hc := coeE_algebraMap_ne_zero G lam ht
  have : ∑ i, Ψ lam a i * tsmul G t g lam i =
      coeE G (algebraMap (RatFunc Fq) (G.E lam) t) * ∑ i, Ψ lam a i * g lam i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [tsmul]
    ring
  rw [this, mul_eq_zero, or_iff_right hc]

/-- **Continuity of `ε_X`** at `g = (g_{λ_0}, 0) ≠ 0` (`HahnEps.epsX_tendsto_of`: a continuous local choice of the
kernel matrix `Ψ` and `prop:continuity`, `continuity_gen`). -/
theorem epsX_tendsto (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hdim : vdim X + 1 = N) (g : BVec G β) (hg : SuppIn G lam0 g) (hg0 : g lam0 ≠ 0)
    (u : ℕ → BVec G β) (hu : ∀ n, SuppIn G lam0 (u n))
    (hlim : ∀ i, Filter.Tendsto (fun n => u n lam0 i) Filter.atTop (nhds (g lam0 i))) :
    Filter.Tendsto (fun n => epsX G β X lam0 (u n)) Filter.atTop
      (nhds (epsX G β X lam0 g)) :=
  HahnEps.epsX_tendsto_of G hG hmax β lam0 X hX hdim g hg hg0 u (fun n => hu n) hlim

theorem norm_coeE_X_pow (lam : Fin G.cd.ℓ) (n : ℕ) :
    ‖coeE G (algebraMap (RatFunc Fq) (G.E lam) (RatFunc.X ^ n))‖ =
      (Fintype.card Fq : ℝ) ^ n := by
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hX : (RatFunc.X : RatFunc Fq) ^ n =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ n) := by
    rw [map_pow, RatFunc.algebraMap_X]
  rw [norm_coeE]
  change absE (G.E lam) (algebraMap (RatFunc Fq) Kb ((RatFunc.X : RatFunc Fq) ^ n)) = _
  rw [absE_algebraMap _ _ (pow_ne_zero _ RatFunc.X_ne_zero), hX, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_pow, zpow_natCast]

theorem norm_coeE_X_pow_inv (lam : Fin G.cd.ℓ) (n : ℕ) :
    ‖coeE G (algebraMap (RatFunc Fq) (G.E lam) (RatFunc.X ^ n)⁻¹)‖ =
      (Fintype.card Fq : ℝ) ^ (-(n : ℤ)) := by
  rw [norm_coeE]
  exact absEAbv_tInvEB G lam n

theorem rowNorm_nonneg {ι : Type*} [Fintype ι] {lam : Fin G.cd.ℓ} (b : ι → Einf G lam) :
    0 ≤ rowNorm G b :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_le_rowNorm {ι : Type*} [Fintype ι] {lam : Fin G.cd.ℓ} (b : ι → Einf G lam) (i : ι) :
    ‖b i‖ ≤ rowNorm G b :=
  le_ciSup (f := fun j => ‖b j‖) (Set.finite_range _).bddAbove i

theorem rowNorm_le {ι : Type*} [Fintype ι] {lam : Fin G.cd.ℓ} (b : ι → Einf G lam) {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ i, ‖b i‖ ≤ R) : rowNorm G b ≤ R :=
  Real.iSup_le h hR

theorem abs_rowNorm_sub_le {ι : Type*} [Fintype ι] {lam : Fin G.cd.ℓ} (b b' : ι → Einf G lam)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, ‖b i - b' i‖ ≤ R) : |rowNorm G b - rowNorm G b'| ≤ R := by
  rw [abs_le]
  constructor
  · have : rowNorm G b' ≤ rowNorm G b + R := by
      refine rowNorm_le G b' (add_nonneg (rowNorm_nonneg G b) hR) fun i => ?_
      have h1 := norm_le_rowNorm G b i
      have h2 : ‖b' i‖ ≤ ‖b i‖ + ‖b i - b' i‖ := by
        have := norm_sub_le (b i) (b i - b' i)
        rwa [sub_sub_cancel] at this
      linarith [h i]
    linarith
  · have : rowNorm G b ≤ rowNorm G b' + R := by
      refine rowNorm_le G b (add_nonneg (rowNorm_nonneg G b') hR) fun i => ?_
      have h1 := norm_le_rowNorm G b' i
      have h2 : ‖b i‖ ≤ ‖b' i‖ + ‖b i - b' i‖ := by
        have := norm_add_le (b' i) (b i - b' i)
        rwa [add_sub_cancel] at this
      linarith [h i]
    linarith

end HahnB

/-- **`lem:hahn`(b)** (from `hahn_a` and the helpers above). -/
theorem hahn_b {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    (hβ : ∃ i, β i = lam0) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb))
    (hX : IsIrred X) (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    (hdim : vdim X + 1 = N) :
    ∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g := by
  intro g hg hg0
  classical
  set r := (G.cd.ψ lam0).r with hr
  set q : ℝ := (Fintype.card Fq : ℝ) with hq
  have hq1 : 1 < q := by rw [hq]; exact_mod_cast Fintype.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq1
  choose ρ hρ c hcint hc using fun lam => approx_proof G lam
  -- the integral approximations `g_n` of `T^n g`
  let gN : ℕ → BVec G β := fun n lam i =>
    if g lam i = 0 then 0 else coeE G (c lam (tsmul G (RatFunc.X ^ n) g lam i))
  have hgNS : ∀ n, SuppIn G lam0 (gN n) := by
    intro n lam hlam
    funext i
    simp [gN, hg lam hlam]
  have hgNint : ∀ n i, ∃ c' ∈ intE G lam0, gN n lam0 i = coeE G c' := by
    intro n i
    by_cases h0 : g lam0 i = 0
    · have hz : (0 : G.E lam0) ∈ intE G lam0 := by
        have := intE_sub G lam0 (hcint lam0 0) (hcint lam0 0)
        rwa [sub_self] at this
      refine ⟨0, hz, ?_⟩
      simp only [gN, h0, if_true]
      exact (map_zero (coeEHom G lam0)).symm
    · exact ⟨c lam0 (tsmul G (RatFunc.X ^ n) g lam0 i), hcint lam0 _, by simp [gN, h0]⟩
  have hdist : ∀ n i, ‖tsmul G (RatFunc.X ^ n) g lam0 i - gN n lam0 i‖ ≤ ρ lam0 := by
    intro n i
    by_cases h0 : g lam0 i = 0
    · simp [gN, tsmul, h0, (hρ lam0).le]
    · simp only [gN, h0, if_false]
      exact hc lam0 _
  have hnorm_t : ∀ n (i : BIdx G β lam0),
      ‖tsmul G (RatFunc.X ^ n) g lam0 i‖ = q ^ n * ‖g lam0 i‖ := by
    intro n i
    simp only [tsmul]
    rw [norm_mul, norm_coeE_X_pow]
  obtain ⟨i0, hi0⟩ : ∃ i, g lam0 i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hg0 (funext h)
  have hgi0 : 0 < ‖g lam0 i0‖ := norm_pos_iff.mpr hi0
  have hev : ∀ᶠ n in Filter.atTop, ρ lam0 < q ^ n * ‖g lam0 i0‖ := by
    have : Filter.Tendsto (fun n : ℕ => q ^ n * ‖g lam0 i0‖) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hq1).atTop_mul_const hgi0
    exact this.eventually_gt_atTop _
  have hne : ∀ᶠ n in Filter.atTop, gN n lam0 ≠ 0 := by
    filter_upwards [hev] with n hn
    intro h
    have h1 := hdist n i0
    rw [h, Pi.zero_apply, sub_zero, hnorm_t] at h1
    linarith
  set R := rowNorm G (g lam0) with hR
  have hrow : ∀ n, |rowNorm G (gN n lam0) - q ^ n * R| ≤ ρ lam0 := by
    intro n
    have hrt : rowNorm G (tsmul G (RatFunc.X ^ n) g lam0) = q ^ n * R := by
      rw [hR]
      unfold rowNorm
      simp only [hnorm_t]
      exact (Real.mul_iSup_of_nonneg (pow_nonneg hq0.le n) _).symm
    rw [← hrt, abs_sub_comm]
    exact abs_rowNorm_sub_le G _ _ (hρ lam0).le (hdist n)
  have hgeo : ∀ C : ℝ, Filter.Tendsto (fun n : ℕ => C / q ^ n) Filter.atTop (nhds 0) := fun C =>
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hq1)
  have hlimR : Filter.Tendsto (fun n => rowNorm G (gN n lam0) / q ^ n) Filter.atTop (nhds R) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (hgeo (ρ lam0))
    rw [Real.norm_eq_abs]
    have hqn : 0 < q ^ n := pow_pos hq0 n
    rw [show rowNorm G (gN n lam0) / q ^ n - R = (rowNorm G (gN n lam0) - q ^ n * R) / q ^ n by
      field_simp, abs_div, abs_of_pos hqn]
    exact div_le_div_of_nonneg_right (hrow n) hqn.le
  have hlimE : Filter.Tendsto (fun n => epsX G β X lam0 (gN n)) Filter.atTop
      (nhds (epsX G β X lam0 g)) := by
    let u : ℕ → BVec G β := fun n => tsmul G (RatFunc.X ^ n)⁻¹ (gN n)
    have hu : ∀ n, SuppIn G lam0 (u n) := fun n lam hlam => by
      funext i
      have := congrFun (hgNS n lam hlam) i
      simp only [u, tsmul, Pi.zero_apply] at this ⊢
      rw [this, mul_zero]
    have hconv : ∀ i, Filter.Tendsto (fun n => u n lam0 i) Filter.atTop (nhds (g lam0 i)) := by
      intro i
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (hgeo (ρ lam0))
      have h1 : coeE G (algebraMap (RatFunc Fq) (G.E lam0) (RatFunc.X ^ n)⁻¹) *
          coeE G (algebraMap (RatFunc Fq) (G.E lam0) (RatFunc.X ^ n)) = 1 := by
        change coeEHom G lam0 _ * coeEHom G lam0 _ = 1
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), map_one,
          map_one]
      have key : u n lam0 i - g lam0 i =
          coeE G (algebraMap (RatFunc Fq) (G.E lam0) (RatFunc.X ^ n)⁻¹) *
            (gN n lam0 i - tsmul G (RatFunc.X ^ n) g lam0 i) := by
        simp only [u, tsmul]
        linear_combination (g lam0 i) * h1
      rw [key, norm_mul, norm_coeE_X_pow_inv, norm_sub_rev, zpow_neg, zpow_natCast,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hdist n i) (inv_nonneg.2 (pow_nonneg hq0.le n))
    refine (epsX_tendsto G hG hmax β lam0 X hX hdim g hg hg0 u hu hconv).congr' ?_
    filter_upwards [hne] with n hn
    exact epsX_tsmul G hG hmax β lam0 X hX hdim (gN n) (hgNS n) hn _
      (inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero))
  have hlimA : Filter.Tendsto
      (fun n => (rowNorm G (gN n lam0) / q ^ n) ^ r * epsX G β X lam0 (gN n)) Filter.atTop
      (nhds (R ^ r * epsX G β X lam0 g)) := (hlimR.pow r).mul hlimE
  set K : ℝ := (F.totalDegree : ℝ) * max 1 (ρ lam0 ^ r) with hK
  have hbound : ∀ᶠ n in Filter.atTop, |(EX G β F g : ℝ) -
      (rowNorm G (gN n lam0) / q ^ n) ^ r * epsX G β X lam0 (gN n)| ≤ K / (q ^ n) ^ r := by
    filter_upwards [hne] with n hn
    have hA := hahn_a G hP hT hG hmax β lam0 hβ F X hX hXF hdim (gN n) (hgNS n) hn (hgNint n)
    have hTn := EX_tsmul G hG hmax β lam0 F X hX hXF hdim g hg hg0 n
    have htS : SuppIn G lam0 (tsmul G (RatFunc.X ^ n) g) := fun lam hlam => by
      funext i
      have := congrFun (hg lam hlam) i
      simp only [tsmul, Pi.zero_apply] at this ⊢
      rw [this, mul_zero]
    have hap := EX_approx G hG hmax β lam0 F X hX hXF hdim _ _ htS (hgNS n) (ρ lam0)
      (hρ lam0).le (hdist n)
    rw [hTn, hA] at hap
    have hqr : 0 < (q ^ n) ^ r := by positivity
    have : (EX G β F g : ℝ) - (rowNorm G (gN n lam0) / q ^ n) ^ r * epsX G β X lam0 (gN n) =
        ((q ^ n) ^ r * EX G β F g - rowNorm G (gN n lam0) ^ r * epsX G β X lam0 (gN n)) /
          (q ^ n) ^ r := by
      rw [div_pow]
      field_simp
    rw [this, abs_div, abs_of_pos hqr]
    exact div_le_div_of_nonneg_right hap hqr.le
  have hr1 : r ≠ 0 := (G.cd.ψ lam0).r_pos.ne'
  have hKlim : Filter.Tendsto (fun n : ℕ => K / (q ^ n) ^ r) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((Filter.tendsto_pow_atTop hr1).comp (tendsto_pow_atTop_atTop_of_one_lt hq1))
  have hlimA' : Filter.Tendsto
      (fun n => (rowNorm G (gN n lam0) / q ^ n) ^ r * epsX G β X lam0 (gN n)) Filter.atTop
      (nhds (EX G β F g : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ hKlim
    filter_upwards [hbound] with n hn
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hn
  exact tendsto_nhds_unique hlimA' hlimA

/-- **`lem:hahn`(c)** (open). -/
theorem hahn_c {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    (_hβ : ∃ i, β i = lam0) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb))
    (_hX : IsIrred X) (_hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    (_hdim : vdim X + 1 = N) :
    ∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 → EX G β F g = 0 →
      (∀ x ∈ X, ∀ h ∈ HRgSet G β g, x + h ∈ X) ∧ 1 ≤ varDim (HRgSet G β g) :=
  HahnC.hahn_c_proof G _hP _hT _hG _hmax β lam0 _hβ F X _hX _hXF _hdim

/-- **`lem:hahn`** with the hypotheses (and binder order) of the frozen statement. -/
theorem hahn_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    (hβ : ∃ i, β i = lam0) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) (hdim : vdim X + 1 = N) :
    (∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (∀ i, ∃ c ∈ intE G lam0, g lam0 i = coeE G c) →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g) ∧
    (∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g) ∧
    (∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 → EX G β F g = 0 →
      (∀ x ∈ X, ∀ h ∈ HRgSet G β g, x + h ∈ X) ∧ 1 ≤ varDim (HRgSet G β g)) :=
  ⟨hahn_a G hP hT hG hmax β lam0 hβ F X hX hXF hdim,
    hahn_b G hP hT hG hmax β lam0 hβ F X hX hXF hdim,
    hahn_c G hP hT hG hmax β lam0 hβ F X hX hXF hdim⟩

end

end ZilberPinkLowDim.Sec5
