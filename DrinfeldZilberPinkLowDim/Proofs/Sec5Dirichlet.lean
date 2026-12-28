module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 5: `lem:dirichlet`

Task ZL-19, label `lem:dirichlet` of `ZilberPinkLowDim.Sec5Draft`. The manuscript counts
`𝔽_q`-dimensions with Riemann-Roch. We use a pigeonhole argument that needs only the
cocompactness of `Γ` and the local compactness of `E_{λ,∞}` (`einf_properSpace`; the discreteness and `B_λ`-stability of `Γ` are not needed):

Cover the compact ball `‖x‖ ≤ R` of `V` (`R` the covering radius of `Γ`) by `N` balls of radius
`ε'/2`, `ε' = min(ε, ‖u‖)`. For the `N + 1` scalars `c_j = T^j ∈ A ⊆ E_{λ,∞}` write
`c_j u = γ_j + r_j` with `γ_j ∈ Γ`, `‖r_j‖ ≤ R`. Two of the `r_j` lie in one small ball, so
`γ = γ_i - γ_j`, `c = c_i - c_j` have `‖γ - c u‖ < ε'`. Since `|c| ≥ 1` (a nonzero polynomial),
`‖c u‖ ≥ ‖u‖ ≥ ε'`, so `γ ≠ 0`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- **Local compactness of `E_{λ,∞}`**: the completion of `E_λ` (finite over `k`) at `∞_λ` is
a finite extension of `k_∞ = 𝔽_q((1/T))`, hence a local field, and its closed balls are compact.
Proof: `σ : E_λ → \overline{k_∞}` is an isometry onto its image for the spectral norm
(`absE_eq_spectralNorm`, which uses the unique place above `∞`), and lands in the finite extension
`L = k_∞(σ(b_1), …, σ(b_n))` (`b` a `k`-basis of `E_λ`). `L` is complete and proper (finite
dimensional over the proper `k_∞`, `KinfLocal.kinf_properSpace`), so `σ` extends to an isometry
`E_{λ,∞} → L`, which is a closed embedding. -/
theorem einf_properSpace (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)
    [FiniteDimensional (RatFunc Fq) (G.E lam)] : ProperSpace (Einf G lam) := by
  classical
  let K := KInfN Fq
  let Ω := AlgebraicClosure K
  let σ := sigmaInf (G.E lam)
  let b := Module.finBasis (RatFunc Fq) (G.E lam)
  let L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range fun i => σ (b i))
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨i, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := RatFunc Fq) (b i)).map σ).tower_top
  have hσL : ∀ e : G.E lam, σ e ∈ L := by
    intro e
    rw [← b.sum_repr e, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply (RatFunc Fq) K Ω]
    exact mul_mem (L.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  letI : NormedField L := spectralNorm.normedField K L
  letI : NormedSpace K L := spectralNorm.normedSpace K L
  haveI : CompleteSpace L := spectralNorm.completeSpace K L
  haveI : ProperSpace L := FiniteDimensional.proper K L
  let j : WithAbs (absEAbv G lam) → L := fun x => ⟨σ (WithAbs.ofAbs x), hσL _⟩
  have hj : Isometry j := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : j x - j y = ⟨σ (WithAbs.ofAbs x - WithAbs.ofAbs y), hσL _⟩ := by
      apply Subtype.ext
      simp [j, map_sub]
    rw [e1]
    change spectralNorm K L _ = absE (G.E lam) ((WithAbs.ofAbs (x - y) : G.E lam) : Kb)
    rw [spectralNorm.eq_of_tower (K := K) (L := Ω), WithAbs.ofAbs_sub,
      absE_eq_spectralNorm _ _ (minpoly_map_kinf_irreducible _ (G.cd.ψ_s lam) _)]
    rfl
  have hf : Isometry (fun x : Einf G lam =>
      UniformSpace.Completion.extension j (AbsoluteValue.Completion.toCompletion x)) :=
    hj.completion_extension.comp (AbsoluteValue.Completion.isometry_toCompletion _)
  exact ⟨fun x r => by
    have h := hf.isClosedEmbedding.isCompact_preimage (isCompact_closedBall
      (UniformSpace.Completion.extension j (AbsoluteValue.Completion.toCompletion x)) r)
    rw [hf.preimage_closedBall] at h
    exact h⟩

/-- A nonzero polynomial has absolute value at least `1` in `E_λ`. -/
theorem one_le_absE_polyToK (E : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) E] (a : Polynomial Fq) (ha : a ≠ 0) :
    1 ≤ absE E (polyToK (Fq := Fq) (Kb := Kb) a) := by
  have hK : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha
  change 1 ≤ absE E (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) a))
  rw [absE_algebraMap E _ hK, RatFunc.intDegree_polynomial]
  have hq : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  exact one_le_zpow₀ hq (by positivity)

/-- `lem:dirichlet` from local compactness and cocompactness. -/
theorem dirichlet_core (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)
    [FiniteDimensional (RatFunc Fq) (G.E lam)] [ProperSpace (Einf G lam)] (m : ℕ)
    (Γ : AddSubgroup (Fin m → Einf G lam))
    (hcocpt : ∃ R : ℝ, ∀ x : Fin m → Einf G lam, ∃ γ ∈ Γ, ‖x - γ‖ ≤ R)
    (u : Fin m → Einf G lam) (hu : u ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ ∈ Γ, γ ≠ 0 ∧ ∃ c : Einf G lam, ‖γ - c • u‖ < ε := by
  classical
  obtain ⟨R, hR⟩ := hcocpt
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set ε' := min ε ‖u‖ with hε'
  have hε'0 : 0 < ε' := lt_min hε hu0
  have hcpt : IsCompact (Metric.closedBall (0 : Fin m → Einf G lam) R) :=
    isCompact_closedBall _ _
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hcpt.totallyBounded (ε' / 2)
    (half_pos hε'0)
  set tF := ht.toFinset
  set N := tF.card
  -- the scalars `c_j = T^j`
  let xs : Fin (N + 1) → G.E lam := fun j =>
    algebraMap (RatFunc Fq) (G.E lam)
      (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (j : ℕ)))
  have hγ : ∀ j : Fin (N + 1), ∃ γ ∈ Γ, ‖coeE G (xs j) • u - γ‖ ≤ R := fun j => hR _
  choose γs hγs hγR using hγ
  have hmem : ∀ j, coeE G (xs j) • u - γs j ∈ Metric.closedBall (0 : Fin m → Einf G lam) R := by
    intro j; rw [Metric.mem_closedBall, dist_zero_right]; exact hγR j
  have hy : ∀ j, ∃ y : tF, coeE G (xs j) • u - γs j ∈ Metric.ball (y : Fin m → Einf G lam)
      (ε' / 2) := by
    intro j
    have := hcov (hmem j)
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hyt, hy⟩ := this
    exact ⟨⟨y, ht.mem_toFinset.mpr hyt⟩, hy⟩
  choose ys hys using hy
  obtain ⟨i, j, hij, hyij⟩ : ∃ i j, i ≠ j ∧ ys i = ys j := by
    apply Fintype.exists_ne_map_eq_of_card_lt
    simp [N]
  have hsub : ∀ e c : G.E lam, coeE G e - coeE G c = coeE G (e - c) := fun e c =>
    (AbsoluteValue.Completion.coe_sub (WithAbs.toAbs _ e) (WithAbs.toAbs _ c)).symm
  set ri := coeE G (xs i) • u - γs i
  set rj := coeE G (xs j) • u - γs j
  have hclose : ‖ri - rj‖ < ε' := by
    have h1 := hys i
    have h2 := hys j
    rw [hyij] at h1
    rw [Metric.mem_ball] at h1 h2
    calc ‖ri - rj‖ = dist ri rj := (dist_eq_norm _ _).symm
      _ ≤ dist ri (ys j) + dist rj (ys j) := dist_triangle_right _ _ _
      _ < ε' / 2 + ε' / 2 := add_lt_add h1 h2
      _ = ε' := add_halves ε'
  have hc : 1 ≤ ‖coeE G (xs i) - coeE G (xs j)‖ := by
    rw [hsub, norm_coeE]
    have hne : (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : Polynomial Fq) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have := congrArg Polynomial.natDegree h
      simp only [Polynomial.natDegree_X_pow] at this
      exact hij (Fin.ext this)
    have := one_le_absE_polyToK (G.E lam) _ hne
    simpa [xs, polyToK, map_sub] using this
  refine ⟨γs i - γs j, Γ.sub_mem (hγs i) (hγs j), ?_, coeE G (xs i) - coeE G (xs j), ?_⟩
  · intro h0
    have heq : (coeE G (xs i) - coeE G (xs j)) • u = ri - rj := by
      rw [sub_eq_zero] at h0
      simp only [ri, rj, sub_smul, h0]
      abel
    have h1 : ‖u‖ ≤ ‖(coeE G (xs i) - coeE G (xs j)) • u‖ := by
      rw [norm_smul]; exact le_mul_of_one_le_left (norm_nonneg _) hc
    rw [heq] at h1
    exact absurd (lt_of_le_of_lt h1 (hclose.trans_le (min_le_right _ _))) (lt_irrefl _)
  · have heq : γs i - γs j - (coeE G (xs i) - coeE G (xs j)) • u = -(ri - rj) := by
      simp only [ri, rj, sub_smul]; abel
    rw [heq, norm_neg]
    exact hclose.trans_le (min_le_left _ _)

/-- **`lem:dirichlet`** with the hypotheses (and binder order) of the draft statement. Uses only
cocompactness; discreteness and `B_λ`-stability are not needed. -/
theorem dirichlet_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (m : ℕ) (Γ : AddSubgroup (Fin m → Einf G lam))
    (_hB : ∀ c ∈ intE G lam, ∀ γ ∈ Γ, coeE G c • γ ∈ Γ)
    (_hdisc : ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, γ ≠ 0 → r ≤ ‖γ‖)
    (hcocpt : ∃ R : ℝ, ∀ x : Fin m → Einf G lam, ∃ γ ∈ Γ, ‖x - γ‖ ≤ R)
    (u : Fin m → Einf G lam) (hu : u ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ ∈ Γ, γ ≠ 0 ∧ ∃ c : Einf G lam, ‖γ - c • u‖ < ε := by
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have := einf_properSpace G lam
  exact dirichlet_core G lam m Γ hcocpt u hu ε hε

end

end ZilberPinkLowDim.Sec5
