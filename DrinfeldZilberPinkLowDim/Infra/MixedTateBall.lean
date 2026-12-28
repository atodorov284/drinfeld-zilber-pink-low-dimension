module

public import DrinfeldZilberPinkLowDim.Infra.MixedTate

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Finiteness of a mixed system over every small ball near a point with finite fibre (ZL-20)

`MixedTate.moduleFinite_of_finite_fibreAlg` proves: if the fibre algebra `Ki⟨z⟩/(F(y₀, ·))` is
finite-dimensional, then `R⟨z⟩/(F_U)` is a finite module over `R = Ki⟨(y - y₀)/η⟩` for one small
`η`, on the ball centred at `y₀`. For `thm:finitepres` the balls must be centred at points of
`k^{N_1}` with radii in `|k^×|`, and restriction to a sub-ball is not available as a ring map in
the infrastructure. This file proves the uniform version directly
(`moduleFinite_of_finite_fibreAlg_ball`): there is `ε > 0` such that `R⟨z⟩/(F_U)` is finite over
`R = Ki⟨(y - c)/η⟩` for **every** centre `c` with `|c - y₀| ≤ ε` and every radius `0 < η ≤ ε`.
The proof is the same successive approximation; the only new input is the uniform estimate
`exists_norm_liftF_sub_le_ball` (`‖F(c + w, z) - F(y₀, z)‖ ≤ K ε` on such balls), obtained from
the elementary product estimate `norm_prod_add_pow_sub_le`.

Algebra-level finiteness (`Module.Finite`) is the invariant that `thm:finitepres` needs: the
point-level monic equations (`MixedTate.IntegralAt`, `Sec7FinitePres.MonicEqs`) do not imply it
(counterexample of opus-zpl-s7j: `F = y - θ⁻¹ z` on the unit ball).
-/

namespace ZilberPinkLowDim.MixedTate

open DenisAxSchanuel WeakZilberPink MvPowerSeries ZilberPinkLowDim.Rigid ZilberPinkLowDim

noncomputable section

/-! ## An elementary product estimate -/

theorem norm_add_pow_sub_le {R : Type*} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
    (x u : R) (B ε : ℝ) (hB : 1 ≤ B) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hx : ‖x‖ ≤ B) (hu : ‖u‖ ≤ ε)
    (n : ℕ) : ‖(x + u) ^ n - x ^ n‖ ≤ B ^ n * ε := by
  have hxu : ‖x + u‖ ≤ B :=
    (IsUltrametricDist.norm_add_le_max x u).trans (max_le hx (hu.trans (hε.trans hB)))
  induction n with
  | zero => simp [hε0]
  | succ n ih =>
    have h : (x + u) ^ (n + 1) - x ^ (n + 1) = (x + u) * ((x + u) ^ n - x ^ n) + u * x ^ n := by
      ring
    rw [h]
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      calc ‖x + u‖ * ‖(x + u) ^ n - x ^ n‖ ≤ B * (B ^ n * ε) :=
            mul_le_mul hxu ih (norm_nonneg _) hB0
        _ = B ^ (n + 1) * ε := by ring
    · refine (norm_mul_le _ _).trans ?_
      calc ‖u‖ * ‖x ^ n‖ ≤ ε * B ^ n :=
            mul_le_mul hu ((norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx n))
              (norm_nonneg _) hε0
        _ ≤ ε * B ^ (n + 1) := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hB (Nat.le_succ n)) hε0
        _ = B ^ (n + 1) * ε := by ring

theorem norm_prod_add_pow_sub_le {R ι : Type*} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] (s : Finset ι) (x u : ι → R) (n : ι → ℕ) (B ε : ℝ) (hB : 1 ≤ B)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hx : ∀ i, ‖x i‖ ≤ B) (hu : ∀ i, ‖u i‖ ≤ ε) :
    ‖∏ i ∈ s, (x i + u i) ^ n i - ∏ i ∈ s, x i ^ n i‖ ≤ B ^ (∑ i ∈ s, n i) * ε := by
  classical
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp [hε0]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have h : (x a + u a) ^ n a * ∏ i ∈ s, (x i + u i) ^ n i - x a ^ n a * ∏ i ∈ s, x i ^ n i =
        (x a + u a) ^ n a * (∏ i ∈ s, (x i + u i) ^ n i - ∏ i ∈ s, x i ^ n i) +
          ((x a + u a) ^ n a - x a ^ n a) * ∏ i ∈ s, x i ^ n i := by ring
    rw [h]
    have hxu : ‖x a + u a‖ ≤ B := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hx a) ((hu a).trans (hε.trans hB)))
    have hQ : ‖∏ i ∈ s, x i ^ n i‖ ≤ B ^ (∑ i ∈ s, n i) := by
      refine (Finset.norm_prod_le _ _).trans ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      gcongr with i hi
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      calc ‖(x a + u a) ^ n a‖ * ‖∏ i ∈ s, (x i + u i) ^ n i - ∏ i ∈ s, x i ^ n i‖
          ≤ B ^ n a * (B ^ (∑ i ∈ s, n i) * ε) :=
            mul_le_mul ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hxu _)) ih
              (norm_nonneg _) (by positivity)
        _ = B ^ (n a + ∑ i ∈ s, n i) * ε := by rw [pow_add]; ring
    · refine (norm_mul_le _ _).trans ?_
      calc ‖(x a + u a) ^ n a - x a ^ n a‖ * ‖∏ i ∈ s, x i ^ n i‖
          ≤ (B ^ n a * ε) * B ^ (∑ i ∈ s, n i) :=
            mul_le_mul (norm_add_pow_sub_le _ _ B ε hB hε0 hε (hx a) (hu a) _) hQ
              (norm_nonneg _) (by positivity)
        _ = B ^ (n a + ∑ i ∈ s, n i) * ε := by rw [pow_add]; ring

/-! ## The uniform estimate -/

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]
variable {N₁ M : ℕ}

theorem norm_wvar {η : ℝ} [Fact (0 < η)] (i : Fin N₁) : ‖(wvar i : BaseRing Ki N₁ η)‖ = η :=
  MvPowerSeries.norm_X (R := Ki) (c := fun _ : Fin N₁ => η) i

/-- **Uniform closeness of the restricted equations.** For a mixed equation `F` and a point `y₀`
there is `K` such that on every ball `B(c, η)` with `|c - y₀| ≤ ε` and `η ≤ ε ≤ 1`,
`‖F(c + w, z) - F(y₀, z)‖ ≤ K ε` in `R⟨z⟩`. -/
theorem exists_norm_liftF_sub_le_ball (y₀ : Fin N₁ → Ki)
    (F : MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : Fin N₁ → Ki) (η ε : ℝ) (hη : 0 < η), η ≤ ε → ε ≤ 1 →
      (∀ i, ‖c i - y₀ i‖ ≤ ε) →
      letI : Fact (0 < η) := ⟨hη⟩
      ‖liftF M η c F - liftCoeff N₁ η (specF M y₀ F)‖ ≤ K * ε := by
  classical
  set B : ℝ := 1 + ∑ i, ‖y₀ i‖ with hBdef
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hyB : ∀ i, ‖y₀ i‖ ≤ B := fun i =>
    (Finset.single_le_sum (f := fun i => ‖y₀ i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  set K : ℝ := ∑ α ∈ F.support, ‖F.coeff α‖ * B ^ (∑ i ∈ α.support, α i) with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun α _ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)
  refine ⟨K, hK0, fun c η ε hη hηε hε1 hc => ?_⟩
  letI : Fact (0 < η) := ⟨hη⟩
  have hε0 : 0 ≤ ε := hη.le.trans hηε
  set A := algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) with hA
  set ι := algebraMap Ki (BaseRing Ki N₁ η) with hι
  set x : Fin N₁ → FibRing Ki N₁ M η := fun i => A (ι (y₀ i)) with hx
  set u : Fin N₁ → FibRing Ki N₁ M η := fun i => A (ι (c i - y₀ i) + wvar i) with hu
  have hxn : ∀ i, ‖x i‖ ≤ B := fun i => by
    simp only [hx, hA, hι, norm_algebraMap_isRestrictedSubring]
    exact hyB i
  have hun : ∀ i, ‖u i‖ ≤ ε := fun i => by
    simp only [hu, hA, norm_algebraMap_isRestrictedSubring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hι, norm_algebraMap_isRestrictedSubring]; exact hc i
    · rw [norm_wvar]; exact hηε
  have hxu : ∀ i, A (ι (c i) + wvar i) = x i + u i := fun i => by
    simp only [hx, hu]
    rw [← A.map_add]
    congr 1
    rw [← add_assoc, ← ι.map_add]
    congr 2
    ring
  have hlift : liftF M η c F = ∑ α ∈ F.support,
      liftCoeff N₁ η (F.coeff α) * ∏ i ∈ α.support, (x i + u i) ^ α i := by
    rw [liftF, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun α _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    exact congrArg (· ^ α i) (hxu i)
  have hspec : liftCoeff N₁ η (specF M y₀ F) = ∑ α ∈ F.support,
      liftCoeff N₁ η (F.coeff α) * ∏ i ∈ α.support, x i ^ α i := by
    rw [specF, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_prod, RingHom.id_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, liftCoeff_algebraMap]
  rw [hlift, hspec, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hK0 hε0)
    fun α hα => ?_
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_liftCoeff]
  calc ‖F.coeff α‖ * ‖∏ i ∈ α.support, (x i + u i) ^ α i - ∏ i ∈ α.support, x i ^ α i‖
      ≤ ‖F.coeff α‖ * (B ^ (∑ i ∈ α.support, α i) * ε) :=
        mul_le_mul_of_nonneg_left
          (norm_prod_add_pow_sub_le _ x u _ B ε hB hε0 hε1 hxn hun) (norm_nonneg _)
    _ = (‖F.coeff α‖ * B ^ (∑ i ∈ α.support, α i)) * ε := by ring
    _ ≤ K * ε := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun α => ‖F.coeff α‖ * B ^ (∑ i ∈ α.support, α i))
          (fun α _ => mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans hB) _)) hα) hε0

/-! ## Finiteness on every small ball -/

/-- **Deformation of a finite fibre algebra, uniformly on small balls.** If `Ki⟨z⟩ / (F(y₀, ·))`
is finite-dimensional, there is `ε > 0` such that for every centre `c` with `|c - y₀| ≤ ε` and every
radius `0 < η ≤ ε`, `R⟨z⟩ / (F_U)` is a finite module over `R = Ki⟨(y - c)/η⟩`. The proof of
`moduleFinite_of_finite_fibreAlg` with the uniform estimate `exists_norm_liftF_sub_le_ball`. -/
theorem moduleFinite_of_finite_fibreAlg_ball (hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (y₀ : Fin N₁ → Ki)
    (hfd : Module.Finite Ki (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) ⧸
      Ideal.span ((specF M y₀ : _ → polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) ''
        (Fs : Set _)))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (c : Fin N₁ → Ki) (η : ℝ) (hη : 0 < η), η ≤ ε →
      (∀ i, ‖c i - y₀ i‖ ≤ ε) → letI : Fact (0 < η) := ⟨hη⟩
      Module.Finite (BaseRing Ki N₁ η) (FibRing Ki N₁ M η ⧸
        Ideal.span ((liftF M η c : _ → FibRing Ki N₁ M η) '' (Fs : Set _))) := by
  classical
  let κ := ↥(Fs : Set (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
  let gs : κ → polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) := fun F => specF M y₀ F.1
  have hspan0 : Ideal.span ((specF M y₀ : _ → polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) ''
      (Fs : Set _)) =
      Ideal.span (Set.range gs) := by rw [Set.image_eq_range]
  rw [hspan0] at hfd
  obtain ⟨p, m, C, hC, hD⟩ := bounded_division hnt gs hfd
  choose KF hKF0 hKF using fun F : κ => exists_norm_liftF_sub_le_ball (N₁ := N₁) y₀ F.1
  set K := ∑ F, KF F with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun F _ => hKF0 F
  have hKle : ∀ F, KF F ≤ K := fun F =>
    Finset.single_le_sum (f := KF) (fun F _ => hKF0 F) (Finset.mem_univ F)
  set ε : ℝ := 1 / (2 * (C * K + 1)) with hεdef
  have hCK : 0 ≤ C * K := mul_nonneg hC hK0
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    nlinarith
  have hlam : C * K * ε < 1 := by
    rw [hεdef, mul_one_div, div_lt_one (by positivity)]
    nlinarith
  refine ⟨ε, hε, hε1, fun c η hη hηε hc => ?_⟩
  letI : Fact (0 < η) := ⟨hη⟩
  have hspan : Ideal.span ((liftF M η c : _ → FibRing Ki N₁ M η) '' (Fs : Set _)) =
      Ideal.span (Set.range fun F : κ => liftF M η c F.1) := by rw [Set.image_eq_range]
  rw [hspan]
  set A := algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) with hAdef
  set ι := algebraMap Ki (BaseRing Ki N₁ η) with hιdef
  have hAn : ∀ r, ‖A r‖ = ‖r‖ := fun r => norm_algebraMap_isRestrictedSubring r
  have hιn : ∀ c, ‖ι c‖ = ‖c‖ := fun c => norm_algebraMap_isRestrictedSubring c
  have hAc : Continuous A :=
    AddMonoidHomClass.continuous_of_bound A 1 fun r => by simp [hAn]
  refine moduleFinite_of_approx (fun r => (hAn r).le) (fun j => liftCoeff N₁ η (m j))
    (fun F : κ => liftF M η c F.1) (C * K * ε) C (by positivity) hlam fun g => ?_
  let mono : (Fin M →₀ ℕ) → polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) :=
    fun t => ⟨monomial t 1, isRestricted_monomial _ t 1⟩
  have hmono : ∀ t, ‖mono t‖ = 1 := fun t => by
    change ‖(⟨monomial t 1, isRestricted_monomial _ t 1⟩ :
      polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))‖ = 1
    rw [MvPowerSeries.norm_monomial]
    simp
  choose cc GG hcc hGG hdec using fun t => hD (mono t)
  set a : (Fin M →₀ ℕ) → BaseRing Ki N₁ η :=
    fun t => coeff t (g : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) with hadef
  have ha : ∀ t, ‖a t‖ ≤ ‖g‖ := fun t => norm_coeff_le_norm g t
  have hat : Filter.Tendsto (fun t => ‖a t‖) Filter.cofinite (nhds 0) := by
    have hg : IsRestricted (fun _ : Fin M => (1 : ℝ))
      (g : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) := g.2
    simpa [IsRestricted, hadef] using hg
  have hcc' : ∀ t j, ‖cc t j‖ ≤ C := fun t j => by simpa [hmono] using hcc t j
  have hGG' : ∀ t i, ‖GG t i‖ ≤ C := fun t i => by simpa [hmono] using hGG t i
  set ur : Fin p → (Fin M →₀ ℕ) → BaseRing Ki N₁ η := fun j t => a t * ι (cc t j) with hur
  set uH : κ → (Fin M →₀ ℕ) → FibRing Ki N₁ M η :=
    fun i t => A (a t) * liftCoeff N₁ η (GG t i) with huH
  have hur_le : ∀ j t, ‖ur j t‖ ≤ C * ‖a t‖ := fun j t => by
    refine (norm_mul_le _ _).trans ?_
    rw [hιn, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hcc' t j) (norm_nonneg _)
  have huH_le : ∀ i t, ‖uH i t‖ ≤ C * ‖a t‖ := fun i t => by
    refine (norm_mul_le _ _).trans ?_
    rw [hAn, norm_liftCoeff, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hGG' t i) (norm_nonneg _)
  have hlimC : Filter.Tendsto (fun t => C * ‖a t‖) Filter.cofinite (nhds 0) := by
    simpa using hat.const_mul C
  have hsr : ∀ j, Summable (ur j) := fun j =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (squeeze_zero_norm (hur_le j) hlimC)
  have hsH : ∀ i, Summable (uH i) := fun i =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (squeeze_zero_norm (huH_le i) hlimC)
  refine ⟨fun j => ∑' t, ur j t, fun i => ∑' t, uH i t, fun j => ?_, fun i => ?_, ?_⟩
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun t =>
      (hur_le j t).trans (mul_le_mul_of_nonneg_left (ha t) hC)
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun t =>
      (huH_le i t).trans (mul_le_mul_of_nonneg_left (ha t) hC)
  have hterm : ∀ t, (⟨monomial t (a t), isRestricted_monomial _ t (a t)⟩ : FibRing Ki N₁ M η) =
      ∑ j, A (ur j t) * liftCoeff N₁ η (m j) +
        ∑ i, uH i t * liftCoeff N₁ η (gs i) := by
    intro t
    rw [monomial_eq_mul_liftCoeff]
    change A (a t) * liftCoeff N₁ η (mono t) = _
    rw [hdec t, (liftCoeff N₁ η).map_add, map_sum (liftCoeff N₁ η), map_sum (liftCoeff N₁ η),
      mul_add, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [liftCoeff_smul, hur, map_mul]
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, huH]
      ring
  have hAeq : g = ∑ j, A (∑' t, ur j t) * liftCoeff N₁ η (m j) +
      ∑ i, (∑' t, uH i t) * liftCoeff N₁ η (gs i) := by
    have h1 := hasSum_monomial_restricted g
    have h2 : HasSum (fun t => (⟨monomial t (a t), isRestricted_monomial _ t (a t)⟩ :
        FibRing Ki N₁ M η)) (∑ j, A (∑' t, ur j t) * liftCoeff N₁ η (m j) +
          ∑ i, (∑' t, uH i t) * liftCoeff N₁ η (gs i)) := by
      rw [funext hterm]
      refine HasSum.add (hasSum_sum fun j _ => ?_) (hasSum_sum fun i _ => ?_)
      · exact ((hsr j).hasSum.map A hAc).mul_right _
      · exact (hsH i).hasSum.mul_right _
    exact h1.unique h2
  have hdiff : g - (∑ j, A (∑' t, ur j t) * liftCoeff N₁ η (m j) +
      ∑ i, (∑' t, uH i t) * liftF M η c i.1) =
      ∑ i, (∑' t, uH i t) * (liftCoeff N₁ η (gs i) - liftF M η c i.1) := by
    conv_lhs => rw [hAeq]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [hdiff]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  refine (norm_mul_le _ _).trans ?_
  have hHi : ‖∑' t, uH i t‖ ≤ C * ‖g‖ :=
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun t =>
      (huH_le i t).trans (mul_le_mul_of_nonneg_left (ha t) hC)
  have hΔ : ‖liftCoeff N₁ η (gs i) - liftF M η c i.1‖ ≤ K * ε := by
    rw [norm_sub_rev]
    exact (hKF i c η ε hη hηε hε1 hc).trans (mul_le_mul_of_nonneg_right (hKle i) hε.le)
  calc ‖∑' t, uH i t‖ * ‖liftCoeff N₁ η (gs i) - liftF M η c i.1‖
      ≤ (C * ‖g‖) * (K * ε) := mul_le_mul hHi hΔ (norm_nonneg _) (by positivity)
    _ = C * K * ε * ‖g‖ := by ring

end

end ZilberPinkLowDim.MixedTate
