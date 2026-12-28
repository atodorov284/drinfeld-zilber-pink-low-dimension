module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Infra.Sec5AbsE
public import DrinfeldZilberPinkLowDim.Infra.PolarScaling
public import DrinfeldZilberPinkLowDim.Infra.ThetaAlg

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Facts about `Θ : E_{λ,∞} → k̄((τ^{-1}))` and `Θ(x)(Y)` (task ZL-19)

Manuscript `sec:height`, "Hahn series": `c ↦ ψ_{λ,c}` extends to a ring embedding of `E_λ`, and,
being isometric up to the factor `r`, to a continuous ring embedding `Θ` of `E_{λ,∞}` with
`deg Θ(c) = r log_q |c|`. Used by `lem:hahn` (a), (b), (c) (`Proofs/Sec5Hahn*.lean`).

## Finite-level facts about `thetaE` (proved in `Infra/ThetaAlg.lean`)

* `thetaE_sub`: `Θ` is additive on `E_λ` (independence of the denominator `a` in
  `Θ(c) = ψ_a^{-1} ψ_{ac}`, commutativity of `End ψ`).
* `thetaE_eq_zero_of_lt`: the coefficients of `Θ(c)` vanish above `r log_q |c|`.
* `thetaE_lead`: for `c ≠ 0` the coefficient at `r log_q |c|` is nonzero.
* `thetaE_mul_endo`: `Θ(b c) = ψ_b Θ(c)` for `b ∈ R_λ`.

## Derived facts (no `sorry`)

* `thetaCoeff_stab`: the coefficients of `Θ(c)` stabilize along `c → x`, and `thetaCoeff` is their
  eventual value; `thetaCoeff_coeE`: `Θ` extends `thetaE`.
* `thetaCoeff_sub`, `thetaCoeff_eq_zero_of_lt`, `thetaCoeff_lead`: additivity, degree bound and
  leading coefficient on `E_{λ,∞}`; `thetaCoeff_mul_endo`: `Θ(b x) = ψ_b Θ(x)`.
* `twSeriesHahn_coeff_pow`, `twSeriesHahn_coeff_of_not`: the coefficients of `∑ a_k Y^{q^k}`.
* `thetaSeries_sub`, `thetaSeries_zero`, `thetaSeries_bdd` (exponents `≤ |x|^r`),
  `thetaSeries_map` (base change `k̄ → κ`), `thetaSeries_eq_zero_iff` (`Θ(x)(Y) = 0 ↔ x = 0`),
  `thetaSeries_coeff_lead` (the coefficient of `Y^{|x|^r}` is nonzero).
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

namespace ThetaFacts

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

/-! ### Norms on `E_{λ,∞}` -/

theorem norm_coeE' {lam : Fin G.cd.ℓ} (c : G.E lam) : ‖coeE G c‖ = absE (G.E lam) (c : Kb) :=
  AbsoluteValue.Completion.norm_coe _

theorem coeE_sub' {lam : Fin G.cd.ℓ} (c c' : G.E lam) : coeE G (c - c') = coeE G c - coeE G c' :=
  map_sub (coeEHom G lam) c c'

theorem exists_coeE_near' {lam : Fin G.cd.ℓ} (z : Einf G lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : G.E lam, ‖coeE G c - z‖ < ε := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (AbsoluteValue.Completion.denseRange_coe
    (v := absEAbv G lam)) z ε hε
  refine ⟨WithAbs.ofAbs y, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  simpa [coeE] using hy

theorem absE_sub_le_norm {lam : Fin G.cd.ℓ} (c c' : G.E lam) (x : Einf G lam) :
    absE (G.E lam) ((c - c' : G.E lam) : Kb) ≤ ‖coeE G c - x‖ + ‖coeE G c' - x‖ := by
  rw [← norm_coeE', coeE_sub']
  have := norm_sub_le (coeE G c - x) (coeE G c' - x)
  rwa [sub_sub_sub_cancel_right] at this

/-- Ultrametric: `|c + y| = |c|` for `|y| < |c|`. -/
theorem absE_add_eq_of_lt {lam : Fin G.cd.ℓ} (c y : G.E lam)
    (h : absE (G.E lam) (y : Kb) < absE (G.E lam) (c : Kb)) :
    absE (G.E lam) ((c + y : G.E lam) : Kb) = absE (G.E lam) (c : Kb) := by
  have h1 := absE_add_le G lam c y
  have h2 := absE_add_le G lam (c + y) (-y)
  have hneg : absE (G.E lam) ((-y : G.E lam) : Kb) = absE (G.E lam) (y : Kb) := by
    have := (absEAbv G lam).map_neg y
    exact this
  rw [add_neg_cancel_right, hneg] at h2
  rw [max_eq_left h.le] at h1
  refine le_antisymm h1 ?_
  rcases le_max_iff.mp h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.mpr h)

/-- For `t ≥ 0` below `min 1 B` (`B > 0`), `t^r < B`. -/
theorem pow_lt_of_lt_min {t B : ℝ} (ht : 0 ≤ t) (htB : t < min 1 B) {r : ℕ} (hr : r ≠ 0) :
    t ^ r < B :=
  (pow_le_of_le_one ht ((htB.trans_le (min_le_left _ _)).le) hr).trans_lt
    (htB.trans_le (min_le_right _ _))

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ### Finite-level facts (from `Infra/ThetaAlg.lean`) -/

/-- **`Θ` is additive on `E_λ`** -/
theorem thetaE_sub (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c c' : G.E lam) : thetaE G lam (c - c') = thetaE G lam c - thetaE G lam c' :=
  ThetaAlg.thetaE_sub' G hmax c c'

/-- **The coefficients of `Θ(c)` vanish above `r log_q |c|`**: `ψ_{ac}` has `τ`-degree
`r log_q |ac|`, and `ψ_a^{-1}` has top degree `-r log_q |a|`. -/
theorem thetaE_eq_zero_of_lt (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (k : ℤ)
    (hk : absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r < (Fintype.card Fq : ℝ) ^ k) :
    thetaE G lam c k = 0 :=
  ThetaAlg.thetaE_eq_zero_of_lt' G hmax c k hk

/-- **The leading coefficient of `Θ(c)`**: `ψ_{λ,c} = Δ_c τ^{r log_q |c|}(1 + ε_c)`. -/
theorem thetaE_lead (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (hc : c ≠ 0) :
    ∃ k : ℤ, (Fintype.card Fq : ℝ) ^ k = absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r ∧
      thetaE G lam c k ≠ 0 :=
  ThetaAlg.thetaE_lead' G hmax c hc

/-- **`Θ(b c) = ψ_b Θ(c)`** for `b ∈ R_λ` -/
theorem thetaE_mul_endo (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (b c : G.E lam) (hb : (b : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    thetaE G lam (b * c) = twMul Fq (twOfAdd (endoOf G lam (b : Kb))) (thetaE G lam c) :=
  ThetaAlg.thetaE_mul_endo' G hmax b c hb

/-! ### Stabilization of the coefficients and the extension to `E_{λ,∞}` -/

section Ext

variable (hG : IsNormalized G) (hmax : HasMaxOrders G)
include hG hmax

theorem q_pos : (0 : ℝ) < Fintype.card Fq := by
  exact_mod_cast Fintype.card_pos

theorem thetaE_eq_of_close {lam : Fin G.cd.ℓ} (c c' : G.E lam) (k : ℤ)
    (h : absE (G.E lam) ((c - c' : G.E lam) : Kb) ^ (G.cd.ψ lam).r <
      (Fintype.card Fq : ℝ) ^ k) : thetaE G lam c k = thetaE G lam c' k := by
  have := congrFun (thetaE_sub G hG hmax c c') k
  rw [thetaE_eq_zero_of_lt G hG hmax _ k h, Pi.sub_apply] at this
  exact (sub_eq_zero.mp this.symm)

/-- **The coefficients of `Θ(c)` stabilize along `c → x`.** -/
theorem thetaE_stab {lam : Fin G.cd.ℓ} (x : Einf G lam) (k : ℤ) :
    ∃ ε > 0, ∀ c c' : G.E lam, ‖coeE G c - x‖ < ε → ‖coeE G c' - x‖ < ε →
      thetaE G lam c k = thetaE G lam c' k := by
  have hqk : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ k := zpow_pos (q_pos G hG hmax) k
  set δ := min 1 ((Fintype.card Fq : ℝ) ^ k)
  have hδ : 0 < δ := lt_min one_pos hqk
  refine ⟨δ / 2, half_pos hδ, fun c c' hc hc' => thetaE_eq_of_close G hG hmax c c' k ?_⟩
  refine pow_lt_of_lt_min (absE_nonneg _ _) ?_ (G.cd.ψ lam).r_pos.ne'
  have := absE_sub_le_norm G c c' x
  linarith

theorem thetaCoeff_eq_of_eventually {lam : Fin G.cd.ℓ} (x : Einf G lam) (k : ℤ) (v : Kb)
    (h : ∃ ε > 0, ∀ c : G.E lam, ‖coeE G c - x‖ < ε → thetaE G lam c k = v) :
    thetaCoeff G x k = v := by
  obtain ⟨ε, hε, h⟩ := h
  unfold thetaCoeff
  letI : TopologicalSpace Kb := ⊥
  haveI : DiscreteTopology Kb := ⟨rfl⟩
  haveI : (Filter.comap (coeE G) (nhds x)).NeBot := by
    refine Filter.comap_neBot fun t ht => ?_
    obtain ⟨η, hη, hηt⟩ := Metric.mem_nhds_iff.mp ht
    obtain ⟨c, hc⟩ := exists_coeE_near' G x hη
    exact ⟨c, hηt (by rw [Metric.mem_ball, dist_eq_norm]; exact hc)⟩
  refine Filter.Tendsto.limUnder_eq ?_
  rw [nhds_discrete Kb, Filter.tendsto_pure]
  refine Filter.mem_comap.mpr ⟨Metric.ball x ε, Metric.ball_mem_nhds x hε, fun c hc => ?_⟩
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hc
  exact h c hc

/-- **`thetaCoeff` is the eventual value of the coefficients.** -/
theorem thetaCoeff_stab {lam : Fin G.cd.ℓ} (x : Einf G lam) (k : ℤ) :
    ∃ ε > 0, ∀ c : G.E lam, ‖coeE G c - x‖ < ε → thetaCoeff G x k = thetaE G lam c k := by
  obtain ⟨ε, hε, h⟩ := thetaE_stab G hG hmax x k
  refine ⟨ε, hε, fun c hc => ?_⟩
  exact thetaCoeff_eq_of_eventually G hG hmax x k _ ⟨ε, hε, fun c' hc' => h c' c hc' hc⟩

/-- `Θ` extends `thetaE`. -/
theorem thetaCoeff_coeE {lam : Fin G.cd.ℓ} (c : G.E lam) : thetaCoeff G (coeE G c) = thetaE G lam c := by
  funext k
  obtain ⟨ε, hε, h⟩ := thetaCoeff_stab G hG hmax (coeE G c) k
  exact h c (by simpa using hε)

theorem thetaCoeff_sub {lam : Fin G.cd.ℓ} (x y : Einf G lam) :
    thetaCoeff G (x - y) = thetaCoeff G x - thetaCoeff G y := by
  funext k
  obtain ⟨ε1, h1, hx⟩ := thetaCoeff_stab G hG hmax x k
  obtain ⟨ε2, h2, hy⟩ := thetaCoeff_stab G hG hmax y k
  obtain ⟨ε3, h3, hxy⟩ := thetaCoeff_stab G hG hmax (x - y) k
  set ε := min (min ε1 ε2) ε3 with hεdef
  have hε : 0 < ε := lt_min (lt_min h1 h2) h3
  obtain ⟨c, hc⟩ := exists_coeE_near' G x (half_pos hε)
  obtain ⟨c', hc'⟩ := exists_coeE_near' G y (half_pos hε)
  have hε1 : ε ≤ ε1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε3 := min_le_right _ _
  have hcc : ‖coeE G (c - c') - (x - y)‖ < ε3 := by
    rw [coeE_sub']
    have := norm_sub_le (coeE G c - x) (coeE G c' - y)
    rw [show coeE G c - x - (coeE G c' - y) = coeE G c - coeE G c' - (x - y) by abel] at this
    linarith
  rw [Pi.sub_apply, hxy _ hcc, hx c (by linarith), hy c' (by linarith),
    thetaE_sub G hG hmax, Pi.sub_apply]

theorem thetaCoeff_zero {lam : Fin G.cd.ℓ} : thetaCoeff G (0 : Einf G lam) = 0 := by
  have := thetaCoeff_sub G hG hmax (0 : Einf G lam) 0
  rwa [sub_self, sub_self] at this

/-- **The coefficients of `Θ(x)` vanish above `r log_q |x|`.** -/
theorem thetaCoeff_eq_zero_of_lt {lam : Fin G.cd.ℓ} (x : Einf G lam) (k : ℤ)
    (hk : ‖x‖ ^ (G.cd.ψ lam).r < (Fintype.card Fq : ℝ) ^ k) : thetaCoeff G x k = 0 := by
  set r := (G.cd.ψ lam).r
  have hr : r ≠ 0 := (G.cd.ψ lam).r_pos.ne'
  -- choose `δ > 0` with `(‖x‖ + δ)^r < q^k`
  have hcont : Continuous fun t : ℝ => (‖x‖ + t) ^ r := by fun_prop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp hcont 0 _ (sub_pos.mpr hk)
  obtain ⟨ε, hε, h⟩ := thetaCoeff_stab G hG hmax x k
  set η := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (half_pos hδ)
  obtain ⟨c, hc⟩ := exists_coeE_near' G x hη
  rw [h c (hc.trans_le (min_le_left _ _))]
  refine thetaE_eq_zero_of_lt G hG hmax c k ?_
  have hcx : absE (G.E lam) (c : Kb) ≤ ‖x‖ + η := by
    rw [← norm_coeE']
    have := norm_le_insert' (coeE G c) x
    linarith [norm_sub_rev (coeE G c) x]
  have h1 : (absE (G.E lam) (c : Kb)) ^ r ≤ (‖x‖ + η) ^ r :=
    pow_le_pow_left₀ (absE_nonneg _ _) hcx r
  have h2 := hδ' η (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ))
  rw [Real.dist_eq, add_zero] at h2
  have h3 := (abs_lt.mp h2).2
  linarith

/-- `‖x‖ = |c|` for `c` close to `x ≠ 0`. -/
theorem norm_eq_absE_of_close {lam : Fin G.cd.ℓ} (x : Einf G lam) (c : G.E lam)
    (hc : ‖coeE G c - x‖ < ‖x‖ / 3) : ‖x‖ = absE (G.E lam) (c : Kb) := by
  have hx : 0 < ‖x‖ := by
    have := norm_nonneg (coeE G c - x); linarith
  have hc0 : 2 * (‖x‖ / 3) ≤ absE (G.E lam) (c : Kb) := by
    rw [← norm_coeE']
    have := norm_le_insert' x (coeE G c)
    linarith [norm_sub_rev x (coeE G c)]
  -- every `c'` close to `x` has `|c'| = |c|`
  have hsame : ∀ c' : G.E lam, ‖coeE G c' - x‖ < ‖x‖ / 3 →
      absE (G.E lam) (c' : Kb) = absE (G.E lam) (c : Kb) := by
    intro c' hc'
    have h1 := absE_sub_le_norm G c' c x
    have := absE_add_eq_of_lt G c (c' - c) (by linarith)
    rwa [add_sub_cancel] at this
  refine le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_)
    (le_of_forall_pos_lt_add fun η hη => ?_)
  · obtain ⟨c', hc'⟩ := exists_coeE_near' G x (lt_min hη (by linarith : 0 < ‖x‖ / 3))
    have h1 := hsame c' (hc'.trans_le (min_le_right _ _))
    have h2 : ‖x‖ ≤ ‖coeE G c'‖ + ‖coeE G c' - x‖ := by
      have := norm_le_insert' x (coeE G c'); linarith [norm_sub_rev x (coeE G c')]
    rw [norm_coeE', h1] at h2
    linarith [hc'.trans_le (min_le_left _ _)]
  · obtain ⟨c', hc'⟩ := exists_coeE_near' G x (lt_min hη (by linarith : 0 < ‖x‖ / 3))
    have h1 := hsame c' (hc'.trans_le (min_le_right _ _))
    have h2 : ‖coeE G c'‖ ≤ ‖x‖ + ‖coeE G c' - x‖ := by
      have := norm_le_insert' (coeE G c') x; linarith
    rw [norm_coeE', h1] at h2
    linarith [hc'.trans_le (min_le_left _ _)]

/-- **The leading coefficient of `Θ(x)`**, `x ≠ 0`. -/
theorem thetaCoeff_lead {lam : Fin G.cd.ℓ} (x : Einf G lam) (hx : x ≠ 0) :
    ∃ k : ℤ, (Fintype.card Fq : ℝ) ^ k = ‖x‖ ^ (G.cd.ψ lam).r ∧ thetaCoeff G x k ≠ 0 := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨c0, hc0⟩ := exists_coeE_near' G x (by linarith : 0 < ‖x‖ / 3)
  have hnx := norm_eq_absE_of_close G hG hmax x c0 hc0
  have hc0ne : c0 ≠ 0 := by
    intro h; rw [h] at hnx
    rw [ZeroMemClass.coe_zero, show absE (G.E lam) (0 : Kb) = 0 by
      simpa using (absE_eq_zero_iff (G.E lam) (0 : G.E lam)).mpr rfl] at hnx
    linarith
  obtain ⟨k, hk, hk0⟩ := thetaE_lead G hG hmax c0 hc0ne
  refine ⟨k, by rw [hk, hnx], ?_⟩
  obtain ⟨ε, hε, h⟩ := thetaCoeff_stab G hG hmax x k
  obtain ⟨c1, hc1⟩ := exists_coeE_near' G x (lt_min hε (by linarith : 0 < ‖x‖ / 3))
  rw [h c1 (hc1.trans_le (min_le_left _ _)), thetaE_eq_of_close G hG hmax c1 c0 k]
  · exact hk0
  · rw [hk, ← hnx]
    have := absE_sub_le_norm G c1 c0 x
    have h1 := hc1.trans_le (min_le_right _ _)
    exact pow_lt_pow_left₀ (by linarith) (absE_nonneg _ _) (G.cd.ψ lam).r_pos.ne'

/-- **`Θ(b x) = ψ_b Θ(x)`** for `b ∈ R_λ` and `x ∈ E_{λ,∞}`. -/
theorem thetaCoeff_mul_endo {lam : Fin G.cd.ℓ} (b : G.E lam)
    (hb : (b : Kb) ∈ endDiffs (G.cd.ψ lam)) (x : Einf G lam) :
    thetaCoeff G (coeE G b * x) = twMul Fq (twOfAdd (endoOf G lam (b : Kb))) (thetaCoeff G x) := by
  classical
  funext m
  obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam hb
  have hst : ∀ k : ℤ, ∃ ε > 0, ∀ c : G.E lam, ‖coeE G c - x‖ < ε →
      thetaCoeff G x (m - k) = thetaE G lam c (m - k) :=
    fun k => thetaCoeff_stab G hG hmax x (m - k)
  choose εf hεf hεf' using hst
  set s : Finset ℤ := Finset.Icc 0 (A : ℤ)
  have hs : s.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩
  set ε1 := s.inf' hs εf
  have hε1 : 0 < ε1 := (Finset.lt_inf'_iff hs).mpr fun k _ => hεf k
  obtain ⟨ε2, hε2, h2⟩ := thetaCoeff_stab G hG hmax (coeE G b * x) m
  set η := min ε1 (ε2 / (‖coeE G b‖ + 1))
  have hη : 0 < η := lt_min hε1 (div_pos hε2 (by positivity))
  obtain ⟨c, hc⟩ := exists_coeE_near' G x hη
  have hbc : ‖coeE G (b * c) - coeE G b * x‖ < ε2 := by
    have hm : coeE G (b * c) = coeE G b * coeE G c := map_mul (coeEHom G lam) b c
    rw [hm, ← mul_sub, norm_mul]
    have h1 : ‖coeE G c - x‖ < ε2 / (‖coeE G b‖ + 1) := hc.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg (coeE G b), norm_nonneg (coeE G c - x)]
  rw [h2 _ hbc, thetaE_mul_endo G hG hmax b c hb]
  unfold twMul
  refine finsum_congr fun k => ?_
  by_cases hk : twOfAdd (endoOf G lam (b : Kb)) k = 0
  · rw [hk, zero_mul, zero_mul]
  · have hk0 : 0 ≤ k := by
      by_contra h; exact hk (by simp [twOfAdd, not_le.mp h |>.not_ge])
    have hkA : k ≤ A := by
      by_contra h
      apply hk
      simp only [twOfAdd, if_pos hk0]
      exact hA _ (by omega)
    have hks : k ∈ s := Finset.mem_Icc.mpr ⟨hk0, hkA⟩
    rw [hεf' k c (hc.trans_le ((min_le_left _ _).trans (Finset.inf'_le _ hks)))]

end Ext

/-! ### The Hahn series `∑ a_k Y^{q^k}` -/

section Series

theorem one_lt_q : (1 : ℚ) < Fintype.card Fq := by
  exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

theorem twSeriesHahn_coeff_pow (κ : Type*) [Field κ] [Algebra Kb κ] (a : ℤ → Kb)
    (ha : BddAbove (Function.support a)) (k : ℤ) :
    (twSeriesHahn Fq κ a).coeff (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) =
      algebraMap Kb κ (a k) := by
  unfold twSeriesHahn
  rw [dif_pos ha]
  set k0 := ha.choose
  by_cases hk : k ≤ k0
  · have he : OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k) =
        expEmb (Fq := Fq) k0 (k0 - k).toNat := by
      change _ = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ (k0 - ((k0 - k).toNat : ℤ)))
      congr 2; omega
    rw [he, HahnSeries.embDomain_coeff]
    simp only [HahnSeries.coeff_toPowerSeries_symm, PowerSeries.coeff_mk]
    congr 2; omega
  · have hak : a k = 0 := by
      by_contra h
      exact hk (ha.choose_spec h)
    rw [hak, map_zero, HahnSeries.embDomain_notin_range]
    rintro ⟨j, hj⟩
    have : ((Fintype.card Fq : ℚ) ^ (k0 - j)) = (Fintype.card Fq : ℚ) ^ k :=
      congrArg OrderDual.ofDual hj
    have h2 := zpow_right_injective₀ (zero_lt_one.trans (one_lt_q (Fq := Fq)))
      (one_lt_q (Fq := Fq)).ne' this
    omega

theorem twSeriesHahn_coeff_of_not (κ : Type*) [Field κ] [Algebra Kb κ] (a : ℤ → Kb)
    (e : ℚᵒᵈ) (he : ∀ k : ℤ, e ≠ OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) :
    (twSeriesHahn Fq κ a).coeff e = 0 := by
  unfold twSeriesHahn
  split_ifs with ha
  · rw [HahnSeries.embDomain_notin_range]
    rintro ⟨j, rfl⟩
    exact he (ha.choose - j) rfl
  · rfl

theorem twSeriesHahn_map (κ : Type*) [Field κ] [Algebra Kb κ] (a : ℤ → Kb) :
    twSeriesHahn Fq κ a = (twSeriesHahn Fq Kb a).map (algebraMap Kb κ) := by
  unfold twSeriesHahn
  split_ifs with h
  · ext e
    rw [HahnSeries.map_coeff]
    by_cases he : e ∈ Set.range (expEmb (Fq := Fq) h.choose)
    · obtain ⟨j, rfl⟩ := he
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
      simp [HahnSeries.coeff_toPowerSeries_symm]
    · rw [HahnSeries.embDomain_notin_range he, HahnSeries.embDomain_notin_range he, map_zero]
  · ext e; simp

/-- Exponents of `∑ a_k Y^{q^k}` are among the `q^k` with `a_k ≠ 0`. -/
theorem twSeriesHahn_support (κ : Type*) [Field κ] [Algebra Kb κ] (a : ℤ → Kb) (e : ℚᵒᵈ)
    (he : e ∈ (twSeriesHahn Fq κ a).support) :
    ∃ k : ℤ, e = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k) ∧ a k ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply (HahnSeries.mem_support _ _).mp he
  by_cases hk : ∃ k : ℤ, e = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)
  · obtain ⟨k, rfl⟩ := hk
    unfold twSeriesHahn
    split_ifs with ha
    · have := twSeriesHahn_coeff_pow (Fq := Fq) κ a ha k
      unfold twSeriesHahn at this
      rw [dif_pos ha] at this
      rw [this, hc k rfl, map_zero]
    · rfl
  · push_neg at hk
    exact twSeriesHahn_coeff_of_not κ a e hk

theorem twSeriesHahn_sub (κ : Type*) [Field κ] [Algebra Kb κ] (a b : ℤ → Kb)
    (ha : BddAbove (Function.support a)) (hb : BddAbove (Function.support b)) :
    twSeriesHahn Fq κ (a - b) = twSeriesHahn Fq κ a - twSeriesHahn Fq κ b := by
  have hab : BddAbove (Function.support (a - b)) := by
    obtain ⟨A, hA⟩ := ha
    obtain ⟨B, hB⟩ := hb
    refine ⟨max A B, fun k hk => ?_⟩
    by_cases h1 : a k = 0
    · have : b k ≠ 0 := by
        intro h2; apply hk; simp [h1, h2]
      exact (hB this).trans (le_max_right _ _)
    · exact (hA h1).trans (le_max_left _ _)
  ext e
  rw [HahnSeries.coeff_sub]
  by_cases hk : ∃ k : ℤ, e = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)
  · obtain ⟨k, rfl⟩ := hk
    rw [twSeriesHahn_coeff_pow κ _ hab, twSeriesHahn_coeff_pow κ _ ha,
      twSeriesHahn_coeff_pow κ _ hb, Pi.sub_apply, map_sub]
  · push_neg at hk
    rw [twSeriesHahn_coeff_of_not κ _ e hk, twSeriesHahn_coeff_of_not κ _ e hk,
      twSeriesHahn_coeff_of_not κ _ e hk, sub_zero]

end Series

/-! ### `Θ(x)(Y)` -/

section ThetaSeries

theorem thetaSeries_map (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x : Einf G lam) :
    thetaSeries G κ x = (thetaSeries G Kb x).map (algebraMap Kb κ) :=
  twSeriesHahn_map κ _

theorem thetaSeries_coeff_pow (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x : Einf G lam) (hx : BddAbove (Function.support (thetaCoeff G x))) (k : ℤ) :
    (thetaSeries G κ x).coeff (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) =
      algebraMap Kb κ (thetaCoeff G x k) :=
  twSeriesHahn_coeff_pow κ _ hx k

variable (hG : IsNormalized G) (hmax : HasMaxOrders G)
include hG hmax

/-- `q^k ≤ ‖x‖^r` on the support of `Θ(x)`. -/
theorem le_of_thetaCoeff_ne_zero {lam : Fin G.cd.ℓ} (x : Einf G lam) (k : ℤ)
    (hk : thetaCoeff G x k ≠ 0) : (Fintype.card Fq : ℝ) ^ k ≤ ‖x‖ ^ (G.cd.ψ lam).r := by
  by_contra h
  exact hk (thetaCoeff_eq_zero_of_lt G hG hmax x k (not_le.mp h))

theorem thetaCoeff_bddAbove {lam : Fin G.cd.ℓ} (x : Einf G lam) :
    BddAbove (Function.support (thetaCoeff G x)) := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast (one_lt_q (Fq := Fq))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖x‖ ^ (G.cd.ψ lam).r) hq
  refine ⟨n, fun k hk => ?_⟩
  have := le_of_thetaCoeff_ne_zero G hG hmax x k hk
  by_contra hlt
  push_neg at hlt
  have : (Fintype.card Fq : ℝ) ^ (n : ℤ) < (Fintype.card Fq : ℝ) ^ k :=
    zpow_lt_zpow_right₀ hq hlt
  rw [zpow_natCast] at this
  linarith

/-- **`Θ(x)(Y)` is additive.** -/
theorem thetaSeries_sub (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x y : Einf G lam) : thetaSeries G κ (x - y) = thetaSeries G κ x - thetaSeries G κ y := by
  unfold thetaSeries
  rw [thetaCoeff_sub G hG hmax]
  exact twSeriesHahn_sub κ _ _ (thetaCoeff_bddAbove G hG hmax x)
    (thetaCoeff_bddAbove G hG hmax y)

theorem thetaSeries_zero (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ} :
    thetaSeries G κ (0 : Einf G lam) = 0 := by
  have := thetaSeries_sub G hG hmax κ (0 : Einf G lam) 0
  rwa [sub_self, sub_self] at this

theorem thetaSeries_add (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x y : Einf G lam) : thetaSeries G κ (x + y) = thetaSeries G κ x + thetaSeries G κ y := by
  have h1 := thetaSeries_sub G hG hmax κ x (-y)
  have h2 := thetaSeries_sub G hG hmax κ 0 y
  rw [zero_sub, thetaSeries_zero G hG hmax, zero_sub] at h2
  rw [sub_neg_eq_add, h2, sub_neg_eq_add] at h1
  exact h1

/-- **The exponents of `Θ(x)(Y)` are positive and at most `|x|^r`.** -/
theorem thetaSeries_exp (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x : Einf G lam) (e : ℚᵒᵈ) (he : e ∈ (thetaSeries G κ x).support) :
    0 < OrderDual.ofDual e ∧ ((OrderDual.ofDual e : ℚ) : ℝ) ≤ ‖x‖ ^ (G.cd.ψ lam).r := by
  obtain ⟨k, rfl, hk⟩ := twSeriesHahn_support κ _ e he
  refine ⟨zpow_pos (zero_lt_one.trans (one_lt_q (Fq := Fq))) k, ?_⟩
  have := le_of_thetaCoeff_ne_zero G hG hmax x k hk
  simpa using this

/-- **The coefficient of `Y^{|x|^r}` in `Θ(x)(Y)` is nonzero** (`x ≠ 0`). -/
theorem thetaSeries_coeff_lead (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x : Einf G lam) (hx : x ≠ 0) :
    ∃ k : ℤ, (Fintype.card Fq : ℝ) ^ k = ‖x‖ ^ (G.cd.ψ lam).r ∧
      (thetaSeries G κ x).coeff (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) ≠ 0 := by
  obtain ⟨k, hk, hk0⟩ := thetaCoeff_lead G hG hmax x hx
  refine ⟨k, hk, ?_⟩
  rw [thetaSeries_coeff_pow G κ x (thetaCoeff_bddAbove G hG hmax x)]
  exact (map_ne_zero _).mpr hk0

/-- **`Θ(x)(Y) = 0` only for `x = 0`.** -/
theorem thetaSeries_eq_zero_iff (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x : Einf G lam) : thetaSeries G κ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨k, -, hk⟩ := thetaSeries_coeff_lead G hG hmax κ x hx
    rw [h, HahnSeries.coeff_zero] at hk
    exact hk rfl
  · rintro rfl
    exact thetaSeries_zero G hG hmax κ

end ThetaSeries

end ThetaFacts

end

end ZilberPinkLowDim.Sec5
