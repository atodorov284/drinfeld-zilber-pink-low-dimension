module

public import DrinfeldZilberPinkLowDim.Unified.Foundations.Cinf
public import Mathlib.Analysis.Normed.Field.ProperSpace

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `k_∞ = 𝔽_q((1/T))` is locally compact, and `A = 𝔽_q[T]` is cocompact in it

Infrastructure for Section 5 of *The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension* (task ZL-19). `KInfN Fq` is `LaurentSeries Fq` in the parameter `u = 1/T`, with
`‖f‖ = q^{-ord_u f}`.

* `kinf_norm_le_iff`: `‖f‖ ≤ q^{-D}` iff the coefficients of `f` below `D` vanish.
* `kinf_totallyBounded_closedBall`, `kinf_properSpace`: the unit ball is totally bounded (it is
  covered by the `q^j` balls of radius `q^{-j}` around the truncations), so `k_∞` is proper.
* `kinf_exists_poly_near`: every `c ∈ k_∞` is within `1` of a polynomial `a ∈ A`.
-/

namespace ZilberPinkLowDim.KinfLocal

open DenisAxSchanuel Metric Filter

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

theorem kinfExpHom_exp (D : ℤ) :
    (kinfExpHom (kinfQ Fq) (kinfQ_ne_zero Fq) (WithZero.exp D) : ℝ) =
      (Fintype.card Fq : ℝ) ^ D := by
  simp [kinfExpHom, kinfQ]

/-- `‖f‖ ≤ q^{-D}` iff all coefficients of `f` of index `< D` vanish. -/
theorem kinf_norm_le_iff (D : ℤ) (f : KInfN Fq) :
    ‖f‖ ≤ (Fintype.card Fq : ℝ) ^ (-D) ↔ ∀ n : ℤ, n < D → f.coeff n = 0 := by
  rw [← LaurentSeries.valuation_le_iff_coeff_lt_eq_zero Fq, kinf_norm_eq, ← kinfExpHom_exp,
    NNReal.coe_le_coe]
  exact (kinfExpHom_strictMono (kinfQ_one_lt Fq) (kinfQ_ne_zero Fq)).le_iff_le

theorem one_lt_q : (1 : ℝ) < Fintype.card Fq := by
  have h : (1 : ℕ) < Fintype.card Fq := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact_mod_cast h

/-- The closed unit ball of `k_∞` is totally bounded. -/
theorem kinf_totallyBounded_closedBall :
    TotallyBounded (closedBall (0 : KInfN Fq) 1) := by
  classical
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hq := one_lt_q (Fq := Fq)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hq)
  let p : (Fin j → Fq) → KInfN Fq := fun c => ∑ i : Fin j, HahnSeries.single (i : ℤ) (c i)
  refine ⟨Set.range p, Set.finite_range p, ?_⟩
  intro x hx
  rw [mem_closedBall, dist_zero_right] at hx
  have hx0 : ∀ n : ℤ, n < 0 → x.coeff n = 0 := by
    have := (kinf_norm_le_iff (Fq := Fq) 0 x).1 (by simpa using hx)
    exact this
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
  refine ⟨p fun i => x.coeff (i : ℤ), ⟨_, rfl⟩, ?_⟩
  rw [mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ((kinf_norm_le_iff (Fq := Fq) (j : ℤ) _).2 ?_) ?_
  · intro n hn
    simp only [p, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_single]
    by_cases hn0 : n < 0
    · rw [hx0 n hn0, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]; omega
    · have hnn : 0 ≤ n := not_lt.mp hn0
      rw [Finset.sum_eq_single ⟨n.toNat, by omega⟩]
      · rw [if_pos (by simp; omega)]
        simp [Int.toNat_of_nonneg hnn]
      · intro b _ hb
        rw [if_neg]
        intro h
        apply hb
        ext; simp [h]
      · simp
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact hj

/-- `k_∞` is proper (locally compact). -/
theorem kinf_properSpace : ProperSpace (KInfN Fq) := by
  have hc : IsCompact (closedBall (0 : KInfN Fq) 1) :=
    kinf_totallyBounded_closedBall.isCompact_of_isClosed isClosed_closedBall
  rcases NormedField.exists_one_lt_norm (KInfN Fq) with ⟨c, hc1⟩
  have hC n : IsCompact (closedBall (0 : KInfN Fq) (‖c‖ ^ n * 1)) := by
    have : c ^ n ≠ 0 := pow_ne_zero _ <| fun h ↦ by simp [h, zero_le_one.not_gt] at hc1
    convert hc.smul (c ^ n)
    ext
    simp only [mem_closedBall, dist_zero_right, Set.mem_smul_set_iff_inv_smul_mem₀ this,
      smul_eq_mul, norm_mul, norm_inv, norm_pow, mul_one,
      inv_mul_le_iff₀ (by simpa only [norm_pow] using norm_pos_iff.mpr this)]
  have hTop : Tendsto (fun n ↦ ‖c‖ ^ n * 1) atTop atTop :=
    Tendsto.atTop_mul_const one_pos (tendsto_pow_atTop_atTop_of_one_lt hc1)
  exact .of_seq_closedBall hTop (Eventually.of_forall hC)

instance : ProperSpace (KInfN Fq) := kinf_properSpace

omit [Fintype Fq] in
/-- `θ = u⁻¹` is the Laurent monomial `u^{-1}`. -/
theorem theta_eq_single : (Carlitz.theta : KInfN Fq) = HahnSeries.single (-1 : ℤ) (1 : Fq) := by
  unfold Carlitz.theta Carlitz.u
  refine inv_eq_of_mul_eq_one_left ?_
  rw [HahnSeries.single_mul_single]
  simp

theorem algebraMap_poly_eq (a : Polynomial Fq) :
    algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) a) =
      Polynomial.aeval (Carlitz.theta : KInfN Fq) a := by
  have h := Polynomial.ringHom_ext (f := (algebraMap (RatFunc Fq) (KInfN Fq)).comp
      (algebraMap (Polynomial Fq) (RatFunc Fq)))
    (g := (Polynomial.aeval (Carlitz.theta : KInfN Fq)).toRingHom) (fun c => by
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.aeval_C]
      rw [show Polynomial.C c = algebraMap Fq (Polynomial Fq) c from rfl,
        ← IsScalarTower.algebraMap_apply Fq (Polynomial Fq) (RatFunc Fq)]
      exact (Carlitz.fractionMap (F := Fq)).commutes c)
    (by
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Polynomial.aeval_X, RatFunc.algebraMap_X]
      exact algebraMap_ratFunc_X_KInfN Fq)
  exact congrArg (fun f => f a) h

/-- Every element of `k_∞` is within `1` of an element of `A`. -/
theorem kinf_exists_poly_near (c : KInfN Fq) :
    ∃ a : Polynomial Fq,
      ‖c - algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) a)‖ ≤ 1 := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n : ℤ, n < -(M : ℤ) → c.coeff n = 0 := by
    by_cases hc : c = 0
    · exact ⟨0, fun n _ => by simp [hc]⟩
    · refine ⟨(-c.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
      omega
  let a : Polynomial Fq := ∑ i ∈ Finset.range (M + 1), Polynomial.C (c.coeff (-(i : ℤ))) *
    Polynomial.X ^ i
  refine ⟨a, ?_⟩
  have ha : algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) a) =
      ∑ i ∈ Finset.range (M + 1), HahnSeries.single (-(i : ℤ)) (c.coeff (-(i : ℤ))) := by
    rw [algebraMap_poly_eq]
    simp only [a, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, theta_eq_single,
      HahnSeries.single_pow, LaurentSeries.algebraMap_apply, one_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [ha]
  have := (kinf_norm_le_iff (Fq := Fq) 0 (c - ∑ i ∈ Finset.range (M + 1),
    HahnSeries.single (-(i : ℤ)) (c.coeff (-(i : ℤ))))).2
  simp only [neg_zero, zpow_zero] at this
  refine this fun n hn => ?_
  simp only [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_single]
  by_cases hnM : n < -(M : ℤ)
  · rw [hM n hnM, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_neg]; omega
  · rw [Finset.sum_eq_single (-n).toNat]
    · rw [if_pos (by omega)]
      have : (-(((-n).toNat : ℕ) : ℤ)) = n := by omega
      rw [this, sub_self]
    · intro b _ hb
      rw [if_neg]; omega
    · intro h
      exfalso; apply h
      rw [Finset.mem_range]; omega

end

end ZilberPinkLowDim.KinfLocal
