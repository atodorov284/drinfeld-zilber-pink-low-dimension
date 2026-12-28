module

public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.Unified.SupportingV2
public import DrinfeldZilberPinkLowDim.Unified.Exponential.Basic
public import DrinfeldZilberPinkLowDim.Unified.Foundations.CompletedClosure
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Lattice.Dirichlet

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 7 infrastructure: periods are `k_∞`-linearly independent

Proof of `ZilberPinkLowDim.Rigid.periodBasis_kinf_independent` (stated in
`ZilberPinkLowDim.Infra.RigidFacts`): an `A`-basis `ω_1, …, ω_r` of the period lattice
`Λ_ψ = ker e_ψ ⊆ C_∞` is linearly independent over `k_∞`.

Proof. `Λ_ψ` is an `A`-submodule (`e_ψ` is `𝔽_q`-linear and `e_ψ(θ z) = φ_T(e_ψ(z))`), and it is
discrete (`e_ψ` is an isometry near `0`, `DrinfeldData.exists_local_isometry`). If
`∑ c_i ω_i = 0` with `c ∈ k_∞^r`, `c_{i₀} = 1`, approximate the `c_i` by `y_i ∈ k` and apply
Dirichlet's theorem over `F_∞` (`ZilberPink.Infra.Lattice.exists_dirichlet`) to the `y_i`: there
are `l ∈ A ∖ 0` of degree `≤ N` and `a ∈ A^r` with `|l y_i - a_i|` tiny. Then `∑ a_i ω_i` is a
small element of `Λ_ψ`, hence zero, so `a = 0`, contradicting `|l c_{i₀}| = |l| ≥ 1`.
-/

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim

noncomputable section

section Periods

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ## 1. The functional equation `e(θ z) = θ e(z) + ∑ κ_j e(z)^{Q₀^j}` -/

section Functional

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- The characteristic of a `k`-algebra field is the characteristic of `𝔽_q`. -/
theorem charP_ringChar_of_ratFunc : CharP K (ringChar Fq) := by
  have hinj : Function.Injective ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))) :=
    ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))).injective
  exact charP_of_injective_ringHom hinj (ringChar Fq)

/-- `x ↦ x^{Q₀^j}` commutes with infinite sums (it is an iterated Frobenius). -/
theorem hasSum_pow_Q0 (φ : DrinfeldData Fq K) (j : ℕ) {f : ℕ → K} {a : K} (hf : HasSum f a) :
    HasSum (fun m => f m ^ (φ.Q0 ^ j)) (a ^ (φ.Q0 ^ j)) := by
  have := charP_ringChar_of_ratFunc (Fq := Fq) (K := K)
  have hp : (ringChar Fq).Prime := CharP.char_is_prime Fq (ringChar Fq)
  haveI : Fact (ringChar Fq).Prime := ⟨hp⟩
  obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hQ : φ.Q0 ^ j = ringChar Fq ^ ((k : ℕ) * φ.s * j) := by
    rw [DrinfeldData.Q0, hk, ← pow_mul, ← pow_mul, mul_assoc]
  rw [hQ]
  have hcont : Continuous (iterateFrobenius K (ringChar Fq) ((k : ℕ) * φ.s * j)) := by
    have : ⇑(iterateFrobenius K (ringChar Fq) ((k : ℕ) * φ.s * j)) =
        fun x : K => x ^ (ringChar Fq ^ ((k : ℕ) * φ.s * j)) := by
      rfl
    rw [this]; exact continuous_pow _
  exact hf.map (iterateFrobenius K (ringChar Fq) ((k : ℕ) * φ.s * j)) hcont

/-- The functional equation `e_φ(θ z) = θ e_φ(z) + ∑_{j=1}^r κ_j e_φ(z)^{Q₀^j}`, for every `s`. -/
theorem expVal_theta_mul_eq (φ : DrinfeldData Fq K) (z : K) :
    φ.expVal (theta Fq K * z) = theta Fq K * φ.expVal z +
      ∑ j ∈ Finset.range φ.r, φ.κ (j + 1) * φ.expVal z ^ (φ.Q0 ^ (j + 1)) := by
  classical
  set θ := theta Fq K with hθ
  set Q := φ.Q0 with hQdef
  set c := φ.expCoeff with hc
  have hz : HasSum (fun n => c n * z ^ (Q ^ n)) (φ.expVal z) :=
    (summable_expCoeff φ z).hasSum
  have hθz : HasSum (fun n => c n * (θ * z) ^ (Q ^ n)) (φ.expVal (θ * z)) :=
    (summable_expCoeff φ (θ * z)).hasSum
  set d : ℕ → K := fun n => (θ ^ (Q ^ n) - θ) * c n * z ^ (Q ^ n) with hd
  have hD : HasSum d (φ.expVal (θ * z) - θ * φ.expVal z) := by
    have := hθz.sub (hz.mul_left θ)
    refine this.congr_fun ?_
    intro n
    simp only [hd, mul_pow]
    ring
  set b : ℕ → ℕ → K := fun j n =>
    if j ≤ n then φ.κ (j + 1) * c (n - j) ^ (Q ^ (j + 1)) * z ^ (Q ^ (n + 1)) else 0 with hb
  have hd0 : d 0 = 0 := by simp [hd]
  have hdsucc : ∀ n, d (n + 1) = ∑ j ∈ Finset.range φ.r, b j n := by
    intro n
    have h1 : (θ ^ (Q ^ (n + 1)) - θ) * c (n + 1) =
        ∑ j ∈ Finset.range (min (n + 1) φ.r), φ.κ (j + 1) * c (n - j) ^ (Q ^ (j + 1)) :=
      expCoeff_succ_mul φ n
    simp only [hd, hb]
    rw [h1, Finset.sum_mul]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    · intro j _; rfl
  have hbj : ∀ j ∈ Finset.range φ.r,
      HasSum (b j) (φ.κ (j + 1) * φ.expVal z ^ (Q ^ (j + 1))) := by
    intro j _
    have h1 := (hasSum_pow_Q0 φ (j + 1) hz).mul_left (φ.κ (j + 1))
    rw [← hasSum_nat_add_iff' j]
    have hzero : ∑ i ∈ Finset.range j, b j i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_range] at hi
      simp only [hb]; rw [if_neg (by omega)]
    rw [hzero, sub_zero]
    refine h1.congr_fun fun m => ?_
    simp only [hb, if_pos (Nat.le_add_left j m), Nat.add_sub_cancel]
    rw [mul_pow, ← pow_mul, ← pow_add, mul_assoc]
    congr 3
  have hsum := hasSum_sum hbj
  have hD' : HasSum d (∑ j ∈ Finset.range φ.r, φ.κ (j + 1) * φ.expVal z ^ (Q ^ (j + 1))) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, hd0, sub_zero]
    refine hsum.congr_fun fun n => ?_
    rw [hdsucc n]
  have := hD.unique hD'
  rw [← this]
  ring

end Functional

/-! ## 2. The period lattice is an `A`-submodule and is discrete -/

section Lattice

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

theorem expVal_zero_eq (φ : DrinfeldData Fq K) : φ.expVal 0 = 0 := by
  unfold DrinfeldData.expVal addConst
  have : ∀ m, φ.expCoeff m * (0 : K) ^ (φ.Q0 ^ m) = 0 := fun m => by
    rw [zero_pow (pow_pos (by have := two_le_Q0 φ; omega) m).ne', mul_zero]
  simp [this]

theorem expVal_add_of_zero (φ : DrinfeldData Fq K) {x y : K} (hx : φ.expVal x = 0)
    (hy : φ.expVal y = 0) : φ.expVal (x + y) = 0 := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  haveI := charP_ringChar_of_ratFunc (Fq := Fq) (K := K)
  obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hQ : ∃ m, φ.Q0 = ringChar Fq ^ m := ⟨(k : ℕ) * φ.s, by rw [DrinfeldData.Q0, hk, ← pow_mul]⟩
  unfold DrinfeldData.expVal at *
  rw [DrinfeldData.addConst_add (Fq := Fq) hQ (summable_expCoeff φ x) (summable_expCoeff φ y),
    hx, hy, add_zero]

theorem expVal_const_mul (φ : DrinfeldData Fq K) (c : Fq) (x : K) :
    φ.expVal (algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) * x) =
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) * φ.expVal x := by
  set cK := algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)
  have hc : ∀ m, cK ^ (φ.Q0 ^ m) = cK := fun m => by
    simp only [cK, ← map_pow]
    rw [DrinfeldData.Q0, ← pow_mul, FiniteField.pow_card_pow]
  unfold DrinfeldData.expVal addConst
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [mul_pow, hc]
  ring

theorem expVal_theta_mul_of_zero (φ : DrinfeldData Fq K) {x : K} (hx : φ.expVal x = 0) :
    φ.expVal (theta Fq K * x) = 0 := by
  rw [expVal_theta_mul_eq, hx, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [zero_pow (pow_pos (by have := two_le_Q0 φ; omega) _).ne', mul_zero]

theorem expVal_poly_mul_of_zero (φ : DrinfeldData Fq K) (a : Polynomial Fq) {x : K}
    (hx : φ.expVal x = 0) :
    φ.expVal (algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a) * x) = 0 := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_mul]
    exact expVal_add_of_zero φ hp hq
  | monomial n c =>
    have hθn : φ.expVal (theta Fq K ^ n * x) = 0 := by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ, mul_comm (theta Fq K ^ n) _, mul_assoc]
        exact expVal_theta_mul_of_zero φ ih
    have hm : algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq)
        (Polynomial.monomial n c)) =
        algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c) * theta Fq K ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow, theta]
      rfl
    rw [hm, mul_assoc, expVal_const_mul, hθn, mul_zero]

/-- The period lattice is discrete: no nonzero period of norm `≤ ρ`. -/
theorem exists_period_discrete (φ : DrinfeldData Fq K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ω : K, φ.expVal ω = 0 → ‖ω‖ ≤ ρ → ω = 0 := by
  letI : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  obtain ⟨ρ, hρ, hiso, -⟩ := φ.exists_local_isometry
  refine ⟨ρ, hρ, fun ω hω hle => ?_⟩
  have := hiso ω 0 hle (by simpa using hρ.le)
  rw [hω, expVal_zero_eq, sub_zero, sub_zero, norm_zero] at this
  exact norm_eq_zero.mp this.symm

end Lattice

/-! ## 3. `k ⊆ F_∞`: the expansion in `1/T` and the norm -/

section Laurent

open ZilberPink.Infra.Lattice Polynomial

theorem toFinf_injective : Function.Injective (toFinf Fq) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  have := congrArg (fun f : LaurentSeries Fq => f.coeff (-(n : ℤ))) hp
  simp only [toFinf_coeff, HahnSeries.coeff_zero] at this
  simpa using this

/-- The embedding `k → F_∞ = 𝔽_q((1/T))` extending `toFinf`. -/
def ratToFinf : RatFunc Fq →+* LaurentSeries Fq :=
  RatFunc.liftRingHom (toFinf Fq) (fun p hp => by
    rw [Submonoid.mem_comap]
    exact mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff _ toFinf_injective).mpr (nonZeroDivisors.ne_zero hp)))

theorem ratToFinf_algebraMap (p : Fq[X]) :
    ratToFinf (algebraMap Fq[X] (RatFunc Fq) p) = toFinf Fq p :=
  RatFunc.liftRingHom_algebraMap _ _ p

theorem order_toFinf {p : Fq[X]} (hp : p ≠ 0) : (toFinf Fq p).order = -(p.natDegree : ℤ) := by
  have hne : toFinf Fq p ≠ 0 := (map_ne_zero_iff _ toFinf_injective).mpr hp
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [toFinf_coeff, if_pos (by omega)]
    simpa using hp
  · have h := HahnSeries.coeff_order_eq_zero.not.mpr hne
    rw [toFinf_coeff] at h
    split_ifs at h with h0
    · have := Polynomial.le_natDegree_of_ne_zero h
      omega
    · exact absurd rfl h

variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K]

/-- If the expansion of `f ∈ k` in `1/T` has no terms of order `≤ e`, then
`|f| ≤ q^{-(e+1)}`. -/
theorem norm_le_of_ratToFinf_coeff (f : RatFunc Fq) (e : ℕ)
    (hf : ∀ n : ℤ, n ≤ e → (ratToFinf f).coeff n = 0) :
    ‖algebraMap (RatFunc Fq) K f‖ ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ (e + 1) := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  by_cases h0 : f = 0
  · rw [h0, map_zero, norm_zero]; positivity
  have hne : ratToFinf f ≠ 0 := (_root_.map_ne_zero _).mpr h0
  have hord : (e : ℤ) + 1 ≤ (ratToFinf f).order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hne) (hf _ (by omega))
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero h0
  have hden : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hmul : ratToFinf f * toFinf Fq f.denom = toFinf Fq f.num := by
    rw [← ratToFinf_algebraMap, ← ratToFinf_algebraMap, ← map_mul]
    congr 1
    exact (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).mpr
      hden)).mp (RatFunc.num_div_denom f).symm
  have h1 := congrArg HahnSeries.order hmul
  rw [HahnSeries.order_mul hne ((map_ne_zero_iff _ toFinf_injective).mpr hden),
    order_toFinf hden, order_toFinf hnum] at h1
  rw [CinfField.norm_algebraMap_ratFunc f h0, RatFunc.intDegree, inv_pow, ← zpow_natCast,
    ← zpow_neg]
  apply zpow_le_zpow_right₀ hq.le
  push_cast
  omega

end Laurent

/-! ## 4. `k_∞`-independence of an `A`-basis of periods -/

section Main

open ZilberPink.Infra.Lattice Polynomial

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable {Ki : Type*} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki]
  [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `e_ψ` on `Ki` is the exponential of the base change of `ψ` to `Ki`. -/
theorem expPsi_eq_expVal (ψ : DrinfeldData Fq Kb) (z : Ki) :
    expPsi ψ z = (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal z := by
  unfold expPsi DrinfeldData.expVal
  congr 1
  funext j
  rw [DrinfeldData.expCoeff_mapAlgHom]
  rfl

theorem periodBasis_kinf_independent_proof (ψ : DrinfeldData Fq Kb) (ω : Fin ψ.r → Ki)
    (hω : IsPeriodBasis ψ ω) (c : Fin ψ.r → Ki) (hc : ∀ i, c i ∈ kinf Fq Ki)
    (h0 : ∑ i, c i * ω i = 0) : c = 0 := by
  classical
  haveI : IsUltrametricDist Ki := CinfField.ultrametric (Fq := Fq)
  set φ := ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) with hφ
  have hΛ : ∀ z : Ki, z ∈ periodLattice ψ ↔ φ.expVal z = 0 := fun z => by
    rw [periodLattice, Set.mem_setOf_eq, expPsi_eq_expVal]
  -- `A`-independence
  have hind : ∀ a : Fin ψ.r → Fq[X], ∑ i, polyToKi (a i) * ω i = 0 → a = 0 := by
    intro a ha
    have h0mem : (0 : Ki) ∈ periodLattice ψ := (hΛ 0).mpr (expVal_zero_eq φ)
    obtain ⟨a₀, -, huniq⟩ := hω.2 0 h0mem
    rw [huniq a ha.symm, huniq 0 (by simp)]
  -- closure under `A`-combinations
  have hcomb : ∀ a : Fin ψ.r → Fq[X], φ.expVal (∑ i, polyToKi (a i) * ω i) = 0 := by
    intro a
    refine Finset.sum_induction _ (fun z => φ.expVal z = 0)
      (fun x y hx hy => expVal_add_of_zero φ hx hy) (expVal_zero_eq φ) fun i _ => ?_
    exact expVal_poly_mul_of_zero φ (a i) ((hΛ _).mp (hω.1 i))
  obtain ⟨ρ, hρ, hdisc⟩ := exists_period_discrete φ
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  set c' : Fin ψ.r → Ki := fun i => c i / c i₀ with hc'
  have hc'k : ∀ i, c' i ∈ kinf Fq Ki := fun i => div_mem (hc i) (hc i₀)
  have hc'0 : ∑ i, c' i * ω i = 0 := by
    simp only [hc', div_eq_mul_inv, mul_comm (c _) (c i₀)⁻¹, mul_assoc, ← Finset.mul_sum, h0,
      mul_zero]
  have hc'1 : c' i₀ = 1 := div_self hi₀
  -- constants
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast Fintype.one_lt_card (α := Fq)
  set M : ℝ := ∑ i, ‖ω i‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (div_pos hρ hM0) (inv_lt_one_of_one_lt₀ hq)
  set t : ℝ := q⁻¹ ^ (e + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hq) (by omega)
  have htM : t * M ≤ ρ := by
    have : t ≤ q⁻¹ ^ e := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le)
      (by omega)
    have := (lt_div_iff₀ hM0).mp (lt_of_le_of_lt this he)
    linarith
  set N : ℕ := ψ.r * e with hN
  set δ : ℝ := t / q ^ N with hδ
  have hδ0 : 0 < δ := by positivity
  -- approximate the `c'_i` by elements of `k`
  have happrox : ∀ i, ∃ y : RatFunc Fq, ‖c' i - algebraMap (RatFunc Fq) Ki y‖ < δ := by
    intro i
    have hmem : c' i ∈ closure ((algebraMap (RatFunc Fq) Ki).fieldRange : Set Ki) := hc'k i
    obtain ⟨b, ⟨y, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hmem δ hδ0
    exact ⟨y, by rwa [← dist_eq_norm]⟩
  choose y hy using happrox
  -- Dirichlet
  obtain ⟨l, hl0, hldeg, a, ha⟩ := exists_dirichlet (Fq := Fq) (m := 1) (k := ψ.r)
    (fun j _ => ratToFinf (y j)) N e (by rw [hN]; omega)
  set L := l 0 with hL
  have hL0 : L ≠ 0 := by
    intro h; apply hl0; funext i; rw [Fin.fin_one_eq_zero i]; exact h
  have hLnorm : ‖polyToKi (Ki := Ki) L‖ = q ^ L.natDegree :=
    CinfField.norm_algebraMap_polynomial L hL0
  have hLge : 1 ≤ ‖polyToKi (Ki := Ki) L‖ := by rw [hLnorm]; exact one_le_pow₀ hq.le
  have hLle : ‖polyToKi (Ki := Ki) L‖ ≤ q ^ N := by
    rw [hLnorm]; exact pow_le_pow_right₀ hq.le (hldeg 0)
  have hbound : ∀ j, ‖polyToKi (Ki := Ki) L * c' j - polyToKi (a j)‖ ≤ t := by
    intro j
    have h1 : ‖algebraMap (RatFunc Fq) Ki
        (algebraMap Fq[X] (RatFunc Fq) L * y j - algebraMap Fq[X] (RatFunc Fq) (a j))‖ ≤ t := by
      apply norm_le_of_ratToFinf_coeff
      intro n hn
      have := ha j n hn
      simpa [Fin.sum_univ_one, map_sub, map_mul, ratToFinf_algebraMap, ← hL] using this
    rw [map_sub, map_mul] at h1
    have h2 : polyToKi (Ki := Ki) L * c' j - polyToKi (a j) =
        polyToKi L * (c' j - algebraMap (RatFunc Fq) Ki (y j)) +
          (polyToKi L * algebraMap (RatFunc Fq) Ki (y j) - polyToKi (a j)) := by ring
    rw [h2]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h1)
    rw [norm_mul]
    calc ‖polyToKi (Ki := Ki) L‖ * ‖c' j - algebraMap (RatFunc Fq) Ki (y j)‖
        ≤ q ^ N * δ := mul_le_mul hLle (hy j).le (norm_nonneg _) (by positivity)
      _ = t := by rw [hδ]; field_simp
  -- the small period `∑ a_j ω_j`
  have hsmall : ‖∑ j, polyToKi (Ki := Ki) (a j) * ω j‖ ≤ ρ := by
    have heq : ∑ j, polyToKi (Ki := Ki) (a j) * ω j =
        -∑ j, (polyToKi L * c' j - polyToKi (a j)) * ω j := by
      have : ∑ j, polyToKi (Ki := Ki) L * c' j * ω j = 0 := by
        simp only [mul_assoc, ← Finset.mul_sum, hc'0, mul_zero]
      simp only [sub_mul, Finset.sum_sub_distrib, this, zero_sub, neg_neg]
    rw [heq, norm_neg]
    calc ‖∑ j, (polyToKi (Ki := Ki) L * c' j - polyToKi (a j)) * ω j‖
        ≤ ∑ j, ‖(polyToKi (Ki := Ki) L * c' j - polyToKi (a j)) * ω j‖ := norm_sum_le _ _
      _ ≤ ∑ j, t * ‖ω j‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)
      _ ≤ t * M := by rw [← Finset.mul_sum, hM]; nlinarith
      _ ≤ ρ := htM
  have ha0 : a = 0 := hind a (hdisc _ (hcomb a) hsmall)
  have := hbound i₀
  rw [hc'1, ha0, Pi.zero_apply, map_zero, sub_zero, mul_one] at this
  linarith

end Main

end Periods

end

end ZilberPinkLowDim.Rigid
