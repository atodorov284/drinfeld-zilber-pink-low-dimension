module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.UltraHeight
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.ENNReal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The unlabeled claims of `ssec:ultra` (`Sec9Draft.ultra_fields`)

## Statement issue: `ultra_fields` is false without `Algebra.IsAlgebraic (RatFunc Fq) Kb`

`stdHeight` is `absLogHeight`, which is `0` on elements transcendental over `k = 𝔽_q(T)`
(`absLogHeight_of_not_isAlgebraic`). If `Kb` is not algebraic over `k` (e.g. an algebraic closure
of `k(S)`), take `t ∈ Kb` transcendental over `k`, `M_n = n + 1`, a nonprincipal `U`,
`a = [t]` (diagonal) and `b = [T^n - t]`. All `t`, `T^n - t` are transcendental, so
`𝔥(a) = 𝔥(b) = 0`, while `a + b = [T^n]` has `𝔥 = lim n log q / (n + 1) = log q > 0`.
So the subadditivity clause fails. The manuscript's `k̄` is algebraic over `k`; with the extra
hypothesis `[Algebra.IsAlgebraic (RatFunc Fq) Kb]` (added to the Section 9 statements at the second
freeze, AUDIT2 §3.1) the statement is proved here (`ultra_fields_of_isAlgebraic`, and
`ultra_fields_proof` with the frozen binder order), including `IsAlgClosed F_0` (`isAlgClosed_F0`,
from the root height bound `h(x) ≤ ∑ h(a_i)` for a root of a monic polynomial, `stdH_root_le`;
proved by `opus-zpl-s9b`).
The same hypothesis is probably needed wherever `F_0` is used with arbitrary elements of `𝒦`
(`row`, `stabilizer`): transcendental elements have height `0`.

Author: `opus-zpl-s9a` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open DenisAxSchanuel WeakZilberPink ZilberPink Filter Topology
open scoped ENNReal

noncomputable section

/-! ### Limits along ultrafilters in `[0, ∞]` -/

section UltraLim

variable (U : Ultrafilter ℕ)

theorem tendsto_limsup_ultra (u : ℕ → ℝ≥0∞) : Tendsto u U (𝓝 (limsup u (U : Filter ℕ))) := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map u U) (by simp)
  have ht : Tendsto u U (𝓝 y) := hy
  rwa [ht.limsup_eq]

theorem limsup_add_ultra (u v : ℕ → ℝ≥0∞) :
    limsup (u + v) (U : Filter ℕ) = limsup u U + limsup v U :=
  ((tendsto_limsup_ultra U u).add (tendsto_limsup_ultra U v)).limsup_eq

end UltraLim

/-! ### The standard height -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Std

open ZilberPink.Infra.FFHeight

theorem stdH_nonneg (x : Kb) : 0 ≤ stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_nonneg _ _ _ x

theorem stdH_zero : stdHeight Fq Kb (0 : Kb) = 0 := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_zero _ _ _

theorem stdH_one : stdHeight Fq Kb (1 : Kb) = 0 := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_one _ _ _

variable [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem stdH_add_le (x y : Kb) : stdHeight Fq Kb (x + y) ≤ stdHeight Fq Kb x + stdHeight Fq Kb y := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_add_le _ _ _ x y

theorem stdH_mul_le (x y : Kb) : stdHeight Fq Kb (x * y) ≤ stdHeight Fq Kb x + stdHeight Fq Kb y := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_mul_le _ _ _ x y

theorem stdH_neg (x : Kb) : stdHeight Fq Kb (-x) = stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_neg _ _ _ x

theorem stdH_inv (x : Kb) : stdHeight Fq Kb x⁻¹ = stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_inv _ _ _ x

theorem stdH_pow (x : Kb) (n : ℕ) : stdHeight Fq Kb (x ^ n) = n * stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_pow _ _ _ x n

end Std

/-! ### `𝔥` on the ultrapower -/

section Frak

open ZilberPink.Infra.FFHeight

variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "hS" => stdHeight Fq Kb
local notation "𝔥" => frakH (stdHeight Fq Kb) M U

theorem exists_mk (x : UPow Kb U) : ∃ a : ℕ → Kb, x = Ultraproduct.mk U _ a := by
  obtain ⟨a, ha⟩ := Ultraproduct.mk_surjective (U := U) (K := fun _ : ℕ => Kb) x
  exact ⟨a, ha.symm⟩

/-- Sequence heights are monotone and subadditive in the height. -/
theorem seqHt_le_add (hM : ∀ n, 0 < M n) (a b c : ℕ → Kb)
    (h : ∀ n, hS (c n) ≤ hS (a n) + hS (b n)) :
    seqHt hS M U c ≤ seqHt hS M U a + seqHt hS M U b := by
  unfold seqHt
  rw [← limsup_add_ultra]
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (div_nonneg (stdH_nonneg _) (hM n).le)
    (div_nonneg (stdH_nonneg _) (hM n).le), ← add_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h n) (hM n).le)

theorem seqHt_congr_ht {a b : ℕ → Kb} (h : ∀ n, hS (a n) = hS (b n)) :
    seqHt hS M U a = seqHt hS M U b := by
  unfold seqHt; simp only [h]

theorem seqHt_pow (hM : ∀ n, 0 < M n) (a b : ℕ → Kb) (m : ℕ) (h : ∀ n, hS (b n) = m * hS (a n)) :
    seqHt hS M U b = (m : ℝ≥0∞) * seqHt hS M U a := by
  unfold seqHt
  rw [← ENNReal.limsup_const_mul_of_ne_top (ENNReal.natCast_ne_top m)]
  congr 1; funext n
  rw [h, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]

theorem frakH_add_le [Algebra.IsAlgebraic (RatFunc Fq) Kb] (hM : ∀ n, 0 < M n)
    (x y : UPow Kb U) : 𝔥 (x + y) ≤ 𝔥 x + 𝔥 y := by
  obtain ⟨a, rfl⟩ := exists_mk U x
  obtain ⟨b, rfl⟩ := exists_mk U y
  rw [← map_add, frakH_mk, frakH_mk, frakH_mk]
  exact seqHt_le_add (Fq := Fq) U M hM a b _ fun n => stdH_add_le _ _

theorem frakH_mul_le [Algebra.IsAlgebraic (RatFunc Fq) Kb] (hM : ∀ n, 0 < M n)
    (x y : UPow Kb U) : 𝔥 (x * y) ≤ 𝔥 x + 𝔥 y := by
  obtain ⟨a, rfl⟩ := exists_mk U x
  obtain ⟨b, rfl⟩ := exists_mk U y
  rw [← map_mul, frakH_mk, frakH_mk, frakH_mk]
  exact seqHt_le_add (Fq := Fq) U M hM a b _ fun n => stdH_mul_le _ _

theorem frakH_neg [Algebra.IsAlgebraic (RatFunc Fq) Kb] (x : UPow Kb U) : 𝔥 (-x) = 𝔥 x := by
  obtain ⟨a, rfl⟩ := exists_mk U x
  rw [← map_neg, frakH_mk, frakH_mk]
  exact seqHt_congr_ht (Fq := Fq) U M fun n => stdH_neg _

omit [Fintype Fq] [Algebra (RatFunc Fq) Kb] in
theorem mk_inv (a : ℕ → Kb) :
    (Ultraproduct.mk U (fun _ : ℕ => Kb) a)⁻¹ = Ultraproduct.mk U _ (fun n => (a n)⁻¹) := by
  by_cases h : Ultraproduct.mk U (fun _ : ℕ => Kb) a = 0
  · rw [h, inv_zero, eq_comm, Ultraproduct.mk_eq_zero_iff]
    rw [Ultraproduct.mk_eq_zero_iff] at h
    filter_upwards [h] with n hn
    simp [hn]
  · rw [inv_eq_of_mul_eq_one_right]
    rw [← map_mul, ← map_one (Ultraproduct.mk U (fun _ : ℕ => Kb)), Ultraproduct.mk_eq_mk_iff]
    have h' : ∀ᶠ n in (U : Filter ℕ), a n ≠ 0 := by
      by_contra hc
      apply h
      rw [Ultraproduct.mk_eq_zero_iff]
      rw [Filter.not_eventually] at hc
      simpa using (Ultrafilter.frequently_iff_eventually.1 hc)
    filter_upwards [h'] with n hn
    simp [hn]

theorem frakH_inv [Algebra.IsAlgebraic (RatFunc Fq) Kb] (x : UPow Kb U) : 𝔥 x⁻¹ = 𝔥 x := by
  obtain ⟨a, rfl⟩ := exists_mk U x
  rw [mk_inv, frakH_mk, frakH_mk]
  exact seqHt_congr_ht (Fq := Fq) U M fun n => stdH_inv _

theorem frakH_pow [Algebra.IsAlgebraic (RatFunc Fq) Kb] (hM : ∀ n, 0 < M n) (x : UPow Kb U)
    (m : ℕ) : 𝔥 (x ^ m) = (m : ℝ≥0∞) * 𝔥 x := by
  obtain ⟨a, rfl⟩ := exists_mk U x
  rw [← map_pow, frakH_mk, frakH_mk]
  exact seqHt_pow (Fq := Fq) U M hM a _ m fun n => stdH_pow _ _

theorem frakH_zero : 𝔥 0 = 0 := by
  rw [← map_zero (Ultraproduct.mk U (fun _ : ℕ => Kb)), frakH_mk]
  unfold seqHt
  simp [stdH_zero]

theorem frakH_one : 𝔥 1 = 0 := by
  rw [← map_one (Ultraproduct.mk U (fun _ : ℕ => Kb)), frakH_mk]
  unfold seqHt
  simp [stdH_one]

theorem frakH_diag (hU : (U : Filter ℕ) ≤ cofinite) (hMt : Tendsto M atTop atTop) (c : Kb) :
    𝔥 (diag U c) = 0 := by
  unfold diag
  rw [frakH_mk]
  unfold seqHt
  have h1 : Tendsto (fun n => hS c / M n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hMt
  have h2 : Tendsto (fun n => ENNReal.ofReal (hS c / M n)) (U : Filter ℕ) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal h1).mono_left (hU.trans Nat.cofinite_eq_atTop.le)
  exact h2.limsup_eq

/-- **Root height bound.** A root `x` of a monic `∑_{i ≤ D} b_i X^i` (`b_D = 1`, `D ≥ 1`) has
`h(x) ≤ ∑_{i < D} h(b_i)`. -/
theorem stdH_root_le [Algebra.IsAlgebraic (RatFunc Fq) Kb] (b : ℕ → Kb) (D : ℕ) (hD : 0 < D)
    (hbD : b D = 1) (x : Kb) (hx : ∑ i ∈ Finset.range (D + 1), b i * x ^ i = 0) :
    hS x ≤ ∑ i ∈ Finset.range D, hS (b i) := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := le_absLogHeight_sum_mul_pow (Kb := Kb) (TauCeti.IsFunctionField.ratFunc Fq)
    (Fintype.card Fq : ℝ) (one_lt_card Fq) b D (by rw [hbD]; exact one_ne_zero) x
  rw [hx, hbD, inv_one, absLogHeight_zero, absLogHeight_one, zero_add, zero_add] at h
  simp only [div_one] at h
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  unfold stdHeight
  exact le_of_mul_le_mul_left h hDpos

/-- `seqHt` is bounded by finite sums. -/
theorem seqHt_le_sum (hM : ∀ n, 0 < M n) (a : ℕ → Kb) {ι : Type*} (s : Finset ι)
    (b : ι → ℕ → Kb) (h : ∀ᶠ n in (U : Filter ℕ), hS (a n) ≤ ∑ i ∈ s, hS (b i n)) :
    seqHt hS M U a ≤ ∑ i ∈ s, seqHt hS M U (b i) := by
  unfold seqHt
  have ht : Tendsto (fun n => ∑ i ∈ s, ENNReal.ofReal (hS (b i n) / M n)) U
      (𝓝 (∑ i ∈ s, limsup (fun n => ENNReal.ofReal (hS (b i n) / M n)) (U : Filter ℕ))) :=
    tendsto_finsetSum s fun i _ => tendsto_limsup_ultra U _
  rw [← ht.limsup_eq]
  refine limsup_le_limsup (h.mono fun n hn => ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (stdH_nonneg _) (hM n).le),
    ← Finset.sum_div]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn (hM n).le)

/-- **`F_0` is algebraically closed** (root height bound). A root `x = [x_n]` of a monic
`P = X^d + ∑ a_i X^i` over `F_0` has, by Łoś, `x_n` a root of `P_n` for `U`-most `n`, and
`h(x_n) ≤ ∑_i h(a_{i,n})`, so `𝔥(x) ≤ ∑ 𝔥(a_i) = 0`. (Needs `k̄` algebraically closed, so that
`𝒦` is.) -/
theorem isAlgClosed_F0 [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (hM : ∀ n, 0 < M n)
    (S0 : Subfield (UPow Kb U)) (hS0 : (S0 : Set (UPow Kb U)) = F0 (stdHeight Fq Kb) M U) :
    IsAlgClosed S0 := by
  classical
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  set P : Polynomial (UPow Kb U) := p.map S0.subtype
  set D := p.natDegree
  have hPD : P.natDegree = D := Polynomial.natDegree_map _
  have hD : 0 < D := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (hmon.map _)), hPD]
    exact_mod_cast hD.ne')
  -- representatives
  choose b hb using fun i => exists_mk U ((p.coeff i : S0) : UPow Kb U)
  let b' : ℕ → ℕ → Kb := fun i => if i = D then fun _ => 1 else b i
  have hb' : ∀ i, ((p.coeff i : S0) : UPow Kb U) = Ultraproduct.mk U _ (b' i) := by
    intro i
    by_cases hi : i = D
    · simp only [b', hi]
      rw [show p.coeff D = 1 from hmon.coeff_natDegree, OneMemClass.coe_one, ← map_one
        (Ultraproduct.mk U (fun _ : ℕ => Kb))]
      rfl
    · simp only [b', if_neg hi]; exact hb i
  obtain ⟨a, rfl⟩ := exists_mk U x
  have hroot : ∀ᶠ n in (U : Filter ℕ), ∑ i ∈ Finset.range (D + 1), b' i n * a n ^ i = 0 := by
    rw [← Ultraproduct.mk_eq_zero_iff]
    rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, hPD] at hx
    rw [← hx, show (fun n => ∑ i ∈ Finset.range (D + 1), b' i n * a n ^ i) =
      ∑ i ∈ Finset.range (D + 1), b' i * a ^ i from by ext n; simp [Finset.sum_apply], map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Subfield.coe_subtype, hb' i]
    rw [map_mul, map_pow]
  have hle : seqHt hS M U a ≤ ∑ i ∈ Finset.range D, seqHt hS M U (b' i) :=
    seqHt_le_sum U M hM a _ b' (hroot.mono fun n hn =>
      stdH_root_le (fun i => b' i n) D hD (by simp [b']) (a n) hn)
  have hzero : ∀ i ∈ Finset.range D, seqHt hS M U (b' i) = 0 := by
    intro i _
    rw [← frakH_mk, ← hb' i]
    have := (p.coeff i).2
    rw [← SetLike.mem_coe, hS0] at this
    exact this
  rw [Finset.sum_eq_zero hzero] at hle
  have hxS : Ultraproduct.mk U _ a ∈ S0 := by
    rw [← SetLike.mem_coe, hS0]
    show frakH hS M U _ = 0
    rw [frakH_mk]
    exact le_antisymm hle zero_le
  refine ⟨⟨_, hxS⟩, ?_⟩
  apply S0.subtype_injective
  rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]
  exact hx

end Frak

/-! ### The statement with the missing hypothesis -/

section Main

open ZilberPink.Infra.FFHeight

variable [IsAlgClosed Kb] (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "𝔥" => frakH (stdHeight Fq Kb) M U

theorem frakH_frob [Algebra.IsAlgebraic (RatFunc Fq) Kb] (hM : ∀ n, 0 < M n)
    (a : UPow Kb U) (j : ℤ) :
    𝔥 (((frobeniusEquiv (UPow Kb U) p : RingAut _) ^ j) a) = (p : ℝ≥0∞) ^ j * 𝔥 a := by
  have hnat : ∀ (n : ℕ) (b : UPow Kb U),
      𝔥 (((frobeniusEquiv (UPow Kb U) p : RingAut _) ^ n) b) = (p : ℝ≥0∞) ^ n * 𝔥 b := by
    intro n b
    rw [frob_pow_apply, frakH_pow (Fq := Fq) U M hM, Nat.cast_pow]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]; exact hnat n a
  · set b := ((frobeniusEquiv (UPow Kb U) p : RingAut _) ^ (-(n : ℤ))) a
    have hb : ((frobeniusEquiv (UPow Kb U) p : RingAut _) ^ n) b = a := by
      rw [← zpow_natCast, ← RingAut.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
    have := hnat n b
    rw [hb] at this
    rw [this, ← mul_assoc, ← zpow_natCast, ← ENNReal.zpow_add hp0 hpt, neg_add_cancel, zpow_zero,
      one_mul]

/-- **`ultra_fields` with the missing hypothesis `Algebra.IsAlgebraic (RatFunc Fq) Kb`.** -/
theorem ultra_fields_of_isAlgebraic [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hq : Fintype.card Fq = p ^ w)
    (hU : (U : Filter ℕ) ≤ cofinite ∧ (∀ n, 0 < M n) ∧ Tendsto M atTop atTop) :
    (∃ Sb S0 : Subfield (UPow Kb U), (Sb : Set _) = Fb (stdHeight Fq Kb) M U ∧
      (S0 : Set _) = F0 (stdHeight Fq Kb) M U ∧
      (∀ c : Kb, diag U c ∈ S0) ∧ IsAlgClosed S0) ∧
    (∀ a b : UPow Kb U, 𝔥 (a + b) ≤ 𝔥 a + 𝔥 b ∧ 𝔥 (a * b) ≤ 𝔥 a + 𝔥 b) ∧
    (∀ a c : UPow Kb U, c ≠ 0 → 𝔥 c = 0 → 𝔥 (c * a) = 𝔥 a) ∧
    (∀ (a : UPow Kb U) (j : ℤ),
      𝔥 (((frobeniusEquiv (UPow Kb U) p : RingAut _) ^ j) a) = (p : ℝ≥0∞) ^ j * 𝔥 a) := by
  obtain ⟨hUc, hM, hMt⟩ := hU
  let Sb : Subfield (UPow Kb U) :=
    { carrier := Fb (stdHeight Fq Kb) M U
      mul_mem' := fun {a b} ha hb =>
        lt_of_le_of_lt (frakH_mul_le (Fq := Fq) U M hM a b) (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
      one_mem' := by show 𝔥 1 < ⊤; rw [frakH_one]; exact ENNReal.zero_lt_top
      add_mem' := fun {a b} ha hb =>
        lt_of_le_of_lt (frakH_add_le (Fq := Fq) U M hM a b) (ENNReal.add_lt_top.2 ⟨ha, hb⟩)
      zero_mem' := by show 𝔥 0 < ⊤; rw [frakH_zero]; exact ENNReal.zero_lt_top
      neg_mem' := fun {a} ha => by show 𝔥 (-a) < ⊤; rw [frakH_neg]; exact ha
      inv_mem' := fun a ha => by show 𝔥 a⁻¹ < ⊤; rw [frakH_inv]; exact ha }
  let S0 : Subfield (UPow Kb U) :=
    { carrier := F0 (stdHeight Fq Kb) M U
      mul_mem' := fun {a b} ha hb => by
        show 𝔥 (a * b) = 0
        have := frakH_mul_le (Fq := Fq) U M hM a b
        rw [show 𝔥 a = 0 from ha, show 𝔥 b = 0 from hb, add_zero] at this
        exact le_antisymm this zero_le
      one_mem' := frakH_one (Fq := Fq) U M
      add_mem' := fun {a b} ha hb => by
        show 𝔥 (a + b) = 0
        have := frakH_add_le (Fq := Fq) U M hM a b
        rw [show 𝔥 a = 0 from ha, show 𝔥 b = 0 from hb, add_zero] at this
        exact le_antisymm this zero_le
      zero_mem' := frakH_zero (Fq := Fq) U M
      neg_mem' := fun {a} ha => by show 𝔥 (-a) = 0; rw [frakH_neg]; exact ha
      inv_mem' := fun a ha => by show 𝔥 a⁻¹ = 0; rw [frakH_inv]; exact ha }
  refine ⟨⟨Sb, S0, rfl, rfl, fun c => frakH_diag (Fq := Fq) U M hUc hMt c, isAlgClosed_F0 (Fq := Fq) U M hM S0 rfl⟩,
    fun a b => ⟨frakH_add_le (Fq := Fq) U M hM a b, frakH_mul_le (Fq := Fq) U M hM a b⟩, fun a c hc hc0 => ?_,
    fun a j => frakH_frob (Fq := Fq) p U M hM a j⟩
  refine le_antisymm ?_ ?_
  · have := frakH_mul_le (Fq := Fq) U M hM c a
    rwa [hc0, zero_add] at this
  · have h := frakH_mul_le (Fq := Fq) U M hM c⁻¹ (c * a)
    rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul, frakH_inv, hc0, zero_add] at h

end Main

/-! ### The frozen statement

Since the second freeze the Section 9 statements carry `[Algebra.IsAlgebraic (RatFunc Fq) Kb]`
(AUDIT2 §3.1), so `ultra_fields_of_isAlgebraic` is `Sec9Draft.ultra_fields` itself (binders in the
order of the frozen variable line; `Kst`, `hgt`, `dg`, `UltraSetting` unfolded). -/

open ZilberPink.Infra.FFHeight in
/-- **`Sec9Draft.ultra_fields`** (exact type up to unfolding the draft's abbreviations). -/
theorem ultra_fields_proof [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (hq : Fintype.card Fq = p ^ w)
    (hU : (U : Filter ℕ) ≤ cofinite ∧ (∀ n, 0 < M n) ∧ Tendsto M atTop atTop) :
    (∃ Sb S0 : Subfield (UPow Kb U), (Sb : Set _) = Fb (stdHeight Fq Kb) M U ∧
      (S0 : Set _) = F0 (stdHeight Fq Kb) M U ∧
      (∀ c : Kb, diag U c ∈ S0) ∧ IsAlgClosed S0) ∧
    (∀ a b : UPow Kb U, frakH (stdHeight Fq Kb) M U (a + b) ≤
        frakH (stdHeight Fq Kb) M U a + frakH (stdHeight Fq Kb) M U b ∧
      frakH (stdHeight Fq Kb) M U (a * b) ≤
        frakH (stdHeight Fq Kb) M U a + frakH (stdHeight Fq Kb) M U b) ∧
    (∀ a c : UPow Kb U, c ≠ 0 → frakH (stdHeight Fq Kb) M U c = 0 →
      frakH (stdHeight Fq Kb) M U (c * a) = frakH (stdHeight Fq Kb) M U a) ∧
    (∀ (a : UPow Kb U) (j : ℤ),
      frakH (stdHeight Fq Kb) M U (((frobeniusEquiv (UPow Kb U) p : RingAut _) ^ j) a) =
        (p : ℝ≥0∞) ^ j * frakH (stdHeight Fq Kb) M U a) :=
  ultra_fields_of_isAlgebraic p w U M hq hU

end

end ZilberPinkLowDim.Sec9Proofs
