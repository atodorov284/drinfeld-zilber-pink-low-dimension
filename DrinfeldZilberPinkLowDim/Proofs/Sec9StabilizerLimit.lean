module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9TruncML
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

/-!
# Helpers for the limit step of `lem:stabilizer`

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proof of Lemma `lem:stabilizer`, end of the second paragraph: "So
`Q(δ_N) = Q(v_N)` and `𝔥(Q(v_N)) → 0` along `𝒱`. By Lemma `lem:truncML`(iii),
`[δ_N] → (D_σ - 1)[x]`, and `Q` acts continuously, so `Q(D_σ - 1)[x] = 0`."

* `addEval_add`, `addEval_sub`: `Q(v) = ∑ Q_k v^{p^k}` is additive (characteristic `p`).
* `hgt_addEval_le`: `𝔥(Q(y)) ≤ (∑_{k ≤ B} p^k) 𝔥(y)` for coefficients in `F_0` ("a monomial
  `c τ_0^j` with `c ∈ F_0` acts with Lipschitz constant `p^j`").
* `hgt_trunc_mul_sub`: for `Q ∈ F_0[τ_0]` and `R` with no positive powers of `τ_0` and coefficients
  of height `0`, the partial sums of `Q R` differ from `Q` applied to the partial sums of `R` by
  tail terms of height `≤ C p^{-(N+1)} 𝔥(y)` (continuity of `Q`).
* `embedL_coeff_hgt`, `embedL_coeff_pos`: the coefficients of `embedL ρ` are diagonal, and vanish
  in positive degree when those of `ρ` do.
* `tendsto_of_forall_le_mul`, `tendsto_inv_pow`: `ε`-bookkeeping in `[0, ∞]`.

Author: `opus-zpl-f9b` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9StabLimit

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim.Sec9Draft ZilberPinkLowDim.Sec9Proofs
open ZilberPinkLowDim.Sec9Proofs.TruncMLParts Filter
open scoped ENNReal Topology

noncomputable section

/-! ### `ε`-bookkeeping -/

theorem tendsto_of_forall_le_mul (K : ℝ≥0∞) (hK : K ≠ ⊤) (f : ℕ → ℝ≥0∞)
    (h : ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ n in atTop, f n ≤ K * η) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne K 0 with hK0 | hK0
  · filter_upwards [h 1 one_pos] with n hn
    rw [hK0, zero_mul] at hn
    exact hn.trans bot_le
  · filter_upwards [h (ε / K) (ENNReal.div_pos hε.ne' hK)] with n hn
    exact hn.trans (le_of_eq (ENNReal.mul_div_cancel hK0 hK))

theorem tendsto_inv_pow (r : ℝ≥0∞) (hr : 1 < r) :
    Tendsto (fun N : ℕ => (r ^ N)⁻¹) atTop (𝓝 0) := by
  have : (fun N : ℕ => (r ^ N)⁻¹) = fun N => r⁻¹ ^ N := funext fun N => ENNReal.inv_pow
  rw [this]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 hr)

/-! ### Partial sums -/

section Trunc

variable {R𝒦 : Type*} [Field R𝒦] {s : RingAut R𝒦}

theorem truncApply_add (f g : SkewLaurent s) (N : ℕ) (y : R𝒦) :
    truncApply (f + g) N y = truncApply f N y + truncApply g N y := by
  unfold truncApply
  simp only [SkewLaurent.coeff_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem truncApply_sub (f g : SkewLaurent s) (N : ℕ) (y : R𝒦) :
    truncApply (f - g) N y = truncApply f N y - truncApply g N y := by
  unfold truncApply
  simp only [SkewLaurent.coeff_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem truncApply_sum {ι : Type*} (t : Finset ι) (f : ι → SkewLaurent s) (N : ℕ) (y : R𝒦) :
    truncApply (∑ i ∈ t, f i) N y = ∑ i ∈ t, truncApply (f i) N y := by
  unfold truncApply
  simp only [SkewLaurent.coeff_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem truncApply_one (N : ℕ) (y : R𝒦) : truncApply (1 : SkewLaurent s) N y = y := by
  unfold truncApply
  simp only [SkewLaurent.coeff_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) h

theorem truncApply_single_mul (a : ℕ) (c : R𝒦) (R : SkewLaurent s) (N : ℕ) (y : R𝒦) :
    truncApply (SkewLaurent.single (a : ℤ) c * R) N y =
      c * (s ^ (a : ℤ)) (∑ l ∈ Finset.Icc (-(N : ℤ) - a) (N - a), R.coeff l * (s ^ l) y) := by
  unfold truncApply
  simp only [SkewLaurent.coeff_single_mul, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => k - a) (fun l => l + a) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
  · intro k _; simp
  · intro l _; simp
  · intro k _
    have : (s ^ (a : ℤ)) ((s ^ (k - a)) y) = (s ^ k) y := by
      rw [← RingAut.mul_apply, ← zpow_add, add_sub_cancel]
    rw [this, mul_assoc]

theorem window_sub (f : ℤ → R𝒦) (hf : ∀ l, 0 < l → f l = 0) (a N : ℕ) (ha : a ≤ N) :
    ∑ l ∈ Finset.Icc (-(N : ℤ) - a) (N - a), f l - ∑ l ∈ Finset.Icc (-(N : ℤ)) N, f l =
      ∑ l ∈ Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1), f l := by
  have h1 : Finset.Icc (-(N : ℤ) - a) (N - a) =
      Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1) ∪ Finset.Icc (-(N : ℤ)) (N - a) := by
    ext l; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h2 : Disjoint (Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1)) (Finset.Icc (-(N : ℤ)) (N - a)) := by
    rw [Finset.disjoint_left]; intro l h h'; simp only [Finset.mem_Icc] at h h'; omega
  have h3 : ∑ l ∈ Finset.Icc (-(N : ℤ)) N, f l = ∑ l ∈ Finset.Icc (-(N : ℤ)) (N - a), f l := by
    symm
    refine Finset.sum_subset (fun l hl => ?_) (fun l hl hl' => ?_)
    · simp only [Finset.mem_Icc] at hl ⊢; omega
    · simp only [Finset.mem_Icc] at hl hl'; exact hf l (by omega)
  rw [h1, Finset.sum_union h2, h3, add_sub_cancel_right]

theorem exists_bound (Q : SkewLaurent s) : ∃ B : ℕ, ∀ k : ℤ, (B : ℤ) < k → Q.coeff k = 0 := by
  obtain ⟨B, hB0, hB⟩ := Q.bdd_nonneg
  exact ⟨B.toNat, fun k hk => hB k (by omega)⟩

theorem eq_sum_single (Q : SkewLaurent s) (hQ : Q.IsPoly) (B : ℕ)
    (hB : ∀ k : ℤ, (B : ℤ) < k → Q.coeff k = 0) :
    Q = ∑ a ∈ Finset.range (B + 1), SkewLaurent.single (a : ℤ) (Q.coeff a) := by
  ext k
  rw [SkewLaurent.coeff_sum]
  simp only [SkewLaurent.coeff_single]
  rcases lt_or_ge k 0 with hk | hk
  · rw [hQ k hk]; symm; exact Finset.sum_eq_zero fun a _ => by rw [if_neg (by omega)]
  · rcases lt_or_ge (B : ℤ) k with hkB | hkB
    · rw [hB k hkB]; symm
      exact Finset.sum_eq_zero fun a ha => by
        rw [Finset.mem_range] at ha; rw [if_neg (by omega)]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end Trunc

/-! ### The ultrapower -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "𝒦" => Kst (Kb := Kb) U
local notation "sF" => (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U))

theorem addEval_eq_sum (Q : LL p U (Kb := Kb)) (B : ℕ) (hB : ∀ k : ℤ, (B : ℤ) < k → Q.coeff k = 0)
    (y : 𝒦) : addEval p U Q y = ∑ k ∈ Finset.range (B + 1), Q.coeff k * y ^ (p ^ k) := by
  unfold addEval
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hk (by rw [hB k (by omega), zero_mul])

theorem addEval_add (Q : LL p U (Kb := Kb)) (a b : 𝒦) :
    addEval p U Q (a + b) = addEval p U Q a + addEval p U Q b := by
  obtain ⟨B, hB⟩ := exists_bound Q
  rw [addEval_eq_sum p U Q B hB, addEval_eq_sum p U Q B hB, addEval_eq_sum p U Q B hB,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_pow_char_pow, mul_add]

theorem addEval_sub (Q : LL p U (Kb := Kb)) (a b : 𝒦) :
    addEval p U Q (a - b) = addEval p U Q a - addEval p U Q b := by
  rw [eq_sub_iff_add_eq, ← addEval_add, sub_add_cancel]

variable {U M} in
theorem hgt_addEval_le (hM : ∀ n, 0 < M n) (Q : LL p U (Kb := Kb)) (B : ℕ)
    (hB : ∀ k : ℤ, (B : ℤ) < k → Q.coeff k = 0)
    (hQ0 : ∀ k, hgt (Fq := Fq) U M (Q.coeff k) = 0) (y : 𝒦) :
    hgt (Fq := Fq) U M (addEval p U Q y) ≤
      ((∑ k ∈ Finset.range (B + 1), p ^ k : ℕ) : ℝ≥0∞) * hgt (Fq := Fq) U M y := by
  rw [addEval_eq_sum p U Q B hB]
  refine (hgt_sum_le hM _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans (le_of_eq ?_)
  have h0 := hQ0 k
  unfold hgt at h0 ⊢
  rw [h0, zero_add, frakH_pow (Fq := Fq) U M hM]

variable {U M} in
/-- **Continuity of `Q`** on the partial sums of `R` (no positive powers of `τ_0`). -/
theorem hgt_trunc_mul_sub (hM : ∀ n, 0 < M n) (Q R : LL p U (Kb := Kb)) (hQ : Q.IsPoly) (B : ℕ)
    (hB : ∀ k : ℤ, (B : ℤ) < k → Q.coeff k = 0)
    (hQ0 : ∀ k, hgt (Fq := Fq) U M (Q.coeff k) = 0)
    (hR : ∀ l, 0 < l → R.coeff l = 0) (hR0 : ∀ l, hgt (Fq := Fq) U M (R.coeff l) = 0)
    (N : ℕ) (hN : B ≤ N) (y : 𝒦) :
    hgt (Fq := Fq) U M (truncApply (Q * R) N y - addEval p U Q (truncApply R N y)) ≤
      ((∑ a ∈ Finset.range (B + 1), p ^ a * a : ℕ) : ℝ≥0∞) *
        (((p : ℝ≥0∞) ^ (N + 1))⁻¹ * hgt (Fq := Fq) U M y) := by
  have hf0 : ∀ l, 0 < l → (fun l => R.coeff l * (sF ^ l) y) l = 0 := fun l hl => by
    simp only [hR l hl, zero_mul]
  have hdecomp : truncApply (Q * R) N y - addEval p U Q (truncApply R N y) =
      ∑ a ∈ Finset.range (B + 1), Q.coeff a * (sF ^ (a : ℤ))
        (∑ l ∈ Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1), R.coeff l * (sF ^ l) y) := by
    have hQe := eq_sum_single Q hQ B hB
    rw [show Q * R = (∑ a ∈ Finset.range (B + 1), SkewLaurent.single (a : ℤ) (Q.coeff a)) * R from by
      rw [← hQe]]
    rw [Finset.sum_mul, truncApply_sum, addEval_eq_sum p U Q B hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have haN : a ≤ N := by rw [Finset.mem_range] at ha; omega
    have hpow : (truncApply R N y) ^ (p ^ a) =
        (sF ^ (a : ℤ)) (∑ l ∈ Finset.Icc (-(N : ℤ)) N, R.coeff l * (sF ^ l) y) := by
      rw [zpow_natCast, frob_pow_apply]; rfl
    have hw := window_sub (fun l => R.coeff l * (sF ^ l) y) hf0 a N haN
    simp only at hw
    rw [truncApply_single_mul, hpow, ← mul_sub, ← map_sub, hw]
  rw [hdecomp]
  refine (hgt_sum_le hM _ _).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
  have hQa := hQ0 a
  unfold hgt at hQa
  rw [hQa, zero_add, frakH_frob (Fq := Fq) p U M hM, zpow_natCast]
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hterm : ∀ l ∈ Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1),
      frakH (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U (R.coeff l * (sF ^ l) y) ≤
        ((p : ℝ≥0∞) ^ (N + 1))⁻¹ * hgt (Fq := Fq) U M y := by
    intro l hl
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    have hRl := hR0 l
    unfold hgt at hRl ⊢
    rw [hRl, zero_add, frakH_frob (Fq := Fq) p U M hM]
    gcongr
    rw [← zpow_natCast, ← ENNReal.zpow_neg]
    exact ENNReal.zpow_le_of_le hp1 (by simp only [Finset.mem_Icc] at hl; push_cast; omega)
  have hsum := (hgt_sum_le (Fq := Fq) hM _ (fun l => R.coeff l * (sF ^ l) y)).trans
    (Finset.sum_le_card_nsmul _ _ _ hterm)
  have hcard : (Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1)).card = a := by
    rw [Int.card_Icc, show (-(N : ℤ) - 1 + 1 - (-(N : ℤ) - a)) = (a : ℤ) by ring, Int.toNat_natCast]
  rw [hcard, nsmul_eq_mul] at hsum
  calc (p : ℝ≥0∞) ^ a * frakH (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (∑ l ∈ Finset.Icc (-(N : ℤ) - a) (-(N : ℤ) - 1), R.coeff l * (sF ^ l) y)
      ≤ (p : ℝ≥0∞) ^ a * ((a : ℝ≥0∞) * (((p : ℝ≥0∞) ^ (N + 1))⁻¹ * hgt (Fq := Fq) U M y)) := by
        gcongr; exact hsum
    _ = _ := by push_cast; ring

variable {U M} in
theorem embedL_coeff_hgt (hU : UltraSetting U M) (w : ℕ) (ρ : Lk (Kb := Kb) p w) (l : ℤ) :
    hgt (Fq := Fq) U M ((embedL p w (Kst (Kb := Kb) U) ρ).coeff l) = 0 := by
  unfold embedL skewOf
  split_ifs with h
  · simp only [SkewLaurent.coeff_ofBddAbove]
    split_ifs
    · exact frakH_diag (Fq := Fq) U M hU.1 hU.2.2 _
    · exact frakH_zero (Fq := Fq) U M
  · exact frakH_zero (Fq := Fq) U M

theorem embedL_coeff_pos (w : ℕ) (hw : 0 < w) (ρ : Lk (Kb := Kb) p w)
    (hρ : ∀ m, 0 < m → ρ.coeff m = 0) (l : ℤ) (hl : 0 < l) :
    (embedL p w (Kst (Kb := Kb) U) ρ).coeff l = 0 := by
  unfold embedL skewOf
  split_ifs with h
  · simp only [SkewLaurent.coeff_ofBddAbove]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      have hw' : (0 : ℤ) < w := by exact_mod_cast hw
      rw [Int.mul_ediv_cancel_left _ hw'.ne', hρ m (pos_of_mul_pos_right hl hw'.le), map_zero]
    · rfl
  · rfl

end

end ZilberPinkLowDim.Sec9StabLimit
