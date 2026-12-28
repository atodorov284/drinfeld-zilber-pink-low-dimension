module

public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Infra.SkewDivision
public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `twInv`, `twOfAdd` and the division ring `k̄((τ^{-1}))` (task ZL-19, for `Infra/ThetaFacts.lean`)

* `SkewLaurent.lead_mul`: leading terms multiply, `(f g)_{N+M} = f_N s^N(g_M)`.
* `skewOf_coeff`, `twMul_eq_coeff_mul`: the coefficient encoding of `Defs.lean` and the ring.
* `twMul_twInv`: `twInv P · P = 1` coefficientwise, hence `skewOf (twInv P) = (skewOf P)⁻¹`
  (`skewOf_twInv`).
* `twOfAdd_addCompG`: composition of additive polynomials is the product in `k̄{τ}`.

No `sorry`.
-/

namespace ZilberPinkLowDim

noncomputable section

namespace SkewLaurent

variable {K : Type*} [Field K] {s : RingAut K}

/-- **Leading terms multiply.** -/
theorem lead_mul {f g : SkewLaurent s} {N M : ℤ} (hf : ∀ k, N < k → f.coeff k = 0)
    (hg : ∀ k, M < k → g.coeff k = 0) :
    (f * g).coeff (N + M) = f.coeff N * (s ^ N) (g.coeff M) ∧
      ∀ k, N + M < k → (f * g).coeff k = 0 := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [coeff_mul, mulCoeff, finsum_eq_single _ N]
    · congr 2; ring_nf
    · intro k hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hg _ (by omega), map_zero, mul_zero]
      · rw [hf _ h, zero_mul]
  · rw [coeff_mul, mulCoeff]
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    by_cases h : N < j
    · rw [hf _ h, zero_mul]
    · rw [hg _ (by omega), map_zero, mul_zero]

/-- The leading exponent of a product of series with leading exponents `N`, `M` is `N + M`. -/
theorem lead_mul_ne {f g : SkewLaurent s} {N M : ℤ} (hf : ∀ k, N < k → f.coeff k = 0)
    (hg : ∀ k, M < k → g.coeff k = 0) (hfN : f.coeff N ≠ 0) (hgM : g.coeff M ≠ 0) :
    (f * g).coeff (N + M) ≠ 0 := by
  rw [(lead_mul hf hg).1]
  exact mul_ne_zero hfN ((map_ne_zero _).mpr hgM)

/-- Uniqueness of the leading exponent. -/
theorem lead_unique {f : SkewLaurent s} {N M : ℤ} (hf : ∀ k, N < k → f.coeff k = 0)
    (hfN : f.coeff N ≠ 0) (hg : ∀ k, M < k → f.coeff k = 0) (hgM : f.coeff M ≠ 0) : N = M := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact hgM (hf _ h)
  · exact hfN (hg _ h)

end SkewLaurent

open Sec5 DenisAxSchanuel

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p]

theorem skewOf_coeff {w : ℕ} {f : ℤ → Kb} (hf : BddAbove (Function.support f)) :
    (skewOf (s := qFrob p w) f).coeff = f := by
  unfold skewOf
  rw [dif_pos hf]
  rfl

theorem skewOf_coeff_self {w : ℕ} (f : SkewLaurent (qFrob (Kb := Kb) p w)) :
    skewOf (s := qFrob p w) f.coeff = f := by
  ext1
  exact skewOf_coeff p f.bddAbove_support

theorem twMul_eq_coeff_mul {w : ℕ} (hq : Fintype.card Fq = p ^ w) {f g : ℤ → Kb}
    (hf : BddAbove (Function.support f)) (hg : BddAbove (Function.support g)) :
    twMul Fq f g = (skewOf (s := qFrob p w) f * skewOf g).coeff := by
  rw [SkewLaurent.coeff_mul, skewOf_coeff p hf, skewOf_coeff p hg, twMul_eq_mulCoeff p hq]

theorem twistPow_ne_zero {w : ℕ} (hq : Fintype.card Fq = p ^ w) (k : ℤ) {a : Kb} (ha : a ≠ 0) :
    twistPow Fq k a ≠ 0 := by
  rw [← qFrob_zpow_apply p hq]
  exact (map_ne_zero _).mpr ha

theorem twistPow_zero' {w : ℕ} (hq : Fintype.card Fq = p ^ w) (k : ℤ) :
    twistPow Fq k (0 : Kb) = 0 := by
  rw [← qFrob_zpow_apply p hq, map_zero]

/-! ### `twInv` -/

section TwInv

variable (P : ℤ → Kb) (hP : BddAbove (Function.support P)) (hP0 : (Function.support P).Nonempty)
include hP hP0

theorem top_mem : P (sSup (Function.support P)) ≠ 0 := Int.csSup_mem hP0 hP

theorem eq_zero_above (k : ℤ) (hk : sSup (Function.support P) < k) : P k = 0 := by
  by_contra h
  exact absurd (le_csSup hP h) (not_le.mpr hk)

theorem twInv_apply (m : ℤ) :
    twInv Fq P m = if m ≤ -sSup (Function.support P) then
      twInvAux (Fq := Fq) P (sSup (Function.support P)) (-sSup (Function.support P) - m).toNat
    else 0 := by
  unfold twInv
  rw [dif_pos ⟨hP, hP0⟩]

theorem twInv_bdd : BddAbove (Function.support (twInv Fq P)) := by
  refine ⟨-sSup (Function.support P), fun m hm => ?_⟩
  by_contra h
  exact hm (by rw [twInv_apply P hP hP0, if_neg h])

/-- **`twInv P · P = 1`.** -/
theorem twMul_twInv {w : ℕ} (hq : Fintype.card Fq = p ^ w) (m : ℤ) :
    twMul Fq (twInv Fq P) P m = if m = 0 then 1 else 0 := by
  set k₀ := sSup (Function.support P) with hk₀
  have htop := top_mem P hP hP0
  have habove := eq_zero_above P hP hP0
  unfold twMul
  rcases lt_or_ge 0 m with hm | hm
  · rw [if_neg hm.ne']
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    rw [twInv_apply P hP hP0]
    split_ifs with h
    · rw [habove _ (by omega), twistPow_zero' p hq, mul_zero]
    · rw [zero_mul]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -(j : ℤ) := ⟨(-m).toNat, by omega⟩
    -- the terms `k = -k₀ - i`, `i ≤ j`
    set T : ℤ → Kb := fun k => twInv Fq P k * twistPow Fq k (P (-(j : ℤ) - k)) with hT
    have hsupp : Function.support T ⊆
        ((Finset.range (j + 1)).image fun i : ℕ => -k₀ - i : Finset ℤ) := by
      intro k hk
      rw [Function.mem_support] at hk
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      have h1 : k ≤ -k₀ := by
        by_contra h
        exact hk (by simp only [hT]; rw [twInv_apply P hP hP0, if_neg h, zero_mul])
      have h2 : -(j : ℤ) - k ≤ k₀ := by
        by_contra h
        exact hk (by simp only [hT]; rw [habove _ (by omega), twistPow_zero' p hq, mul_zero])
      exact ⟨(-k₀ - k).toNat, by omega, by omega⟩
    change ∑ᶠ k, T k = _
    rw [finsum_eq_sum_of_support_subset T hsupp,
      Finset.sum_image (fun i _ i' _ h => by simpa using h)]
    have hterm : ∀ i : ℕ, T (-k₀ - i) =
        twInvAux (Fq := Fq) P k₀ i * twistPow Fq (-k₀ - i) (P (k₀ + i - j)) := by
      intro i
      simp only [hT]
      rw [twInv_apply P hP hP0, if_pos (by omega)]
      congr 3
      · omega
      · ring
    simp_rw [hterm]
    rw [Finset.sum_range_succ]
    have hd : twistPow Fq (-k₀ - j) (P k₀) ≠ 0 := twistPow_ne_zero p hq _ htop
    have hrec := twInvAux.eq_1 (Fq := Fq) P k₀ j
    rw [show k₀ + (j : ℤ) - j = k₀ by ring, hrec, div_mul_cancel₀ _ hd,
      Fin.sum_univ_eq_sum_range (fun i => twInvAux (Fq := Fq) P k₀ i *
        twistPow Fq (-k₀ - i) (P (k₀ + i - j))) j]
    simp only [add_sub_cancel, neg_eq_zero, Nat.cast_eq_zero]

theorem skewOf_twInv {w : ℕ} (hq : Fintype.card Fq = p ^ w) :
    skewOf (s := qFrob p w) (twInv Fq P) = (skewOf P)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  ext1
  rw [← twMul_eq_coeff_mul p hq (twInv_bdd P hP hP0) hP]
  funext m
  rw [twMul_twInv p P hP hP0 hq, SkewLaurent.coeff_one]

end TwInv

/-! ### `twOfAdd` -/

theorem twOfAdd_bdd {a : ℕ → Kb} (ha : ∃ N, ∀ i, N < i → a i = 0) :
    BddAbove (Function.support (twOfAdd a)) := by
  obtain ⟨N, hN⟩ := ha
  refine ⟨N, fun m hm => ?_⟩
  by_contra h
  apply hm
  simp only [twOfAdd, if_pos (show (0 : ℤ) ≤ m by omega)]
  exact hN _ (by omega)

theorem twOfAdd_sub (a b : ℕ → Kb) : twOfAdd (a - b) = twOfAdd a - twOfAdd b := by
  funext m
  simp only [twOfAdd, Pi.sub_apply]
  split_ifs <;> simp

theorem twOfAdd_zero : twOfAdd (0 : ℕ → Kb) = 0 := by
  funext m
  simp [twOfAdd]

/-- **Composition is the product in `k̄{τ}`.** -/
theorem twOfAdd_addCompG {w : ℕ} (hq : Fintype.card Fq = p ^ w) (a b : ℕ → Kb) :
    twOfAdd (addCompG (Fintype.card Fq) a b) = twMul Fq (twOfAdd a) (twOfAdd b) := by
  funext m
  unfold twMul
  rcases lt_or_ge m 0 with hm | hm
  · rw [show twOfAdd (addCompG (Fintype.card Fq) a b) m = 0 by simp [twOfAdd, not_le.mpr hm]]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : 0 ≤ k
    · rw [show twOfAdd b (m - k) = 0 by simp only [twOfAdd]; rw [if_neg (by omega)],
        twistPow_zero' p hq, mul_zero]
    · rw [show twOfAdd a k = 0 by simp [twOfAdd, hk], zero_mul]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
    set T : ℤ → Kb := fun k => twOfAdd a k * twistPow Fq k (twOfAdd b (n - k)) with hT
    have hsupp : Function.support T ⊆ ((Finset.range (n + 1)).map Nat.castEmbedding : Finset ℤ) := by
      intro k hk
      rw [Function.mem_support] at hk
      simp only [Finset.coe_map, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Nat.castEmbedding_apply]
      have h1 : 0 ≤ k := by
        by_contra h
        exact hk (by simp only [hT]; rw [show twOfAdd a k = 0 by simp [twOfAdd, h], zero_mul])
      have h2 : k ≤ n := by
        by_contra h
        exact hk (by
          simp only [hT]
          rw [show twOfAdd b (n - k) = 0 by simp only [twOfAdd]; rw [if_neg (by omega)],
            twistPow_zero' p hq, mul_zero])
      exact ⟨k.toNat, by omega, by omega⟩
    change _ = ∑ᶠ k, T k
    rw [finsum_eq_sum_of_support_subset T hsupp, Finset.sum_map]
    simp only [twOfAdd, Nat.cast_nonneg, if_true, Int.toNat_natCast, addCompG,
      Nat.castEmbedding_apply, hT]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [if_pos (by omega), show ((n : ℤ) - i).toNat = n - i by omega, twistPow,
      if_pos (Nat.cast_nonneg i), Int.toNat_natCast]

end

end ZilberPinkLowDim
