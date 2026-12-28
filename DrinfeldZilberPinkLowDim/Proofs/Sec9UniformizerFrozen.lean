module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:uniformizer`, first sentence (the frozen `ZilberPinkLowDim.uniformizer`)

"For each `λ` there is `Z_λ = ∑_{m ≤ 0} z_m τ^m` with `z_m ∈ K^sep`, `z_0 ≠ 0` and
`ψ_{λ,T} Z_λ = Z_λ τ^{r_λ}`."

Proof (manuscript, Section 9). Write `ψ_T = ∑_{i=0}^r c_i τ^i` with `c_0 = θ`, `c_r = Δ ≠ 0`.
Comparing coefficients of `τ^{r-n}` (`n ≥ 0`) in `ψ_T Z = Z τ^r` gives
`z_{-n} = Δ z_{-n}^{q^r} + s_n`, `s_n = ∑_{i<r} c_i z_{r-n-i}^{q^i}`, where `s_n` only involves
`z_{-j}` with `j < n` (and `s_0 = 0`); the coefficients of `τ^N`, `N > r`, vanish on both sides.
So `z_{-n}` is chosen recursively as a nonzero root of `Δ X^{q^r} - X + s_n` (a nonzero root
exists for `s_n = 0` as well, since `q^r ≥ 2`). That polynomial has derivative `-1`, hence is
separable, so by induction every `z_{-n}` is separable over `K` (the coefficients lie in the
separable closure of `K` in `k̄`, and separability is transitive).

The second sentence is `Sec9Proofs.uniformizer_inv_proof` (`Sec9Uniformizer.lean`).
Author: `opus-zpl-s9s` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9UniformizerFrozen

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## Twisted powers -/

theorem twistPow_zero (k : ℤ) : twistPow Fq k (0 : Kb) = 0 := by
  unfold twistPow
  have hq : 0 < Fintype.card Fq := Fintype.card_pos
  split_ifs with hk
  · exact zero_pow (pow_pos hq _).ne'
  · have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ (-k).toNat) = 0 :=
      ⟨0, zero_pow (pow_pos hq _).ne'⟩
    exact pow_eq_zero_iff (pow_pos hq _).ne' |>.1 (Classical.epsilon_spec hex)

theorem twistPow_natCast (i : ℕ) (a : Kb) : twistPow Fq (i : ℤ) a = a ^ (Fintype.card Fq ^ i) := by
  unfold twistPow
  rw [if_pos (by positivity : (0:ℤ) ≤ i), Int.toNat_natCast]

theorem twistPow_one (p w : ℕ) [Fact p.Prime] [CharP Kb p] (hq : Fintype.card Fq = p ^ w)
    (k : ℤ) : twistPow Fq k (1 : Kb) = 1 := by
  unfold twistPow
  split_ifs with hk
  · exact one_pow _
  · have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ (-k).toNat) = 1 := ⟨1, one_pow _⟩
    have hspec := Classical.epsilon_spec hex
    set y := Classical.epsilon (fun y : Kb => y ^ (Fintype.card Fq ^ (-k).toNat) = 1)
    rw [hq, ← pow_mul] at hspec
    apply ZilberPinkLowDim.pow_injective_of_charP p (w * (-k).toNat)
    simp only [one_pow]
    exact hspec

/-! ## The root lemma -/

variable [IsAlgClosed Kb]

omit [Algebra (RatFunc Fq) Kb] in
/-- `Δ X^Q - X + s` has a nonzero root for `Δ ≠ 0`, `Q ≥ 2`. -/
theorem exists_root (Δ s : Kb) (hΔ : Δ ≠ 0) (Q : ℕ) (hQ : 2 ≤ Q) :
    ∃ x : Kb, x ≠ 0 ∧ Δ * x ^ Q - x + s = 0 := by
  by_cases hs : s = 0
  · subst hs
    obtain ⟨n, rfl⟩ : ∃ n, Q = n + 2 := ⟨Q - 2, by omega⟩
    have hdeg : (C Δ * X ^ (n + 1) - 1 : Kb[X]).degree ≠ 0 := by
      have : (C Δ * X ^ (n + 1) - 1 : Kb[X]).natDegree = n + 1 := by
        compute_degree!
      intro h
      rw [Polynomial.degree_eq_natDegree (by rintro h'; simp [h'] at this)] at h
      rw [this] at h; norm_cast at h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    simp only [IsRoot, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hx
    refine ⟨x, ?_, ?_⟩
    · rintro rfl; simp at hx
    · have : Δ * x ^ (n + 2) - x = x * (Δ * x ^ (n + 1) - 1) := by ring
      rw [add_zero, this, hx, mul_zero]
  · have hdeg : (C Δ * X ^ Q - X + C s : Kb[X]).degree ≠ 0 := by
      have : (C Δ * X ^ Q - X + C s : Kb[X]).natDegree = Q := by
        obtain ⟨n, rfl⟩ : ∃ n, Q = n + 2 := ⟨Q - 2, by omega⟩
        compute_degree!
      intro h
      rw [Polynomial.degree_eq_natDegree (by rintro h'; simp [h'] at this; omega)] at h
      rw [this] at h; norm_cast at h; omega
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    simp only [IsRoot, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hx
    refine ⟨x, ?_, hx⟩
    rintro rfl
    apply hs
    simpa [zero_pow (by omega : Q ≠ 0)] using hx

/-! ## The recursion -/

section Rec

variable (c : ℕ → Kb) (Δ : Kb) (r Q q : ℕ)

/-- `Z = ∑_{m ≤ 0} f(-m) τ^m`. -/
def zOf (f : ℕ → Kb) : ℤ → Kb := fun m => if m ≤ 0 then f (-m).toNat else 0

/-- `s_n = ∑_{i<r} c_i z_{r-n-i}^{q^i}`. -/
def sOf (f : ℕ → Kb) (n : ℕ) : Kb :=
  ∑ i ∈ Finset.range r, c i * zOf f ((r : ℤ) - n - i) ^ (q ^ i)

variable (hΔ : Δ ≠ 0) (hQ : 2 ≤ Q)

/-- The next coefficient: a nonzero root of `Δ X^Q - X + s_n`. -/
def next (f : ℕ → Kb) (n : ℕ) : Kb :=
  Classical.choose (exists_root Δ (sOf c r q f n) hΔ Q hQ)

/-- The first `k` coefficients (indices `< k`). -/
def zlist : ℕ → ℕ → Kb
  | 0 => 0
  | k + 1 => Function.update (zlist k) k (next c Δ r Q q hΔ hQ (zlist k) k)

/-- The coefficient sequence `z_{-n}`. -/
def zseq (n : ℕ) : Kb := zlist c Δ r Q q hΔ hQ (n + 1) n

theorem zlist_eq (k j : ℕ) (hj : j < k) : zlist c Δ r Q q hΔ hQ k j = zseq c Δ r Q q hΔ hQ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · simp only [zlist]
      rw [Function.update_of_ne h.ne]
      exact ih h
    · rfl

theorem sOf_zlist (n : ℕ) :
    sOf c r q (zlist c Δ r Q q hΔ hQ n) n = sOf c r q (zseq c Δ r Q q hΔ hQ) n := by
  unfold sOf
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  unfold zOf
  split_ifs with h
  · rw [zlist_eq c Δ r Q q hΔ hQ n _ (by omega)]
  · rfl

theorem zseq_spec (n : ℕ) :
    zseq c Δ r Q q hΔ hQ n ≠ 0 ∧
      Δ * zseq c Δ r Q q hΔ hQ n ^ Q - zseq c Δ r Q q hΔ hQ n +
        sOf c r q (zseq c Δ r Q q hΔ hQ) n = 0 := by
  have h := Classical.choose_spec (exists_root Δ (sOf c r q (zlist c Δ r Q q hΔ hQ n) n) hΔ Q hQ)
  have he : zseq c Δ r Q q hΔ hQ n = next c Δ r Q q hΔ hQ (zlist c Δ r Q q hΔ hQ n) n := by
    simp [zseq, zlist]
  rw [he, ← sOf_zlist c Δ r Q q hΔ hQ n]
  exact h

end Rec

/-! ## The two products -/

omit [IsAlgClosed Kb] in
/-- `(∑_{i ≤ r} c_i τ^i) g` at `τ^N` is `∑_{i ≤ r} c_i g_{N-i}^{q^i}`. -/
theorem twMul_twOfAdd (c : ℕ → Kb) (r : ℕ) (hc : ∀ j, r < j → c j = 0) (g : ℤ → Kb) (N : ℤ) :
    twMul Fq (twOfAdd c) g N =
      ∑ i ∈ Finset.range (r + 1), c i * g (N - i) ^ (Fintype.card Fq ^ i) := by
  unfold twMul
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range (r + 1)).map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.castEmbedding_apply, twOfAdd, twistPow_natCast]
    rw [if_pos (by positivity : (0 : ℤ) ≤ i), Int.toNat_natCast]
  · intro k hk
    rw [Function.mem_support] at hk
    have hk' : twOfAdd c k ≠ 0 := fun h => hk (by rw [h, zero_mul])
    unfold twOfAdd at hk'
    split_ifs at hk' with h0
    · simp only [Finset.coe_map, Nat.castEmbedding_apply, Set.mem_image, Finset.mem_coe,
        Finset.mem_range]
      refine ⟨k.toNat, ?_, Int.toNat_of_nonneg h0⟩
      by_contra hlt
      exact hk' (hc _ (by omega))
    · exact absurd rfl hk'

omit [IsAlgClosed Kb] in
/-- `g τ^r` at `τ^N` is `g_{N-r}`. -/
theorem twMul_twTauPow (p w : ℕ) [Fact p.Prime] [CharP Kb p] (hq : Fintype.card Fq = p ^ w)
    (g : ℤ → Kb) (r : ℕ) (N : ℤ) : twMul Fq g (twTauPow r) N = g (N - r) := by
  unfold twMul
  rw [finsum_eq_single _ (N - r)]
  · simp only [twTauPow, sub_sub_cancel, if_true, twistPow_one p w hq, mul_one]
  · intro k hk
    simp only [twTauPow]
    rw [if_neg (by omega), twistPow_zero, mul_zero]

/-! ## The proof -/

variable [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`lem:uniformizer`, first sentence** (instance binders in the order of this file). -/
theorem uniformizer_core (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ) :
    ∃ Z : ℤ → Kb, IsAdmissibleSeries (G.cd.ψ lam) K Z := by
  -- characteristic
  obtain ⟨n0, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  have hinj : Function.Injective
      ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))) :=
    (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  have : CharP Kb (ringChar Fq) := charP_of_injective_ringHom hinj (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  set ψ := G.cd.ψ lam with hψ
  set c := ψ.phiCoeffsG with hc
  set r := ψ.r with hr
  set q := Fintype.card Fq with hqdef
  have hr0 : 0 < r := ψ.r_pos
  have hcr : c r = ψ.κ r := by simp [hc, DrinfeldData.phiCoeffsG, hr0.ne']
  have hΔ : c r ≠ 0 := by rw [hcr]; exact ψ.κ_top
  have hq1 : 1 < q := Fintype.one_lt_card
  have hQ : 2 ≤ q ^ r := by
    calc 2 ≤ q := hq1
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr0
  have hcz : ∀ j, r < j → c j = 0 := by
    intro j hj
    simp only [hc, DrinfeldData.phiCoeffsG]
    rw [if_neg (by omega)]
    exact ψ.κ_supp j (Or.inr hj)
  set z := zseq c (c r) r (q ^ r) q hΔ hQ with hz
  have hspec := zseq_spec c (c r) r (q ^ r) q hΔ hQ
  set Z := zOf z with hZ
  -- separability
  set L := separableClosure K Kb with hL
  have hcL : ∀ i, c i ∈ L := by
    intro i
    have hK' : c i ∈ K := by
      simp only [hc, DrinfeldData.phiCoeffsG]
      split_ifs
      · exact K.algebraMap_mem _
      · exact hK.2.1 lam i
    exact mem_separableClosure_iff.2 (isSeparable_algebraMap (⟨c i, hK'⟩ : K))
  have hQ0 : ((q ^ r : ℕ) : Kb) = 0 := by
    rw [CharP.cast_eq_zero_iff Kb (ringChar Fq), hcard, ← pow_mul]
    exact dvd_pow_self _ (by have := hr0; positivity)
  have hsepL : ∀ x s : Kb, s ∈ L → c r * x ^ (q ^ r) - x + s = 0 → x ∈ L := by
    intro x s hs hx
    set P : L[X] := C (⟨c r, hcL r⟩ : L) * X ^ (q ^ r) - X + C (⟨s, hs⟩ : L) with hP
    have hPx : aeval x P = 0 := by
      simp only [hP, map_add, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      exact hx
    have hQL : ((q ^ r : ℕ) : L) = 0 := by
      apply (algebraMap L Kb).injective
      rw [map_natCast, map_zero]
      exact hQ0
    have hPsep : P.Separable := by
      rw [Polynomial.separable_def]
      have hd : derivative P = -1 := by
        simp only [hP, derivative_add, derivative_sub, derivative_mul, derivative_C, zero_mul,
          zero_add, derivative_X_pow, derivative_X]
        rw [Nat.cast_pow] at hQL
        simp [hQL]
      rw [hd]
      exact isCoprime_one_right.neg_right
    have hxL : IsSeparable L x := hPsep.of_dvd (minpoly.dvd L x hPx)
    exact mem_separableClosure_iff.2 (IsSeparable.of_algebra_isSeparable_of_isSeparable K hxL)
  have hzL : ∀ n, z n ∈ L := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine hsepL _ _ ?_ (hspec n).2
      show sOf c r q z n ∈ L
      unfold sOf
      refine sum_mem fun i hi => mul_mem (hcL i) (pow_mem ?_ _)
      rw [Finset.mem_range] at hi
      simp only [zOf]
      split_ifs with h
      · exact ih _ (by omega)
      · exact zero_mem L
  refine ⟨Z, fun m hm => ?_, ?_, fun m => ?_, ?_⟩
  · simp only [hZ, zOf]; rw [if_neg (by omega)]
  · simp only [hZ, zOf, le_refl, if_true, neg_zero, Int.toNat_zero]
    exact (hspec 0).1
  · refine mem_separableClosure_iff.1 ?_
    simp only [hZ, zOf]
    split_ifs
    · exact hzL _
    · exact zero_mem L
  · funext N
    rw [twMul_twOfAdd c r hcz, twMul_twTauPow (ringChar Fq) (n0 : ℕ) hcard]
    rcases lt_or_ge (r : ℤ) N with hN | hN
    · have h0 : ∀ m : ℤ, 0 < m → Z m = 0 := fun m hm => by
        simp only [hZ, zOf]; rw [if_neg (by omega)]
      rw [h0 _ (by omega)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [h0 _ (by omega), zero_pow (by positivity), mul_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = r - n := ⟨(r - N).toNat, by omega⟩
      have hZn : Z ((r : ℤ) - n - r) = z n := by
        simp only [hZ, zOf]
        rw [if_pos (by omega)]
        congr 1; omega
      rw [Finset.sum_range_succ, hZn]
      have hs : ∑ i ∈ Finset.range r, c i * Z ((r : ℤ) - n - i) ^ (q ^ i) = sOf c r q z n := rfl
      rw [hs]
      have h2 := (hspec n).2
      rw [← hz] at h2
      linear_combination h2

end

/-- **`lem:uniformizer`, first sentence**, with the exact type of the frozen
`ZilberPinkLowDim.uniformizer`. -/
theorem uniformizer_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (lam : Fin G.cd.ℓ) :
    ∃ Z : ℤ → Kb, IsAdmissibleSeries (G.cd.ψ lam) K Z :=
  uniformizer_core G hG K hK lam

end ZilberPinkLowDim.Sec9UniformizerFrozen
