module

public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Additive polynomials evaluated at the series `∑ a_k Y^{q^k}` (task ZL-19, `opus-zpl-f5c`)

Manuscript `sec:height`, "Hahn series": for a twisted Laurent series `P = ∑ a_k τ^k` with support
bounded above, `P(Y) = ∑ a_k Y^{q^k}` (`twSeriesHahn`), and for an additive polynomial
`b = ∑_i b_i τ^i`, `b(P(Y)) = (bP)(Y)` (`evalAdd_twSeriesHahn`). The only input is the Frobenius
identity `(∑ a_k Y^{q^k})^q = ∑ a_k^q Y^{q^{k+1}}` in characteristic `p` (`twSeriesHahn_pow_q`):
the coefficient at `Y^t` (`t > 0`) only sees the finitely many terms with `q^k ≥ t/q²`, and the
rest has `q`-th power supported below `t`.

No `sorry`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5.HahnFrob

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ### Supports of powers -/

theorem supp_pow_bound {R : Type*} [Semiring R] (z : HahnSeries ℚᵒᵈ R) (B : ℚ)
    (hz : ∀ g ∈ z.support, 0 < OrderDual.ofDual g ∧ OrderDual.ofDual g ≤ B) (n : ℕ) :
    ∀ g ∈ (z ^ (n + 1)).support,
      0 < OrderDual.ofDual g ∧ OrderDual.ofDual g ≤ ((n : ℚ) + 1) * B := by
  induction n with
  | zero =>
    intro g hg
    rw [zero_add, pow_one] at hg
    simpa using hz g hg
  | succ n ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hg
    have h1 := ih a ha
    have h2 := hz b hb
    have hab : OrderDual.ofDual (a + b) = OrderDual.ofDual a + OrderDual.ofDual b := rfl
    rw [hab]
    push_cast
    constructor <;> nlinarith

/-! ### Coefficient functions -/

/-- `m ↦ a_{m-1}^q`: the coefficients of `τ P`. -/
def shift1 (a : ℤ → Kb) : ℤ → Kb := fun m => a (m - 1) ^ Fintype.card Fq

/-- `m ↦ a_{m-i}^{q^i}`: the coefficients of `τ^i P`. -/
def shiftN (i : ℕ) (a : ℤ → Kb) : ℤ → Kb := fun m => twistPow Fq i (a (m - i))

theorem bdd_shift1 {a : ℤ → Kb} (ha : BddAbove (Function.support a)) :
    BddAbove (Function.support (shift1 (Fq := Fq) a)) := by
  obtain ⟨B, hB⟩ := ha
  refine ⟨B + 1, fun m hm => ?_⟩
  have h : a (m - 1) ≠ 0 := fun h => hm (by simp [shift1, h, zero_pow Fintype.card_ne_zero])
  have := hB h
  omega

theorem bdd_shiftN {a : ℤ → Kb} (ha : BddAbove (Function.support a)) (i : ℕ) :
    BddAbove (Function.support (shiftN (Fq := Fq) i a)) := by
  obtain ⟨B, hB⟩ := ha
  refine ⟨B + i, fun m hm => ?_⟩
  have h : a (m - i) ≠ 0 := fun h => hm (by
    simp only [shiftN, twistPow, h]
    split_ifs
    · exact zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
    · omega)
  have := hB h
  omega

theorem bdd_mul_left {a : ℤ → Kb} (ha : BddAbove (Function.support a)) (c : Kb) :
    BddAbove (Function.support fun m => c * a m) := by
  obtain ⟨B, hB⟩ := ha
  exact ⟨B, fun m hm => hB fun h => hm (by simp [h])⟩

theorem bdd_add {a b : ℤ → Kb} (ha : BddAbove (Function.support a))
    (hb : BddAbove (Function.support b)) : BddAbove (Function.support (a + b)) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨max A B, fun k hk => ?_⟩
  by_cases h1 : a k = 0
  · have : b k ≠ 0 := by
      intro h2; apply hk; simp [h1, h2]
    exact (hB this).trans (le_max_right _ _)
  · exact (hA h1).trans (le_max_left _ _)

theorem bdd_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ → Kb)
    (hf : ∀ i ∈ s, BddAbove (Function.support (f i))) :
    BddAbove (Function.support (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact bdd_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

section Series

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (κ : Type*) [Field κ] [Algebra Kb κ]

theorem q_pos_rat : (0 : ℚ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos

theorem toDual_zpow_injective {k m : ℤ}
    (h : OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k) =
      OrderDual.toDual ((Fintype.card Fq : ℚ) ^ m)) : k = m :=
  zpow_right_injective₀ (q_pos_rat (Fq := Fq)) (ThetaFacts.one_lt_q (Fq := Fq)).ne'
    (congrArg OrderDual.ofDual h)

/-- The coefficients of `∑ a_k Y^{q^k}` are `a_k` at `q^k` and `0` elsewhere. -/
theorem twSeriesHahn_ext {a b : ℤ → Kb} (ha : BddAbove (Function.support a))
    (hb : BddAbove (Function.support b)) (x : HahnSeries ℚᵒᵈ κ)
    (hx : ∀ k : ℤ, x.coeff (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) = algebraMap Kb κ (b k))
    (hx' : ∀ e : ℚᵒᵈ, (∀ k : ℤ, e ≠ OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) →
      x.coeff e = 0) : x = twSeriesHahn Fq κ b := by
  ext e
  by_cases he : ∃ k : ℤ, e = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)
  · obtain ⟨k, rfl⟩ := he
    rw [hx, ThetaFacts.twSeriesHahn_coeff_pow κ b hb]
  · push_neg at he
    rw [hx' e he, ThetaFacts.twSeriesHahn_coeff_of_not κ b e he]

theorem twSeriesHahn_add {a b : ℤ → Kb} (ha : BddAbove (Function.support a))
    (hb : BddAbove (Function.support b)) :
    twSeriesHahn Fq κ (a + b) = twSeriesHahn Fq κ a + twSeriesHahn Fq κ b := by
  refine (twSeriesHahn_ext κ ha (bdd_add ha hb) _ (fun k => ?_) (fun e he => ?_)).symm
  · rw [HahnSeries.coeff_add, ThetaFacts.twSeriesHahn_coeff_pow κ a ha,
      ThetaFacts.twSeriesHahn_coeff_pow κ b hb, Pi.add_apply, map_add]
  · rw [HahnSeries.coeff_add, ThetaFacts.twSeriesHahn_coeff_of_not κ a e he,
      ThetaFacts.twSeriesHahn_coeff_of_not κ b e he, add_zero]

theorem twSeriesHahn_zero : twSeriesHahn Fq κ (0 : ℤ → Kb) = 0 := by
  ext e
  by_cases he : ∃ k : ℤ, e = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)
  · obtain ⟨k, rfl⟩ := he
    rw [ThetaFacts.twSeriesHahn_coeff_pow κ _ (by simp)]
    simp
  · push_neg at he
    rw [ThetaFacts.twSeriesHahn_coeff_of_not κ _ e he, HahnSeries.coeff_zero]

theorem twSeriesHahn_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ → Kb)
    (hf : ∀ i ∈ s, BddAbove (Function.support (f i))) :
    twSeriesHahn Fq κ (∑ i ∈ s, f i) = ∑ i ∈ s, twSeriesHahn Fq κ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using twSeriesHahn_zero (Fq := Fq) κ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      twSeriesHahn_add κ (hf i (Finset.mem_insert_self i s))
        (bdd_sum s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem algebraMap_mul_twSeriesHahn {a : ℤ → Kb} (ha : BddAbove (Function.support a)) (c : Kb) :
    algebraMap Kb (HahnSeries ℚᵒᵈ κ) c * twSeriesHahn Fq κ a =
      twSeriesHahn Fq κ (fun m => c * a m) := by
  refine twSeriesHahn_ext κ ha (bdd_mul_left ha c) _ (fun k => ?_) (fun e he => ?_)
  · rw [HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      ThetaFacts.twSeriesHahn_coeff_pow κ a ha, smul_eq_mul, map_mul]
  · rw [HahnSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      ThetaFacts.twSeriesHahn_coeff_of_not κ a e he, smul_zero]

/-- **Frobenius**: `(∑ a_k Y^{q^k})^q = ∑ a_{k-1}^q Y^{q^k}`. -/
theorem twSeriesHahn_pow_q (a : ℤ → Kb) (ha : BddAbove (Function.support a)) :
    twSeriesHahn Fq κ a ^ Fintype.card Fq = twSeriesHahn Fq κ (shift1 (Fq := Fq) a) := by
  classical
  have hq1 : (1 : ℚ) < Fintype.card Fq := ThetaFacts.one_lt_q (Fq := Fq)
  have hq0 : (0 : ℚ) < Fintype.card Fq := q_pos_rat (Fq := Fq)
  obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (ringChar Fq).Prime := ⟨hp⟩
  haveI : CharP κ (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb κ
  haveI : CharP (HahnSeries ℚᵒᵈ κ) (ringChar Fq) :=
    charP_of_injective_algebraMap (R := κ) (A := HahnSeries ℚᵒᵈ κ)
      (fun x y h => HahnSeries.C_injective (by simpa [HahnSeries.algebraMap_apply] using h)) _
  set x := twSeriesHahn Fq κ a with hxdef
  obtain ⟨k0, hk0⟩ := ha
  have hak : ∀ k, k0 < k → a k = 0 := fun k hk => by
    by_contra h
    exact absurd (hk0 h) (not_le.mpr hk)
  have hxsupp : ∀ g ∈ x.support, ∃ k : ℤ, g = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k) ∧
      k ≤ k0 := by
    intro g hg
    obtain ⟨k, rfl, hk⟩ := ThetaFacts.twSeriesHahn_support κ a g hg
    exact ⟨k, rfl, hk0 hk⟩
  have hqq : Fintype.card Fq = (Fintype.card Fq - 1) + 1 := by
    have := Fintype.card_pos (α := Fq); omega
  ext e
  set t := OrderDual.ofDual e with ht_def
  by_cases ht : t ≤ 0
  · have hR : (twSeriesHahn Fq κ (shift1 (Fq := Fq) a)).coeff e = 0 := by
      apply ThetaFacts.twSeriesHahn_coeff_of_not
      intro k hk
      have h1 : t = (Fintype.card Fq : ℚ) ^ k := by rw [ht_def, hk]; rfl
      have := zpow_pos hq0 k
      linarith
    rw [hR]
    by_contra hne
    have hmem : e ∈ (x ^ Fintype.card Fq).support := (HahnSeries.mem_support _ _).2 hne
    have hB : ∀ g ∈ x.support, 0 < OrderDual.ofDual g ∧
        OrderDual.ofDual g ≤ (Fintype.card Fq : ℚ) ^ k0 := by
      intro g hg
      obtain ⟨k, rfl, hk⟩ := hxsupp g hg
      exact ⟨zpow_pos hq0 k, zpow_le_zpow_right₀ hq1.le hk⟩
    rw [hqq] at hmem
    have := supp_pow_bound x _ hB _ e hmem
    linarith [this.1]
  · push_neg at ht
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt ((Fintype.card Fq : ℚ) / t) hq1
    set L : ℤ := -(n0 : ℤ) with hLdef
    have hL : (Fintype.card Fq : ℚ) ^ L * Fintype.card Fq < t := by
      rw [hLdef, zpow_neg, zpow_natCast]
      rw [div_lt_iff₀ ht] at hn0
      have hpos : (0 : ℚ) < (Fintype.card Fq : ℚ) ^ n0 := pow_pos hq0 _
      rw [inv_mul_lt_iff₀ hpos]
      linarith
    have hL' : (Fintype.card Fq : ℚ) ^ L < t := by
      have : (Fintype.card Fq : ℚ) ^ L ≤ (Fintype.card Fq : ℚ) ^ L * Fintype.card Fq :=
        le_mul_of_one_le_right (zpow_pos hq0 L).le hq1.le
      linarith
    set y : HahnSeries ℚᵒᵈ κ := ∑ k ∈ Finset.Icc L k0,
      HahnSeries.single (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) (algebraMap Kb κ (a k))
      with hydef
    have hycoeff : ∀ k : ℤ, y.coeff (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) =
        if k ∈ Finset.Icc L k0 then algebraMap Kb κ (a k) else 0 := by
      intro k
      rw [hydef, HahnSeries.coeff_sum]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · exact HahnSeries.coeff_single_same _ _
        · intro j _ hjk
          exact HahnSeries.coeff_single_of_ne fun h => hjk (toDual_zpow_injective h).symm
        · intro h; exact absurd hk h
      · refine Finset.sum_eq_zero fun j hj => HahnSeries.coeff_single_of_ne fun h => ?_
        rw [toDual_zpow_injective h] at hk
        exact hk hj
    have hycoeff' : ∀ g : ℚᵒᵈ, (∀ k : ℤ, g ≠ OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)) →
        y.coeff g = 0 := by
      intro g hg
      rw [hydef, HahnSeries.coeff_sum]
      exact Finset.sum_eq_zero fun j _ => HahnSeries.coeff_single_of_ne (hg j)
    set z := x - y with hzdef
    have hz : ∀ g ∈ z.support, 0 < OrderDual.ofDual g ∧
        OrderDual.ofDual g ≤ (Fintype.card Fq : ℚ) ^ (L - 1) := by
      intro g hg
      have hg' := (HahnSeries.mem_support _ _).1 hg
      by_cases hk : ∃ k : ℤ, g = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)
      · obtain ⟨k, rfl⟩ := hk
        refine ⟨zpow_pos hq0 k, ?_⟩
        by_contra hlt
        have hkL : L ≤ k := by
          by_contra h
          exact hlt (zpow_le_zpow_right₀ hq1.le (by omega))
        apply hg'
        rw [hzdef, HahnSeries.coeff_sub, hxdef, ThetaFacts.twSeriesHahn_coeff_pow κ a ⟨k0, hk0⟩,
          hycoeff]
        split_ifs with hmem
        · exact sub_self _
        · have : k0 < k := by
            by_contra h
            exact hmem (Finset.mem_Icc.mpr ⟨hkL, by omega⟩)
          rw [hak k this, map_zero, sub_zero]
      · push_neg at hk
        exfalso
        apply hg'
        rw [hzdef, HahnSeries.coeff_sub, hxdef, ThetaFacts.twSeriesHahn_coeff_of_not κ a g hk,
          hycoeff' g hk, sub_zero]
    have hxyz : x = y + z := by rw [hzdef]; abel
    have hpow : x ^ Fintype.card Fq = y ^ Fintype.card Fq + z ^ Fintype.card Fq := by
      rw [hxyz, hcard, add_pow_char_pow]
    have hzq : (z ^ Fintype.card Fq).coeff e = 0 := by
      by_contra hne
      have hmem : e ∈ (z ^ Fintype.card Fq).support := (HahnSeries.mem_support _ _).2 hne
      rw [hqq] at hmem
      have h := (supp_pow_bound z _ hz _ e hmem).2
      have h2 : (((Fintype.card Fq - 1 : ℕ) : ℚ) + 1) = Fintype.card Fq := by
        rw [Nat.cast_sub Fintype.card_pos]; push_cast; ring
      rw [h2] at h
      have h3 : (Fintype.card Fq : ℚ) * (Fintype.card Fq : ℚ) ^ (L - 1) =
          (Fintype.card Fq : ℚ) ^ L := by
        rw [zpow_sub_one₀ hq0.ne']; field_simp
      rw [h3] at h
      linarith
    have hyq : y ^ Fintype.card Fq = ∑ k ∈ Finset.Icc L k0,
        HahnSeries.single (OrderDual.toDual ((Fintype.card Fq : ℚ) ^ (k + 1)))
          (algebraMap Kb κ (a k) ^ Fintype.card Fq) := by
      haveI : ExpChar (HahnSeries ℚᵒᵈ κ) (ringChar Fq) := ExpChar.prime hp
      rw [hydef, hcard, sum_pow_char_pow, ← hcard]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [HahnSeries.single_pow]
      have hsm : (Fintype.card Fq) • OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k) =
          OrderDual.toDual ((Fintype.card Fq : ℚ) ^ (k + 1)) := by
        change OrderDual.toDual ((Fintype.card Fq : ℕ) • (Fintype.card Fq : ℚ) ^ k) = _
        rw [nsmul_eq_mul, zpow_add_one₀ hq0.ne', mul_comm]
      rw [hsm]
    rw [hpow, HahnSeries.coeff_add, hzq, add_zero, hyq, HahnSeries.coeff_sum]
    by_cases he : ∃ m : ℤ, e = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ m)
    · obtain ⟨m, hm⟩ := he
      rw [hm, ThetaFacts.twSeriesHahn_coeff_pow κ _ (bdd_shift1 ⟨k0, hk0⟩)]
      have htm : t = (Fintype.card Fq : ℚ) ^ m := by rw [ht_def, hm]; rfl
      have hmL : L < m - 1 := by
        have h1 : (Fintype.card Fq : ℚ) ^ (L + 1) < (Fintype.card Fq : ℚ) ^ m := by
          rw [zpow_add_one₀ hq0.ne', ← htm]; exact hL
        have := (zpow_lt_zpow_iff_right₀ hq1).mp h1
        omega
      rw [Finset.sum_eq_single (m - 1)]
      · rw [show m - 1 + 1 = m by ring, HahnSeries.coeff_single_same, shift1, map_pow]
      · intro j _ hj
        exact HahnSeries.coeff_single_of_ne fun h => hj (by
          have := toDual_zpow_injective h; omega)
      · intro hnot
        have : k0 < m - 1 := by
          by_contra h
          exact hnot (Finset.mem_Icc.mpr ⟨hmL.le, by omega⟩)
        rw [show m - 1 + 1 = m by ring, HahnSeries.coeff_single_same, hak _ this, map_zero,
          zero_pow Fintype.card_ne_zero]
    · push_neg at he
      rw [ThetaFacts.twSeriesHahn_coeff_of_not κ _ e he]
      exact Finset.sum_eq_zero fun k _ => HahnSeries.coeff_single_of_ne (he (k + 1))

theorem twSeriesHahn_pow_qpow (a : ℤ → Kb) (ha : BddAbove (Function.support a)) (i : ℕ) :
    twSeriesHahn Fq κ a ^ (Fintype.card Fq ^ i) = twSeriesHahn Fq κ (shiftN (Fq := Fq) i a) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_one]
    congr 1
    funext m
    simp [shiftN, twistPow]
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, twSeriesHahn_pow_q κ _ (bdd_shiftN ha i)]
    congr 1
    funext m
    simp only [shift1, shiftN, twistPow]
    have h1 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    have h2 : (0 : ℤ) ≤ ((i + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [if_pos h1, if_pos h2, Int.toNat_natCast, Int.toNat_natCast, ← pow_mul, ← pow_succ]
    congr 2
    push_cast
    ring

/-- **`b(P(Y)) = (bP)(Y)`** for an additive polynomial `b` and a twisted series `P`. -/
theorem evalAdd_twSeriesHahn (b : ℕ → Kb) (B : ℕ) (hB : ∀ i, B < i → b i = 0) (a : ℤ → Kb)
    (ha : BddAbove (Function.support a)) :
    evalAdd (Fintype.card Fq) b (twSeriesHahn Fq κ a) =
      twSeriesHahn Fq κ (twMul Fq (twOfAdd b) a) := by
  classical
  rw [DenisAxSchanuel.evalAdd_eq_sum (Fq := Fq) hB]
  have hterm : ∀ i ∈ Finset.range (B + 1),
      algebraMap Kb (HahnSeries ℚᵒᵈ κ) (b i) * twSeriesHahn Fq κ a ^ (Fintype.card Fq ^ i) =
        twSeriesHahn Fq κ (fun m => b i * shiftN (Fq := Fq) i a m) := by
    intro i _
    rw [twSeriesHahn_pow_qpow κ a ha i, algebraMap_mul_twSeriesHahn κ (bdd_shiftN ha i)]
  rw [Finset.sum_congr rfl hterm, ← twSeriesHahn_sum κ _ _
    (fun i _ => bdd_mul_left (bdd_shiftN ha i) _)]
  congr 1
  funext m
  rw [Finset.sum_apply]
  unfold twMul
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (B + 1)).map Nat.castEmbedding)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.castEmbedding_apply, shiftN, twOfAdd, Int.natCast_nonneg, if_true,
      Int.toNat_natCast]
  · intro k hk
    simp only [Function.mem_support] at hk
    have hk1 : twOfAdd b k ≠ 0 := fun h => hk (by rw [h, zero_mul])
    unfold twOfAdd at hk1
    split_ifs at hk1 with hk0
    · simp only [Finset.coe_map, Nat.castEmbedding_apply, Finset.coe_range, Set.mem_image,
        Set.mem_Iio]
      refine ⟨k.toNat, ?_, Int.toNat_of_nonneg hk0⟩
      by_contra h
      exact hk1 (hB _ (by omega))
    · exact absurd rfl hk1

end Series

end

end ZilberPinkLowDim.Sec5.HahnFrob
