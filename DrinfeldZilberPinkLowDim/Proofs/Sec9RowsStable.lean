module

public import Mathlib
public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Hyps
public import DrinfeldZilberPinkLowDim.Infra.RowSpan
public import DrinfeldZilberPinkLowDim.Infra.SkewSubring
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The rows `Q(D_σ - 1)` span a `𝐓`-stable space (`prop:algind`, paragraphs two and three)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1,
`sec:ML`, proof of `prop:algind`. Target: `Sec9Algind.rows_stable`, proved here as
`rows_stable_proof` (sorry-free) from the abstract argument `RowSpan.good_pow`
(`Infra/RowSpan.lean`) and the following facts, each a separate lemma (all proved):

* `L0`: `𝕃 = F_0((τ_0^{-1}))` as the subring of `𝒦((τ_0^{-1}))` of series with coefficients in
  `F_0`, closed under inverses (`L0_inv`).
* `isZero_add`, `isZero_smul`: "every row of `U` kills `[x]`" (`\widehat{𝓜}` is a left
  `𝕃`-module, `ssec:ultra`). `isZero_smul` writes the partial sums of `(cR)[x]` as
  `∑_i c_i τ_0^i(V(N+i))` with `V(n)` the partial sums of `R[x]` (`trunc_smul_eq`), bounds
  `𝔥(V(n)) ≤ C` uniformly, and splits off the tail `∑_{i < -L} p^i C ≤ C p^{-L}` (`geom_Icc_le`).
* `embedL_mem_L0`: `ρ_j(σ)` and `Φ_j` have coefficients in `k̄ ⊆ F_0`.
* `rho_mul`: `ρ_λ` is a homomorphism on `W''` (Zywina Lemma 2.2(v), used for
  `Q(D_σ-1)D_η = Q(D_{ση}-1)-Q(D_η-1)`).
* `rho_nontrivial`: "each `ρ_j` is nontrivial on `W''`" (`sec:ML`, after `lem:uniformizer`, from
  `H_ZywinaOpen`).

Author: `opus-zpl-s9n` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9RowsStable

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
open Filter Topology
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

/-! ## `F_0` and `𝕃 = F_0((τ_0^{-1}))` -/

section F0

open Sec9Proofs

theorem F0_add (hU : UltraSetting U M) {a b : Kst (Kb := Kb) U} (ha : a ∈ F0 hS M U)
    (hb : b ∈ F0 hS M U) : a + b ∈ F0 hS M U := by
  have := frakH_add_le (Fq := Fq) U M hU.2.1 a b
  rw [show frakH hS M U a = 0 from ha, show frakH hS M U b = 0 from hb, add_zero] at this
  exact le_antisymm this zero_le

theorem F0_mul (hU : UltraSetting U M) {a b : Kst (Kb := Kb) U} (ha : a ∈ F0 hS M U)
    (hb : b ∈ F0 hS M U) : a * b ∈ F0 hS M U := by
  have := frakH_mul_le (Fq := Fq) U M hU.2.1 a b
  rw [show frakH hS M U a = 0 from ha, show frakH hS M U b = 0 from hb, add_zero] at this
  exact le_antisymm this zero_le

variable (Fq) in
/-- `F_0 = {𝔥 = 0}` as a subring of `𝒦`. -/
def F0Sub (hU : UltraSetting U M) : Subring (Kst (Kb := Kb) U) where
  carrier := F0 hS M U
  zero_mem' := frakH_zero (Fq := Fq) U M
  one_mem' := frakH_one (Fq := Fq) U M
  add_mem' := fun ha hb => F0_add U M hU ha hb
  mul_mem' := fun ha hb => F0_mul U M hU ha hb
  neg_mem' := fun {a} ha => by
    show frakH hS M U (-a) = 0
    rw [frakH_neg (Fq := Fq) U M]; exact ha

theorem mem_F0Sub (hU : UltraSetting U M) (c : Kst (Kb := Kb) U) :
    c ∈ F0Sub Fq U M hU ↔ c ∈ F0 hS M U := Iff.rfl

theorem F0_frob (hU : UltraSetting U M) (n : ℤ) (a : Kst (Kb := Kb) U) (ha : a ∈ F0Sub Fq U M hU) :
    (((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _)) ^ n) a ∈ F0Sub Fq U M hU := by
  show frakH hS M U _ = 0
  rw [frakH_frob (Fq := Fq) (p := p) U M hU.2.1 a n, show frakH hS M U a = 0 from ha, mul_zero]

theorem F0_inv (hU : UltraSetting U M) (a : Kst (Kb := Kb) U) (ha : a ∈ F0Sub Fq U M hU) :
    a⁻¹ ∈ F0Sub Fq U M hU := by
  show frakH hS M U a⁻¹ = 0
  rw [frakH_inv (Fq := Fq) U M]; exact ha

end F0

variable (Fq) in
/-- `𝕃 = F_0((τ_0^{-1}))`: series in `𝒦((τ_0^{-1}))` with all coefficients in `F_0`. -/
def L0 (hU : UltraSetting U M) : Subring (LL p U (Kb := Kb)) :=
  SkewLaurent.coeffSubring (F0Sub Fq U M hU) (F0_frob p U M hU)

theorem mem_L0 (hU : UltraSetting U M) (f : LL p U (Kb := Kb)) :
    f ∈ L0 Fq p U M hU ↔ ∀ k, f.coeff k ∈ F0 hS M U := Iff.rfl

theorem L0_inv (hU : UltraSetting U M) (f : LL p U (Kb := Kb)) (hf : f ∈ L0 Fq p U M hU) :
    f⁻¹ ∈ L0 Fq p U M hU := by
  exact SkewLaurent.coeffSubring_inv (F0Sub Fq (Kb := Kb) U M hU) (F0_frob (Kb := Kb) p U M hU)
    (F0_inv (Kb := Kb) U M hU) hf

theorem algebraMap_mem_F0 (hU : UltraSetting U M) (c : Kb) :
    algebraMap Kb (Kst (Kb := Kb) U) c ∈ F0 hS M U :=
  Sec9Proofs.frakH_diag (Fq := Fq) U M hU.1 hU.2.2 c

theorem skewOf_coeff_cases {K : Type*} [CommRing K] {s : RingAut K} (g : ℤ → K) (k : ℤ) :
    (skewOf (s := s) g).coeff k = g k ∨ (skewOf (s := s) g).coeff k = 0 := by
  unfold skewOf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The coefficients of `embedL f` are diagonal, hence in `F_0`. -/
theorem embedL_mem_L0 (hU : UltraSetting U M) (f : Lk (Kb := Kb) p w) :
    embedL p w (Kst (Kb := Kb) U) f ∈ L0 Fq p U M hU := by
  intro k
  rcases skewOf_coeff_cases (s := (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _))
    (fun n : ℤ => if (w : ℤ) ∣ n then algebraMap Kb (Kst (Kb := Kb) U) (f.coeff (n / w)) else 0)
    k with h | h
  · show (embedL p w (Kst (Kb := Kb) U) f).coeff k ∈ F0 hS M U
    unfold embedL
    rw [h]
    split_ifs
    · exact algebraMap_mem_F0 U M hU _
    · exact (F0Sub Fq U M hU).zero_mem
  · show (embedL p w (Kst (Kb := Kb) U) f).coeff k ∈ F0 hS M U
    unfold embedL
    rw [h]
    exact (F0Sub Fq U M hU).zero_mem

/-! ## Rows killing `[x]` -/

theorem truncApplyRow_add {g : ℕ} (R R' : Fin g → LL p U (Kb := Kb))
    (x : Fin g → Kst (Kb := Kb) U) (N : ℕ) :
    truncApplyRow (R + R') N x = truncApplyRow R N x + truncApplyRow R' N x := by
  simp [truncApplyRow, truncApply, add_mul, Finset.sum_add_distrib]

theorem isZero_add (hU : UltraSetting U M) {g : ℕ} (R R' : Fin g → LL p U (Kb := Kb))
    (x : Fin g → Kst (Kb := Kb) U) (hR : IsZeroInCompletion hS M U R x)
    (hR' : IsZeroInCompletion hS M U R' x) : IsZeroInCompletion hS M U (R + R') x := by
  unfold IsZeroInCompletion at *
  have hsum := hR.add hR'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun N => zero_le)
    (fun N => ?_)
  rw [truncApplyRow_add]
  exact Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 _ _

/-! ### `\widehat{𝓜}` is a left `𝕃`-module -/

section Smul

open Finset

local notation "s₀" => (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U))
local notation "𝔥" => frakH hS M U

theorem frakH_sum_le (hU : UltraSetting U M) {ι : Type*} (t : Finset ι)
    (f : ι → Kst (Kb := Kb) U) : 𝔥 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, 𝔥 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Sec9Proofs.frakH_zero (Fq := Fq) U M]
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 _ _).trans (add_le_add le_rfl ih)

theorem frakH_term_le (hU : UltraSetting U M) (a y : Kst (Kb := Kb) U) (ha : a ∈ F0 hS M U)
    (l : ℤ) : 𝔥 (a * (s₀ ^ l) y) ≤ (p : ℝ≥0∞) ^ l * 𝔥 y := by
  refine (Sec9Proofs.frakH_mul_le (Fq := Fq) U M hU.2.1 _ _).trans (le_of_eq ?_)
  rw [show 𝔥 a = 0 from ha, zero_add, Sec9Proofs.frakH_frob (Fq := Fq) (p := p) U M hU.2.1]

theorem p_ne_zero' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem p_ne_top' : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p

/-- `∑_{a ≤ i < L} p^i ≤ p^L`. -/
theorem geom_Icc_le (L a : ℤ) :
    ∑ i ∈ Icc a (L - 1), (p : ℝ≥0∞) ^ i ≤ (p : ℝ≥0∞) ^ L := by
  have key : ∀ (n : ℕ) (L : ℤ), ∑ i ∈ Icc (L - n) (L - 1), (p : ℝ≥0∞) ^ i ≤ (p : ℝ≥0∞) ^ L := by
    intro n
    induction n with
    | zero => intro L; simp
    | succ n ih =>
      intro L
      have hset : Icc (L - (n + 1 : ℕ)) (L - 1) = insert (L - 1) (Icc (L - 1 - n) (L - 1 - 1)) := by
        ext i; simp only [mem_Icc, mem_insert]; push_cast; omega
      have hnot : L - 1 ∉ Icc (L - 1 - n) (L - 1 - 1) := by simp
      rw [hset, sum_insert hnot]
      have h1 := ih (L - 1)
      have h2 : (p : ℝ≥0∞) ^ L = (p : ℝ≥0∞) ^ (L - 1) * p := by
        have := ENNReal.zpow_add (p_ne_zero' p) (p_ne_top' p) (L - 1) 1
        rwa [sub_add_cancel, zpow_one] at this
      have h2p : (2 : ℝ≥0∞) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      calc (p : ℝ≥0∞) ^ (L - 1) + ∑ i ∈ Icc (L - 1 - n) (L - 1 - 1), (p : ℝ≥0∞) ^ i
          ≤ (p : ℝ≥0∞) ^ (L - 1) + (p : ℝ≥0∞) ^ (L - 1) := add_le_add le_rfl h1
        _ = (p : ℝ≥0∞) ^ (L - 1) * 2 := by rw [mul_two]
        _ ≤ (p : ℝ≥0∞) ^ (L - 1) * p := mul_le_mul_right h2p _
        _ = _ := h2.symm
  by_cases ha : a ≤ L
  · have := key (L - a).toNat L
    rwa [show L - ((L - a).toNat : ℤ) = a by omega] at this
  · rw [Icc_eq_empty (by omega), sum_empty]; exact zero_le

variable {g : ℕ} (R : Fin g → LL p U (Kb := Kb)) (x : Fin g → Kst (Kb := Kb) U) (B : ℤ)

/-- `V(n) = ∑_j ∑_{-n ≤ l ≤ B} R_{j,l} τ_0^l(x_j)`. -/
def Vs (n : ℤ) : Kst (Kb := Kb) U :=
  ∑ j, ∑ l ∈ Icc (-n) B, (R j).coeff l * (s₀ ^ l) (x j)

theorem Vs_eq (hB : ∀ j l, B < l → (R j).coeff l = 0) (n : ℕ) (hn : B ≤ n) :
    Vs p U R x B n = truncApplyRow R n x := by
  unfold Vs truncApplyRow truncApply
  refine sum_congr rfl fun j _ => (sum_subset (fun l hl => ?_) fun l hl hl' => ?_)
  · simp only [mem_Icc] at hl ⊢; omega
  · simp only [mem_Icc] at hl hl'
    rw [hB j l (by omega), zero_mul]

theorem Vs_lt_top (hU : UltraSetting U M) (hRS : ∀ j, R j ∈ L0 Fq p U M hU)
    (hx : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) (n : ℤ) : 𝔥 (Vs p U R x B n) < ⊤ := by
  refine (frakH_sum_le U M hU _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => ?_)
  refine (frakH_sum_le U M hU _ _).trans_lt (ENNReal.sum_lt_top.2 fun l _ => ?_)
  refine (frakH_term_le p U M hU _ _ (hRS j l) l).trans_lt (ENNReal.mul_lt_top ?_ (hx j))
  exact ENNReal.zpow_lt_top (p_ne_zero' p) (p_ne_top' p) l

theorem shift_sum (F : ℤ → Kst (Kb := Kb) U) (hF : ∀ l, B < l → F l = 0) (N : ℕ) (i : ℤ)
    (hi : i ≤ N - B) :
    ∑ k ∈ Icc (-(N : ℤ)) N, F (k - i) = ∑ l ∈ Icc (-((N : ℤ) + i)) B, F l := by
  have h1 : ∑ k ∈ Icc (-(N : ℤ)) N, F (k - i) = ∑ l ∈ Icc (-(N : ℤ) + -i) (N + -i), F l := by
    rw [← map_add_right_Icc, sum_map]
    simp [sub_eq_add_neg]
  rw [h1]
  refine (sum_subset (fun l hl => ?_) fun l hl hl' => ?_).symm
  · simp only [mem_Icc] at hl ⊢; omega
  · simp only [mem_Icc] at hl hl'
    exact hF l (by omega)

theorem trunc_smul_eq (c : LL p U (Kb := Kb)) (A : ℤ) (hcA : ∀ i, A < i → c.coeff i = 0)
    (hB : ∀ j l, B < l → (R j).coeff l = 0) (N : ℕ) (hN : A + B ≤ N) :
    truncApplyRow (fun j => c * R j) N x =
      ∑ i ∈ Icc (-(N : ℤ) - B) A, c.coeff i * (s₀ ^ i) (Vs p U R x B (N + i)) := by
  unfold truncApplyRow truncApply Vs
  have hcoef : ∀ j, ∀ k ∈ Icc (-(N : ℤ)) N, (c * R j).coeff k =
      ∑ i ∈ Icc (-(N : ℤ) - B) A, c.coeff i * (s₀ ^ i) ((R j).coeff (k - i)) := by
    intro j k hk
    rw [mem_Icc] at hk
    exact SkewLaurent.coeff_mul_eq_sum c (R j) hcA (hB j) k (by omega) le_rfl
  have hL : ∀ j, ∑ k ∈ Icc (-(N : ℤ)) N, (c * R j).coeff k * (s₀ ^ k) (x j) =
      ∑ i ∈ Icc (-(N : ℤ) - B) A, ∑ k ∈ Icc (-(N : ℤ)) N,
        c.coeff i * (s₀ ^ i) ((R j).coeff (k - i) * (s₀ ^ (k - i)) (x j)) := by
    intro j
    rw [sum_congr rfl fun k hk => by rw [hcoef j k hk], ]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [map_mul, ← RingAut.mul_apply, ← zpow_add, add_sub_cancel, mul_assoc]
  rw [sum_congr rfl fun j _ => hL j, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, mul_sum]
  exact shift_sum U B (fun l => c.coeff i * (s₀ ^ i) ((R j).coeff l * (s₀ ^ l) (x j)))
    (fun l hl => by simp [hB j l hl]) N i (by omega)

end Smul

/-- `\widehat{𝓜}` is a left `𝕃`-module: if `R[x] = 0` then `(cR)[x] = 0` for `c ∈ 𝕃`. -/
theorem isZero_smul (hU : UltraSetting U M) {g : ℕ} (c : LL p U (Kb := Kb))
    (hc : c ∈ L0 Fq p U M hU) (R : Fin g → LL p U (Kb := Kb)) (hRS : ∀ j, R j ∈ L0 Fq p U M hU)
    (x : Fin g → Kst (Kb := Kb) U) (hx : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (hR : IsZeroInCompletion hS M U R x) :
    IsZeroInCompletion hS M U (fun j => c * R j) x := by
  classical
  obtain ⟨A, hA0, hcA⟩ := c.bdd_nonneg
  choose Bj hBj0 hBj using fun j => (R j).bdd_nonneg
  set B : ℤ := ∑ j, Bj j
  have hB : ∀ j l, B < l → (R j).coeff l = 0 := fun j l hl => hBj j l
    (lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hBj0 j) (Finset.mem_univ j)) hl)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hBj0 j
  -- A uniform bound `𝔥(V(n)) ≤ C`.
  have hR1 := ENNReal.tendsto_nhds_zero.1 hR 1 one_pos
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hR1
  set C : ℝ≥0∞ := 1 + ∑ n ∈ Finset.Icc (-B) (max (n₀ : ℤ) B), frakH hS M U (Vs p U R x B n)
  have hCtop : C < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    ENNReal.sum_lt_top.2 fun n _ => Vs_lt_top p U M R x B hU hRS hx n⟩
  have hC : ∀ n : ℤ, frakH hS M U (Vs p U R x B n) ≤ C := by
    intro n
    by_cases h1 : n < -B
    · have : Vs p U R x B n = 0 := by
        unfold Vs; simp [Finset.Icc_eq_empty (show ¬ -n ≤ B by omega)]
      rw [this, Sec9Proofs.frakH_zero (Fq := Fq) U M]; exact zero_le
    by_cases h2 : n ≤ max (n₀ : ℤ) B
    · exact (Finset.single_le_sum (f := fun n => frakH hS M U (Vs p U R x B n))
        (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨by omega, h2⟩)).trans le_add_self
    · have hn : n = (n.toNat : ℤ) := by omega
      rw [hn, Vs_eq p U R x B hB _ (by omega)]
      exact (hn₀ _ (by omega)).trans le_self_add
  -- The tail `C ∑_{i < -L} p^i ≤ C p^{-L}` is small.
  have hp1 : (p : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have htail : Tendsto (fun L : ℕ => C * (p : ℝ≥0∞) ^ (-(L : ℤ))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp1)
      (Or.inr hCtop.ne) (a := C)
    rw [mul_zero] at this
    refine this.congr fun L => ?_
    rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
  unfold IsZeroInCompletion
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 htail _ hε2)
  -- The head: finitely many shifted copies of `R[x] = 0`.
  have hhead : Tendsto (fun N : ℕ => ∑ i ∈ Finset.Icc (-(L : ℤ)) A,
      (p : ℝ≥0∞) ^ i * frakH hS M U (Vs p U R x B (N + i))) atTop (𝓝 0) := by
    have heach : ∀ i : ℤ, Tendsto (fun N : ℕ => (p : ℝ≥0∞) ^ i *
        frakH hS M U (Vs p U R x B (N + i))) atTop (𝓝 0) := by
      intro i
      rw [← mul_zero ((p : ℝ≥0∞) ^ i)]
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.zpow_lt_top (p_ne_zero' p)
        (p_ne_top' p) i).ne)
      have hshift : Tendsto (fun N : ℕ => ((N : ℤ) + i).toNat) atTop atTop := by
        refine tendsto_atTop_atTop.2 fun b => ⟨b + i.natAbs, fun N hN => ?_⟩
        omega
      refine (hR.comp hshift).congr' (Filter.eventually_atTop.2
        ⟨(B + i.natAbs).toNat, fun N hN => ?_⟩)
      simp only [Function.comp]
      rw [← Vs_eq p U R x B hB _ (by omega), show (((N : ℤ) + i).toNat : ℤ) = N + i by omega]
    simpa using tendsto_finsetSum (Finset.Icc (-(L : ℤ)) A) (fun i _ => heach i)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hhead _ hε2)
  refine Filter.eventually_atTop.2 ⟨max N₁ (A + B).toNat, fun N hN => ?_⟩
  have hNAB : A + B ≤ N := by omega
  rw [trunc_smul_eq p U R x B c A hcA hB N hNAB]
  refine (frakH_sum_le U M hU _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => frakH_term_le p U M hU _ _ (hc i) i).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => i < -(L : ℤ))]
  calc _ ≤ C * (p : ℝ≥0∞) ^ (-(L : ℤ)) + ε / 2 := by
        refine add_le_add ?_ ?_
        · calc _ ≤ ∑ i ∈ (Finset.Icc (-(N : ℤ) - B) A).filter (fun i : ℤ => i < -(L : ℤ)),
                (p : ℝ≥0∞) ^ i * C := Finset.sum_le_sum fun i _ => mul_le_mul_right (hC _) _
            _ ≤ ∑ i ∈ Finset.Icc (-(N : ℤ) - B) (-(L : ℤ) - 1), (p : ℝ≥0∞) ^ i * C := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => zero_le
                simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
            _ = C * ∑ i ∈ Finset.Icc (-(N : ℤ) - B) (-(L : ℤ) - 1), (p : ℝ≥0∞) ^ i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            _ ≤ C * (p : ℝ≥0∞) ^ (-(L : ℤ)) := mul_le_mul_right (geom_Icc_le p _ _) _
        · refine le_trans ?_ (hN₁ N (by omega))
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => zero_le
          simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hi ⊢; omega
    _ ≤ ε / 2 + ε / 2 := add_le_add (hL L le_rfl) le_rfl
    _ = ε := ENNReal.add_halves ε

theorem isZero_zero {g : ℕ} (x : Fin g → Kst (Kb := Kb) U) :
    IsZeroInCompletion hS M U (0 : Fin g → LL p U (Kb := Kb)) x := by
  unfold IsZeroInCompletion
  have h : ∀ N, truncApplyRow (0 : Fin g → LL p U (Kb := Kb)) N x = 0 := by
    intro N; simp [truncApplyRow, truncApply]
  simp only [h, Sec9Proofs.frakH_zero (Fq := Fq) U M]
  exact tendsto_const_nhds

/-! ## Zywina's representation on `W''` -/

theorem skewOf_coeff_of_le {K : Type*} [CommRing K] {s : RingAut K} (f : ℤ → K) (B : ℤ)
    (hf : ∀ m, B < m → f m = 0) : (skewOf (s := s) f).coeff = f := by
  have hb : BddAbove (Function.support f) :=
    ⟨B, fun k hk => by by_contra h; exact hk (hf k (lt_of_not_ge h))⟩
  unfold skewOf
  rw [dif_pos hb]
  rfl

/-- `σ ∈ Aut(k̄/K'')` commutes with the `q`-Frobenius. -/
theorem gal_comm_qFrob {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (a : Kb) :
    (σ : Kb ≃+* Kb) (qFrob p w a) = qFrob p w ((σ : Kb ≃+* Kb) a) := by
  have h := qFrob_pow_apply (Kb := Kb) p w 1
  simp only [pow_one] at h
  rw [h, h, map_pow]

/-- The coefficientwise action of `σ` on `k̄((τ^{-1}))`. -/
def galMap {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) :
    Lk (Kb := Kb) p w →+* Lk (Kb := Kb) p w :=
  SkewLaurent.mapCoeff (σ : Kb ≃+* Kb) (gal_comm_qFrob p w σ)

/-- If `c τ^r = τ^r c` with `r ≥ 1`, every coefficient of `c` is fixed by `σ` of Weil degree `0`
(the coefficients lie in `𝔽_{q^r}`). -/
theorem galMap_fix_of_comm (hq : Fintype.card Fq = p ^ w) {K'' : IntermediateField (RatFunc Fq) Kb}
    (σ : Kb ≃ₐ[K''] Kb) (hσ : IsWeilDeg Fq σ 0) (r : ℕ) (hr : 0 < r) (c : Lk (Kb := Kb) p w)
    (hc : SkewLaurent.single (r : ℤ) 1 * c = c * SkewLaurent.single (r : ℤ) 1) :
    galMap p w σ c = c := by
  ext k
  have h := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff (k + r)) hc
  simp only [SkewLaurent.coeff_single_mul, SkewLaurent.coeff_mul_single, add_sub_cancel_right,
    one_mul, map_one, mul_one] at h
  have hfix : (c.coeff k) ^ (Fintype.card Fq ^ r) = c.coeff k := by
    rw [hq, ← pow_mul, ← qFrob_pow_apply, ← zpow_natCast]; exact h
  show σ (c.coeff k) = c.coeff k
  rw [hσ _ ⟨r, hr, hfix⟩]
  simp [twistPow]

/-- **`ρ_λ` is a homomorphism on `W''`** (Zywina Lemma 2.2(v)): for `σ, η` of Weil degree `0`
fixing `K`, `ρ(ση) = ρ(σ)ρ(η)`. Proof: `c(σ) = Z^{-1}σ(Z)` commutes with `τ^r`, so its coefficients
lie in `𝔽_{q^r}` and are fixed by `η`; `ρ(σ) = Z c(σ) Z^{-1}` and `c(ση) = c(σ)σ(c(η))`. -/
theorem rho_mul (hq : Fintype.card Fq = p ^ w) (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries (G.cd.ψ lam) K Z)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (σ η : Kb ≃ₐ[K''] Kb)
    (hσ : IsWeilDeg Fq σ 0) (hη : IsWeilDeg Fq η 0) :
    rho p w Z (σ * η) 0 = rho p w Z σ 0 * rho p w Z η 0 := by
  set ψ := G.cd.ψ lam
  set Zs : Lk (Kb := Kb) p w := skewOf Z with hZs_def
  have hZs : Zs.coeff = Z := skewOf_coeff_of_le Z 0 hZ.1
  have hne : Zs ≠ 0 := fun h => hZ.2.1 (by rw [← hZs, h]; rfl)
  have fixK : ∀ τ : Kb ≃ₐ[K''] Kb, ∀ c ∈ K, τ c = c := fun τ c hc => τ.commutes ⟨c, hKK hc⟩
  -- `Φ Z = Z τ^r` in `k̄((τ^{-1}))`.
  set Φs : Lk (Kb := Kb) p w := skewOf (twOfAdd ψ.phiCoeffsG) with hΦs_def
  have hΦc : Φs.coeff = twOfAdd ψ.phiCoeffsG := skewOf_coeff_of_le _ ψ.r fun m hm => by
    unfold twOfAdd
    rw [if_pos (by omega)]
    unfold DrinfeldData.phiCoeffsG
    rw [if_neg (by omega)]
    exact ψ.κ_supp _ (Or.inr (by omega))
  set T : Lk (Kb := Kb) p w := SkewLaurent.single (ψ.r : ℤ) 1
  have hTc : T.coeff = twTauPow ψ.r := by
    funext m; simp only [T, SkewLaurent.coeff_single, twTauPow]
  have hΦ : Φs * Zs = Zs * T := by
    ext m
    rw [SkewLaurent.coeff_mul, SkewLaurent.coeff_mul, hΦc, hZs, hTc, ← twMul_eq_mulCoeff p hq,
      ← twMul_eq_mulCoeff p hq, hZ.2.2.2]
  have hΦfix : ∀ τ : Kb ≃ₐ[K''] Kb, galMap p w τ Φs = Φs := by
    intro τ
    ext m
    show τ (Φs.coeff m) = Φs.coeff m
    rw [hΦc]
    unfold twOfAdd
    split_ifs
    · unfold DrinfeldData.phiCoeffsG
      split_ifs
      · exact τ.commutes ⟨_, K''.algebraMap_mem RatFunc.X⟩
      · exact fixK τ _ (hK.2.1 lam _)
    · exact map_zero _
  have hTfix : ∀ τ : Kb ≃ₐ[K''] Kb, galMap p w τ T = T := by
    intro τ; ext m
    show τ (T.coeff m) = T.coeff m
    simp only [T, SkewLaurent.coeff_single]; split_ifs <;> simp
  -- `c(η) = Z^{-1} η(Z)` commutes with `τ^r`.
  have hc : ∀ τ : Kb ≃ₐ[K''] Kb, T * (Zs⁻¹ * galMap p w τ Zs) = (Zs⁻¹ * galMap p w τ Zs) * T := by
    intro τ
    have h1 := congrArg (galMap p w τ) hΦ
    rw [map_mul, map_mul, hΦfix, hTfix] at h1
    have hΦ' : Φs = Zs * T * Zs⁻¹ := by rw [← hΦ, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    rw [hΦ'] at h1
    calc T * (Zs⁻¹ * galMap p w τ Zs) = Zs⁻¹ * (Zs * T * Zs⁻¹ * galMap p w τ Zs) := by
          simp only [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = Zs⁻¹ * galMap p w τ Zs * T := by rw [h1, mul_assoc]
  have hcfix := galMap_fix_of_comm p w hq σ hσ ψ.r ψ.r_pos _ (hc η)
  have hgal : ∀ τ : Kb ≃ₐ[K''] Kb,
      (skewOf (fun k => τ (Z k)) : Lk (Kb := Kb) p w) = galMap p w τ Zs := by
    intro τ
    ext k
    rw [skewOf_coeff_of_le _ 0 fun m hm => by rw [hZ.1 m hm, map_zero]]
    show τ (Z k) = τ (Zs.coeff k)
    rw [hZs]
  have hση : galMap p w (σ * η) Zs = galMap p w σ (galMap p w η Zs) := by
    ext k; rfl
  unfold rho
  simp only [SkewLaurent.single_zero_one, mul_one, Ring.inverse_eq_inv']
  rw [hgal, hgal, hgal, hση]
  have hηZ : galMap p w η Zs = Zs * (Zs⁻¹ * galMap p w η Zs) := by
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  conv_lhs => rw [hηZ, map_mul, hcfix]
  simp only [mul_assoc]
  rfl

theorem isWeilDeg_mul {K'' : IntermediateField (RatFunc Fq) Kb} (σ η : Kb ≃ₐ[K''] Kb)
    (hσ : IsWeilDeg Fq σ 0) (hη : IsWeilDeg Fq η 0) : IsWeilDeg Fq (σ * η) 0 := by
  intro x hx
  have h1 := hη x hx
  have h0 : twistPow Fq 0 x = x := by simp [twistPow]
  rw [AlgEquiv.mul_apply, h1, h0, hσ x hx, h0]

theorem twistPow_zero (a : Kb) : twistPow Fq 0 a = a := by simp [twistPow]

theorem twMul_one_left (f : ℤ → Kb) : twMul Fq (twTauPow 0) f = f := by
  funext m
  unfold twMul
  rw [finsum_eq_single _ 0]
  · simp [twTauPow, twistPow_zero]
  · intro k hk
    simp [twTauPow, hk]

theorem twMul_one_right (hq : Fintype.card Fq = p ^ w) (f : ℤ → Kb) :
    twMul Fq f (twTauPow 0) = f := by
  funext m
  unfold twMul
  rw [finsum_eq_single _ m]
  · simp only [sub_self, twTauPow, Nat.cast_zero, if_true]
    rw [← qFrob_zpow_apply p hq, map_one, mul_one]
  · intro k hk
    have : m - k ≠ 0 := by omega
    simp only [twTauPow, Nat.cast_zero, this, if_false]
    rw [← qFrob_zpow_apply p hq, map_zero, mul_zero]

theorem twMul_zero_right (f : ℤ → Kb) : twMul Fq f (fun _ => 0) = fun _ => 0 := by
  funext m
  unfold twMul
  have h0 : ∀ k : ℤ, twistPow Fq k (0 : Kb) = 0 := by
    intro k; unfold twistPow
    split_ifs
    · exact zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
    · have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ (-k).toNat) = 0 := ⟨0, zero_pow (pow_ne_zero _
        Fintype.card_ne_zero)⟩
      exact pow_eq_zero_iff (pow_ne_zero _ Fintype.card_ne_zero) |>.1 (Classical.epsilon_spec hex)
  simp [h0]

theorem skewOf_coeff_of_bdd {K : Type*} [CommRing K] {s : RingAut K} (f : ℤ → K)
    (hf : ∀ m, 0 < m → f m = 0) : (skewOf (s := s) f).coeff = f := by
  have hb : BddAbove (Function.support f) :=
    ⟨0, fun k hk => by by_contra h; exact hk (hf k (lt_of_not_ge h))⟩
  unfold skewOf
  rw [dif_pos hb]
  rfl

/-- **Each `ρ_λ` is nontrivial on `W''`** (`sec:ML`, after `lem:uniformizer`: the image of `W''` is
open in `𝒪_𝔇^×`; from `H_ZywinaOpen` with `b = 1`: `Z = Φ^m(σ(Z) - Z)`, so `σ(Z) ≠ Z`). -/
theorem rho_nontrivial (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ)
    (Z : ℤ → Kb) (hZa : IsAdmissibleSeries (G.cd.ψ lam) K Z)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') :
    ∃ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 ∧ rho p w Z σ 0 ≠ 1 := by
  obtain ⟨m, hm⟩ := hZ.1 (G.cd.ψ lam) K (G.cd.ψ_s lam) (hmax lam) hK.1 (hK.2.1 lam) (hK.2.2 lam)
    Z hZa K'' hKK hK''
  obtain ⟨σ, hσfix, hσ⟩ := hm (twTauPow 0)
    ⟨0, fun k hk => by by_contra h; exact hk (by simp [twTauPow]; omega)⟩
    (fun k hk => by simp [twTauPow]; omega)
    (fun e _ => by rw [twMul_one_left, twMul_one_right p w hq])
  refine ⟨σ, fun x hx => by rw [hσfix x hx, twistPow_zero], fun h1 => ?_⟩
  -- `ρ(σ) = 1` forces `σ(Z) = Z`, and then `Z = Φ^m (σ(Z) - Z) = 0`.
  have hZs : (skewOf Z : Lk (Kb := Kb) p w).coeff = Z := skewOf_coeff_of_bdd Z hZa.1
  have hσZs : (skewOf (fun k => σ (Z k)) : Lk (Kb := Kb) p w).coeff = fun k => σ (Z k) :=
    skewOf_coeff_of_bdd _ fun k hk => by rw [hZa.1 k hk, map_zero]
  have hne : (skewOf Z : Lk (Kb := Kb) p w) ≠ 0 := fun h => hZa.2.1 (by
    rw [← hZs, h]; rfl)
  unfold rho at h1
  rw [SkewLaurent.single_zero_one, mul_one, Ring.inverse_eq_inv', mul_inv_eq_one₀ hne] at h1
  have hfix : ∀ k, σ (Z k) = Z k := fun k => by
    have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff k) h1
    simp only [hσZs, hZs] at this
    exact this
  rw [twMul_one_left] at hσ
  have hz : (fun k => σ (Z k) - Z k) = fun _ => (0 : Kb) := funext fun k => by rw [hfix, sub_self]
  rw [hz, twMul_zero_right] at hσ
  exact hZa.2.1 (congrFun hσ 0)

/-! ## `embedL` -/

theorem embedL_coeff (hw : 0 < w) (f : Lk (Kb := Kb) p w) (n : ℤ) :
    (embedL p w (Kst (Kb := Kb) U) f).coeff n =
      if (w : ℤ) ∣ n then algebraMap Kb (Kst (Kb := Kb) U) (f.coeff (n / w)) else 0 := by
  obtain ⟨B, hB0, hB⟩ := f.bdd_nonneg
  have hbdd : BddAbove (Function.support fun n : ℤ => if (w : ℤ) ∣ n then
      algebraMap Kb (Kst (Kb := Kb) U) (f.coeff (n / w)) else 0) := by
    refine ⟨w * B, fun k hk => ?_⟩
    by_contra hlt
    apply hk
    simp only
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      have hwz : (0 : ℤ) < w := by exact_mod_cast hw
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hB m (lt_of_not_ge fun h =>
        hlt (mul_le_mul_of_nonneg_left h hwz.le)), map_zero]
    · rfl
  unfold embedL skewOf
  rw [dif_pos hbdd]
  rfl

theorem aut_cancel {R : Type*} [CommRing R] (σ : RingAut R) (m : ℕ) (y : R) :
    (σ ^ m) ((σ ^ (-(m : ℤ))) y) = y := by
  rw [← RingAut.mul_apply, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero]; rfl

theorem alg_frob_zpow (n : ℤ) (c : Kb) :
    ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ n) (algebraMap Kb (Kst (Kb := Kb) U) c) =
      algebraMap Kb (Kst (Kb := Kb) U) (((frobeniusEquiv Kb p : RingAut Kb) ^ n) c) := by
  have hnat : ∀ (m : ℕ) (c : Kb),
      ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ m) (algebraMap Kb (Kst (Kb := Kb) U) c) =
        algebraMap Kb (Kst (Kb := Kb) U) (((frobeniusEquiv Kb p : RingAut Kb) ^ m) c) := by
    intro m c
    rw [frob_pow_apply, frob_pow_apply, map_pow]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast]; exact hnat m c
  · apply ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ m).injective
    rw [aut_cancel, hnat, aut_cancel]

theorem embedL_one (hw : 0 < w) : embedL (Kb := Kb) p w (Kst (Kb := Kb) U) 1 = 1 := by
  ext n
  rw [embedL_coeff p w U hw, SkewLaurent.coeff_one, SkewLaurent.coeff_one]
  have hwz : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, if_false]
    split_ifs with hd h0
    · exfalso; obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz] at h0
      exact hn (by rw [h0, mul_zero])
    · exact map_zero _
    · rfl

theorem embedL_injective (hw : 0 < w) :
    Function.Injective (embedL (Kb := Kb) p w (Kst (Kb := Kb) U)) := by
  intro f f' h
  have hwz : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  ext m
  have := congrArg (fun F : LL p U (Kb := Kb) => F.coeff (w * m)) h
  simp only [embedL_coeff p w U hw, dvd_mul_right, if_true, Int.mul_ediv_cancel_left _ hwz] at this
  exact (algebraMap Kb (Kst (Kb := Kb) U)).injective this

theorem embedL_mul (hw : 0 < w) (f f' : Lk (Kb := Kb) p w) :
    embedL p w (Kst (Kb := Kb) U) (f * f') =
      embedL p w (Kst (Kb := Kb) U) f * embedL p w (Kst (Kb := Kb) U) f' := by
  classical
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  set E := embedL (Kb := Kb) p w (Kst (Kb := Kb) U)
  have hE : ∀ (h : Lk (Kb := Kb) p w) (B : ℤ), (∀ k, B < k → h.coeff k = 0) →
      ∀ k, (w : ℤ) * B < k → (E h).coeff k = 0 := by
    intro h B hB k hk
    simp only [E]
    rw [embedL_coeff p w U hw]
    split_ifs with hd
    · obtain ⟨i, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hB i (lt_of_not_ge fun hi =>
        absurd hk (not_lt.2 (mul_le_mul_of_nonneg_left hi hwz.le))), map_zero]
    · rfl
  obtain ⟨Bf, -, hBf⟩ := f.bdd_nonneg
  obtain ⟨Bg, -, hBg⟩ := f'.bdd_nonneg
  ext n
  simp only [E] at hE ⊢
  by_cases hd : (w : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [embedL_coeff p w U hw, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hwz.ne',
      SkewLaurent.coeff_mul_eq_sum f f' hBf hBg m (a := m - Bg) (b := max Bf (m - Bg)) le_rfl
        (le_max_left _ _), map_sum,
      SkewLaurent.coeff_mul_eq_sum _ _ (hE f Bf hBf) (hE f' Bg hBg) (w * m)
        (a := w * (m - Bg)) (b := w * max Bf (m - Bg)) (by rw [mul_sub])
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hwz.le)]
    have himg : (Finset.Icc (m - Bg) (max Bf (m - Bg))).image (fun i : ℤ => (w : ℤ) * i) ⊆
        Finset.Icc (w * (m - Bg)) (w * max Bf (m - Bg)) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.mem_Icc] at hi ⊢
      exact ⟨mul_le_mul_of_nonneg_left hi.1 hwz.le, mul_le_mul_of_nonneg_left hi.2 hwz.le⟩
    rw [← Finset.sum_subset himg, Finset.sum_image (fun i _ j _ hij =>
      mul_left_cancel₀ hwz.ne' hij)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : (w : ℤ) * m - w * i = w * (m - i) := by ring
      rw [hsub, embedL_coeff p w U hw, embedL_coeff p w U hw, if_pos (dvd_mul_right _ _),
        if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hwz.ne',
        Int.mul_ediv_cancel_left _ hwz.ne', map_mul, alg_frob_zpow]
      congr 3
      unfold qFrob
      rw [← zpow_natCast, ← zpow_mul]
    · intro k hk hkn
      have hnd : ¬ (w : ℤ) ∣ k := by
        rintro ⟨i, rfl⟩
        apply hkn
        refine Finset.mem_image.2 ⟨i, ?_, rfl⟩
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨le_of_mul_le_mul_left hk.1 hwz, le_of_mul_le_mul_left hk.2 hwz⟩
      rw [embedL_coeff p w U hw, if_neg hnd, zero_mul]
  · rw [embedL_coeff p w U hw, if_neg hd,
      SkewLaurent.coeff_mul_eq_sum _ _ (hE f Bf hBf) (hE f' Bg hBg) n
        (a := n - w * Bg) (b := w * Bf) le_rfl le_rfl]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hk : (w : ℤ) ∣ k
    · have hnk : ¬ (w : ℤ) ∣ n - k := fun h => hd (by simpa using dvd_add h hk)
      rw [embedL_coeff p w U hw (f := f') (n := n - k), if_neg hnk, map_zero, mul_zero]
    · rw [embedL_coeff p w U hw, if_neg hk, zero_mul]

/-! ## `rows_stable` -/

theorem rows_stable_proof (hInt : Sec9Algind.IntertwinerHyp Fq Kb)
    (hZ : H_Zywina Fq Kb)
    (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M) (G : ProdModule Fq Kb)
    (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (x : Fin G.n → Kst (Kb := Kb) U) (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Q : Fin G.n → LL p U (Kb := Kb)) (hQp : ∀ j, (Q j).IsPoly)
    (hQ0 : ∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) (hQ : Q ≠ 0)
    (hQσ : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x) :
    ∀ m : ℕ, IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun j => Q j * embedL p w (Kst (Kb := Kb) U) (psiSkew p w (G.cd.ψ (G.cd.cls j))
        Polynomial.X) ^ m) x := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := Fintype.one_lt_card (α := Fq); rw [hq, pow_zero] at this; exact absurd this (lt_irrefl _)
    · exact hw
  set S := L0 Fq (Kb := Kb) p U M hU
  set E := embedL (Kb := Kb) p w (Kst (Kb := Kb) U)
  refine RowSpan.good_pow (S := S) (L0_inv p U M hU)
    (fun σ : Kb ≃ₐ[K''] Kb => IsWeilDeg Fq σ 0)
    (fun j σ => E (rho p w (Zc (G.cd.cls j)) σ 0))
    (fun j => E (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X)) Q
    (fun j => (mem_L0 p U M hU _).2 (hQ0 j))
    (fun j σ _ => embedL_mem_L0 p w U M hU _)
    (fun j => embedL_mem_L0 p w U M hU _)
    ?_ ?_ ?_
    (fun R => IsZeroInCompletion hS M U R x) (isZero_zero p U M x)
    (fun u v _ _ hu hv => isZero_add p U M hU u v x hu hv)
    (fun c hc v hv hgv => isZero_smul p U M hU c hc v hv x hxh hgv)
    hQσ
  · intro σ η hσ hη
    refine ⟨σ * η, isWeilDeg_mul σ η hσ hη, fun j => ?_⟩
    simp only [E]
    rw [rho_mul p w hq G hG K hK _ _ (hZc _) K'' hKK σ η hσ hη, embedL_mul p w U hw]
  · intro j
    obtain ⟨σ, hσ, hne⟩ := rho_nontrivial p w hZ hq G hG hmax K hK (G.cd.cls j) _ (hZc _) K'' hKK
      hK''
    refine ⟨σ, hσ, fun h => hne (embedL_injective p w U hw ?_)⟩
    rw [embedL_one p w U hw]
    exact h
  · intro i j R hR hcomm
    exact ((hInt p w) hZ hq G hG hmax K hK Zc hZc K'' hKK hK'' (Kst (Kb := Kb) U) i j R hR
      hcomm).2

end

end ZilberPinkLowDim.Sec9RowsStable
