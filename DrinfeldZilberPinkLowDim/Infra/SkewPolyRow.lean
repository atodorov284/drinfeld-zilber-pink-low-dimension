module

public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Skew polynomials inside `SkewLaurent`: degrees, division, action (for `lem:row`)

Infrastructure for the proof of `lem:row` of *The Zilber-Pink Conjecture for Drinfeld Modules in
Low Dimension* (`sec:ML`), in `Proofs/Sec9Row.lean`. For a field `K` with an automorphism `s`, the
polynomials `K{τ} ⊆ K((τ^{-1}))_s` (`SkewLaurent.IsPoly`):

* `PolyB f B` (support in `[0, B]`), `SB f n` (support in `[0, n)`), product bounds, top and bottom
  coefficients of products (`coeff_mul_top`, `coeff_mul_bot`), no zero divisors;
* right division `A = C B + J` with `deg J < deg B` inside a subfield stable under `s`
  (`exists_div`, the manuscript's "right division");
* the action `act f y = ∑_k f_k s^k(y)` and `act (f g) = act f ∘ act g`;
* for `s` the `p`-Frobenius of a perfect field: the polynomial `∑ f_k X^{p^k}` (`toPoly`), so
  that an additive polynomial vanishing on an infinite field is zero (`eq_zero_of_act_eq_zero`),
  a separable one of degree `d` has `p^d` roots (`exists_roots_finset`), and one of degree `< d`
  vanishing at those roots is zero (`eq_zero_of_act_vanish_roots`).

Author: `opus-zpl-s9j` (2026-12-26).
-/

namespace ZilberPinkLowDim.SkewPolyRow

noncomputable section

open Finset SkewLaurent

section Generic

variable {K : Type*} [Field K] {s : RingAut K}

/-- `f` is supported in `[0, B]`. -/
def PolyB (f : SkewLaurent s) (B : ℕ) : Prop :=
  ∀ k : ℤ, (k < 0 ∨ (B : ℤ) < k) → f.coeff k = 0

/-- `f` is supported in `[0, n)`. -/
def SB (f : SkewLaurent s) (n : ℕ) : Prop :=
  ∀ k : ℤ, (k < 0 ∨ (n : ℤ) ≤ k) → f.coeff k = 0

theorem PolyB.isPoly {f : SkewLaurent s} {B : ℕ} (h : PolyB f B) : f.IsPoly :=
  fun k hk => h k (Or.inl hk)

theorem PolyB.mono {f : SkewLaurent s} {B B' : ℕ} (h : PolyB f B) (hB : B ≤ B') : PolyB f B' :=
  fun k hk => h k (by omega)

theorem SB.polyB {f : SkewLaurent s} {n : ℕ} (h : SB f (n + 1)) : PolyB f n :=
  fun k hk => h k (by omega)

theorem PolyB.sB {f : SkewLaurent s} {n : ℕ} (h : PolyB f n) : SB f (n + 1) :=
  fun k hk => h k (by omega)

theorem exists_polyB {f : SkewLaurent s} (hf : f.IsPoly) : ∃ B, PolyB f B := by
  obtain ⟨B, hB0, hB⟩ := f.bdd_nonneg
  exact ⟨B.toNat, fun k hk => hk.elim (hf k) (fun h => hB k (by omega))⟩

theorem polyB_zero (B : ℕ) : PolyB (0 : SkewLaurent s) B := fun _ _ => rfl

theorem polyB_add {f g : SkewLaurent s} {B : ℕ} (hf : PolyB f B) (hg : PolyB g B) :
    PolyB (f + g) B := fun k hk => by
  rw [coeff_add, Pi.add_apply, hf k hk, hg k hk, add_zero]

theorem polyB_sub {f g : SkewLaurent s} {B : ℕ} (hf : PolyB f B) (hg : PolyB g B) :
    PolyB (f - g) B := fun k hk => by
  rw [coeff_sub, Pi.sub_apply, hf k hk, hg k hk, sub_zero]

theorem polyB_single (n : ℕ) (a : K) : PolyB (single (s := s) (n : ℤ) a) n := fun k hk => by
  rw [coeff_single, if_neg (by omega)]

theorem polyB_one : PolyB (1 : SkewLaurent s) 0 := fun k hk => by
  rw [coeff_one]; simp only; rw [if_neg (by omega)]

theorem isPoly_add {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly) : (f + g).IsPoly :=
  fun k hk => by rw [coeff_add, Pi.add_apply, hf k hk, hg k hk, add_zero]

theorem isPoly_sub {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly) : (f - g).IsPoly :=
  fun k hk => by rw [coeff_sub, Pi.sub_apply, hf k hk, hg k hk, sub_zero]

/-- The coefficient of a product of polynomials as a sum over `[0, L]`, `L ≥ deg f`. -/
theorem coeff_mul_box {f g : SkewLaurent s} {Bf Bg : ℕ} (hf : PolyB f Bf) (hg : PolyB g Bg)
    (m : ℤ) {L : ℤ} (hL : (Bf : ℤ) ≤ L) :
    (f * g).coeff m = ∑ k ∈ Icc (0 : ℤ) L, f.coeff k * (s ^ k) (g.coeff (m - k)) := by
  rw [coeff_mul_eq_sum f g (fun k hk => hf k (Or.inr hk)) (fun k hk => hg k (Or.inr hk)) m
    (a := min 0 (m - Bg)) (b := L) (min_le_right _ _) hL]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    constructor <;> omega
  · intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    have : k < 0 := by omega
    rw [hf k (Or.inl this), zero_mul]

theorem polyB_mul {f g : SkewLaurent s} {Bf Bg : ℕ} (hf : PolyB f Bf) (hg : PolyB g Bg) :
    PolyB (f * g) (Bf + Bg) := fun m hm => by
  rw [coeff_mul_box hf hg m le_rfl]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  rw [hg (m - k) (by omega), map_zero, mul_zero]

theorem isPoly_mul {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly) : (f * g).IsPoly := by
  obtain ⟨Bf, hBf⟩ := exists_polyB hf
  obtain ⟨Bg, hBg⟩ := exists_polyB hg
  exact (polyB_mul hBf hBg).isPoly

theorem polyB_pow {f : SkewLaurent s} {B : ℕ} (hf : PolyB f B) (m : ℕ) : PolyB (f ^ m) (B * m) := by
  induction m with
  | zero => rw [pow_zero]; exact polyB_one.mono (by omega)
  | succ m ih => rw [pow_succ]; exact (polyB_mul ih hf).mono (by rw [Nat.mul_succ])

theorem isPoly_pow {f : SkewLaurent s} (hf : f.IsPoly) (m : ℕ) : (f ^ m).IsPoly := by
  obtain ⟨B, hB⟩ := exists_polyB hf
  exact (polyB_pow hB m).isPoly

/-- The top coefficient of a product. -/
theorem coeff_mul_top {f g : SkewLaurent s} {df dg : ℕ} (hf : PolyB f df) (hg : PolyB g dg) :
    (f * g).coeff ((df + dg : ℕ) : ℤ) = f.coeff df * (s ^ (df : ℤ)) (g.coeff dg) := by
  rw [coeff_mul_box hf hg _ le_rfl, Finset.sum_eq_single (df : ℤ)]
  · congr 3; push_cast; ring
  · intro k hk hne
    simp only [Finset.mem_Icc] at hk
    rw [hg _ (Or.inr (by push_cast; omega)), map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩) h

/-- The bottom coefficient of a product. -/
theorem coeff_mul_bot {f g : SkewLaurent s} {Bf Bg : ℕ} (hf : PolyB f Bf) (hg : PolyB g Bg)
    {v u : ℕ} (hfv : ∀ k : ℤ, k < v → f.coeff k = 0) (hgu : ∀ k : ℤ, k < u → g.coeff k = 0) :
    (f * g).coeff ((v + u : ℕ) : ℤ) = f.coeff v * (s ^ (v : ℤ)) (g.coeff u) := by
  rw [coeff_mul_box hf hg _ (le_max_left (Bf : ℤ) v), Finset.sum_eq_single (v : ℤ)]
  · congr 3; push_cast; ring
  · intro k hk hne
    simp only [Finset.mem_Icc] at hk
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hfv k h, zero_mul]
    · rw [hgu _ (by push_cast; omega), map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_Icc.2 ⟨by omega, le_max_right _ _⟩) h

theorem coeff_mul_lt_bot {f g : SkewLaurent s} {Bf Bg : ℕ} (hf : PolyB f Bf) (hg : PolyB g Bg)
    {v u : ℕ} (hfv : ∀ k : ℤ, k < v → f.coeff k = 0) (hgu : ∀ k : ℤ, k < u → g.coeff k = 0)
    (m : ℤ) (hm : m < ((v + u : ℕ) : ℤ)) : (f * g).coeff m = 0 := by
  rw [coeff_mul_box hf hg m le_rfl]
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases h : k < v
  · rw [hfv k h, zero_mul]
  · rw [hgu _ (by push_cast at hm; omega), map_zero, mul_zero]

/-- A nonzero polynomial has a top coefficient. -/
theorem exists_top {f : SkewLaurent s} (hf : f.IsPoly) (h0 : f ≠ 0) :
    ∃ d : ℕ, PolyB f d ∧ f.coeff d ≠ 0 := by
  classical
  have hex : ∃ B, PolyB f B := exists_polyB hf
  refine ⟨Nat.find hex, Nat.find_spec hex, fun hc => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · apply h0
    ext k
    by_cases hk : k = 0
    · subst hk; have := hc; rw [h] at this; simpa using this
    · exact Nat.find_spec hex k (by rw [h]; omega)
  · refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) fun k hk => ?_
    rcases hk with hk | hk
    · exact hf k hk
    · by_cases hke : k = (Nat.find hex : ℤ)
      · rw [hke]; exact hc
      · exact Nat.find_spec hex k (Or.inr (by omega))

/-- A nonzero polynomial has a bottom coefficient. -/
theorem exists_bot {f : SkewLaurent s} (hf : f.IsPoly) (h0 : f ≠ 0) :
    ∃ v : ℕ, f.coeff v ≠ 0 ∧ ∀ k : ℤ, k < v → f.coeff k = 0 := by
  classical
  have hex : ∃ v : ℕ, f.coeff v ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h0
    ext k
    by_cases hk : k < 0
    · exact hf k hk
    · have := hc k.toNat; rwa [Int.toNat_of_nonneg (by omega)] at this
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => ?_⟩
  by_cases hk0 : k < 0
  · exact hf k hk0
  · have := Nat.find_min hex (m := k.toNat) (by omega)
    push Not at this
    rwa [Int.toNat_of_nonneg (by omega)] at this

/-- No zero divisors among polynomials. -/
theorem eq_zero_of_mul_eq_zero {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly)
    (h : f * g = 0) (hg0 : g ≠ 0) : f = 0 := by
  by_contra hf0
  obtain ⟨df, hdf, hdf0⟩ := exists_top hf hf0
  obtain ⟨dg, hdg, hdg0⟩ := exists_top hg hg0
  have := coeff_mul_top hdf hdg
  rw [h, coeff_zero, Pi.zero_apply] at this
  exact mul_ne_zero hdf0 (fun h => hdg0 ((s ^ (df : ℤ)).injective (by rw [h, map_zero]))) this.symm

/-- **Right division** `A = C B + J`, `J` supported in `[0, d)`, inside a subfield stable under the
nonnegative powers of `s`. -/
theorem exists_div (F : Subfield K) (hF : ∀ (k : ℕ) (a : K), a ∈ F → (s ^ (k : ℤ)) a ∈ F)
    {B : SkewLaurent s} {d : ℕ} (hB : PolyB B d) (hBd : B.coeff d ≠ 0) (hBF : ∀ k, B.coeff k ∈ F) :
    ∀ (n : ℕ) (A : SkewLaurent s), SB A n → (∀ k, A.coeff k ∈ F) →
      ∃ Cq J : SkewLaurent s, Cq.IsPoly ∧ (∀ k, Cq.coeff k ∈ F) ∧ SB J d ∧ (∀ k, J.coeff k ∈ F) ∧
        A = Cq * B + J := by
  intro n
  induction n with
  | zero =>
    intro A hA _
    refine ⟨0, 0, fun _ _ => rfl, fun _ => F.zero_mem, fun _ _ => rfl, fun _ => F.zero_mem, ?_⟩
    ext k; rw [hA k (by omega)]; simp
  | succ n ih =>
    intro A hA hAF
    by_cases hnd : n + 1 ≤ d
    · exact ⟨0, A, fun _ _ => rfl, fun _ => F.zero_mem, fun k hk => hA k (by omega), hAF,
        by rw [zero_mul, zero_add]⟩
    · push Not at hnd
      set e : ℕ := n - d with he
      set c : K := A.coeff n / (s ^ (e : ℤ)) (B.coeff d) with hc
      have hsB : (s ^ (e : ℤ)) (B.coeff d) ≠ 0 := by
        intro h0; exact hBd ((s ^ (e : ℤ)).injective (by rw [h0, map_zero]))
      have hcF : c ∈ F := F.div_mem (hAF n) (hF e _ (hBF d))
      set A' := A - single (e : ℤ) c * B with hA'
      have hcoef : ∀ k : ℤ, A'.coeff k = A.coeff k - c * (s ^ (e : ℤ)) (B.coeff (k - e)) := by
        intro k; rw [hA', coeff_sub, Pi.sub_apply, coeff_single_mul]
      have hA'n : SB A' n := by
        intro k hk
        rw [hcoef]
        rcases hk with hk | hk
        · rw [hA k (Or.inl hk), hB (k - e) (Or.inl (by omega)), map_zero, mul_zero, sub_zero]
        · by_cases hkn : k = n
          · subst hkn
            rw [show (n : ℤ) - e = d by omega, hc, div_mul_cancel₀ _ hsB, sub_self]
          · rw [hA k (Or.inr (by omega)), hB (k - e) (Or.inr (by omega)), map_zero, mul_zero,
              sub_zero]
      have hA'F : ∀ k, A'.coeff k ∈ F := fun k => by
        rw [hcoef]; exact F.sub_mem (hAF k) (F.mul_mem hcF (by
          by_cases hk : k - e < 0
          · rw [hB _ (Or.inl hk), map_zero]; exact F.zero_mem
          · have := hF e _ (hBF (k - e)); exact this))
      obtain ⟨Cq, J, hCq, hCqF, hJ, hJF, hEq⟩ := ih A' hA'n hA'F
      refine ⟨single (e : ℤ) c + Cq, J, isPoly_add (polyB_single e c).isPoly hCq, fun k => ?_,
        hJ, hJF, ?_⟩
      · rw [coeff_add, Pi.add_apply, coeff_single]
        exact F.add_mem (by split_ifs; exacts [hcF, F.zero_mem]) (hCqF k)
      · rw [add_mul, add_assoc, ← hEq, hA']; abel

/-! ### The action `y ↦ ∑ f_k s^k(y)` -/

/-- The action of a polynomial `f = ∑ f_k τ^k` on `K`: `∑_k f_k s^k(y)`. -/
def act (f : SkewLaurent s) (y : K) : K := ∑ᶠ k : ℤ, f.coeff k * (s ^ k) y

theorem act_eq_sum {f : SkewLaurent s} {B : ℕ} (hf : PolyB f B) (y : K) {L : ℤ}
    (hL : (B : ℤ) ≤ L) : act f y = ∑ k ∈ Icc (0 : ℤ) L, f.coeff k * (s ^ k) y := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  simp only [coe_Icc, Set.mem_Icc]
  by_contra h
  exact hk (by rw [hf k (by omega), zero_mul])

theorem act_zero_right (f : SkewLaurent s) : act f 0 = 0 := by
  simp [act]

theorem act_add_right {f : SkewLaurent s} (hf : f.IsPoly) (y z : K) :
    act f (y + z) = act f y + act f z := by
  obtain ⟨B, hB⟩ := exists_polyB hf
  rw [act_eq_sum hB _ le_rfl, act_eq_sum hB _ le_rfl, act_eq_sum hB _ le_rfl, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [map_add, mul_add]

theorem act_sub_right {f : SkewLaurent s} (hf : f.IsPoly) (y z : K) :
    act f (y - z) = act f y - act f z := by
  have := act_add_right hf (y - z) z
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem act_sum_right {f : SkewLaurent s} (hf : f.IsPoly) {ι : Type*} (t : Finset ι) (y : ι → K) :
    act f (∑ i ∈ t, y i) = ∑ i ∈ t, act f (y i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [act_zero_right]
  | insert i t hi ih => rw [sum_insert hi, sum_insert hi, act_add_right hf, ih]

theorem act_add {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly) (y : K) :
    act (f + g) y = act f y + act g y := by
  obtain ⟨B, hB⟩ := exists_polyB hf
  obtain ⟨B', hB'⟩ := exists_polyB hg
  rw [act_eq_sum (polyB_add (hB.mono (le_max_left B B')) (hB'.mono (le_max_right B B'))) _ le_rfl,
    act_eq_sum (hB.mono (le_max_left B B')) _ le_rfl, act_eq_sum (hB'.mono (le_max_right B B')) _
    le_rfl, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [coeff_add, Pi.add_apply, add_mul]

theorem act_sub {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly) (y : K) :
    act (f - g) y = act f y - act g y := by
  have := act_add (isPoly_sub hf hg) hg y
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem act_single (n : ℤ) (a y : K) : act (single (s := s) n a) y = a * (s ^ n) y := by
  unfold act
  rw [finsum_eq_single _ n]
  · rw [coeff_single, if_pos rfl]
  · intro k hk; rw [coeff_single, if_neg hk, zero_mul]

theorem act_one (y : K) : act (1 : SkewLaurent s) y = y := by
  have : (1 : SkewLaurent s) = single 0 1 := by ext k; rw [coeff_one, coeff_single]
  rw [this, act_single, one_mul, zpow_zero]; rfl

/-- `act (f g) = act f ∘ act g` on polynomials. -/
theorem act_mul {f g : SkewLaurent s} (hf : f.IsPoly) (hg : g.IsPoly) (y : K) :
    act (f * g) y = act f (act g y) := by
  obtain ⟨Bf, hBf⟩ := exists_polyB hf
  obtain ⟨Bg, hBg⟩ := exists_polyB hg
  rw [act_eq_sum (polyB_mul hBf hBg) y le_rfl, act_eq_sum hBf _ le_rfl]
  simp_rw [coeff_mul_box hBf hBg _ (le_refl (Bf : ℤ)), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  rw [act_eq_sum hBg y le_rfl, map_sum, mul_sum]
  have hG : ∀ l : ℤ, l < 0 ∨ (Bg : ℤ) < l →
      f.coeff k * (s ^ k) (g.coeff l) * (s ^ (l + k)) y = 0 := fun l hl => by
    rw [hBg l hl, map_zero, mul_zero, zero_mul]
  have := sum_Icc_shift_eq (G := fun l => f.coeff k * (s ^ k) (g.coeff l) * (s ^ (l + k)) y)
    hG k 0 ((Bf + Bg : ℕ) : ℤ) 0 Bg (by omega) (by push_cast; omega) le_rfl le_rfl
  simp only [sub_add_cancel] at this
  rw [this]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul, ← mul_assoc, add_comm l k, zpow_add, RingAut.mul_apply]

theorem act_pow {f : SkewLaurent s} (hf : f.IsPoly) (m : ℕ) (y : K) :
    act (f ^ m) y = (act f)^[m] y := by
  induction m generalizing y with
  | zero => rw [pow_zero, act_one]; rfl
  | succ m ih => rw [pow_succ, act_mul (isPoly_pow hf m) hf, ih, Function.iterate_succ_apply]

end Generic

/-! ### The `p`-Frobenius: additive polynomials as ordinary polynomials -/

section Frob

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

local notation "φK" => (frobeniusEquiv K p : RingAut K)

theorem frobK_pow_nat (n : ℕ) (a : K) : (φK ^ (n : ℤ)) a = a ^ (p ^ n) := by
  rw [zpow_natCast]
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RingAut.mul_apply, frobeniusEquiv_apply, frobenius_def, ih, ← pow_mul,
      pow_succ' p n]

theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (g : ℤ → M) (B : ℕ) :
    ∑ k ∈ Icc (0 : ℤ) B, g k = ∑ k ∈ range (B + 1), g k := by
  rw [← Finset.sum_image (s := range (B + 1)) (g := fun k : ℕ => (k : ℤ))
    (fun a _ b _ h => by simp only at h; exact_mod_cast h)]
  congr 1
  ext k
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨k.toNat, by omega, by omega⟩
  · rintro ⟨n, hn, rfl⟩; omega

/-- `∑_{k ≤ B} f_k X^{p^k}`. -/
def toPoly (f : SkewLaurent φK) (B : ℕ) : Polynomial K :=
  ∑ k ∈ range (B + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ (p ^ k)

theorem eval_toPoly {f : SkewLaurent φK} {B : ℕ} (hf : PolyB f B) (y : K) :
    (toPoly p f B).eval y = act f y := by
  rw [act_eq_sum hf y le_rfl, sum_Icc_eq_sum_range, toPoly, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    frobK_pow_nat]

theorem coeff_toPoly (f : SkewLaurent φK) (B k : ℕ) (hk : k ≤ B) :
    (toPoly p f B).coeff (p ^ k) = f.coeff k := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [toPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hik
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h; exact hik (Nat.pow_right_injective hp h).symm
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem natDegree_toPoly_le (f : SkewLaurent φK) (B : ℕ) : (toPoly p f B).natDegree ≤ p ^ B := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.pow_le_pow_right hp (by simpa [Nat.lt_succ_iff] using hk)

theorem coeff_eq_zero_of_toPoly_eq_zero {f : SkewLaurent φK} {B : ℕ} (hf : PolyB f B)
    (h : toPoly p f B = 0) : f = 0 := by
  ext k
  by_cases hk : k < 0 ∨ (B : ℤ) < k
  · exact hf k hk
  · push Not at hk
    have := coeff_toPoly p f B k.toNat (by omega)
    rw [h, Polynomial.coeff_zero, Int.toNat_of_nonneg hk.1] at this
    rw [coeff_zero, Pi.zero_apply, ← this]

/-- An additive polynomial vanishing on an infinite field is zero. -/
theorem eq_zero_of_act_eq_zero [Infinite K] {f : SkewLaurent φK} (hf : f.IsPoly)
    (h : ∀ y, act f y = 0) : f = 0 := by
  obtain ⟨B, hB⟩ := exists_polyB hf
  refine coeff_eq_zero_of_toPoly_eq_zero p hB (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
  have : {x | (toPoly p f B).IsRoot x} = Set.univ := by
    ext y; simp [Polynomial.IsRoot, eval_toPoly p hB, h]
  rw [this]; exact Set.infinite_univ

/-- A polynomial supported in `[0, d)` vanishing at `p^d` points is zero. -/
theorem eq_zero_of_act_vanish_roots {J : SkewLaurent φK} {d : ℕ} (hJ : SB J d) (V : Finset K)
    (hV : V.card = p ^ d) (h : ∀ y ∈ V, act J y = 0) : J = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext k; exact hJ k (by omega)
  · have hJ' : PolyB J (d - 1) := fun k hk => hJ k (by omega)
    refine coeff_eq_zero_of_toPoly_eq_zero p hJ'
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
        (fun y hy => by rw [eval_toPoly p hJ', h y hy]) ?_)
    rw [hV]
    refine (natDegree_toPoly_le p J (d - 1)).trans_lt ?_
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)

/-- A polynomial of degree `d` with nonzero constant term (separable) has `p^d` distinct roots. -/
theorem exists_roots_finset [IsAlgClosed K] {R : SkewLaurent φK} {d : ℕ} (hR : PolyB R d)
    (hRd : R.coeff d ≠ 0) (hR0 : R.coeff 0 ≠ 0) :
    ∃ V : Finset K, V.card = p ^ d ∧ ∀ y, y ∈ V ↔ act R y = 0 := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  set P := toPoly p R d with hP
  have hdeg : P.natDegree = p ^ d := by
    refine le_antisymm (natDegree_toPoly_le p R d) ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [hP, coeff_toPoly p R d d le_rfl]; exact hRd
  have hP0 : P ≠ 0 := by
    intro h; apply hRd; have := coeff_toPoly p R d d le_rfl; rw [← hP, h] at this; simpa using this.symm
  have hder : Polynomial.derivative P = Polynomial.C (R.coeff 0) := by
    rw [hP, toPoly, Polynomial.derivative_sum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [Polynomial.derivative_C_mul_X_pow]
      have : ((p ^ k : ℕ) : K) = 0 := by
        rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hk]
      rw [this, mul_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hsep : P.Separable := by
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.of_isCoprime_of_dvd_right
      (by rw [Polynomial.C_dvd_iff_dvd_coeff]; intro i; exact ⟨(R.coeff 0)⁻¹ * (1 : Polynomial K).coeff i,
        by rw [← mul_assoc, mul_inv_cancel₀ hR0, one_mul]⟩)
  refine ⟨P.roots.toFinset, ?_, fun y => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, eval_toPoly p hR]

end Frob

end

end ZilberPinkLowDim.SkewPolyRow
