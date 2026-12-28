module

public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Int.LeastGreatest

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Ring maps between skew Laurent series rings

For `ZilberPinkLowDim.SkewLaurent s`:

* `mapC φ hφ`: a ring hom `φ : K →+* K'` intertwining the twists (`φ ∘ s = s' ∘ φ`) acts
  coefficientwise as a ring hom `K((τ^{-1}))_s → K'((τ^{-1}))_{s'}`.
* `expand w`: `∑ a_k τ^k ↦ ∑ a_k τ_0^{wk}`, a ring hom `K((τ^{-1}))_{s^w} → K((τ^{-1}))_s`.
* `coeff_mul_top`: leading coefficients multiply, and over a field the degree of a two-sided
  inverse is minus the degree (`ordGe_of_mul_eq_one`).
* Centralizers in a ring are closed under two-sided inverses (`mem_centralizer_of_inv`).

Used for `lem:intertwiner` (`Proofs/Sec9Intertwiner.lean`).
Author: `opus-zpl-s9k` (2026-12-26).
-/

namespace ZilberPinkLowDim

noncomputable section

namespace SkewLaurent

open Finset

section Map

variable {K K' : Type*} [CommRing K] [CommRing K'] {s : RingAut K} {s' : RingAut K'}

theorem map_zpow_apply (φ : K →+* K') (hφ : ∀ x, φ (s x) = s' (φ x)) (k : ℤ) (x : K) :
    φ ((s ^ k) x) = (s' ^ k) (φ x) := by
  have hnat : ∀ n : ℕ, ∀ x, φ ((s ^ n) x) = (s' ^ n) (φ x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, hφ, ih]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, hnat]
  · have h1 : (s ^ (n : ℤ)) ((s ^ (-(n : ℤ))) x) = x := by
      rw [← RingAut.mul_apply, ← zpow_add]; simp
    have h2 := hnat n ((s ^ (-(n : ℤ))) x)
    rw [← zpow_natCast, h1] at h2
    rw [h2, ← RingAut.mul_apply, ← zpow_natCast, ← zpow_add]; simp

variable (s s') in
/-- Coefficientwise map. -/
def mapC (φ : K →+* K') (hφ : ∀ x, φ (s x) = s' (φ x)) : SkewLaurent s →+* SkewLaurent s' where
  toFun f := ⟨fun k => φ (f.coeff k), by
    obtain ⟨B, hB⟩ := f.bdd
    exact ⟨B, fun k hk => by rw [hB k hk, map_zero]⟩⟩
  map_one' := by
    ext k; simp only [coeff_one]; split_ifs <;> simp
  map_mul' f g := by
    ext m
    obtain ⟨Bf, hBf⟩ := f.bdd
    obtain ⟨Bg, hBg⟩ := g.bdd
    change φ ((f * g).coeff m) = _
    rw [coeff_mul_eq_sum f g hBf hBg m (a := m - Bg) (b := Bf) le_rfl le_rfl,
      coeff_mul_eq_sum (s := s') _ _ (Bf := Bf) (Bg := Bg)
        (fun k hk => by change φ (f.coeff k) = 0; rw [hBf k hk, map_zero])
        (fun k hk => by change φ (g.coeff k) = 0; rw [hBg k hk, map_zero]) m
        (a := m - Bg) (b := Bf) le_rfl le_rfl, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_zpow_apply φ hφ]
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp

@[simp] theorem mapC_coeff (φ : K →+* K') (hφ : ∀ x, φ (s x) = s' (φ x)) (f : SkewLaurent s)
    (k : ℤ) : (mapC s s' φ hφ f).coeff k = φ (f.coeff k) := rfl

end Map

section Expand

variable {K : Type*} [CommRing K] {s : RingAut K}

theorem bdd_expand (w : ℕ) (hw : 0 < w) (f : SkewLaurent (s ^ w)) :
    ∃ B : ℤ, ∀ k, B < k → (if (w : ℤ) ∣ k then f.coeff (k / w) else 0) = 0 := by
  obtain ⟨B, hB0, hB⟩ := f.bdd_nonneg
  refine ⟨B * w, fun k hk => ?_⟩
  split_ifs with hd
  · obtain ⟨c, rfl⟩ := hd
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hw.ne')]
    apply hB
    by_contra hc
    push_neg at hc
    have : (w : ℤ) * c ≤ B * w := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    omega
  · rfl

/-- The coefficient function of `expand`, as a finsum-friendly lemma. -/
theorem finsum_expand {M : Type*} [AddCommMonoid M] (w : ℕ) (hw : 0 < w) (F : ℤ → M)
    (hF : ∀ k, ¬ (w : ℤ) ∣ k → F k = 0) :
    ∑ᶠ k : ℤ, F k = ∑ᶠ k : ℤ, F (w * k) := by
  have hinj : Function.Injective (fun k : ℤ => (w : ℤ) * k) := by
    intro a b h; exact mul_left_cancel₀ (by exact_mod_cast hw.ne') h
  rw [← finsum_mem_range hinj, finsum_mem_def, Set.indicator_eq_self.2]
  intro k hk
  by_contra hc
  exact hk (hF k fun ⟨c, hc'⟩ => hc ⟨c, hc'.symm⟩)

variable (s) in
/-- `∑ a_k τ^k ↦ ∑ a_k τ_0^{wk}` for `τ = τ_0^w`. -/
def expand (w : ℕ) (hw : 0 < w) : SkewLaurent (s ^ w) →+* SkewLaurent s where
  toFun f := ⟨fun k => if (w : ℤ) ∣ k then f.coeff (k / w) else 0, bdd_expand w hw f⟩
  map_one' := by
    ext k
    simp only [coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · split_ifs with h1 h2 <;> try rfl
      · exfalso; obtain ⟨c, rfl⟩ := h1
        rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast hw.ne')] at h2
        exact hk (by rw [h2, mul_zero])
  map_mul' f g := by
    have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
    ext m
    change (if (w : ℤ) ∣ m then (f * g).coeff (m / w) else 0) = mulCoeff s _ _ m
    rw [mulCoeff, finsum_expand w hw]
    swap
    · intro k hk; simp [hk]
    by_cases hm : (w : ℤ) ∣ m
    · obtain ⟨n, rfl⟩ := hm
      rw [if_pos ⟨n, rfl⟩, Int.mul_ediv_cancel_left _ hw', coeff_mul, mulCoeff]
      refine finsum_congr fun k => ?_
      have h1 : (w : ℤ) ∣ (w : ℤ) * k := ⟨k, rfl⟩
      have h2 : (w : ℤ) ∣ (w : ℤ) * n - w * k := ⟨n - k, by ring⟩
      simp only [h1, h2, ite_true, Int.mul_ediv_cancel_left _ hw']
      have hpow : ∀ x : K, ((s ^ w) ^ k) x = (s ^ ((w : ℤ) * k)) x := by
        intro x; rw [← zpow_natCast s w, ← zpow_mul]
      rw [show (w : ℤ) * n - w * k = w * (n - k) by ring, Int.mul_ediv_cancel_left _ hw', hpow]
    · rw [if_neg hm]
      symm
      apply finsum_eq_zero_of_forall_eq_zero
      intro k
      have : ¬ (w : ℤ) ∣ m - w * k := fun ⟨c, hc⟩ => hm ⟨c + k, by linarith⟩
      simp [this]
  map_zero' := by ext k; simp
  map_add' f g := by ext k; simp only [coeff_add, Pi.add_apply]; split_ifs <;> simp

theorem expand_coeff (w : ℕ) (hw : 0 < w) (f : SkewLaurent (s ^ w)) (k : ℤ) :
    (expand s w hw f).coeff k = if (w : ℤ) ∣ k then f.coeff (k / w) else 0 := rfl

end Expand

section Top

variable {K : Type*} [CommRing K] {s : RingAut K}

/-- Leading coefficients multiply. -/
theorem coeff_mul_top (f g : SkewLaurent s) {a b : ℤ} (hf : ∀ k, a < k → f.coeff k = 0)
    (hg : ∀ k, b < k → g.coeff k = 0) : (f * g).coeff (a + b) = f.coeff a * (s ^ a) (g.coeff b) := by
  rw [coeff_mul_eq_sum f g hf hg (a + b) (a := a) (b := a) (by omega) le_rfl, Finset.Icc_self,
    Finset.sum_singleton, add_sub_cancel_left]

end Top

section TopField

variable {K : Type*} [Field K] {s : RingAut K}

theorem exists_top' {f : SkewLaurent s} (hf : f ≠ 0) :
    ∃ a : ℤ, f.coeff a ≠ 0 ∧ ∀ k, a < k → f.coeff k = 0 := by
  obtain ⟨B, hB⟩ := f.bdd
  have hinh : ∃ z : ℤ, f.coeff z ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf (SkewLaurent.ext (funext hc))
  obtain ⟨a, ha, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => f.coeff z ≠ 0)
    ⟨B, fun z hz => by by_contra hlt; exact hz (hB z (by omega))⟩ hinh
  exact ⟨a, ha, fun k hk => by by_contra hne; exact absurd (hmax k hne) (by omega)⟩

/-- If `f` has degree exactly `a` and `f g = 1`, then `g` has degree `≤ -a`. -/
theorem ordGe_of_mul_eq_one {f g : SkewLaurent s} {a : ℤ} (ha : f.coeff a ≠ 0)
    (hf : ∀ k, a < k → f.coeff k = 0) (hfg : f * g = 1) : OrdGe a g := by
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [mul_zero] at hfg
    have := congrArg (fun h : SkewLaurent s => h.coeff 0) hfg
    simp [coeff_one] at this
  obtain ⟨b, hb, hbt⟩ := exists_top' hg0
  have htop := coeff_mul_top f g hf hbt
  rw [hfg] at htop
  have hne : f.coeff a * (s ^ a) (g.coeff b) ≠ 0 :=
    mul_ne_zero ha (fun h => hb ((s ^ a).injective (by rw [h, map_zero])))
  rw [← htop, coeff_one] at hne
  have hab : a + b = 0 := by by_contra h; exact hne (if_neg h)
  intro k hk
  exact hbt k (by omega)

end TopField

end SkewLaurent

/-- Centralizers are closed under two-sided inverses. -/
theorem mem_centralizer_of_inv {R : Type*} [Ring R] {S : Set R} {x y : R}
    (hx : x ∈ Subring.centralizer S) (hxy : x * y = 1) (hyx : y * x = 1) :
    y ∈ Subring.centralizer S := by
  rw [Subring.mem_centralizer_iff] at hx ⊢
  intro g hg
  calc g * y = y * x * g * y := by rw [hyx, one_mul]
    _ = y * (g * x) * y := by rw [hx g hg]; simp only [mul_assoc]
    _ = y * g := by rw [mul_assoc, mul_assoc, hxy, mul_one]

end

end ZilberPinkLowDim
