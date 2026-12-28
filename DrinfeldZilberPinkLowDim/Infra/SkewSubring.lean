module

public import DrinfeldZilberPinkLowDim.Infra.SkewDivision

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Series with coefficients in a twist-stable subring

For a field `K` with an automorphism `s` and a subring `T ⊆ K` stable under all `s^n`, `n ∈ ℤ`,
the series of `K((τ^{-1}))_s` with all coefficients in `T` form a subring (`coeffSubring`). If `T`
is a subfield it is closed under inverses (`coeffSubring_inv`), so `T((τ^{-1}))` is a division
subring of `K((τ^{-1}))`. Used for `𝕃 = F_0((τ_0^{-1})) ⊆ 𝒦((τ_0^{-1}))` (*The Zilber-Pink
Conjecture for Drinfeld Modules in Low Dimension*, `ssec:ultra`, proof of `prop:algind`).

Author: `opus-zpl-s9n` (2026-12-26).
-/

namespace ZilberPinkLowDim

noncomputable section

namespace SkewLaurent

open Finset

variable {K : Type*} [Field K] {s : RingAut K} (T : Subring K)
  (hT : ∀ (n : ℤ) (x : K), x ∈ T → (s ^ n) x ∈ T)

include hT in
theorem coeff_mul_mem {f g : SkewLaurent s} (hf : ∀ k, f.coeff k ∈ T) (hg : ∀ k, g.coeff k ∈ T)
    (m : ℤ) : (f * g).coeff m ∈ T := by
  obtain ⟨Bf, hBf⟩ := f.bdd
  obtain ⟨Bg, hBg⟩ := g.bdd
  rw [coeff_mul_eq_sum f g hBf hBg m (a := m - Bg) (b := max Bf (m - Bg)) le_rfl (le_max_left _ _)]
  exact T.sum_mem fun k _ => T.mul_mem (hf k) (hT k _ (hg _))

/-- The series with all coefficients in `T`. -/
def coeffSubring : Subring (SkewLaurent s) where
  carrier := {f | ∀ k, f.coeff k ∈ T}
  zero_mem' := fun k => by simp [T.zero_mem]
  one_mem' := fun k => by rw [coeff_one]; dsimp only; split_ifs; exacts [T.one_mem, T.zero_mem]
  add_mem' := fun hf hg k => by simpa using T.add_mem (hf k) (hg k)
  neg_mem' := fun hf k => by simpa using T.neg_mem (hf k)
  mul_mem' := fun hf hg k => coeff_mul_mem T hT hf hg k

theorem mem_coeffSubring (f : SkewLaurent s) :
    f ∈ coeffSubring T hT ↔ ∀ k, f.coeff k ∈ T := Iff.rfl

theorem single_mem_coeffSubring (n : ℤ) {a : K} (ha : a ∈ T) :
    single n a ∈ coeffSubring T hT := fun k => by
  rw [coeff_single]; split_ifs; exacts [ha, T.zero_mem]

include hT in
theorem geom_mem_coeffSubring {h : SkewLaurent s} (hh : OrdGe 1 h)
    (hc : h ∈ coeffSubring T hT) : geom h hh ∈ coeffSubring T hT := fun m => by
  show ∑ n ∈ range ((-m).toNat + 1), (h ^ n).coeff m ∈ T
  exact T.sum_mem fun n _ => (pow_mem hc n) m

/-- If `T` is a subfield, `T((τ^{-1}))` is closed under inverses. -/
theorem coeffSubring_inv (hinvT : ∀ x ∈ T, x⁻¹ ∈ T) {f : SkewLaurent s}
    (hf : f ∈ coeffSubring T hT) : f⁻¹ ∈ coeffSubring T hT := by
  by_cases hf0 : f = 0
  · rw [hf0, inv_zero]; exact zero_mem _
  obtain ⟨a, ha, hta⟩ := exists_lead f hf0
  set f' := single (-a) 1 * f with hf'
  have hf'm : f' ∈ coeffSubring T hT := mul_mem (single_mem_coeffSubring T hT _ T.one_mem) hf
  have hord : OrdGe 0 f' := by
    intro k hk
    rw [hf', coeff_single_mul, hta _ (by omega), map_zero, mul_zero]
  have hc0 : f'.coeff 0 ≠ 0 := by
    rw [hf', coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
    exact fun h => ha ((s ^ (-a)).injective (by rw [h, map_zero]))
  have hc : (f'.coeff 0)⁻¹ * f'.coeff 0 = 1 := inv_mul_cancel₀ hc0
  obtain ⟨-, h1, -⟩ := inv_of_ordGe_zero hord hc
  have hcT : (f'.coeff 0)⁻¹ ∈ T := hinvT _ (hf'm 0)
  have hgm : geom (oneSubC (f'.coeff 0)⁻¹ f') (ordGe_oneSubC hord hc) * C s (f'.coeff 0)⁻¹ ∈
      coeffSubring T hT := by
    refine mul_mem (geom_mem_coeffSubring T hT _ ?_) ?_
    · exact sub_mem (one_mem _) (mul_mem (by rw [C_apply]; exact single_mem_coeffSubring T hT _ hcT)
        hf'm)
    · rw [C_apply]; exact single_mem_coeffSubring T hT _ hcT
  have hss : single (s := s) a 1 * single (-a) 1 = 1 := by
    rw [single_mul_single, map_one, mul_one, add_neg_cancel, single_zero_one]
  have hff : f = single a 1 * f' := by rw [hf', ← mul_assoc, hss, one_mul]
  have hinv : f⁻¹ = (geom (oneSubC (f'.coeff 0)⁻¹ f') (ordGe_oneSubC hord hc) *
      C s (f'.coeff 0)⁻¹) * single (-a) 1 := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc f * ((geom (oneSubC (f'.coeff 0)⁻¹ f') (ordGe_oneSubC hord hc) *
          C s (f'.coeff 0)⁻¹) * single (-a) 1)
        = single a 1 * (f' * (geom (oneSubC (f'.coeff 0)⁻¹ f') (ordGe_oneSubC hord hc) *
          C s (f'.coeff 0)⁻¹)) * single (-a) 1 := by rw [hff]; simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, hss]
  rw [hinv]
  exact mul_mem hgm (single_mem_coeffSubring T hT _ T.one_mem)

/-! ### Coefficientwise action of a ring automorphism commuting with the twist -/

section MapCoeff

variable {K' : Type*} [CommRing K'] {s' : RingAut K'}

theorem comm_zpow (σ : K' ≃+* K') (hσ : ∀ a, σ (s' a) = s' (σ a)) (n : ℤ) (a : K') :
    σ ((s' ^ n) a) = (s' ^ n) (σ a) := by
  induction n using Int.induction_on generalizing a with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, RingAut.mul_apply, RingAut.mul_apply, ih, hσ]
  | pred n ih =>
    have hinv : ∀ b, σ ((s'⁻¹ : RingAut K') b) = (s'⁻¹ : RingAut K') (σ b) := by
      intro b
      apply s'.injective
      have h1 : s' ((s'⁻¹ : RingAut K') b) = b := by
        rw [← RingAut.mul_apply, mul_inv_cancel]; rfl
      have h2 : s' ((s'⁻¹ : RingAut K') (σ b)) = σ b := by
        rw [← RingAut.mul_apply, mul_inv_cancel]; rfl
      rw [← hσ, h1, h2]
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, RingAut.mul_apply, RingAut.mul_apply, ih, hinv]

/-- The coefficientwise action `∑ a_k τ^k ↦ ∑ σ(a_k) τ^k` of an automorphism commuting with `s`. -/
def mapCoeff (σ : K' ≃+* K') (hσ : ∀ a, σ (s' a) = s' (σ a)) :
    SkewLaurent s' →+* SkewLaurent s' where
  toFun f := ⟨fun k => σ (f.coeff k), by
    obtain ⟨B, hB⟩ := f.bdd
    exact ⟨B, fun k hk => by rw [hB k hk, map_zero]⟩⟩
  map_one' := by
    ext k
    show σ ((1 : SkewLaurent s').coeff k) = (1 : SkewLaurent s').coeff k
    rw [coeff_one]; dsimp only; split_ifs <;> simp
  map_mul' f g := by
    obtain ⟨Bf, hBf⟩ := f.bdd
    obtain ⟨Bg, hBg⟩ := g.bdd
    ext m
    show σ ((f * g).coeff m) = _
    rw [coeff_mul_eq_sum f g hBf hBg m (a := m - Bg) (b := max Bf (m - Bg)) le_rfl
      (le_max_left _ _), map_sum]
    rw [coeff_mul_eq_sum (Bf := Bf) (Bg := Bg) _ _ (fun k hk => by
        show σ (f.coeff k) = 0; rw [hBf k hk, map_zero])
      (fun k hk => by show σ (g.coeff k) = 0; rw [hBg k hk, map_zero]) m (a := m - Bg)
      (b := max Bf (m - Bg)) le_rfl (le_max_left _ _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, comm_zpow σ hσ]
  map_zero' := by ext k; show σ 0 = 0; exact map_zero _
  map_add' f g := by ext k; show σ (f.coeff k + g.coeff k) = _; rw [map_add]; rfl

@[simp] theorem coeff_mapCoeff (σ : K' ≃+* K') (hσ : ∀ a, σ (s' a) = s' (σ a))
    (f : SkewLaurent s') (k : ℤ) : (mapCoeff σ hσ f).coeff k = σ (f.coeff k) := rfl

end MapCoeff

end SkewLaurent

end

end ZilberPinkLowDim
