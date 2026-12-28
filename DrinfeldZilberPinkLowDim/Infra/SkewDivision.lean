module

public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `K((τ^{-1}))_s` is a division ring for a field `K`

Infrastructure for the proof of `prop:algind` (*The Zilber-Pink Conjecture for Drinfeld Modules in
Low Dimension*, `sec:ML`: "the left `𝕃`-span of the rows", "reduced echelon basis"), where
`𝕃 = F_0((τ_0^{-1}))` is a skew field.

* `exists_lead`: a nonzero series has a leading term `a_N τ^N`, `a_N ≠ 0`.
* `isUnit_of_ne_zero`: a nonzero series is a two-sided unit: `f = (f τ^{-N}) τ^N`, and `f τ^{-N}`
  has order `≥ 0` with constant term `a_N` (inverse by the geometric series,
  `inv_of_ordGe_zero`).
* `instDivisionRing`: the division ring structure (`DivisionRing.ofIsUnitOrEqZero`), extending the
  ring structure of `Infra/SkewLaurent.lean`.

Author: `opus-zpl-s9h` (2026-12-26).
-/

namespace ZilberPinkLowDim

noncomputable section

namespace SkewLaurent

variable {K : Type*} [Field K] {s : RingAut K}

theorem exists_lead (f : SkewLaurent s) (hf : f ≠ 0) :
    ∃ N : ℤ, f.coeff N ≠ 0 ∧ ∀ k, N < k → f.coeff k = 0 := by
  classical
  obtain ⟨B, hB⟩ := f.bdd
  have hne : ∃ z, f.coeff z ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (SkewLaurent.ext (funext h))
  obtain ⟨N, hN, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => f.coeff z ≠ 0)
    ⟨B, fun z hz => by by_contra h; exact hz (hB z (lt_of_not_ge h))⟩ hne
  exact ⟨N, hN, fun k hk => by by_contra h; exact absurd (hmax k h) (not_le.2 hk)⟩

theorem single_zero_one : (single 0 1 : SkewLaurent s) = 1 := by
  ext k
  rw [coeff_single, coeff_one]

theorem isUnit_single_one (N : ℤ) : IsUnit (single N 1 : SkewLaurent s) := by
  refine ⟨⟨single N 1, single (-N) 1, ?_, ?_⟩, rfl⟩
  · rw [single_mul_single, map_one, mul_one, add_neg_cancel, single_zero_one]
  · rw [single_mul_single, map_one, mul_one, neg_add_cancel, single_zero_one]

/-- A nonzero skew Laurent series over a field is a unit. -/
theorem isUnit_of_ne_zero (f : SkewLaurent s) (hf : f ≠ 0) : IsUnit f := by
  obtain ⟨N, hN, hmax⟩ := exists_lead f hf
  set g := f * single (-N) 1 with hg
  have hgc : ∀ m, g.coeff m = f.coeff (m + N) := by
    intro m
    rw [hg, coeff_mul_single, map_one, mul_one, sub_neg_eq_add]
  have hg0 : OrdGe 0 g := by
    intro k hk
    rw [hgc]
    exact hmax _ (by omega)
  have hc : (f.coeff N)⁻¹ * g.coeff 0 = 1 := by
    rw [hgc, zero_add, inv_mul_cancel₀ hN]
  obtain ⟨-, h1, h2⟩ := inv_of_ordGe_zero hg0 hc
  have hgu : IsUnit g := ⟨⟨g, _, h1, h2⟩, rfl⟩
  have hf' : f = g * single N 1 := by
    rw [hg, mul_assoc, single_mul_single, map_one, mul_one, neg_add_cancel, single_zero_one,
      mul_one]
  rw [hf']
  exact hgu.mul (isUnit_single_one N)

instance : Nontrivial (SkewLaurent s) :=
  ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : SkewLaurent s => f.coeff 0) h
    simp [coeff_one] at this⟩⟩

/-- `K((τ^{-1}))_s` is a division ring. -/
instance instDivisionRing : DivisionRing (SkewLaurent s) :=
  DivisionRing.ofIsUnitOrEqZero fun f => by
    by_cases hf : f = 0
    · exact Or.inr hf
    · exact Or.inl (isUnit_of_ne_zero f hf)

/-- The division ring structure extends the ring structure of `Infra/SkewLaurent.lean` (no
diamond). -/
theorem divisionRing_toRing_eq :
    (instDivisionRing : DivisionRing (SkewLaurent s)).toRing = SkewLaurent.instRing := rfl

theorem mul_inv_cancel_of_ne_zero (f : SkewLaurent s) (hf : f ≠ 0) : f * f⁻¹ = 1 :=
  mul_inv_cancel₀ hf

theorem inv_mul_cancel_of_ne_zero (f : SkewLaurent s) (hf : f ≠ 0) : f⁻¹ * f = 1 :=
  inv_mul_cancel₀ hf

end SkewLaurent

end

end ZilberPinkLowDim
