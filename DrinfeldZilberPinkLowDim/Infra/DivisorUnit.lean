module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Field.Subfield.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Principal ideals of a subring of a field and units

General input for `divisor_core` (`ZilberPinkLowDim.Proofs.Sec9Intertwiner`, section `SimDivisor`):
two elements of a subring `S` of a field generating the same principal ideal of `S` differ by a
unit `u` of `S`, that is `u ∈ S` and `u⁻¹ ∈ S`; and products of powers of principal ideals are
principal.

Author: `opus-zpl-f9g` (2026-12-26).
-/

namespace ZilberPinkLowDim.Infra.DivisorUnit

theorem exists_unit_of_span_eq {K : Type*} [Field K] (S : Subring K) {x y : S}
    (h : Ideal.span {x} = Ideal.span {y}) :
    ∃ u : K, u ≠ 0 ∧ u ∈ S ∧ u⁻¹ ∈ S ∧ (y : K) = u * x := by
  obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.1 h
  have hvv : ((v : S) : K) * ((v⁻¹ : Sˣ) : S) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
  have hv0 : ((v : S) : K) ≠ 0 := left_ne_zero_of_mul_eq_one hvv
  refine ⟨(v : S), hv0, (v : S).2, ?_, ?_⟩
  · rw [inv_eq_of_mul_eq_one_right hvv]; exact ((v⁻¹ : Sˣ) : S).2
  · rw [← hv, Subring.coe_mul, mul_comm]

theorem span_prod_pow {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (x : ι → R)
    (n : ι → ℕ) : ∏ t ∈ s, Ideal.span {x t} ^ n t = Ideal.span {∏ t ∈ s, x t ^ n t} := by
  rw [← Ideal.prod_span_singleton]
  exact Finset.prod_congr rfl fun t _ => Ideal.span_singleton_pow _ _

end ZilberPinkLowDim.Infra.DivisorUnit
