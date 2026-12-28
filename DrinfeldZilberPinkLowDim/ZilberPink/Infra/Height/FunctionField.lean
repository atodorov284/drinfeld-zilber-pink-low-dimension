module

public import DrinfeldZilberPinkLowDim.Spec
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
public import TauCeti.Algebra.Polynomial.CommonXPower
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.Data.Nat.MulSucc
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.AffineModel.Place
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Place.Adic
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.IntermediateField.FieldRange
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import TauCeti.FieldTheory.RatFunc.Automorphism
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.FieldTheory.Separable.SimpleRoot
public import TauCeti.FieldTheory.SeparableDegree
public import TauCeti.LinearAlgebra.Dimension.Tower
public import TauCeti.LinearAlgebra.LinearIndependent.Algebra
public import TauCeti.RingTheory.AlgebraTower
public import TauCeti.RingTheory.Algebraic.Basic
public import TauCeti.RingTheory.Algebraic.LinearIndependent
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Valuation.AbsoluteValue
public import TauCeti.RingTheory.Valuation.Approximation
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.IsTrivialOn
public import TauCeti.RingTheory.Valuation.LinearIndependent
public import TauCeti.RingTheory.Valuation.Polynomial
public import TauCeti.RingTheory.Valuation.Sum
public import TauCeti.RingTheory.Valuation.ValuationSubring

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Admissible absolute values on algebraic function fields

Gap item H1(a) of `goals/full-zilber-pink/INFRA.md` (task T1).

Let `F / k` be an algebraic function field of one variable (Tau Ceti `TauCeti.IsFunctionField`)
and let `c > 1` be a real number. Every place `P` of `F / k` gives the absolute value
`|x|_P = c ^ (-(deg P · ord_P x))`, and these absolute values satisfy the product formula
`∏_P |x|_P = 1` because principal divisors have degree zero (Tau Ceti
`TauCeti.Divisor.degree_principal`, Stichtenoth Thm. 1.4.11). So they form a family of
`Height.AdmissibleAbsValues` with no archimedean absolute values.

For a finite extension `K` of `𝔽_q(T)` (Mathlib `FunctionField Fq K`) the choice `c = q` gives
the usual height on `K`, *not* normalized by `[K : 𝔽_q(T)]`. This is the convention of the Mathlib
instance for number fields, and the absolute height on `k̄` is obtained by dividing by the degree.
A normalized family is the special case `c = q ^ (1 / [K : 𝔽_q(T)])`.

## Main definitions and results

* `ZilberPink.Infra.FFHeight.placeAbsVal c P`: the absolute value `c ^ (-(deg P · ord_P x))`.
* `placeAbsVal_injective`: distinct places give distinct absolute values.
* `finprod_placeAbsVal`: the product formula.
* `ZilberPink.Infra.FFHeight.admissibleAbsValues hF c hc`: the admissible family.
* `mulHeight₁_eq_rpow_degree_poles`, `logHeight₁_eq_degree_poles`: the height of `x` is `c ^ deg (x)_∞`, the pole divisor.
* `logHeight₁_eq_finrank`: `h(x) = log c · [F : k(x)]` for `x` transcendental over `k`, and
  `logHeight₁_eq_zero_of_isAlgebraic`: `h(x) = 0` for `x` algebraic over `k`.
* `ZilberPink.Infra.FFHeight.ratFuncAdmissible Fq K`: the family on a finite extension `K` of
  `RatFunc Fq` for a finite field `Fq`, with `c = q`. It is a `def` (to be used with `letI` or
  `attribute [local instance]`), because a global instance on `K` could not determine `Fq`.
-/

namespace ZilberPink.Infra.FFHeight

open TauCeti Height IntermediateField AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### The absolute value of a place -/

theorem placeAbsVal_apply_eq (c : ℝ) (hc : 1 ≤ c) (P : Place k F) (x : F) :
    placeAbsVal c hc P x = placeFun c P x := rfl

/-! ### Products over places and the degree of a divisor -/

/-! ### The admissible family -/

theorem archAbsVal_admissibleAbsValues (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) :
    (admissibleAbsValues hF c hc).archAbsVal = 0 := rfl

theorem nonarchAbsVal_admissibleAbsValues (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) :
    (admissibleAbsValues hF c hc).nonarchAbsVal =
      Set.range (placeAbsVal (k := k) (F := F) c hc.le) := rfl

/-- In the admissible family of `F / k`, a finite product over the nonarchimedean absolute
values is the product over the places. -/
theorem finprod_nonarchAbsVal (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) (f : ℝ → ℝ)
    (x : F) :
    ∏ᶠ v : (admissibleAbsValues hF c hc).nonarchAbsVal, f (v.val x) =
      ∏ᶠ P : Place k F, f (placeAbsVal c hc.le P x) := by
  rw [nonarchAbsVal_admissibleAbsValues hF c hc]
  rw [finprod_set_coe_eq_finprod_mem (f := fun v : AbsoluteValue F ℝ ↦ f (v x)),
    finprod_mem_range (placeAbsVal_injective hF c hc)]

/-- `max (|x|_P) 1 = c ^ (deg P · max (-ord_P x) 0)`, the local contribution of the pole divisor. -/
theorem max_placeAbsVal_one (c : ℝ) (hc : 1 < c) (P : Place k F) {x : F} (hx : x ≠ 0) :
    max (placeAbsVal c hc.le P x) 1 = c ^ ((P.degree : ℝ) * ((-P.ord x ⊔ 0 : ℤ) : ℝ)) := by
  rw [placeAbsVal_apply c hc.le P hx]
  have hd : (0 : ℝ) ≤ P.degree := Nat.cast_nonneg _
  rcases le_or_gt 0 (P.ord x) with h | h
  · have h0 : (-P.ord x ⊔ 0 : ℤ) = 0 := by omega
    rw [h0]
    simp only [Int.cast_zero, mul_zero, Real.rpow_zero, max_eq_right_iff]
    conv_rhs => rw [← Real.rpow_zero c]
    apply Real.rpow_le_rpow_of_exponent_le hc.le
    have : (0 : ℝ) ≤ P.ord x := by exact_mod_cast h
    nlinarith
  · have h0 : (-P.ord x ⊔ 0 : ℤ) = -P.ord x := by omega
    rw [h0, max_eq_left]
    · push_cast; ring_nf
    · conv_lhs => rw [← Real.rpow_zero c]
      apply Real.rpow_le_rpow_of_exponent_le hc.le
      have : (P.ord x : ℝ) < 0 := by exact_mod_cast h
      nlinarith

/-- The multiplicative height is `c` to the degree of the pole divisor. -/
theorem mulHeight₁_eq_rpow_degree_poles (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) {x : F}
    (hx : x ≠ 0) :
    letI := admissibleAbsValues hF c hc
    mulHeight₁ x = c ^ (Divisor.degree (Divisor.poles hF (Units.mk0 x hx)) : ℝ) := by
  let _ := admissibleAbsValues hF c hc
  rw [Height.mulHeight₁_eq, archAbsVal_admissibleAbsValues hF c hc]
  simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [finprod_nonarchAbsVal hF c hc (fun t ↦ max t 1) x,
    ← finprod_rpow_degree c (zero_lt_one.trans hc)]
  refine finprod_congr fun P ↦ ?_
  rw [max_placeAbsVal_one c hc P hx, Divisor.coeff_poles, Units.val_mk0]

/-- The logarithmic height is `log c` times the degree of the pole divisor. -/
theorem logHeight₁_eq_degree_poles (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) {x : F}
    (hx : x ≠ 0) :
    letI := admissibleAbsValues hF c hc
    logHeight₁ x = Real.log c * Divisor.degree (Divisor.poles hF (Units.mk0 x hx)) := by
  let _ := admissibleAbsValues hF c hc
  rw [Height.logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_rpow_degree_poles hF c hc hx,
    Real.log_rpow (zero_lt_one.trans hc), mul_comm]

/-- `h(x) = log c · [F : k(x)]` for `x` transcendental over `k` (Stichtenoth Thm. 1.4.11). -/
theorem logHeight₁_eq_finrank (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) {x : F}
    (hx : Transcendental k x) :
    letI := admissibleAbsValues hF c hc
    logHeight₁ x = Real.log c * Module.finrank k⟮x⟯ F := by
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
  rw [logHeight₁_eq_degree_poles hF c hc hx0,
    Divisor.degree_poles hF _ (by simpa [Transcendental] using hx), Int.cast_natCast]
  rfl

/-- Elements algebraic over the constants have height zero. -/
theorem logHeight₁_eq_zero_of_isAlgebraic (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)
    {x : F} (hx : IsAlgebraic k x) :
    letI := admissibleAbsValues hF c hc
    logHeight₁ x = 0 := by
  let _ := admissibleAbsValues hF c hc
  by_cases hx0 : x = 0
  · rw [hx0, Height.logHeight₁_zero]
  have hpoles : Divisor.poles hF (Units.mk0 x hx0) = 0 := by
    ext P
    rw [Divisor.coeff_poles, Units.val_mk0, P.ord_eq_zero_of_isAlgebraic hx]
    simp
  rw [logHeight₁_eq_degree_poles hF c hc hx0, hpoles]
  simp

/-! ### Finite extensions of `𝔽_q(T)` -/

section RatFunc

variable (Fq K : Type*) [Field Fq] [Field K] [Algebra Fq K]
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]

/-- A finite extension of `RatFunc Fq` is an algebraic function field over `Fq`. -/
theorem isFunctionField_of_functionField : IsFunctionField Fq K :=
  isFunctionField_iff_functionField.mpr inferInstance

/-- The admissible family of a finite extension `K` of `𝔽_q(T)`: one absolute value
`|x|_P = q ^ (-(deg P · ord_P x))` for every place `P` of `K / 𝔽_q`, not normalized by
`[K : 𝔽_q(T)]`. -/
noncomputable abbrev ratFuncAdmissible [Fintype Fq] : AdmissibleAbsValues K :=
  admissibleAbsValues (isFunctionField_of_functionField Fq K) (Fintype.card Fq) (one_lt_card Fq)

/-- On a finite extension of `𝔽_q(T)`, `h(x) = log q · [K : 𝔽_q(x)]` for `x` transcendental
over `𝔽_q`. -/
theorem ratFunc_logHeight₁_eq_finrank [Fintype Fq] {x : K} (hx : Transcendental Fq x) :
    letI := ratFuncAdmissible Fq K
    logHeight₁ x = Real.log (Fintype.card Fq) * Module.finrank Fq⟮x⟯ K :=
  logHeight₁_eq_finrank _ _ _ hx

end RatFunc

end ZilberPink.Infra.FFHeight
