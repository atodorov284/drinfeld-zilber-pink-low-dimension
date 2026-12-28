module

public import Mathlib
public import TauCeti.FieldTheory.FunctionField.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.IntermediateField.FieldRange
public import TauCeti.FieldTheory.SeparableDegree
public import TauCeti.RingTheory.Algebraic.LinearIndependent
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import all TauCeti.FieldTheory.FunctionField.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Rational-parameter embedding and finite-dimensionality (`FCH B7c-1a1`)

Given an algebraic function field `F / k` (`TauCeti.IsFunctionField k F`) and a transcendental
element `x : F`, constructs the injective `k`-algebra homomorphism
`ratFuncHomOfTranscendental : RatFunc k →ₐ[k] F` sending `RatFunc.X ↦ x` with field range
`k⟮x⟯`, equips `F` with compatible `RatFunc k`- and `Polynomial k`-algebra / scalar-tower
instances (as explicit `letI`-ready `def`s to avoid global instance diamonds), and proves
`Module.Finite (RatFunc k) F`.

The main definitions and theorems are:
- `ratFuncHomOfTranscendental` — the `k`-algebra map `RatFunc k →ₐ[k] F` sending `X ↦ x`.
- `ratFuncHomOfTranscendental_X`, `ratFuncHomOfTranscendental_algebraMap`,
  `ratFuncHomOfTranscendental_injective`, `ratFuncHomOfTranscendental_fieldRange`.
- `ratFuncEquivAdjoin` — the `k`-algebra equivalence `RatFunc k ≃ₐ[k] k⟮x⟯`.
- `moduleFinite_of_ratFuncHom` — finiteness of `F` over `RatFunc k` for the induced algebra.
- `RationalParameterModel` — packaged `(x, hx, ratFuncHom, ...)` structure.
- `rationalParameterModel_of_transcendental`, `exists_rationalParameterModel`.
-/

open scoped IntermediateField

namespace FunctionFieldChebotarev

open TauCeti

section TranscendentalParameter

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Evaluation of `k`-polynomials at a transcendental element `x : F` is injective. -/
theorem aeval_injective_of_transcendental {x : F} (hx : Transcendental k x) :
    Function.Injective (Polynomial.aeval (R := k) x) := by
  intro p q hpq
  have hsub : Polynomial.aeval (R := k) x (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  exact sub_eq_zero.mp (by
    by_contra hne
    exact hx ⟨p - q, hne, hsub⟩)

/-- The `k`-algebra map `RatFunc k →ₐ[k] F` sending `RatFunc.X` to a transcendental element `x`. -/
noncomputable def ratFuncHomOfTranscendental {x : F} (hx : Transcendental k x) :
    RatFunc k →ₐ[k] F :=
  RatFunc.liftAlgHom (Polynomial.aeval (R := k) x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_injective_of_transcendental hx))

/-- `ratFuncHomOfTranscendental` is injective. -/
theorem ratFuncHomOfTranscendental_injective {x : F} (hx : Transcendental k x) :
    Function.Injective (ratFuncHomOfTranscendental hx) :=
  (ratFuncHomOfTranscendental hx).toRingHom.injective

/-- On polynomials `p : Polynomial k`, `ratFuncHomOfTranscendental` agrees with `Polynomial.aeval x`. -/
@[simp]
theorem ratFuncHomOfTranscendental_algebraMap {x : F} (hx : Transcendental k x)
    (p : Polynomial k) :
    ratFuncHomOfTranscendental hx (algebraMap (Polynomial k) (RatFunc k) p) =
      Polynomial.aeval (R := k) x p := by
  have h := RatFunc.liftAlgHom_apply_div (φ := Polynomial.aeval (R := k) x)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (aeval_injective_of_transcendental hx))
    p 1
  simpa [ratFuncHomOfTranscendental] using h

/-- `ratFuncHomOfTranscendental` sends `RatFunc.X` to `x`. -/
@[simp]
theorem ratFuncHomOfTranscendental_X {x : F} (hx : Transcendental k x) :
    ratFuncHomOfTranscendental hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, ratFuncHomOfTranscendental_algebraMap, Polynomial.aeval_X]

/-- The field range of `ratFuncHomOfTranscendental hx` is `k⟮x⟯`. -/
theorem ratFuncHomOfTranscendental_fieldRange {x : F} (hx : Transcendental k x) :
    (ratFuncHomOfTranscendental hx).fieldRange = k⟮x⟯ := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, IntermediateField.adjoin_map]
  simp only [Set.image_singleton, ratFuncHomOfTranscendental_X]

/-- The `k`-algebra isomorphism `RatFunc k ≃ₐ[k] k⟮x⟯` induced by a transcendental `x : F`. -/
noncomputable def ratFuncEquivAdjoin {x : F} (hx : Transcendental k x) :
    RatFunc k ≃ₐ[k] k⟮x⟯ :=
  (AlgEquiv.ofInjective (ratFuncHomOfTranscendental hx)
    (ratFuncHomOfTranscendental_injective hx)).trans
    (IntermediateField.equivOfEq (ratFuncHomOfTranscendental_fieldRange hx))

/-- `ratFuncEquivAdjoin` sends `RatFunc.X` to the generator `x` of `k⟮x⟯`. -/
@[simp]
theorem ratFuncEquivAdjoin_X {x : F} (hx : Transcendental k x) :
    ((ratFuncEquivAdjoin hx RatFunc.X : k⟮x⟯) : F) = x := by
  change (ratFuncHomOfTranscendental hx) RatFunc.X = x
  exact ratFuncHomOfTranscendental_X hx

/-- Given a `k`-algebra embedding `RatFunc k →ₐ[k] F` sending `X ↦ x` with `FiniteDimensional k⟮x⟯ F`,
`F` is finite-dimensional over `RatFunc k` for the induced algebra structure. -/
theorem moduleFinite_of_ratFuncHom {x : F} (hx : Transcendental k x)
    (hfin : FiniteDimensional k⟮x⟯ F) :
    letI : Algebra (RatFunc k) F := (ratFuncHomOfTranscendental hx).toRingHom.toAlgebra
    Module.Finite (RatFunc k) F := by
  let : Algebra (RatFunc k) F := (ratFuncHomOfTranscendental hx).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F :=
    IsScalarTower.of_algebraMap_eq' (by
      ext c
      exact ((ratFuncHomOfTranscendental hx).commutes c).symm)
  have : FiniteDimensional (ratFuncHomOfTranscendental hx).fieldRange F := by
    rw [ratFuncHomOfTranscendental_fieldRange]
    exact hfin
  exact (ratFuncHomOfTranscendental hx).finiteDimensional_of_fieldRange (fun _ => rfl)

/-- Compatible `Algebra (RatFunc k) F` structure induced by a transcendental element `x : F`. -/
noncomputable abbrev algebraRatFuncOfTranscendental {x : F} (hx : Transcendental k x) :
    Algebra (RatFunc k) F :=
  (ratFuncHomOfTranscendental hx).toRingHom.toAlgebra

/-- Scalar tower `k → RatFunc k → F` for `algebraRatFuncOfTranscendental`. -/
theorem isScalarTower_ratFunc_of_transcendental {x : F} (hx : Transcendental k x) :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hx
    IsScalarTower k (RatFunc k) F := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hx
  exact IsScalarTower.of_algebraMap_eq fun c =>
    ((ratFuncHomOfTranscendental hx).commutes c).symm

/-- Compatible `Algebra (Polynomial k) F` structure induced by `Polynomial.aeval x`. -/
noncomputable abbrev algebraPolynomialOfTranscendental (x : F) : Algebra (Polynomial k) F :=
  (Polynomial.aeval (R := k) x).toRingHom.toAlgebra

/-- Scalar tower `k → Polynomial k → F` for `algebraPolynomialOfTranscendental`. -/
theorem isScalarTower_k_polynomial_of_transcendental (x : F) :
    letI : Algebra (Polynomial k) F := algebraPolynomialOfTranscendental x
    IsScalarTower k (Polynomial k) F := by
  let : Algebra (Polynomial k) F := algebraPolynomialOfTranscendental x
  exact IsScalarTower.of_algebraMap_eq fun c =>
    ((Polynomial.aeval (R := k) x).commutes c).symm

/-- Scalar tower `Polynomial k → RatFunc k → F` for the induced algebra structures. -/
theorem isScalarTower_polynomial_ratFunc_of_transcendental {x : F} (hx : Transcendental k x) :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hx
    letI : Algebra (Polynomial k) F := algebraPolynomialOfTranscendental x
    IsScalarTower (Polynomial k) (RatFunc k) F := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hx
  let : Algebra (Polynomial k) F := algebraPolynomialOfTranscendental x
  exact IsScalarTower.of_algebraMap_eq fun p =>
    (ratFuncHomOfTranscendental_algebraMap hx p).symm

/-- Packaged rational-parameter data for an algebraic function field `F / k`. -/
structure RationalParameterModel (k F : Type*) [Field k] [Field F] [Algebra k F] where
  /-- The chosen transcendental parameter in `F`. -/
  x : F
  /-- Transcendence of `x` over `k`. -/
  hx : Transcendental k x
  /-- Finiteness of `F` over the intermediate field `k⟮x⟯`. -/
  finiteDimensional_adjoin : FiniteDimensional k⟮x⟯ F

namespace RationalParameterModel

variable (M : RationalParameterModel k F)

/-- The `k`-algebra embedding `RatFunc k →ₐ[k] F` associated to `M`. -/
noncomputable def ratFuncHom : RatFunc k →ₐ[k] F :=
  ratFuncHomOfTranscendental M.hx

@[simp]
theorem ratFuncHom_X : M.ratFuncHom RatFunc.X = M.x :=
  ratFuncHomOfTranscendental_X M.hx

@[simp]
theorem ratFuncHom_algebraMap (p : Polynomial k) :
    M.ratFuncHom (algebraMap (Polynomial k) (RatFunc k) p) = Polynomial.aeval (R := k) M.x p :=
  ratFuncHomOfTranscendental_algebraMap M.hx p

theorem ratFuncHom_injective : Function.Injective M.ratFuncHom :=
  ratFuncHomOfTranscendental_injective M.hx

theorem ratFuncHom_fieldRange : M.ratFuncHom.fieldRange = k⟮M.x⟯ :=
  ratFuncHomOfTranscendental_fieldRange M.hx

theorem moduleFinite :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.hx
    Module.Finite (RatFunc k) F :=
  moduleFinite_of_ratFuncHom M.hx M.finiteDimensional_adjoin

end RationalParameterModel

/-- Build a `RationalParameterModel` from any transcendental element of a function field. -/
noncomputable def rationalParameterModel_of_transcendental
    (hF : IsFunctionField k F) {x : F} (hx : Transcendental k x) :
    RationalParameterModel k F :=
  ⟨x, hx, hF.finiteDimensional_adjoin hx⟩

/-- Every algebraic function field `F / k` admits a `RationalParameterModel`. -/
theorem exists_rationalParameterModel (hF : IsFunctionField k F) :
    Nonempty (RationalParameterModel k F) := by
  obtain ⟨x, hx, hfin⟩ := hF
  exact ⟨⟨x, hx, hfin⟩⟩

end TranscendentalParameter

end FunctionFieldChebotarev
