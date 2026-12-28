module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.Hasse
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Iterative
public import DrinfeldZilberPinkLowDim.Infra.HasseLocal
public import Mathlib.FieldTheory.Galois.Infinite
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Absolute
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.FunctionField
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
public import TauCeti.Algebra.Polynomial.CommonXPower
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Adic
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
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
set_option synthInstance.maxHeartbeats 400000

/-!
# Heights of Hasse derivatives (`Sec9Draft.hasseheight_a`, `Sec9Draft.hasseheight_b`)

"Let `S` be a finite set of places of `K` and fix `ν`. (a) `h(D^{(ν)}x) ≤ h(x) + O_{ν,S}(1)` for
`x ∈ K` with poles only in `S`. (b) `h(D^{(ν)}x) ≤ (1 + c_ν) h(x) + O_ν(1)` for all `x ∈ K`."

The manuscript's proof is local: away from a finite set `S_0` of places, `D^{(ν)}` raises a pole
order by at most `ν` and keeps regular elements regular; at `S_0` the pole order rises by at most a
constant. Summing with weights `deg v` gives both bounds. This file does the global bookkeeping
(Tau Ceti pole divisors, the height formula `h_K(x) = log q · deg (x)_∞`, the bridge between the
draft's places, valuation subrings of `K`, and Tau Ceti places) and isolates the local analysis
in two helpers with exact statements:

* `hasse_mem` (proved): `D^{(ν)}` maps `K` into `K`. For `σ ∈ Gal(K^sep/K)`, `σ⁻¹ ∘ D ∘ σ` and `D`
  agree on `𝔽_q(t_0)` and hence on `K` by Hensel uniqueness (`eq_of_simple_root`), so the
  coefficients of `D(x)` are Galois invariant (`InfiniteGalois.mem_range_algebraMap_iff_fixed`).
* `hasse_poles_le` (proved by `opus-zpl-s9i` via `Infra/HasseLocal.lean`, the local analysis of
  the proof of `lem:hasseheight`): there is a
  divisor `C_0` (supported on `S_0`) with
  `ord⁻_P(D^{(ν)}x) ≤ ord⁻_P(x) + (ν if P is a pole of x) + C_0(P)` for every place `P`.

Proved: `hasseheight_a_proof`, `hasseheight_b_proof` (no `sorry`).

Author: `opus-zpl-s9e` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open TauCeti ZilberPink.Infra.FFHeight WeakZilberPink

noncomputable section

section General

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra Fq Kb] [Algebra (RatFunc Fq) Kb]
  [IsScalarTower Fq (RatFunc Fq) Kb]
variable (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K]

/-- `K` as a function field over `𝔽_q`. -/
abbrev hFK : IsFunctionField Fq K := (IsFunctionField.ratFunc Fq).finite_extension (E := K)

/-- `h(x) = log q · deg (x)_∞ / [K : 𝔽_q(T)]` for `0 ≠ x ∈ K`. -/
theorem ratFuncAbsLogHeight_eq_poles {x : K} (hx : x ≠ 0) :
    ratFuncAbsLogHeight Fq Kb (x : Kb) =
      Real.log (Fintype.card Fq) *
        (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) : ℝ) /
        Module.finrank (RatFunc Fq) K := by
  rw [ratFuncAbsLogHeight, absLogHeight_eq]
  congr 1
  exact logHeight₁_eq_degree_poles (hFK K) _ (one_lt_card Fq) hx

theorem ratFuncAbsLogHeight_zero : ratFuncAbsLogHeight Fq Kb (0 : Kb) = 0 := by
  exact absLogHeight_eq_zero_of_isAlgebraic _ _ _ isAlgebraic_zero

theorem ratFuncAbsLogHeight_nonneg' (x : Kb) : 0 ≤ ratFuncAbsLogHeight Fq Kb x :=
  absLogHeight_nonneg _ _ _ x

/-- `D^{(ν)}` of an element of `K`, as an element of `k̄` (`Sec9Draft.hasseK`). -/
def hasseKK (D : HasseStr ℤ (separableClosure K Kb)) (ν : ℕ) (x : K) : Kb :=
  (D.hasse ν (algebraMap K (separableClosure K Kb) x) : Kb)

/-- The equalizer of two ring maps out of `K^sep`, as a subfield of `k̄`. -/
def eqFldG {R : Type*} [CommRing R] (Φ Ψ : separableClosure K Kb →+* R) : Subfield Kb where
  carrier := {z | ∃ h : z ∈ separableClosure K Kb, Φ ⟨z, h⟩ = Ψ ⟨z, h⟩}
  zero_mem' := ⟨zero_mem _, by
    rw [show (⟨0, zero_mem _⟩ : separableClosure K Kb) = 0 from rfl, map_zero, map_zero]⟩
  one_mem' := ⟨one_mem _, by
    rw [show (⟨1, one_mem _⟩ : separableClosure K Kb) = 1 from rfl, map_one, map_one]⟩
  add_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨add_mem ha hb, ?_⟩
    rw [show (⟨a + b, add_mem ha hb⟩ : separableClosure K Kb) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl,
      map_add, map_add, ea, eb]
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [show (⟨a * b, mul_mem ha hb⟩ : separableClosure K Kb) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
      map_mul, map_mul, ea, eb]
  neg_mem' := by
    rintro a ⟨ha, ea⟩
    refine ⟨neg_mem ha, ?_⟩
    rw [show (⟨-a, neg_mem ha⟩ : separableClosure K Kb) = -⟨a, ha⟩ from rfl, map_neg, map_neg, ea]
  inv_mem' := by
    rintro a ⟨ha, ea⟩
    refine ⟨inv_mem ha, ?_⟩
    rw [show (⟨a⁻¹, inv_mem ha⟩ : separableClosure K Kb) = (⟨a, ha⟩)⁻¹ from rfl]
    set y : separableClosure K Kb := ⟨a, ha⟩
    by_cases hy : y = 0
    · rw [hy, inv_zero, map_zero, map_zero]
    · have h1 : Φ y * Φ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      have h2 : Ψ y * Ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy, map_one]
      rw [ea] at h1
      calc Φ y⁻¹ = Φ y⁻¹ * (Ψ y * Ψ y⁻¹) := by rw [h2, mul_one]
        _ = (Ψ y * Φ y⁻¹) * Ψ y⁻¹ := by ring
        _ = Ψ y⁻¹ := by rw [h1, one_mul]

/-- `D` is Galois equivariant on `K`: `σ⁻¹ ∘ D ∘ σ = D` on `K`, by Hensel uniqueness. -/
theorem hasse_galois_K [IsAlgClosed Kb] (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (σ : separableClosure K Kb ≃ₐ[K] separableClosure K Kb) (x : K) :
    MvPowerSeries.map (σ.symm : separableClosure K Kb →+* separableClosure K Kb)
        (D (σ (algebraMap K _ x))) = D (algebraMap K _ x) := by
  classical
  set F0 : Subfield Kb := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀}) with hF0
  have : IsDomain (MvPowerSeries Unit (separableClosure K Kb)) := NoZeroDivisors.to_isDomain _
  let Φ : separableClosure K Kb →+* MvPowerSeries Unit (separableClosure K Kb) := D.toRingHom
  let Ψ : separableClosure K Kb →+* MvPowerSeries Unit (separableClosure K Kb) :=
    ((MvPowerSeries.map (σ.symm : separableClosure K Kb →+* separableClosure K Kb)).comp
      D.toRingHom).comp (σ : separableClosure K Kb →+* separableClosure K Kb)
  have hΨ : ∀ w, Ψ w = MvPowerSeries.map (σ.symm : separableClosure K Kb →+* separableClosure K Kb)
      (D (σ w)) := fun _ => rfl
  set π : MvPowerSeries Unit (separableClosure K Kb) →+* separableClosure K Kb :=
    MvPowerSeries.constantCoeff
  have hπ1 : ∀ y, π (Φ y) = y := fun y => D.constantCoeff_apply' y
  have hπ2 : ∀ y, π (Ψ y) = y := fun y => by
    simp only [π, hΨ, MvPowerSeries.constantCoeff_map]
    rw [show MvPowerSeries.constantCoeff (D (σ y)) = σ y from D.constantCoeff_apply' (σ y)]
    simp
  have hF0K : ∀ z ∈ F0, z ∈ K := by
    intro z hz
    have : F0 ≤ K.toSubfield := by
      rw [hF0, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | h)
      · exact K.algebraMap_mem _
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact ht₀.1
    exact this hz
  have hσK : ∀ (z : Kb) (hz : z ∈ K), σ ⟨z, mem_ksep_of_mem K hz⟩ = ⟨z, mem_ksep_of_mem K hz⟩ :=
    fun z hz => σ.commutes ⟨z, hz⟩
  have hA : F0 ≤ eqFldG K Φ Ψ := by
    rw [hF0, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | h)
    · have hmK := K.algebraMap_mem (algebraMap Fq (RatFunc Fq) c)
      refine ⟨mem_ksep_of_mem K hmK, ?_⟩
      have hc : (⟨_, mem_ksep_of_mem K hmK⟩ : (separableClosure K Kb)) ∈ D.constField := by
        refine mem_constField_of_pow_card K D _ ⟨1, one_pos, ?_⟩
        simp only [pow_one]
        rw [← map_pow, ← map_pow, FiniteField.pow_card]
      rw [HSStructure.mem_constField] at hc
      rw [hΨ, hσK _ hmK]
      show D _ = _
      rw [hc, MvPowerSeries.map_C]
      congr 1
      exact (σ.symm.commutes ⟨_, hmK⟩).symm
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      refine ⟨mem_ksep_of_mem K ht₀.1, ?_⟩
      rw [hΨ, hσK _ ht₀.1]
      have : (⟨_, mem_ksep_of_mem K ht₀.1⟩ : (separableClosure K Kb)) =
        algebraMap K (separableClosure K Kb) ⟨_, ht₀.1⟩ := rfl
      show D _ = _
      rw [this, hD, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      simp
  have hB : ∀ z (hz : z ∈ K), Φ ⟨z, mem_ksep_of_mem K hz⟩ = Ψ ⟨z, mem_ksep_of_mem K hz⟩ := by
    intro z hz
    have hsep : IsSeparable F0 z := ht₀.2.2 z hz
    let φ : F0 →+* (separableClosure K Kb) :=
      { toFun := fun c => ⟨c, mem_ksep_of_mem K (hF0K c c.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : (algebraMap (separableClosure K Kb) Kb).comp φ = algebraMap F0 Kb :=
      RingHom.ext fun _ => rfl
    have hinj : Function.Injective (algebraMap (separableClosure K Kb) Kb) :=
      (algebraMap (separableClosure K Kb) Kb).injective
    set y : (separableClosure K Kb) := ⟨z, mem_ksep_of_mem K hz⟩
    have hval : algebraMap (separableClosure K Kb) Kb y = z := rfl
    have h0 : (minpoly F0 z).eval₂ φ y = 0 := by
      apply hinj
      rw [Polynomial.hom_eval₂, hφ, hval, map_zero]
      exact minpoly.aeval F0 z
    refine eq_of_simple_root π Φ Ψ hπ1 hπ2 ((minpoly F0 z).map φ) (fun i => ?_) y
      (by rw [Polynomial.eval_map]; exact h0) ?_
    · rw [Polynomial.coeff_map]
      obtain ⟨_, h⟩ := hA ((minpoly F0 z).coeff i).2
      exact h
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      exact hsep.eval₂_derivative_ne_zero φ h0
  exact (hB x x.2).symm

/-- `D^{(ν)}` maps `K` into `K`: the coefficients of `D(x)`, `x ∈ K`, are fixed by
`Gal(K^sep / K)` (`hasse_galois_K`). -/
theorem hasse_mem [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) (ν : ℕ) (x : K) :
    hasseKK K D ν x ∈ K := by
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  haveI : IsAlgClosure K Kb := ⟨inferInstance, inferInstance⟩
  haveI : Normal K Kb := IsAlgClosure.normal K Kb
  have hfix : ∀ σ : separableClosure K Kb ≃ₐ[K] separableClosure K Kb,
      σ (D.hasse ν (algebraMap K _ x)) = D.hasse ν (algebraMap K _ x) := by
    intro σ
    have h := congrArg (MvPowerSeries.coeff (Finsupp.single () ν))
      (hasse_galois_K K t₀ ht₀ D hD σ.symm x)
    rw [AlgEquiv.commutes, MvPowerSeries.coeff_map] at h
    simp only [AlgEquiv.symm_symm] at h
    exact h
  obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  show ((D.hasse ν (algebraMap K _ x) : separableClosure K Kb) : Kb) ∈ K
  rw [← hk]
  exact k.2

/-- The Hasse derivatives `D^{(i)}` as maps `K → K` (`hasse_mem`). -/
def hasseFamK [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) (i : ℕ) (x : K) : K :=
  ⟨hasseKK K D i x, hasse_mem K t₀ ht₀ D hD i x⟩

/-- `D^{(i)}` on `K` is a Hasse family over `𝔽_q`. -/
theorem isHasseFam_hasseFamK [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) :
    HasseLocal.IsHasseFam Fq (hasseFamK K t₀ ht₀ D hD) where
  map_add i x y := by
    apply Subtype.ext
    simp only [hasseFamK, hasseKK, map_add, D.hasse_add, IntermediateField.coe_add]
  map_mul i x y := by
    apply Subtype.ext
    simp only [hasseFamK, hasseKK, map_mul, D.hasse_mul]
    have e1 := map_sum (separableClosure K Kb).val (fun ij : ℕ × ℕ =>
      D.hasse ij.1 (algebraMap K (separableClosure K Kb) x) *
        D.hasse ij.2 (algebraMap K (separableClosure K Kb) y)) (Finset.HasAntidiagonal.antidiagonal i)
    have e2 := map_sum K.val (fun ij : ℕ × ℕ =>
      (⟨hasseKK K D ij.1 x, hasse_mem K t₀ ht₀ D hD ij.1 x⟩ : K) *
        ⟨hasseKK K D ij.2 y, hasse_mem K t₀ ht₀ D hD ij.2 y⟩) (Finset.HasAntidiagonal.antidiagonal i)
    simp only [IntermediateField.coe_val, map_mul] at e1 e2
    exact e1.trans e2.symm
  map_zero_idx x := by
    apply Subtype.ext
    simp [hasseFamK, hasseKK]
  map_const i hi c := by
    apply Subtype.ext
    have hc : algebraMap K (separableClosure K Kb) (algebraMap Fq K c) ∈ D.constField := by
      refine mem_constField_of_pow_card K D _ ⟨1, one_pos, ?_⟩
      simp only [pow_one]
      have : ((algebraMap K (separableClosure K Kb) (algebraMap Fq K c) :
          separableClosure K Kb) : Kb) = algebraMap Fq Kb c := rfl
      rw [this, ← map_pow, FiniteField.pow_card]
    simp only [hasseFamK, hasseKK, (D.mem_constField_iff _).mp hc i hi,
      IntermediateField.coe_zero, ZeroMemClass.coe_zero]

/-- **The local analysis of `lem:hasseheight`.** There is a divisor `C_0` of `K` (supported on
the finite set `S_0` of bad places) such that for every place `P`, `D^{(ν)}` raises the pole order
at `P` by at most `ν` when `x` has a pole at `P`, and by at most `C_0(P)` in any case:
`ord⁻_P(D^{(ν)}x) ≤ ord⁻_P(x) + [P pole of x] ν + C_0(P)`. Proof: `HasseLocal.IsHasseFam.exists_good`
(Tau Ceti holomorphy rings as Dedekind models, a prime element at each place). -/
theorem hasse_poles_le [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) (ν : ℕ) :
    ∃ C₀ : Divisor Fq K, ∀ (x y : K) (hx : x ≠ 0) (hy : y ≠ 0), (y : Kb) = hasseKK K D ν x →
      ∀ P : Place Fq K, (Divisor.poles (hFK K) (Units.mk0 y hy)).coeff P ≤
        (Divisor.poles (hFK K) (Units.mk0 x hx)).coeff P + (if P.ord x < 0 then (ν : ℤ) else 0) +
          C₀.coeff P := by
  classical
  have hd := isHasseFam_hasseFamK K t₀ ht₀ D hD
  obtain ⟨T, hT, hgood, hall⟩ := hd.exists_good ν (hFK K)
  choose c hc0 hc using hall
  let C₀ : Divisor Fq K := ∑ P ∈ hT.toFinset, Finsupp.single P (c P * ν)
  have hC : ∀ P, C₀.coeff P = if P ∈ T then c P * ν else 0 := by
    intro P
    show (∑ Q ∈ hT.toFinset, Finsupp.single Q (c Q * (ν : ℤ))) P = _
    rw [Finsupp.finsetSum_apply]
    split_ifs with hP
    · rw [Finset.sum_eq_single P]
      · simp
      · intro Q _ hQ; simp [Finsupp.single_apply, hQ]
      · intro h; exact absurd (hT.mem_toFinset.2 hP) h
    · refine Finset.sum_eq_zero fun Q hQ => ?_
      have : Q ≠ P := fun h => hP (h ▸ hT.mem_toFinset.1 hQ)
      simp [Finsupp.single_apply, this]
  refine ⟨C₀, fun x y hx hy hyx P => ?_⟩
  have hyd : y = hasseFamK K t₀ ht₀ D hD ν x := Subtype.ext hyx
  -- the relative bound gives `ord y ≥ ord x - c ν`
  have hord : ∀ c' : ℤ, HasseLocal.Gbd (hasseFamK K t₀ ht₀ D hD) P ν c' x →
      -P.ord y ≤ -P.ord x + c' * ν := by
    intro c' hG
    have h := hG ν le_rfl
    rw [← hyd, P.valuation_eq_exp_neg_ord hy, P.valuation_eq_exp_neg_ord hx,
      ← WithZero.exp_add, WithZero.exp_le_exp] at h
    exact h
  rw [Divisor.coeff_poles, Divisor.coeff_poles, hC]
  simp only [Units.val_mk0]
  by_cases hPT : P ∈ T
  · have h1 := hord (c P) (hc P x hx)
    have h2 := hc0 P
    rw [if_pos hPT]
    have : (0 : ℤ) ≤ c P * ν := mul_nonneg h2 (Int.natCast_nonneg ν)
    split_ifs <;> omega
  · rw [if_neg hPT]
    obtain ⟨hO, hG1⟩ := hgood P hPT
    by_cases hxP : P.ord x < 0
    · have h1 := hord 1 (hG1 x hx)
      rw [if_pos hxP]
      omega
    · rw [if_neg hxP]
      have hxO : x ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
      have hyO : y ∈ P.integers := by
        rw [hyd, P.mem_integers_iff]
        simpa using hO x hxO ν le_rfl
      have := P.mem_integers_iff_ord_nonneg.mp hyO
      omega

theorem hasseKK_zero (D : HasseStr ℤ (separableClosure K Kb)) (ν : ℕ) : hasseKK K D ν 0 = 0 := by
  simp [hasseKK, HasseStr.hasse]

theorem finrank_pos' : (0 : ℝ) < Module.finrank (RatFunc Fq) K := by
  exact_mod_cast Module.finrank_pos

/-- The real-number step: `h(y) ≤ h(x) · a + b` from `deg (y)_∞ ≤ a deg (x)_∞ + B`. -/
theorem height_bound_of_degree {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (a B : ℝ)
    (hdeg : (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 y hy)) : ℝ) ≤
      a * Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) + B) :
    ratFuncAbsLogHeight Fq Kb (y : Kb) ≤ a * ratFuncAbsLogHeight Fq Kb (x : Kb) +
      Real.log (Fintype.card Fq) * B / Module.finrank (RatFunc Fq) K := by
  rw [ratFuncAbsLogHeight_eq_poles K hx, ratFuncAbsLogHeight_eq_poles K hy]
  have hL : 0 ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
  have hn := finrank_pos' K (Fq := Fq) (Kb := Kb)
  rw [mul_div_assoc', ← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  calc Real.log (Fintype.card Fq) * (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 y hy)) : ℝ)
      ≤ Real.log (Fintype.card Fq) *
        (a * Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) + B) :=
        mul_le_mul_of_nonneg_left hdeg hL
    _ = _ := by ring

/-- `lem:hasseheight`(b), general form. -/
theorem hasseheight_b_gen [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) (ν : ℕ) :
    ∃ c C : ℝ, 0 ≤ c ∧ ∀ x : K,
      ratFuncAbsLogHeight Fq Kb (hasseKK K D ν x) ≤ (1 + c) * ratFuncAbsLogHeight Fq Kb x + C := by
  obtain ⟨C₀, hC₀⟩ := hasse_poles_le K t₀ ht₀ D hD ν
  have hL : 0 ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
  have hn := finrank_pos' K (Fq := Fq) (Kb := Kb)
  refine ⟨ν, Real.log (Fintype.card Fq) * |(Divisor.degree C₀ : ℝ)| / Module.finrank (RatFunc Fq) K,
    by positivity, fun x => ?_⟩
  have hC : 0 ≤ Real.log (Fintype.card Fq) * |(Divisor.degree C₀ : ℝ)| /
      Module.finrank (RatFunc Fq) K := by positivity
  obtain ⟨y, hyx⟩ : ∃ y : K, (y : Kb) = hasseKK K D ν x := ⟨⟨_, hasse_mem K t₀ ht₀ D hD ν x⟩, rfl⟩
  rw [← hyx]
  by_cases hy : y = 0
  · rw [hy, IntermediateField.coe_zero, ratFuncAbsLogHeight_zero]
    have := ratFuncAbsLogHeight_nonneg' (Fq := Fq) (x : Kb)
    have : (0 : ℝ) ≤ 1 + ν := by positivity
    nlinarith
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    exact Subtype.ext (hyx.trans (hasseKK_zero K D ν))
  have hle : Divisor.poles (hFK K) (Units.mk0 y hy) ≤
      (ν + 1) • Divisor.poles (hFK K) (Units.mk0 x hx) + C₀ := by
    intro P
    have h1 := hC₀ x y hx hy hyx P
    have e1 := Divisor.coeff_poles (hFK K) (Units.mk0 x hx) P
    have e2 : ((ν + 1) • Divisor.poles (hFK K) (Units.mk0 x hx) + C₀) P =
        ((ν + 1 : ℕ) : ℤ) * (Divisor.poles (hFK K) (Units.mk0 x hx)).coeff P + C₀.coeff P := by
      rw [← AlgebraicGeometry.WeilDivisor.coeff_nsmul, ← AlgebraicGeometry.WeilDivisor.coeff_add]; rfl
    show (Divisor.poles (hFK K) (Units.mk0 y hy)).coeff P ≤ _
    rw [e2]
    simp only [Units.val_mk0] at e1
    split_ifs at h1 with hP
    · push_cast
      have : (1 : ℤ) ≤ (Divisor.poles (hFK K) (Units.mk0 x hx)).coeff P := by rw [e1]; omega
      nlinarith
    · have : (Divisor.poles (hFK K) (Units.mk0 x hx)).coeff P = 0 := by rw [e1]; omega
      rw [this] at h1 ⊢
      omega
  have hdeg := Divisor.degree_le_of_le hle
  rw [map_add, map_nsmul, nsmul_eq_mul] at hdeg
  have hdeg' : (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 y hy)) : ℝ) ≤
      (1 + ν) * Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) +
        |(Divisor.degree C₀ : ℝ)| := by
    have := le_abs_self (Divisor.degree C₀ : ℝ)
    have h2 : (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 y hy)) : ℝ) ≤
        ((ν : ℝ) + 1) * Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) +
          Divisor.degree C₀ := by exact_mod_cast hdeg
    linarith
  exact height_bound_of_degree K hx hy _ _ hdeg'

/-- `lem:hasseheight`(a), general form. -/
theorem hasseheight_a_gen [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (S : Finset (ValuationSubring K)) (ν : ℕ) :
    ∃ C : ℝ, ∀ x : K, (∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → x ∈ O) →
      ratFuncAbsLogHeight Fq Kb (hasseKK K D ν x) ≤ ratFuncAbsLogHeight Fq Kb x + C := by
  classical
  obtain ⟨C₀, hC₀⟩ := hasse_poles_le K t₀ ht₀ D hD ν
  have hT : {P : Place Fq K | P.integers ∈ S}.Finite :=
    S.finite_toSet.preimage Place.integers_injective.injOn
  let E : Divisor Fq K := ∑ P ∈ hT.toFinset, Finsupp.single P 1
  have hE : ∀ P : Place Fq K, P.integers ∈ S → E.coeff P = 1 := by
    intro P hP
    show (∑ Q ∈ hT.toFinset, Finsupp.single Q (1 : ℤ)) P = 1
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single P]
    · simp
    · intro Q _ hQ; simp [Finsupp.single_apply, hQ]
    · intro h; exact absurd (hT.mem_toFinset.2 hP) h
  have hE0 : 0 ≤ E := by
    intro P
    show (0 : ℤ) ≤ (∑ Q ∈ hT.toFinset, Finsupp.single Q (1 : ℤ)) P
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun Q _ => by simp [Finsupp.single_apply]; split_ifs <;> omega
  have hL : 0 ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
  have hn := finrank_pos' K (Fq := Fq) (Kb := Kb)
  refine ⟨Real.log (Fintype.card Fq) * ((ν : ℝ) * |(Divisor.degree E : ℝ)| +
    |(Divisor.degree C₀ : ℝ)|) / Module.finrank (RatFunc Fq) K, fun x hxS => ?_⟩
  have hC : 0 ≤ Real.log (Fintype.card Fq) * ((ν : ℝ) * |(Divisor.degree E : ℝ)| +
    |(Divisor.degree C₀ : ℝ)|) / Module.finrank (RatFunc Fq) K := by positivity
  obtain ⟨y, hyx⟩ : ∃ y : K, (y : Kb) = hasseKK K D ν x := ⟨⟨_, hasse_mem K t₀ ht₀ D hD ν x⟩, rfl⟩
  rw [← hyx]
  by_cases hy : y = 0
  · rw [hy, IntermediateField.coe_zero, ratFuncAbsLogHeight_zero]
    have := ratFuncAbsLogHeight_nonneg' (Fq := Fq) (x : Kb)
    linarith
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    exact Subtype.ext (hyx.trans (hasseKK_zero K D ν))
  have hle : Divisor.poles (hFK K) (Units.mk0 y hy) ≤
      Divisor.poles (hFK K) (Units.mk0 x hx) + ν • E + C₀ := by
    intro P
    have h1 := hC₀ x y hx hy hyx P
    have e2 : (Divisor.poles (hFK K) (Units.mk0 x hx) + ν • E + C₀) P =
        (Divisor.poles (hFK K) (Units.mk0 x hx)).coeff P + (ν : ℤ) * E.coeff P + C₀.coeff P := by
      rw [← AlgebraicGeometry.WeilDivisor.coeff_nsmul, ← AlgebraicGeometry.WeilDivisor.coeff_add, ← AlgebraicGeometry.WeilDivisor.coeff_add]; rfl
    show (Divisor.poles (hFK K) (Units.mk0 y hy)).coeff P ≤ _
    rw [e2]
    split_ifs at h1 with hP
    · have hPS : P.integers ∈ S := by
        by_contra hPS
        have := hxS P.integers P.integers_ne_top hPS
        rw [Place.mem_integers_iff_ord_nonneg] at this
        omega
      rw [hE P hPS]
      linarith
    · have : (0 : ℤ) ≤ E.coeff P := hE0 P
      nlinarith
  have hdeg := Divisor.degree_le_of_le hle
  rw [map_add, map_add, map_nsmul, nsmul_eq_mul] at hdeg
  have hdeg' : (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 y hy)) : ℝ) ≤
      1 * Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) +
        ((ν : ℝ) * |(Divisor.degree E : ℝ)| + |(Divisor.degree C₀ : ℝ)|) := by
    have := le_abs_self (Divisor.degree C₀ : ℝ)
    have h3 : (ν : ℝ) * (Divisor.degree E : ℝ) ≤ (ν : ℝ) * |(Divisor.degree E : ℝ)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    have h2 : (Divisor.degree (Divisor.poles (hFK K) (Units.mk0 y hy)) : ℝ) ≤
        Divisor.degree (Divisor.poles (hFK K) (Units.mk0 x hx)) + (ν : ℝ) * Divisor.degree E +
          Divisor.degree C₀ := by exact_mod_cast hdeg
    linarith
  have := height_bound_of_degree K hx hy _ _ hdeg'
  rw [one_mul] at this
  exact this

end General

/-! ### The frozen statements -/

section Frozen

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`lem:hasseheight`(a)** (exact statement `Sec9Draft.hasseheight_a`, definitions unfolded). -/
theorem hasseheight_a_proof (K : IntermediateField (RatFunc Fq) Kb) (t₀ : Kb)
    (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (hKf : FiniteDimensional (RatFunc Fq) K)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (S : Finset (ValuationSubring K)) (ν : ℕ) :
    ∃ C : ℝ, ∀ x : K, (∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → x ∈ O) →
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          ((D.hasse ν (algebraMap K (separableClosure K Kb) x) : Kb)) ≤
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb x + C := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hasseheight_a_gen K t₀ ht₀ D hD S ν

/-- **`lem:hasseheight`(b)** (exact statement `Sec9Draft.hasseheight_b`, definitions unfolded). -/
theorem hasseheight_b_proof (K : IntermediateField (RatFunc Fq) Kb) (t₀ : Kb)
    (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (hKf : FiniteDimensional (RatFunc Fq) K)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) (ν : ℕ) :
    ∃ c C : ℝ, 0 ≤ c ∧ ∀ x : K,
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          ((D.hasse ν (algebraMap K (separableClosure K Kb) x) : Kb)) ≤
        (1 + c) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb x + C := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hasseheight_b_gen K t₀ ht₀ D hD ν

end Frozen

end

end ZilberPinkLowDim.Sec9Proofs
