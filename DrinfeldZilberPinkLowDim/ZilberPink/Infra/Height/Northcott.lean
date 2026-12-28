module

public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Absolute
public import Mathlib.Order.Northcott
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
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
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Adic
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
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
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Polynomial.HeightOneSpectrum
public import TauCeti.RingTheory.UniqueFactorizationDomain.FactorSet
public import TauCeti.RingTheory.Valuation.AbsoluteValue
public import TauCeti.RingTheory.Valuation.Approximation
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.IsTrivialOn
public import TauCeti.RingTheory.Valuation.LinearIndependent
public import TauCeti.RingTheory.Valuation.NontrivialComap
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
# Northcott's theorem over an algebraic function field with finite constant field

Gap item H1(c) of `goals/full-zilber-pink/INFRA.md` (task T3), built on tasks T1
(`ZilberPink.Infra.Height.FunctionField`) and T2 (`ZilberPink.Infra.Height.Absolute`).

Let `F / k` be an algebraic function field of one variable over a finite field `k` and let
`c > 1`. We prove two finiteness statements.

1. **Northcott on `F`.** For every bound `B` only finitely many `x ∈ F` satisfy `h_F(x) ≤ B`
   (`finite_ffLogHeight_le`). Since `h_F(x) = log c · deg (x)_∞`, such an `x` lies in the
   Riemann-Roch space `L(D)` of its pole divisor `D`, an effective divisor of degree at most
   `B / log c`. There are finitely many such divisors (Tau Ceti
   `TauCeti.Divisor.finite_setOf_nonneg_degree_le`, Stichtenoth Lemma 5.1.1), and each `L(D)` is
   a finite-dimensional vector space over the finite field `k` (Tau Ceti
   `TauCeti.finiteDimensional_riemannRochSpace`, Stichtenoth Prop. 1.4.9), hence finite.

2. **Northcott on `Kb`.** For every field `Kb ⊇ F`, every degree bound `D` and every height
   bound `B` only finitely many `x ∈ Kb` algebraic over `F` satisfy `[F(x) : F] ≤ D` and
   `h(x) ≤ B` (`finite_absLogHeight_le`). The coefficients of the minimal polynomial `p` of `x`
   are, up to sign, the elementary symmetric functions of the roots of `p` in an algebraic
   closure of `F`. All these roots are `F`-conjugate to `x`, so they have height `h(x)`, and the
   rules `h(∑ y) ≤ ∑ h(y)`, `h(∏ y) ≤ ∑ h(y)` give `h_F(a) ≤ 2^d · d · h(x)` for every
   coefficient `a` of `p`, where `d = deg p` (`ffLogHeight_coeff_minpoly_le`). By part 1 only
   finitely many polynomials qualify, and each has at most `d` roots in `Kb`.

## Main results

* `ZilberPink.Infra.FFHeight.finite_riemannRochSpace`: `L(D)` is finite over a finite field.
* `finite_setOf_degree_poles_le`: finitely many functions with pole divisor of bounded degree.
* `finite_ffLogHeight_le`, `northcott_ffLogHeight`: Northcott on the function field `F`.
* `absLogHeight_esymm_le`: the height of an elementary symmetric function.
* `ffLogHeight_coeff_minpoly_le`: heights of the coefficients of the minimal polynomial.
* `finite_absLogHeight_le`, `finite_absLogHeight_finrank_le`: Northcott on `Kb` for bounded
  degree and bounded height.
* `finite_absLogHeight_le_of_le`: finitely many elements of bounded height in a fixed finite
  extension `F ⊆ K ⊆ Kb`.
* `finite_ratFuncAbsLogHeight_le`: the case `F = 𝔽_q(T)`, `c = q`, that is Northcott on
  `\overline{𝔽_q(T)}`.
-/

namespace ZilberPink.Infra.FFHeight

open TauCeti Height IntermediateField Module Polynomial

variable {k : Type*} [Field k]

/-! ### Polynomials with coefficients in a finite set -/

/-- Over any semiring only finitely many polynomials have degree at most `D` and all
coefficients in a given finite set. -/
theorem finite_setOf_natDegree_le_coeff_mem {R : Type*} [Semiring R] {S : Set R}
    (hS : S.Finite) (D : ℕ) :
    {p : R[X] | p.natDegree ≤ D ∧ ∀ i, p.coeff i ∈ S}.Finite := by
  set T := {p : R[X] | p.natDegree ≤ D ∧ ∀ i, p.coeff i ∈ S}
  have : Finite S := hS.to_subtype
  have : Finite T := by
    refine Finite.of_injective
      (fun p : T ↦ fun i : Fin (D + 1) ↦ (⟨(p : R[X]).coeff i, p.2.2 i⟩ : S)) ?_
    intro p q h
    refine Subtype.ext ?_
    ext n
    by_cases hn : n < D + 1
    · exact congrArg Subtype.val (congrFun h ⟨n, hn⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by have := p.2.1; omega),
        coeff_eq_zero_of_natDegree_lt (by have := q.2.1; omega)]
  exact Set.toFinite T

/-! ### Northcott on the function field -/

section FF

variable {F : Type*} [Field F] [Algebra k F]

/-- A nonzero function lies in the Riemann-Roch space of its pole divisor. -/
theorem mem_riemannRochSpace_poles (hF : IsFunctionField k F) {x : F} (hx : x ≠ 0) :
    x ∈ riemannRochSpace (Divisor.poles hF (Units.mk0 x hx)) := by
  rw [mem_riemannRochSpace_iff_neg_le_ord hx]
  intro P
  rw [Divisor.coeff_poles, Units.val_mk0]
  omega

/-- Over a finite constant field every Riemann-Roch space is a finite set. -/
theorem finite_riemannRochSpace (hF : IsFunctionField k F) [Finite k] (D : Divisor k F) :
    (riemannRochSpace D : Set F).Finite := by
  have := finiteDimensional_riemannRochSpace hF D
  have : Finite (riemannRochSpace D) := Module.finite_of_finite k
  exact Set.toFinite _

/-- Over a finite constant field only finitely many functions have a pole divisor of degree at
most `n`. -/
theorem finite_setOf_degree_poles_le (hF : IsFunctionField k F) [Finite k] (n : ℕ) :
    {x : F | ∀ hx : x ≠ 0, Divisor.degree (Divisor.poles hF (Units.mk0 x hx)) ≤ n}.Finite := by
  refine ((Divisor.finite_setOf_nonneg_degree_le hF n).biUnion
    fun D _ ↦ finite_riemannRochSpace hF D).subset ?_
  intro x hx
  by_cases h0 : x = 0
  · refine Set.mem_biUnion (x := 0) ⟨le_rfl, ?_⟩ ?_
    · simp
    · rw [h0]; exact (riemannRochSpace 0).zero_mem
  · exact Set.mem_biUnion ⟨Divisor.poles_nonneg hF _, hx h0⟩ (mem_riemannRochSpace_poles hF h0)

/-- **Northcott on `F`.** Over a finite constant field only finitely many functions have height
at most `B`. -/
theorem finite_ffLogHeight_le (hF : IsFunctionField k F) [Finite k] (c : ℝ) (hc : 1 < c)
    (B : ℝ) : {x : F | ffLogHeight hF c hc x ≤ B}.Finite := by
  refine (finite_setOf_degree_poles_le hF (⌊B / Real.log c⌋).toNat).subset ?_
  intro x hx hx0
  have hlog : 0 < Real.log c := Real.log_pos hc
  have h := hx
  simp only [Set.mem_ofPred_eq, ffLogHeight] at h
  rw [logHeight₁_eq_degree_poles hF c hc hx0] at h
  have h1 : (Divisor.degree (Divisor.poles hF (Units.mk0 x hx0)) : ℝ) ≤ B / Real.log c := by
    rw [le_div_iff₀ hlog]; linarith
  have h2 := Int.le_floor.mpr h1
  exact h2.trans (Int.self_le_toNat _)

/-- The height `h_F` on a function field over a finite field is a Northcott function. -/
theorem northcott_ffLogHeight (hF : IsFunctionField k F) [Finite k] (c : ℝ) (hc : 1 < c) :
    Northcott (ffLogHeight hF c hc) :=
  ⟨finite_ffLogHeight_le hF c hc⟩

end FF

/-! ### Heights of symmetric functions -/

section Symmetric

variable {F Kb : Type*} [Field F] [Field Kb] [Algebra k F] [Algebra k Kb] [Algebra F Kb]
  [IsScalarTower k F Kb] [Algebra.IsAlgebraic F Kb]
variable (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)

theorem absLogHeight_multiset_sum_le (s : Multiset Kb) :
    absLogHeight hF c hc s.sum ≤ (s.map (absLogHeight hF c hc)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (absLogHeight_add_le hF c hc _ _).trans (by gcongr)

theorem absLogHeight_multiset_prod_le (s : Multiset Kb) :
    absLogHeight hF c hc s.prod ≤ (s.map (absLogHeight hF c hc)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (absLogHeight_mul_le hF c hc _ _).trans (by gcongr)

/-- If every element of the multiset `s` has height at most `H`, then the `n`-th elementary
symmetric function of `s` has height at most `C(|s|, n) · n · H`. -/
theorem absLogHeight_esymm_le (s : Multiset Kb) (n : ℕ) {H : ℝ}
    (hs : ∀ a ∈ s, absLogHeight hF c hc a ≤ H) :
    absLogHeight hF c hc (s.esymm n) ≤ (Multiset.card s).choose n * (n * H) := by
  rw [Multiset.esymm]
  refine (absLogHeight_multiset_sum_le hF c hc _).trans ?_
  have hbound : ∀ y ∈ ((s.powersetCard n).map Multiset.prod).map (absLogHeight hF c hc),
      y ≤ n * H := by
    intro y hy
    simp only [Multiset.map_map, Function.comp_apply, Multiset.mem_map] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Multiset.mem_powersetCard] at ht
    refine (absLogHeight_multiset_prod_le hF c hc t).trans ?_
    have := Multiset.sum_le_card_nsmul (t.map (absLogHeight hF c hc)) H (by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      exact hs a (Multiset.mem_of_le ht.1 ha))
    rw [Multiset.card_map, ht.2, nsmul_eq_mul] at this
    exact this
  have := Multiset.sum_le_card_nsmul _ _ hbound
  rw [Multiset.card_map, Multiset.card_map, Multiset.card_powersetCard, nsmul_eq_mul] at this
  exact this

end Symmetric

/-! ### Northcott on `Kb` -/

section Absolute

variable {F Kb : Type*} [Field F] [Field Kb] [Algebra k F] [Algebra k Kb] [Algebra F Kb]
  [IsScalarTower k F Kb]
variable (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)

/-- Every root of the minimal polynomial of `x` in an extension `Ω` of `F` is `F`-conjugate to
`x`, so it has the same height. -/
theorem absLogHeight_mem_aroots_minpoly {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra F Ω]
    [IsScalarTower k F Ω] {x : Kb} (hx : IsAlgebraic F x) {α : Ω}
    (hα : α ∈ (minpoly F x).aroots Ω) :
    absLogHeight hF c hc α = absLogHeight hF c hc x := by
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  set φ := (algHomAdjoinIntegralEquiv F (K := Ω) hx.isIntegral).symm ⟨α, hα⟩
  have hφ : φ (AdjoinSimple.gen F x) = α :=
    algHomAdjoinIntegralEquiv_symm_apply_gen F hx.isIntegral ⟨α, hα⟩
  rw [← hφ, absLogHeight_algHom hF c hc φ, ← absLogHeight_eq hF c hc F⟮x⟯]
  rfl

/-- **Heights of the coefficients of a minimal polynomial.** If `x` is algebraic over `F` with
minimal polynomial `p` of degree `d`, then every coefficient `a` of `p` satisfies
`h_F(a) ≤ 2^d · d · h(x)`. -/
theorem ffLogHeight_coeff_minpoly_le {x : Kb} (hx : IsAlgebraic F x) (i : ℕ) :
    ffLogHeight hF c hc ((minpoly F x).coeff i) ≤
      2 ^ (minpoly F x).natDegree *
        ((minpoly F x).natDegree * absLogHeight hF c hc x) := by
  set p := minpoly F x with hp
  set d := p.natDegree
  have hH := absLogHeight_nonneg hF c hc x
  have hRHS : 0 ≤ (2 : ℝ) ^ d * (d * absLogHeight hF c hc x) := by positivity
  by_cases hi : i ≤ d
  swap
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simpa [ffLogHeight] using hRHS
  let Ω := AlgebraicClosure F
  have hmonic : (p.map (algebraMap F Ω)).Monic := (minpoly.monic hx.isIntegral).map _
  have hdeg : (p.map (algebraMap F Ω)).natDegree = d := natDegree_map _
  rw [← absLogHeight_algebraMap hF c hc (Kb := Ω), ← coeff_map,
    coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (by rwa [hdeg]), hmonic.leadingCoeff,
    one_mul, hdeg]
  refine (absLogHeight_mul_le hF c hc _ _).trans ?_
  rw [absLogHeight_pow, absLogHeight_neg, absLogHeight_one, mul_zero, zero_add]
  have hroots : ∀ α ∈ (p.map (algebraMap F Ω)).roots,
      absLogHeight hF c hc α ≤ absLogHeight hF c hc x := fun α hα ↦
    (absLogHeight_mem_aroots_minpoly hF c hc hx hα).le
  refine (absLogHeight_esymm_le hF c hc _ _ hroots).trans ?_
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits _), hdeg]
  have h1 : ((d.choose (d - i) : ℕ) : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.choose_le_two_pow _ _
  have h2 : ((d - i : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  have h3 : (0 : ℝ) ≤ (d - i : ℕ) * absLogHeight hF c hc x := by positivity
  calc ((d.choose (d - i) : ℕ) : ℝ) * ((d - i : ℕ) * absLogHeight hF c hc x)
      ≤ 2 ^ d * ((d - i : ℕ) * absLogHeight hF c hc x) := by gcongr
    _ ≤ 2 ^ d * (d * absLogHeight hF c hc x) := by gcongr

variable [Finite k]

/-- **Northcott's theorem over a function field with finite constant field.** For every degree
bound `D` and height bound `B`, only finitely many `x ∈ Kb` are algebraic over `F` of degree at
most `D` and have absolute height at most `B`. -/
theorem finite_absLogHeight_le (D : ℕ) (B : ℝ) :
    {x : Kb | IsAlgebraic F x ∧ (minpoly F x).natDegree ≤ D ∧
      absLogHeight hF c hc x ≤ B}.Finite := by
  set S := {a : F | ffLogHeight hF c hc a ≤ 2 ^ D * (D * max B 0)}
  set T := {p : F[X] | p.natDegree ≤ D ∧ ∀ i, p.coeff i ∈ S}
  have hT : T.Finite :=
    finite_setOf_natDegree_le_coeff_mem (finite_ffLogHeight_le hF c hc _) D
  refine (hT.biUnion fun p _ ↦ (p.aroots Kb).finite_toSet).subset ?_
  rintro x ⟨hx, hD, hB⟩
  refine Set.mem_biUnion (x := minpoly F x) ⟨hD, fun i ↦ ?_⟩ ?_
  · refine (ffLogHeight_coeff_minpoly_le hF c hc hx i).trans ?_
    have hH := absLogHeight_nonneg hF c hc x
    have hB' : absLogHeight hF c hc x ≤ max B 0 := hB.trans (le_max_left _ _)
    have hD' : ((minpoly F x).natDegree : ℝ) ≤ D := by exact_mod_cast hD
    calc (2 : ℝ) ^ (minpoly F x).natDegree * ((minpoly F x).natDegree * absLogHeight hF c hc x)
        ≤ 2 ^ D * ((minpoly F x).natDegree * absLogHeight hF c hc x) := by
          gcongr
          · norm_num
      _ ≤ 2 ^ D * (D * max B 0) := by gcongr
  · rw [Set.mem_ofPred_eq, mem_aroots]
    exact ⟨minpoly.ne_zero hx.isIntegral, minpoly.aeval F x⟩

/-- **Northcott's theorem**, with the degree `[F(x) : F]` in place of the degree of the minimal
polynomial. -/
theorem finite_absLogHeight_finrank_le (D : ℕ) (B : ℝ) :
    {x : Kb | IsAlgebraic F x ∧ finrank F F⟮x⟯ ≤ D ∧ absLogHeight hF c hc x ≤ B}.Finite := by
  refine (finite_absLogHeight_le hF c hc D B).subset ?_
  rintro x ⟨hx, hD, hB⟩
  exact ⟨hx, (adjoin.finrank hx.isIntegral) ▸ hD, hB⟩

/-- In a fixed finite extension `F ⊆ K ⊆ Kb` only finitely many elements have height at most
`B`. -/
theorem finite_absLogHeight_le_of_le (K : IntermediateField F Kb) [FiniteDimensional F K]
    (B : ℝ) : {x : Kb | x ∈ K ∧ absLogHeight hF c hc x ≤ B}.Finite := by
  refine (finite_absLogHeight_le hF c hc (finrank F K) B).subset ?_
  rintro x ⟨hxK, hB⟩
  set y : K := ⟨x, hxK⟩
  have hy : (y : Kb) = x := rfl
  rw [← hy] at hB ⊢
  refine ⟨isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic y), ?_, hB⟩
  rw [← minpoly_eq]
  exact minpoly.natDegree_le y

end Absolute

/-! ### Northcott on `\overline{𝔽_q(T)}` -/

section RatFunc

variable (Fq Kb : Type*) [Field Fq] [Fintype Fq] [Field Kb] [Algebra Fq Kb]
  [Algebra (RatFunc Fq) Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

/-- **Northcott on `\overline{𝔽_q(T)}`.** Only finitely many `x` algebraic over `𝔽_q(T)` have
degree at most `D` and standard absolute height at most `B`. -/
theorem finite_ratFuncAbsLogHeight_le (D : ℕ) (B : ℝ) :
    {x : Kb | IsAlgebraic (RatFunc Fq) x ∧ (minpoly (RatFunc Fq) x).natDegree ≤ D ∧
      ratFuncAbsLogHeight Fq Kb x ≤ B}.Finite :=
  finite_absLogHeight_le _ _ _ D B

end RatFunc

end ZilberPink.Infra.FFHeight
