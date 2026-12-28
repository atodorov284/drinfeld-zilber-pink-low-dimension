module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.FunctionField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.Tower

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The absolute height over an algebraic function field

Gap item H1(b) of `goals/full-zilber-pink/INFRA.md` (task T2), built on task T1
(`ZilberPink.Infra.Height.FunctionField`).

Let `F / k` be an algebraic function field of one variable and let `c > 1`. Task T1 gives every
finite extension `K / F` the height `h_K(x) = log c · deg (x)_∞` attached to the places of `K / k`
(`ZilberPink.Infra.FFHeight.admissibleAbsValues`), which is not normalized by `[K : F]`. For a
field `Kb` containing `F` the *absolute logarithmic height* of an element `x ∈ Kb` algebraic over
`F` is `h(x) = h_{F(x)}(x) / [F(x) : F]`.

The key fact is `logHeight₁_algebraMap`: for a finite extension `L / K` of function fields
`h_L(x) = [L : K] · h_K(x)`. It follows from `h_K(x) = log c · [K : k(x)]` (T1,
`logHeight₁_eq_finrank`) and the tower law. Consequently `h(f x) = h_K(x) / [K : F]` for every
finite extension `K / F` and every `F`-embedding `f : K → Kb` (`absLogHeight_algHom`), so the
absolute height does not depend on the field of definition, and it is invariant under
`F`-automorphisms of `Kb` (`absLogHeight_algEquiv`). The usual rules `h(xy) ≤ h(x) + h(y)`,
`h(x + y) ≤ h(x) + h(y)`, `h(x^n) = n h(x)`, `h(x⁻¹) = h(x)` follow from the corresponding rules of
Mathlib's `Height.logHeight₁` in the field `F(x, y)` (there are no archimedean places).

For `F = 𝔽_q(T)` and `c = q` this is the standard absolute height on `k̄ = \overline{𝔽_q(T)}`
(`ratFuncAbsLogHeight`), with `h(T) = log q`.

## Main definitions and results

* `ZilberPink.Infra.FFHeight.ffLogHeight hF c hc x`: the height `h_F(x)` of T1 as a function.
* `logHeight₁_algebraMap`: `h_L(x) = [L : K] · h_K(x)`, and `logHeight₁_algEquiv`.
* `ZilberPink.Infra.FFHeight.absLogHeight hF c hc x`: the absolute logarithmic height on `Kb`.
* `absLogHeight_algHom`, `absLogHeight_eq`: independence of the field of definition.
* `absLogHeight_algEquiv`, `absLogHeight_map`: Galois invariance, invariance under `F`-embeddings.
* `absLogHeight_algebraMap`: on `F` the absolute height is `h_F`.
* `absLogHeight_pos`, `absLogHeight_eq_zero_iff`: `h(x) = 0` exactly for `x` algebraic over `k`.
* `absLogHeight_mul_le`, `absLogHeight_add_le`, `absLogHeight_sub_le`, `absLogHeight_pow`,
  `absLogHeight_inv`, `absLogHeight_neg`, `absLogHeight_div_le`, `absLogHeight_zpow`,
  `absLogHeight_sum_le`, `absLogHeight_prod_le`.
* `absLogHeight_eq_zero_of_isAlgebraic`: constants have height zero.
* `ratFuncAbsLogHeight`, `ratFuncAbsLogHeight_X`: the case `F = 𝔽_q(T)`.
-/

namespace ZilberPink.Infra.FFHeight

open TauCeti Height IntermediateField Module

variable {k : Type*} [Field k]

/-! ### The height on a function field as a function -/

section FF

variable {F : Type*} [Field F] [Algebra k F]

theorem ffLogHeight_nonneg (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) (x : F) :
    0 ≤ ffLogHeight hF c hc x :=
  @zero_le_logHeight₁ F _ (admissibleAbsValues hF c hc) x

theorem totalWeight_admissibleAbsValues (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) :
    @totalWeight F _ (admissibleAbsValues hF c hc) = 0 := rfl

theorem ffLogHeight_eq_finrank (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) {x : F}
    (hx : Transcendental k x) :
    ffLogHeight hF c hc x = Real.log c * finrank k⟮x⟯ F :=
  logHeight₁_eq_finrank hF c hc hx

theorem ffLogHeight_eq_zero_of_isAlgebraic (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)
    {x : F} (hx : IsAlgebraic k x) : ffLogHeight hF c hc x = 0 :=
  logHeight₁_eq_zero_of_isAlgebraic hF c hc hx

end FF

/-! ### Behaviour under finite extensions -/

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra k K] [Algebra k L]

/-- `[L : k(f x)] = [K : k(x)] · [L : K]` for a tower `k ⊆ K ⊆ L`. -/
theorem finrank_adjoin_algebraMap [Algebra K L] [IsScalarTower k K L] (x : K) :
    finrank k⟮algebraMap K L x⟯ L = finrank k⟮x⟯ K * finrank K L := by
  set f : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  have hmap : (k⟮x⟯).map f = k⟮algebraMap K L x⟯ := by
    rw [adjoin_map, Set.image_singleton]; rfl
  let i : k⟮x⟯ ≃+* k⟮algebraMap K L x⟯ :=
    ((k⟮x⟯).equivMap f).toRingEquiv.trans (equivOfEq hmap).toRingEquiv
  rw [Module.finrank_mul_finrank]
  refine (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl L) ?_).symm
  ext e
  rfl

/-- **Heights in finite extensions.** For a tower of algebraic function fields `K ⊆ L` over `k`,
`h_L(x) = [L : K] · h_K(x)`. -/
theorem logHeight₁_algebraMap [Algebra K L] [IsScalarTower k K L] (hK : IsFunctionField k K)
    (hL : IsFunctionField k L) (c : ℝ) (hc : 1 < c) (x : K) :
    ffLogHeight hL c hc (algebraMap K L x) = finrank K L * ffLogHeight hK c hc x := by
  by_cases hx : IsAlgebraic k x
  · have hx' : IsAlgebraic k (algebraMap K L x) := hx.algebraMap
    rw [ffLogHeight_eq_zero_of_isAlgebraic hK c hc hx,
      ffLogHeight_eq_zero_of_isAlgebraic hL c hc hx', mul_zero]
  · have hx' : Transcendental k (algebraMap K L x) :=
      (transcendental_algebraMap_iff (algebraMap K L).injective).mpr hx
    rw [ffLogHeight_eq_finrank hK c hc hx, ffLogHeight_eq_finrank hL c hc hx',
      finrank_adjoin_algebraMap]
    push_cast; ring

/-- The height is invariant under `k`-isomorphisms of function fields. -/
theorem logHeight₁_algEquiv (hK : IsFunctionField k K) (hL : IsFunctionField k L) (c : ℝ)
    (hc : 1 < c) (e : K ≃ₐ[k] L) (x : K) :
    ffLogHeight hL c hc (e x) = ffLogHeight hK c hc x := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun a ↦ (e.commutes a).symm
  have h1 : finrank K L = 1 := by
    rw [← Module.finrank_self K]
    exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl K) e.toRingEquiv.symm
      (by ext a; exact (e.symm_apply_apply a).symm)
  have := logHeight₁_algebraMap hK hL c hc x
  rw [h1, Nat.cast_one, one_mul] at this
  exact this

end Extension

/-! ### The absolute height -/

section Absolute

variable {F Kb : Type*} [Field F] [Field Kb] [Algebra k F] [Algebra k Kb] [Algebra F Kb]
  [IsScalarTower k F Kb]

variable (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)

theorem absLogHeight_of_not_isAlgebraic {x : Kb} (hx : ¬ IsAlgebraic F x) :
    absLogHeight hF c hc x = 0 := by
  simp [absLogHeight, hx]

theorem absLogHeight_nonneg (x : Kb) : 0 ≤ absLogHeight hF c hc x := by
  rw [absLogHeight]
  split_ifs
  · exact div_nonneg (ffLogHeight_nonneg _ c hc _) (Nat.cast_nonneg _)
  · exact le_rfl

/-- **Independence of the field of definition.** For every finite extension `K / F` and every
`F`-embedding `f : K → Kb`, `h(f x) = h_K(x) / [K : F]`. -/
theorem absLogHeight_algHom {K : Type*} [Field K] [Algebra k K] [Algebra F K]
    [IsScalarTower k F K] [FiniteDimensional F K] (f : K →ₐ[F] Kb) (x : K) :
    absLogHeight hF c hc (f x) =
      ffLogHeight (hF.finite_extension (E := K)) c hc x / finrank F K := by
  have hxint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hy : IsAlgebraic F (f x) := (hxint.map f).isAlgebraic
  have : FiniteDimensional F F⟮f x⟯ := adjoin.finiteDimensional (hxint.map f)
  have hle : F⟮f x⟯ ≤ f.fieldRange := by
    rw [adjoin_simple_le_iff]; exact ⟨x, rfl⟩
  let g : F⟮f x⟯ →ₐ[F] K := (AlgEquiv.ofInjectiveField f).symm.toAlgHom.comp (inclusion hle)
  have hfg : ∀ e, f (g e) = e := fun e ↦
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField f).apply_symm_apply (inclusion hle e))
  let _ : Algebra F⟮f x⟯ K := g.toRingHom.toAlgebra
  have : IsScalarTower F F⟮f x⟯ K := IsScalarTower.of_algebraMap_eq fun a ↦ (g.commutes a).symm
  have : IsScalarTower k F⟮f x⟯ K := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F F⟮f x⟯, IsScalarTower.algebraMap_apply k F K]
    exact (g.commutes _).symm
  have hgx : g (AdjoinSimple.gen F (f x)) = x := f.toRingHom.injective
    ((hfg (AdjoinSimple.gen F (f x))).trans rfl)
  have key := logHeight₁_algebraMap (k := k) (hF.finite_extension (E := F⟮f x⟯))
    (hF.finite_extension (E := K)) c hc (AdjoinSimple.gen F (f x))
  change ffLogHeight _ c hc (g _) = _ at key
  rw [hgx] at key
  have htower := Module.finrank_mul_finrank F F⟮f x⟯ K
  have : FiniteDimensional F⟮f x⟯ K := Module.Finite.of_restrictScalars_finite F _ K
  have hne : (finrank F⟮f x⟯ K : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos).ne'
  have hne' : (finrank F F⟮f x⟯ : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos).ne'
  rw [absLogHeight, dite_eq_left_of_eq_true (eq_true hy), key, ← htower]
  push_cast
  field_simp

/-- **Independence of the field of definition**, for intermediate fields: for every finite
extension `F ⊆ K ⊆ Kb` and `x ∈ K`, `h(x) = h_K(x) / [K : F]`. -/
theorem absLogHeight_eq (K : IntermediateField F Kb) [FiniteDimensional F K] (x : K) :
    absLogHeight hF c hc (x : Kb) =
      ffLogHeight (hF.finite_extension (E := K)) c hc x / finrank F K :=
  absLogHeight_algHom hF c hc K.val x

/-- On `F` itself the absolute height is the height of `F`. -/
theorem absLogHeight_algebraMap (a : F) :
    absLogHeight hF c hc (algebraMap F Kb a) = ffLogHeight hF c hc a := by
  have h := absLogHeight_algHom hF c hc (Algebra.ofId F Kb) a
  rw [Module.finrank_self, Nat.cast_one, div_one] at h
  exact h

/-- More generally, `F`-embeddings preserve the absolute height. -/
theorem absLogHeight_map {Kb' : Type*} [Field Kb'] [Algebra k Kb'] [Algebra F Kb']
    [IsScalarTower k F Kb'] (σ : Kb →ₐ[F] Kb') (x : Kb) :
    absLogHeight hF c hc (σ x) = absLogHeight hF c hc x := by
  by_cases hx : IsAlgebraic F x
  · have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
    have h1 := absLogHeight_algHom hF c hc (σ.comp (F⟮x⟯).val) (AdjoinSimple.gen F x)
    have h2 := absLogHeight_algHom hF c hc (F⟮x⟯).val (AdjoinSimple.gen F x)
    exact h1.trans h2.symm
  · have hσx : ¬ IsAlgebraic F (σ x) := by
      rwa [isAlgebraic_algHom_iff σ σ.injective]
    rw [absLogHeight_of_not_isAlgebraic hF c hc hx,
      absLogHeight_of_not_isAlgebraic hF c hc hσx]

/-- **Galois invariance.** `h(σ x) = h(x)` for every `F`-automorphism `σ` of `Kb`. -/
theorem absLogHeight_algEquiv (σ : Kb ≃ₐ[F] Kb) (x : Kb) :
    absLogHeight hF c hc (σ x) = absLogHeight hF c hc x :=
  absLogHeight_map hF c hc σ.toAlgHom x

/-- Elements algebraic over the constant field `k` have height zero. -/
theorem absLogHeight_eq_zero_of_isAlgebraic {x : Kb} (hx : IsAlgebraic k x) :
    absLogHeight hF c hc x = 0 := by
  by_cases hxF : IsAlgebraic F x
  · have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hxF.isIntegral
    refine (absLogHeight_eq hF c hc F⟮x⟯ (AdjoinSimple.gen F x)).trans ?_
    have : IsScalarTower k F⟮x⟯ Kb := IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k F F⟮x⟯ a, IsScalarTower.algebraMap_apply k F Kb a]
      rfl
    have hk : IsAlgebraic k (AdjoinSimple.gen F x) :=
      (isAlgebraic_algebraMap_iff (algebraMap F⟮x⟯ Kb).injective).mp hx
    rw [ffLogHeight_eq_zero_of_isAlgebraic _ c hc hk, zero_div]
  · exact absLogHeight_of_not_isAlgebraic hF c hc hxF

/-- Elements algebraic over `F` and transcendental over `k` have positive height. -/
theorem absLogHeight_pos {x : Kb} (hxF : IsAlgebraic F x) (hx : Transcendental k x) :
    0 < absLogHeight hF c hc x := by
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hxF.isIntegral
  refine lt_of_lt_of_eq ?_ (absLogHeight_eq hF c hc F⟮x⟯ (AdjoinSimple.gen F x)).symm
  have : IsScalarTower k F⟮x⟯ Kb := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F F⟮x⟯ a, IsScalarTower.algebraMap_apply k F Kb a]
    rfl
  have hk : Transcendental k (AdjoinSimple.gen F x) :=
    (transcendental_algebraMap_iff (algebraMap F⟮x⟯ Kb).injective).mp hx
  have hE := hF.finite_extension (E := F⟮x⟯)
  have := hE.finiteDimensional_adjoin hk
  rw [ffLogHeight_eq_finrank hE c hc hk]
  have h1 : (0 : ℝ) < finrank k⟮AdjoinSimple.gen F x⟯ F⟮x⟯ := by
    exact_mod_cast Module.finrank_pos
  have h2 : (0 : ℝ) < finrank F F⟮x⟯ := by exact_mod_cast Module.finrank_pos
  have h3 : 0 < Real.log c := Real.log_pos hc
  positivity

/-- For `x` algebraic over `F`, `h(x) = 0` if and only if `x` is algebraic over the constant
field `k` (the function field analogue of Kronecker's theorem). -/
theorem absLogHeight_eq_zero_iff {x : Kb} (hxF : IsAlgebraic F x) :
    absLogHeight hF c hc x = 0 ↔ IsAlgebraic k x := by
  refine ⟨fun h ↦ ?_, absLogHeight_eq_zero_of_isAlgebraic hF c hc⟩
  by_contra hx
  exact (absLogHeight_pos hF c hc hxF hx).ne' h

@[simp] theorem absLogHeight_zero : absLogHeight hF c hc (0 : Kb) = 0 :=
  absLogHeight_eq_zero_of_isAlgebraic hF c hc isAlgebraic_zero

@[simp] theorem absLogHeight_one : absLogHeight hF c hc (1 : Kb) = 0 :=
  absLogHeight_eq_zero_of_isAlgebraic hF c hc isAlgebraic_one

/-! ### The basic rules -/

/-- The absolute height of an element of a finite extension `K / F` inside `Kb`. -/
theorem absLogHeight_of_mem (K : IntermediateField F Kb) [FiniteDimensional F K] {x : Kb}
    (hx : x ∈ K) :
    absLogHeight hF c hc x =
      ffLogHeight (hF.finite_extension (E := K)) c hc ⟨x, hx⟩ / finrank F K :=
  absLogHeight_eq hF c hc K ⟨x, hx⟩

variable [Algebra.IsAlgebraic F Kb]

omit [IsScalarTower k F Kb] in
/-- Two elements of `Kb` lie in a common finite extension of `F`. -/
theorem exists_finiteDimensional_mem (x y : Kb) :
    ∃ K : IntermediateField F Kb, FiniteDimensional F K ∧ x ∈ K ∧ y ∈ K :=
  ⟨adjoin F {x, y}, finiteDimensional_adjoin fun z _ ↦ Algebra.IsIntegral.isIntegral z,
    subset_adjoin F _ (by simp), subset_adjoin F _ (by simp)⟩

theorem absLogHeight_mul_le (x y : Kb) :
    absLogHeight hF c hc (x * y) ≤ absLogHeight hF c hc x + absLogHeight hF c hc y := by
  obtain ⟨K, _, hx, hy⟩ := exists_finiteDimensional_mem (F := F) x y
  rw [absLogHeight_of_mem hF c hc K (mul_mem hx hy), absLogHeight_of_mem hF c hc K hx,
    absLogHeight_of_mem hF c hc K hy, ← add_div]
  gcongr
  exact @logHeight₁_mul_le K _ (admissibleAbsValues _ c hc) ⟨x, hx⟩ ⟨y, hy⟩

theorem absLogHeight_add_le (x y : Kb) :
    absLogHeight hF c hc (x + y) ≤ absLogHeight hF c hc x + absLogHeight hF c hc y := by
  obtain ⟨K, _, hx, hy⟩ := exists_finiteDimensional_mem (F := F) x y
  rw [absLogHeight_of_mem hF c hc K (add_mem hx hy), absLogHeight_of_mem hF c hc K hx,
    absLogHeight_of_mem hF c hc K hy, ← add_div]
  gcongr
  have h := @logHeight₁_add_le K _ (admissibleAbsValues (hF.finite_extension (E := K)) c hc)
    ⟨x, hx⟩ ⟨y, hy⟩
  rw [totalWeight_admissibleAbsValues, Nat.cast_zero, zero_mul, zero_add] at h
  exact h

@[simp] theorem absLogHeight_neg (x : Kb) : absLogHeight hF c hc (-x) = absLogHeight hF c hc x := by
  obtain ⟨K, _, hx, -⟩ := exists_finiteDimensional_mem (F := F) x x
  rw [absLogHeight_of_mem hF c hc K (neg_mem hx), absLogHeight_of_mem hF c hc K hx]
  congr 1
  exact @logHeight₁_neg K _ (admissibleAbsValues _ c hc) ⟨x, hx⟩

theorem absLogHeight_sub_le (x y : Kb) :
    absLogHeight hF c hc (x - y) ≤ absLogHeight hF c hc x + absLogHeight hF c hc y := by
  rw [sub_eq_add_neg, ← absLogHeight_neg hF c hc y]
  exact absLogHeight_add_le hF c hc x (-y)

@[simp] theorem absLogHeight_inv (x : Kb) :
    absLogHeight hF c hc x⁻¹ = absLogHeight hF c hc x := by
  obtain ⟨K, _, hx, -⟩ := exists_finiteDimensional_mem (F := F) x x
  rw [absLogHeight_of_mem hF c hc K (inv_mem hx), absLogHeight_of_mem hF c hc K hx]
  congr 1
  exact @logHeight₁_inv K _ (admissibleAbsValues _ c hc) ⟨x, hx⟩

theorem absLogHeight_div_le (x y : Kb) :
    absLogHeight hF c hc (x / y) ≤ absLogHeight hF c hc x + absLogHeight hF c hc y := by
  rw [div_eq_mul_inv, ← absLogHeight_inv hF c hc y]
  exact absLogHeight_mul_le hF c hc x y⁻¹

@[simp] theorem absLogHeight_pow (x : Kb) (n : ℕ) :
    absLogHeight hF c hc (x ^ n) = n * absLogHeight hF c hc x := by
  obtain ⟨K, _, hx, -⟩ := exists_finiteDimensional_mem (F := F) x x
  rw [absLogHeight_of_mem hF c hc K (pow_mem hx n), absLogHeight_of_mem hF c hc K hx,
    ← mul_div_assoc]
  congr 1
  exact @logHeight₁_pow K _ (admissibleAbsValues _ c hc) ⟨x, hx⟩ n

theorem absLogHeight_zpow (x : Kb) (n : ℤ) :
    absLogHeight hF c hc (x ^ n) = n.natAbs * absLogHeight hF c hc x := by
  obtain ⟨K, _, hx, -⟩ := exists_finiteDimensional_mem (F := F) x x
  rw [absLogHeight_of_mem hF c hc K (zpow_mem hx n), absLogHeight_of_mem hF c hc K hx,
    ← mul_div_assoc]
  congr 1
  exact @logHeight₁_zpow K _ (admissibleAbsValues _ c hc) ⟨x, hx⟩ n

theorem absLogHeight_sum_le {ι : Type*} (s : Finset ι) (x : ι → Kb) :
    absLogHeight hF c hc (∑ i ∈ s, x i) ≤ ∑ i ∈ s, absLogHeight hF c hc (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (absLogHeight_add_le hF c hc _ _).trans (by gcongr)

theorem absLogHeight_prod_le {ι : Type*} (s : Finset ι) (x : ι → Kb) :
    absLogHeight hF c hc (∏ i ∈ s, x i) ≤ ∑ i ∈ s, absLogHeight hF c hc (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (absLogHeight_mul_le hF c hc _ _).trans (by gcongr)

end Absolute

/-! ### The absolute height on `\overline{𝔽_q(T)}` -/

section RatFunc

variable (Fq Kb : Type*) [Field Fq] [Fintype Fq] [Field Kb] [Algebra Fq Kb]
  [Algebra (RatFunc Fq) Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

/-- `h(T) = log q`. -/
theorem ratFuncAbsLogHeight_X :
    ratFuncAbsLogHeight Fq Kb (algebraMap (RatFunc Fq) Kb RatFunc.X) =
      Real.log (Fintype.card Fq) := by
  rw [ratFuncAbsLogHeight, absLogHeight_algebraMap,
    ffLogHeight_eq_finrank _ _ _ RatFunc.transcendental_X, RatFunc.adjoin_X,
    IntermediateField.finrank_top, Nat.cast_one, mul_one]

end RatFunc

end ZilberPink.Infra.FFHeight
