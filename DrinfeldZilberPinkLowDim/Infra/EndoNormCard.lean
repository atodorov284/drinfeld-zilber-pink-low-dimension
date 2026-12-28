module

public import DrinfeldZilberPinkLowDim.Infra.EndoHeight
public import DrinfeldZilberPinkLowDim.Infra.FrobCharPoly
public import DrinfeldZilberPinkLowDim.Infra.IntClosureFinite

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `q^{deg_τ ψ_b} = #(B/bB)^D` for the maximal order `B = End ψ`

Infrastructure for `ReducedChi.endo_tauDeg_card`. Let `E = E_ψ`, `n = [E:k]`, `r = D n`, and
for `0 ≠ x ∈ E` let `d(x) = deg N_{E/k}(x)`, so `|x| = q^{d(x)/n}` (`absE`).

1. *`τ`-degrees* (`tauDeg_mul_finrank`): for `0 ≠ b ∈ B` of `τ`-degree `e`, `e n = d(b) r`.
   The upper bound `q^e ≤ |b|^r` is `ZilberPinkLowDim.Infra.EndoHeight.card_pow_le_absE_pow`. For the lower bound pick
   `0 ≠ a ∈ A` with `b' = a/b ∈ B` (`B` is the maximal order): `ψ_b ψ_{b'} = ψ_a` has `τ`-degree
   `r deg a` and `d(b) + d(b') = n deg a`, so both upper bounds are equalities.
2. *Index* (`card_quot_eq`): `B` is a finite free `A`-module (`IntClosureFinite.finite`, no
   separability needed), so `#(B/bB) = #(A/N_{B/A}(b)) = q^{deg N_{B/A}(b)}` (index-determinant over the PID
   `A`), and `N_{B/A}(b) = N_{E/k}(b)` (`Algebra.norm_localization`).

Author: `opus-zpl-f9k` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Infra.EndoNormCard

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim Polynomial
open ZilberPinkLowDim.Infra.FrobCharPoly ZilberPinkLowDim.Infra.EndoDegree

noncomputable section

/-! ## 1. General inputs -/

section General

/-- **Index-determinant over a PID** (copy of `Sec9FrobNorm.card_coker_eq_card_quot_det`). -/
theorem card_coker_eq_card_quot_det {R F : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Infinite R] [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] (f : F →ₗ[R] F) (hf : Function.Injective f) :
    Nat.card (F ⧸ LinearMap.range f) = Nat.card (R ⧸ Ideal.span {LinearMap.det f}) := by
  classical
  set N := LinearMap.range f
  let e : F ≃ₗ[R] N := LinearEquiv.ofInjective f hf
  let b := Module.Free.chooseBasis R F
  have h : Module.finrank R N = Module.finrank R F := e.finrank_eq.symm
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let ab := Submodule.smithNormalFormBotBasis b h
  have ab_eq := Submodule.smithNormalFormBotBasis_def b h
  let e' : F ≃ₗ[R] N := b'.equiv ab (Equiv.refl _)
  let g : F →ₗ[R] F := N.subtype ∘ₗ (e' : F →ₗ[R] N)
  have hfe : f = N.subtype ∘ₗ (e : F →ₗ[R] N) := by ext x; rfl
  have hassoc : Associated (LinearMap.det g) (LinearMap.det f) := by
    rw [hfe]; exact LinearMap.associated_det_comp_equiv _ _ _
  have hg : ∀ i, g (b' i) = a i • b' i := by
    intro i
    change ((b'.equiv ab (Equiv.refl _) (b' i) : N) : F) = _
    rw [b'.equiv_apply, Equiv.refl_apply]
    exact ab_eq i
  have hdet : LinearMap.det g = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, hg, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [hij, Matrix.diagonal_apply_eq, Finsupp.single_eq_same]
    · rw [Matrix.diagonal_apply_ne _ hij, Finsupp.single_eq_of_ne hij]
  have hspan : Ideal.span {LinearMap.det f} = ∏ i, Ideal.span {a i} := by
    rw [Ideal.prod_span_singleton, ← hdet]
    exact (Ideal.span_singleton_eq_span_singleton.2 hassoc).symm
  rw [Nat.card_congr (Submodule.quotientEquivPiSpan N b h).toEquiv, Nat.card_pi, hspan,
    ← Ideal.absNorm_eq_natCard, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Ideal.absNorm_eq_natCard]

variable {Fq : Type w} [Field Fq] [Fintype Fq]

/-- `#(𝔽_q[T]/(a)) = q^{deg a}`. -/
theorem card_quot_poly {a : Fq[X]} (ha : a ≠ 0) :
    Nat.card (Fq[X] ⧸ Ideal.span {a}) = Fintype.card Fq ^ a.natDegree := by
  let pb := AdjoinRoot.powerBasis ha
  change Nat.card (AdjoinRoot a) = _
  rw [Nat.card_congr pb.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

variable {Kb : Type v} [Field Kb]

/-- `e` is the top degree of `b`. -/
def IsTop (b : ℕ → Kb) (e : ℕ) : Prop := b e ≠ 0 ∧ ∀ i, e < i → b i = 0

theorem IsTop.unique {b : ℕ → Kb} {e e' : ℕ} (h : IsTop b e) (h' : IsTop b e') : e = e' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.1 (h.2 _ hlt)
  · exact h.1 (h'.2 _ hlt)

theorem exists_top {b : ℕ → Kb} (hfin : ∃ A, ∀ i, A < i → b i = 0) (h0 : b 0 ≠ 0) :
    ∃ e, IsTop b e := by
  classical
  obtain ⟨A, hA⟩ := hfin
  refine ⟨Nat.findGreatest (fun i => b i ≠ 0) A,
    Nat.findGreatest_spec (P := fun i => b i ≠ 0) (Nat.zero_le A) h0, fun i hi => ?_⟩
  by_cases hiA : i ≤ A
  · by_contra h
    exact Nat.findGreatest_is_greatest hi hiA h
  · exact hA i (by omega)

theorem isTop_addCompG {a b : ℕ → Kb} {ea eb : ℕ} (ha : IsTop a ea) (hb : IsTop b eb) :
    IsTop (addCompG (Fintype.card Fq) a b) (ea + eb) := by
  constructor
  · unfold addCompG
    rw [Finset.sum_eq_single ea]
    · rw [Nat.add_sub_cancel_left]
      exact mul_ne_zero ha.1 (pow_ne_zero _ hb.1)
    · intro i _ hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rw [hb.2 (ea + eb - i) (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero),
          mul_zero]
      · rw [ha.2 i hlt, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro n hn
    unfold addCompG
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hia : ea < i
    · rw [ha.2 i hia, zero_mul]
    · rw [hb.2 (n - i) (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

end General

/-! ## 2. The maximal order `B` -/

section Concrete

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

/-- `B = ∂ End ψ ⊆ E_ψ`. -/
def toE : endDiffSubring ψ hs →+* endField ψ :=
  (endDiffSubring ψ hs).subtype.codRestrict (endField ψ)
    fun b => IntermediateField.subset_adjoin _ _ b.2

/-- `B → E`. -/
def algBE : Algebra (endDiffSubring ψ hs) (endField ψ) := (toE ψ hs).toAlgebra

/-- `A → B`. -/
def algAB : Algebra (Polynomial Fq) (endDiffSubring ψ hs) := (polyD ψ hs).toAlgebra

/-- `A → E`. -/
def algAE : Algebra (Polynomial Fq) (endField ψ) :=
  ((algebraMap (RatFunc Fq) (endField ψ)).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra

attribute [local instance] algBE algAB algAE

theorem tower_AKE : IsScalarTower (Polynomial Fq) (RatFunc Fq) (endField ψ) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem tower_ABE : IsScalarTower (Polynomial Fq) (endDiffSubring ψ hs) (endField ψ) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] tower_AKE tower_ABE

variable [IsAlgClosed Kb]

/-- `B` is the integral closure of `A` in `E` (copy of `Sec9Intertwiner.endDiff_isIntegralClosure`). -/
theorem isIntegralClosure (hmψ : IsMaxOrder ψ) :
    IsIntegralClosure (endDiffSubring ψ hs) (Polynomial Fq) (endField ψ) := by
  classical
  have hval : ∀ x : endField ψ, ∀ q : Polynomial (Polynomial Fq),
      ((Polynomial.eval₂ (algebraMap (Polynomial Fq) (endField ψ)) x q : endField ψ) : Kb) =
        Polynomial.eval₂ (polyToK (Fq := Fq) (Kb := Kb)) (x : Kb) q := fun x q =>
    Polynomial.hom_eval₂ q (algebraMap (Polynomial Fq) (endField ψ)) (endField ψ).val.toRingHom x
  exact
    { algebraMap_injective := fun a b hab =>
        Subtype.ext (congrArg (fun z : endField ψ => (z : Kb)) hab)
      isIntegral_iff := fun {x} => by
        constructor
        · rintro ⟨q, hqm, hq0⟩
          have hx : (x : Kb) ∈ endDiffs ψ := hmψ _ x.2 ⟨q, hqm, by
            rw [← hval, hq0]; rfl⟩
          exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
        · rintro ⟨y, rfl⟩
          obtain ⟨b, hb, hb0⟩ := y.2
          obtain ⟨q, hqm, hq0⟩ := endDiff_isIntegral ψ hs hb
          refine ⟨q, hqm, Subtype.ext ?_⟩
          rw [hval]
          change Polynomial.eval₂ polyToK (y : Kb) q = 0
          rw [← hb0]
          exact hq0 }

theorem coe_algebraMap_BE (b : endDiffSubring ψ hs) :
    ((algebraMap (endDiffSubring ψ hs) (endField ψ) b : endField ψ) : Kb) = b := rfl

/-- `d(x) = deg N_{E/k}(x)`. -/
def dN (x : endField ψ) : ℤ := RatFunc.intDegree (Algebra.norm (RatFunc Fq) x)

theorem absE_eq (x : endField ψ) (hx : x ≠ 0) :
    absE (endField ψ) (x : Kb) =
      (Fintype.card Fq : ℝ) ^ ((dN ψ x : ℝ) / (Module.finrank (RatFunc Fq) (endField ψ) : ℝ)) := by
  have h : (x : Kb) ∈ endField ψ ∧ (x : Kb) ≠ 0 :=
    ⟨x.2, fun h => hx (Subtype.ext h)⟩
  rw [absE, dif_pos h]
  rfl

/-- **Upper bound** `e n ≤ d(b) r`. -/
theorem tauDeg_le (b : endDiffSubring ψ hs) (hb : b ≠ 0) {e : ℕ} (he : IsTop (endOf ψ b) e) :
    (e : ℝ) * Module.finrank (RatFunc Fq) (endField ψ) ≤
      (dN ψ (algebraMap (endDiffSubring ψ hs) (endField ψ) b) : ℝ) * ψ.r := by
  haveI : FiniteDimensional (RatFunc Fq) (endField ψ) := endField_finiteDimensional_rel ψ hs
  have hn : (0 : ℝ) < Module.finrank (RatFunc Fq) (endField ψ) := by
    exact_mod_cast Module.finrank_pos
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hspec := endOf_spec ψ b.2
  have h := ZilberPinkLowDim.Infra.EndoHeight.card_pow_le_absE_pow ψ hspec.1 he.2 he.1
  rw [hspec.2] at h
  have hbE : algebraMap (endDiffSubring ψ hs) (endField ψ) b ≠ 0 := fun h0 =>
    hb (Subtype.ext (congrArg (fun z : endField ψ => (z : Kb)) h0))
  rw [← coe_algebraMap_BE ψ hs b, absE_eq ψ _ hbE, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), Real.rpow_le_rpow_left_iff hq1] at h
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h hn.le
    _ = _ := by field_simp

theorem phiAG_isTop {a : Polynomial Fq} (ha : a ≠ 0) : IsTop (phiAG ψ a) (a.natDegree * ψ.r) :=
  ⟨Invariant.phiAG_top ψ ha, fun _ hi => Invariant.phiAG_eq_zero_of_lt ψ a hi⟩

theorem endOf_polyD' (a : Polynomial Fq) : endOf ψ (polyD ψ hs a) = phiAG ψ a := by
  have := endOf_eq ψ (SubmoduleLinear.isMorphG_phiAG ψ hs a)
  rwa [show phiAG ψ a 0 = (polyD ψ hs a : Kb) from Invariant.phiAG_zero ψ a] at this

theorem endOf_mul (b b' : endDiffSubring ψ hs) :
    endOf ψ ((b * b' : endDiffSubring ψ hs) : Kb) =
      addCompG (Fintype.card Fq) (endOf ψ b) (endOf ψ b') := by
  have h := endOf_eq ψ (isMorphG_addCompG_self ψ (endOf_spec ψ b.2).1 (endOf_spec ψ b'.2).1)
  rw [addCompG_zero_apply, (endOf_spec ψ b.2).2, (endOf_spec ψ b'.2).2] at h
  exact h

theorem polyD_ne_zero {a : Polynomial Fq} (ha : a ≠ 0) : (polyD ψ hs a : Kb) ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).2
    ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 ha)

theorem algebraMap_BE_ne_zero {b : endDiffSubring ψ hs} (hb : b ≠ 0) :
    algebraMap (endDiffSubring ψ hs) (endField ψ) b ≠ 0 := fun h0 =>
  hb (Subtype.ext (congrArg (fun z : endField ψ => (z : Kb)) h0))

/-- **`e n = d(b) r`** for `0 ≠ b ∈ B` of `τ`-degree `e`. -/
theorem tauDeg_mul_finrank (hmψ : IsMaxOrder ψ) (b : endDiffSubring ψ hs) (hb : b ≠ 0) {e : ℕ}
    (he : IsTop (endOf ψ b) e) :
    (e : ℝ) * Module.finrank (RatFunc Fq) (endField ψ) =
      (dN ψ (algebraMap (endDiffSubring ψ hs) (endField ψ) b) : ℝ) * ψ.r := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (endField ψ) := endField_finiteDimensional_rel ψ hs
  haveI := isIntegralClosure ψ hs hmψ
  set n := Module.finrank (RatFunc Fq) (endField ψ)
  set bE := algebraMap (endDiffSubring ψ hs) (endField ψ) b with hbE
  have hbE0 : bE ≠ 0 := algebraMap_BE_ne_zero ψ hs hb
  obtain ⟨a, ha0, ha⟩ :=
    exists_integral_multiples (Polynomial Fq) (RatFunc Fq) ({bE⁻¹} : Finset (endField ψ))
  obtain ⟨b', hb'⟩ := (IsIntegralClosure.isIntegral_iff (A := (endDiffSubring ψ hs))).1
    (ha _ (Finset.mem_singleton_self _))
  have haE : algebraMap (endDiffSubring ψ hs) (endField ψ) (polyD ψ hs a) =
      algebraMap (RatFunc Fq) (endField ψ) (algebraMap (Polynomial Fq) (RatFunc Fq) a) := Subtype.ext rfl
  have hprodE : algebraMap (endDiffSubring ψ hs) (endField ψ) (b * b') = algebraMap (endDiffSubring ψ hs) (endField ψ) (polyD ψ hs a) := by
    rw [map_mul, hb', Algebra.smul_def, mul_left_comm, ← hbE, mul_inv_cancel₀ hbE0, mul_one, haE]
    rfl
  have hprod : b * b' = polyD ψ hs a :=
    IsIntegralClosure.algebraMap_injective (endDiffSubring ψ hs) (Polynomial Fq) (endField ψ) hprodE
  have hb'0 : b' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hprod
    exact polyD_ne_zero ψ hs ha0 (congrArg (fun z : (endDiffSubring ψ hs) => (z : Kb)) hprod).symm
  obtain ⟨e', he'⟩ := exists_top (endOf_spec ψ b'.2).1.2.2.1
    (by rw [(endOf_spec ψ b'.2).2]; exact fun h => hb'0 (Subtype.ext h))
  have hsum : e + e' = a.natDegree * ψ.r := by
    have h1 := isTop_addCompG (Fq := Fq) he he'
    rw [← endOf_mul ψ hs b b', hprod, endOf_polyD'] at h1
    exact h1.unique (phiAG_isTop ψ ha0)
  have hb'E0 := algebraMap_BE_ne_zero ψ hs hb'0
  have hnorm : dN ψ bE + dN ψ (algebraMap (endDiffSubring ψ hs) (endField ψ) b') = n * a.natDegree := by
    have : Algebra.norm (RatFunc Fq) bE * Algebra.norm (RatFunc Fq) (algebraMap (endDiffSubring ψ hs) (endField ψ) b') =
        algebraMap (Polynomial Fq) (RatFunc Fq) (a ^ n) := by
      rw [← map_mul, hbE, ← map_mul, hprod, haE, Algebra.norm_algebraMap, map_pow]
    unfold dN
    rw [← RatFunc.intDegree_mul (Algebra.norm_ne_zero_iff.2 hbE0)
      (Algebra.norm_ne_zero_iff.2 hb'E0), this, RatFunc.intDegree_polynomial, natDegree_pow]
    push_cast; ring
  have h1 := tauDeg_le ψ hs b hb he
  have h2 := tauDeg_le ψ hs b' hb'0 he'
  have h3 : ((e : ℝ) + e') = (a.natDegree : ℝ) * ψ.r := by exact_mod_cast hsum
  have h4 : ((dN ψ bE : ℝ) + dN ψ (algebraMap (endDiffSubring ψ hs) (endField ψ) b')) = (n : ℝ) * a.natDegree := by
    exact_mod_cast hnorm
  have hn : (0 : ℝ) < n := by exact_mod_cast Module.finrank_pos
  have h5 : ((e : ℝ) + e') * n = ((dN ψ bE : ℝ) + dN ψ (algebraMap (endDiffSubring ψ hs) (endField ψ) b')) * ψ.r := by
    rw [h3, h4]; ring
  nlinarith

/-- **`#(B/bB) = q^{d(b)}`**. -/
theorem card_quot_eq (hmψ : IsMaxOrder ψ) (b : endDiffSubring ψ hs) (hb : b ≠ 0) :
    ∃ m : ℕ, (m : ℤ) = dN ψ (algebraMap (endDiffSubring ψ hs) (endField ψ) b) ∧
      Nat.card (endDiffSubring ψ hs ⧸ Ideal.span {b}) = Fintype.card Fq ^ m := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (endField ψ) := endField_finiteDimensional_rel ψ hs
  haveI := isIntegralClosure ψ hs hmψ
  haveI : Module.Finite (Polynomial Fq) (endDiffSubring ψ hs) :=
    IntClosureFinite.finite Fq (endField ψ) (endDiffSubring ψ hs)
  have hinjAB : Function.Injective (algebraMap (Polynomial Fq) (endDiffSubring ψ hs)) :=
    (injective_iff_map_eq_zero _).2 fun a ha => by
      by_contra h
      exact polyD_ne_zero ψ hs h (congrArg (fun z : endDiffSubring ψ hs => (z : Kb)) ha)
  haveI : Module.IsTorsionFree (Polynomial Fq) (endDiffSubring ψ hs) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinjAB
  haveI : Module.Free (Polynomial Fq) (endDiffSubring ψ hs) := Module.free_of_finite_type_torsion_free'
  haveI := IsIntegralClosure.isLocalization (Polynomial Fq) (RatFunc Fq) (endField ψ) (endDiffSubring ψ hs)
  set NA := Algebra.norm (Polynomial Fq) b
  have hNA : algebraMap (Polynomial Fq) (RatFunc Fq) NA =
      Algebra.norm (RatFunc Fq) (algebraMap (endDiffSubring ψ hs) (endField ψ) b) :=
    (Algebra.norm_localization (Polynomial Fq) (nonZeroDivisors (Polynomial Fq)) b).symm
  have hNA0 : NA ≠ 0 := fun h => by
    rw [h, map_zero] at hNA
    exact Algebra.norm_ne_zero_iff.2 (algebraMap_BE_ne_zero ψ hs hb) hNA.symm
  refine ⟨NA.natDegree, ?_, ?_⟩
  · unfold dN; rw [← hNA, RatFunc.intDegree_polynomial]
  · let f : (endDiffSubring ψ hs) →ₗ[Polynomial Fq] (endDiffSubring ψ hs) := LinearMap.mulLeft (Polynomial Fq) b
    have hf : Function.Injective f := mul_right_injective₀ hb
    have hrange : LinearMap.range f = (Ideal.span {b}).restrictScalars (Polynomial Fq) := by
      ext x
      rw [LinearMap.mem_range, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
      simp only [f, LinearMap.mulLeft_apply, mul_comm b]
    have hdet : LinearMap.det f = NA := (Algebra.norm_apply _ _).symm
    rw [← Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv (Polynomial Fq)
      (Ideal.span {b})).toEquiv, ← hrange, card_coker_eq_card_quot_det f hf, hdet,
      card_quot_poly hNA0]

/-- **`q^e = #(B/bB)^D`** (the statement of `ReducedChi.endo_tauDeg_card`). -/
theorem tauDeg_card (hmψ : IsMaxOrder ψ) (D : ℕ)
    (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) (b : endDiffSubring ψ hs)
    (hb : b ≠ 0) (e : ℕ) (he : endOf ψ b e ≠ 0) (htop : ∀ i, e < i → endOf ψ b i = 0) :
    Fintype.card Fq ^ e = Nat.card (endDiffSubring ψ hs ⧸ Ideal.span {b}) ^ D := by
  haveI : FiniteDimensional (RatFunc Fq) (endField ψ) := endField_finiteDimensional_rel ψ hs
  obtain ⟨m, hm, hcard⟩ := card_quot_eq ψ hs hmψ b hb
  have h := tauDeg_mul_finrank ψ hs hmψ b hb ⟨he, htop⟩
  rw [← hm, ← hD] at h
  have hn : (0 : ℝ) < Module.finrank (RatFunc Fq) (endField ψ) := by
    exact_mod_cast Module.finrank_pos
  have hem : e = m * D := by
    have h' : (e : ℝ) * Module.finrank (RatFunc Fq) (endField ψ) =
        ((m * D : ℕ) : ℝ) * Module.finrank (RatFunc Fq) (endField ψ) := by
      rw [h]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ hn.ne' h'
  rw [hcard, ← pow_mul, hem]

end Concrete

end

end ZilberPinkLowDim.Infra.EndoNormCard
