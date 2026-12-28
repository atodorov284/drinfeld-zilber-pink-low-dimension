module

public import DrinfeldZilberPinkLowDim.Infra.Sec7GoodField
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import DrinfeldZilberPinkLowDim.Unified.Foundations.CompletedClosure
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# Section 7: `log⁺` of the conjugates at the place `∞` against the height

Infrastructure for `Infra/Sec7LocalGlobal.lean` (`sum_posLog_conj_le`, `liouville_conj`).

For `y ∈ k̄` with minimal polynomial `P` over `k = 𝔽_q(T)` and `[k(y) : 𝔽_q(y)] = D`, the absolute
height is `h(y) = D log q / deg P` (`ffLogHeight_eq_finrank`). The powers `1, T, …, T^D` are
`𝔽_q(y)`-dependent, which gives `G ∈ A[X]`, `A = 𝔽_q[T]`, with `G(y) = 0` and all coefficients of
`T`-degree `≤ D`. By Gauss's lemma the primitive multiple `F ∈ A[X]` of `P` divides `G` in `A[X]`,
and the Gauss norm at `∞` (multiplicative, `Polynomial.gaussNorm_mul`) gives
`|lc F| ∏_{P(r) = 0} max(1, |r|) = ‖F‖ ≤ ‖G‖ ≤ q^D`, so `∑_r log⁺ |r| ≤ deg P · h(y)` (roots with
multiplicity in `C_∞`). Every root of `P` has multiplicity `[k(y):k]_insep` (separable contraction),
so the sum over the distinct conjugates is at most `[k(y):k]_sep h(y)`. Passing to conjugates over a
finite `K ⊇ k` costs a factor `[K:k]`, and fibre counting passes from a coordinate (or a polynomial
value) to the conjugates of a tuple.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPink.Infra.FFHeight Polynomial

noncomputable section

open Classical

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type u} [NormedField Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-! ## 1. Conjugates of one element, and fibre counting -/

/-- The conjugates `τ y`, `τ ∈ Aut(k̄/K)`, of one element. -/
def conj1 (K : IntermediateField (RatFunc Fq) Kb) (y : Kb) : Set Kb :=
  {y' | ∃ τ : Kb ≃ₐ[K] Kb, y' = τ y}

theorem conj1_eq_image (K : IntermediateField (RatFunc Fq) Kb) (y : Kb) :
    conj1 K y = (fun x : Fin 1 → Kb => x 0) '' conjSet K (fun _ : Fin 1 => y) := by
  ext y'
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨fun _ => τ y, ⟨τ, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨τ, rfl⟩

theorem conj1_finite (K : IntermediateField (RatFunc Fq) Kb) (y : Kb) : (conj1 K y).Finite := by
  rw [conj1_eq_image]; exact (conjSet_finite K _).image _

theorem ncard_conj1 (K : IntermediateField (RatFunc Fq) Kb) (y : Kb) :
    (conj1 K y).ncard = (conjSet K (fun _ : Fin 1 => y)).ncard := by
  rw [conj1_eq_image]
  refine Set.ncard_image_of_injective _ fun a b h => funext fun i => ?_
  rw [Subsingleton.elim i 0]; exact h

theorem one_le_ncard_conj1 (K : IntermediateField (RatFunc Fq) Kb) (y : Kb) :
    1 ≤ (conj1 K y).ncard := by
  rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (conj1_finite K y)]
  exact Set.nonempty_iff_ne_empty.mp ⟨y, AlgEquiv.refl, rfl⟩

/-- **Fibre counting.** For `f` commuting with `Aut(k̄/K)`, summing `φ ∘ f` over the conjugates of
`x` is summing `φ` over the conjugates of `f x`, each with the same multiplicity. -/
theorem sum_conjSet_comp (K : IntermediateField (RatFunc Fq) Kb) {n : ℕ} (x : Fin n → Kb)
    (f : (Fin n → Kb) → Kb) (hf : ∀ (τ : Kb ≃ₐ[K] Kb) (x' : Fin n → Kb),
      f (fun i => τ (x' i)) = τ (f x')) (φ : Kb → ℝ) :
    ((conj1 K (f x)).ncard : ℝ) * ∑ x' ∈ (conjSet_finite K x).toFinset, φ (f x') =
      (conjSet K x).ncard * ∑ y' ∈ (conj1_finite K (f x)).toFinset, φ y' := by
  set Sx := (conjSet_finite K x).toFinset with hSx
  set T := (conj1_finite K (f x)).toFinset with hT
  have hmaps : ∀ x' ∈ Sx, f x' ∈ T := by
    intro x' hx'
    obtain ⟨ρ, rfl⟩ := (conjSet_finite K x).mem_toFinset.mp hx'
    exact (conj1_finite K (f x)).mem_toFinset.mpr ⟨ρ, hf ρ x⟩
  have hfib : ∀ y' ∈ T, (Sx.filter fun x' => f x' = y').card =
      (Sx.filter fun x' => f x' = f x).card := by
    intro y' hy'
    obtain ⟨σ, rfl⟩ := (conj1_finite K (f x)).mem_toFinset.mp hy'
    symm
    refine Finset.card_nbij' (fun x' i => σ (x' i)) (fun x' i => σ.symm (x' i)) ?_ ?_ ?_ ?_
    · intro x' hx'
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx' ⊢
      obtain ⟨hx1, hx2⟩ := hx'
      obtain ⟨ρ, rfl⟩ := (conjSet_finite K x).mem_toFinset.mp hx1
      refine ⟨(conjSet_finite K x).mem_toFinset.mpr ⟨ρ.trans σ, rfl⟩, ?_⟩
      rw [hf σ, hx2]
    · intro x' hx'
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx' ⊢
      obtain ⟨hx1, hx2⟩ := hx'
      obtain ⟨ρ, rfl⟩ := (conjSet_finite K x).mem_toFinset.mp hx1
      refine ⟨(conjSet_finite K x).mem_toFinset.mpr ⟨ρ.trans σ.symm, rfl⟩, ?_⟩
      rw [hf σ.symm, hx2, AlgEquiv.symm_apply_apply]
    · intro x' _
      funext i; exact σ.symm_apply_apply _
    · intro x' _
      funext i; exact σ.apply_symm_apply _
  have hsum : ∑ x' ∈ Sx, φ (f x') =
      ∑ y' ∈ T, ((Sx.filter fun x' => f x' = f x).card : ℝ) * φ y' := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y' hy' => ?_
    rw [Finset.sum_congr rfl (g := fun _ => φ y') (fun x' hx' => by
      rw [(Finset.mem_filter.mp hx').2]), Finset.sum_const, hfib y' hy', nsmul_eq_mul]
  have hcard : Sx.card = T.card * (Sx.filter fun x' => f x' = f x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (fun x' hx' => hmaps x' hx'),
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  rw [Set.ncard_eq_toFinset_card _ (conj1_finite K (f x)),
    Set.ncard_eq_toFinset_card _ (conjSet_finite K x), ← hSx, ← hT, hsum, hcard,
    ← Finset.mul_sum]
  push_cast
  ring

/-! ## 2. The Gauss norm at `∞` and the roots -/

theorem isNonarchimedean_normAbv {L : Type*} [NormedField L] [IsUltrametricDist L] :
    IsNonarchimedean (NormedField.toAbsoluteValue L) := by
  intro a b
  exact IsUltrametricDist.norm_add_le_max a b

theorem max_one_le_gaussNorm_X_sub_C (r : Ki) :
    max 1 ‖r‖ ≤ (X - C r).gaussNorm (NormedField.toAbsoluteValue Ki) 1 := by
  refine max_le ?_ ?_
  · have := (X - C r).le_gaussNorm (NormedField.toAbsoluteValue Ki) zero_le_one 1
    simpa using this
  · have := (X - C r).le_gaussNorm (NormedField.toAbsoluteValue Ki) zero_le_one 0
    simpa using this

theorem prod_max_one_le_gaussNorm [IsUltrametricDist Ki] (s : Multiset Ki) :
    (s.map fun r => max 1 ‖r‖).prod ≤
      ((s.map fun a => X - C a).prod).gaussNorm (NormedField.toAbsoluteValue Ki) 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, ← C_1,
      gaussNorm_C]
    simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      gaussNorm_mul isNonarchimedean_normAbv one_pos]
    exact mul_le_mul (max_one_le_gaussNorm_X_sub_C a) ih
      (Multiset.prod_nonneg fun x hx => by
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
        exact le_trans zero_le_one (le_max_left _ _))
      (gaussNorm_nonneg _ _ zero_le_one)

theorem sum_logPlus_eq_log_prod (s : Multiset Ki) :
    (s.map fun r => max 0 (Real.log ‖r‖)).sum = Real.log (s.map fun r => max 1 ‖r‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons,
      Real.log_mul (by positivity) (Multiset.prod_ne_zero (by
        intro h; obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp h
        have := le_max_left 1 ‖r‖; linarith)), ih]
    congr 1
    rcases le_total 1 ‖a‖ with h | h
    · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
    · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos (norm_nonneg _) h)]

/-- `|lc F| ∏_r max(1, |r|) = ‖F‖` (Gauss norm), so `∑_r log⁺|r| ≤ log ‖F‖ - log |lc F|`. -/
theorem sum_roots_logPlus_le [IsAlgClosed Ki] [IsUltrametricDist Ki] (F : Polynomial Ki)
    (hF : F ≠ 0) :
    ((F.roots).map fun r => max 0 (Real.log ‖r‖)).sum ≤
      Real.log (F.gaussNorm (NormedField.toAbsoluteValue Ki) 1) - Real.log ‖F.leadingCoeff‖ := by
  have hlc : 0 < ‖F.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hF)
  have hF' := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := F) IsAlgClosed.card_roots_eq_natDegree
  have hP : 0 < (F.roots.map fun r => max 1 ‖r‖).prod := Multiset.prod_pos fun x hx => by
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hle : ‖F.leadingCoeff‖ * (F.roots.map fun r => max 1 ‖r‖).prod ≤
      F.gaussNorm (NormedField.toAbsoluteValue Ki) 1 := by
    conv_rhs => rw [← hF']
    rw [gaussNorm_mul isNonarchimedean_normAbv one_pos, gaussNorm_C]
    exact mul_le_mul_of_nonneg_left (prod_max_one_le_gaussNorm _) hlc.le
  rw [sum_logPlus_eq_log_prod]
  have := Real.log_le_log (mul_pos hlc hP) hle
  rw [Real.log_mul hlc.ne' hP.ne'] at this
  linarith

/-- `1, t, …, t^D` (`D = [L : 𝔽_q(g)]`) are dependent over `𝔽_q(g)`; clearing denominators gives
polynomials `b_i ∈ 𝔽_q[X]`, not all zero, with `∑ b_i(g) t^i = 0`. -/
theorem exists_dep_poly {L : Type*} [Field L] [Algebra Fq L] (g t : L)
    [FiniteDimensional (IntermediateField.adjoin Fq {g}) L] :
    ∃ b : Fin (Module.finrank (IntermediateField.adjoin Fq {g}) L + 1) → Polynomial Fq,
      (∃ i, b i ≠ 0) ∧ ∑ i, Polynomial.aeval g (b i) * t ^ (i : ℕ) = 0 := by
  set E := IntermediateField.adjoin Fq {g}
  set D := Module.finrank E L
  have hnot : ¬ LinearIndependent E (fun i : Fin (D + 1) => t ^ (i : ℕ)) := by
    intro h
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hrs : ∀ i, ∃ r s : Polynomial Fq, Polynomial.aeval g s ≠ 0 ∧
      (c i : L) * Polynomial.aeval g s = Polynomial.aeval g r := by
    intro i
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff Fq (c i : L)).mp (c i).2
    by_cases hs : Polynomial.aeval g s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs, div_zero, zero_mul, map_zero]
    · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose r s hs0 hrs using hrs
  refine ⟨fun i => r i * ∏ j ∈ Finset.univ.erase i, s j, ⟨i₀, ?_⟩, ?_⟩
  · intro h0
    have := congrArg (Polynomial.aeval g) h0
    rw [map_mul, map_prod, map_zero, ← hrs] at this
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact hi₀ (Subtype.ext (by simpa using h'))
      · exact hs0 i₀ h'
    · exact (Finset.prod_ne_zero_iff.mpr fun j _ => hs0 j) h
  · have hS : ∀ i, Polynomial.aeval g (r i * ∏ j ∈ Finset.univ.erase i, s j) =
        (c i : L) * ∏ j, Polynomial.aeval g (s j) := by
      intro i
      rw [map_mul, map_prod, ← hrs, mul_assoc,
        Finset.mul_prod_erase _ (fun j => Polynomial.aeval g (s j)) (Finset.mem_univ i)]
    simp only [hS]
    have hc' : ∑ i, (c i : L) * t ^ (i : ℕ) = 0 := by
      simpa [Algebra.smul_def] using hc
    calc ∑ i, (c i : L) * (∏ j, Polynomial.aeval g (s j)) * t ^ (i : ℕ)
        = (∏ j, Polynomial.aeval g (s j)) * ∑ i, (c i : L) * t ^ (i : ℕ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hc', mul_zero]

/-- **The height bounds the `T`-degrees of an annihilating polynomial.** -/
theorem exists_polyA_annihilating (y : Kb) :
    ∃ (D : ℕ) (G : Polynomial (Polynomial Fq)), G ≠ 0 ∧
      G.eval₂ (polyToK (Fq := Fq) (Kb := Kb)) y = 0 ∧ (∀ j, (G.coeff j).natDegree ≤ D) ∧
      (D : ℝ) * Real.log (Fintype.card Fq) =
        (minpoly (RatFunc Fq) y).natDegree * stdHeight Fq Kb y := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hq1 : (1 : ℝ) < Fintype.card Fq := one_lt_card Fq
  have hint : IsIntegral (RatFunc Fq) y := Algebra.IsIntegral.isIntegral y
  rw [stdHeight_eq, ← IntermediateField.adjoin.finrank hint]
  set L := IntermediateField.adjoin (RatFunc Fq) {y} with hLdef
  haveI : FiniteDimensional (RatFunc Fq) L := IntermediateField.adjoin.finiteDimensional hint
  have hF : TauCeti.IsFunctionField Fq L :=
    (TauCeti.IsFunctionField.ratFunc Fq).finite_extension (E := L)
  have hL0 : (Module.finrank (RatFunc Fq) L : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := RatFunc Fq) (M := L)).ne'
  set gen := IntermediateField.AdjoinSimple.gen (RatFunc Fq) y
  have hh : ratFuncAbsLogHeight Fq Kb y * Module.finrank (RatFunc Fq) L =
      ffLogHeight hF (Fintype.card Fq : ℝ) hq1 gen := by
    rw [ratFuncAbsLogHeight, absLogHeight, dif_pos hint.isAlgebraic, div_mul_cancel₀ _ hL0]
  have hCK : (polyToK (Fq := Fq) (Kb := Kb)).comp Polynomial.C = algebraMap Fq Kb := by
    ext a
    change algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.C a)) =
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) a)
    rw [IsScalarTower.algebraMap_apply Fq (Polynomial Fq) (RatFunc Fq) a]
    rfl
  have hgenval : algebraMap L Kb gen = y := rfl
  haveI : IsScalarTower Fq L Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  by_cases htr : Transcendental Fq gen
  · rw [ffLogHeight_eq_finrank hF _ _ htr] at hh
    haveI : FiniteDimensional (IntermediateField.adjoin Fq {gen}) L :=
      hF.finiteDimensional_adjoin htr
    set t : L := algebraMap (RatFunc Fq) L RatFunc.X
    set D := Module.finrank (IntermediateField.adjoin Fq {gen}) L
    obtain ⟨b, ⟨i₀, hi₀⟩, hb⟩ := exists_dep_poly (Fq := Fq) gen t
    refine ⟨D, ∑ i : Fin (D + 1), Polynomial.C (Polynomial.X ^ (i : ℕ)) * (b i).map Polynomial.C,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨j₀, hj₀⟩ : ∃ j, (b i₀).coeff j ≠ 0 := by
        by_contra hc; push Not at hc
        exact hi₀ (Polynomial.ext fun j => by rw [hc j, Polynomial.coeff_zero])
      intro h0
      have hcoeff : ((∑ i : Fin (D + 1), Polynomial.C (Polynomial.X ^ (i : ℕ)) *
          (b i).map Polynomial.C).coeff j₀).coeff (i₀ : ℕ) = (b i₀).coeff j₀ := by
        rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm,
            Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro i _ hi
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, mul_comm,
            Polynomial.coeff_C_mul_X_pow, if_neg]
          intro h; exact hi (Fin.ext h.symm)
        · simp
      rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero] at hcoeff
      exact hj₀ hcoeff.symm
    · rw [Polynomial.eval₂_finsetSum]
      have hterm : ∀ i : Fin (D + 1), Polynomial.eval₂ (polyToK (Fq := Fq) (Kb := Kb)) y
          (Polynomial.C (Polynomial.X ^ (i : ℕ)) * (b i).map Polynomial.C) =
          algebraMap L Kb (Polynomial.aeval gen (b i) * t ^ (i : ℕ)) := by
        intro i
        have ha : Polynomial.aeval y (b i) = algebraMap L Kb (Polynomial.aeval gen (b i)) :=
          Polynomial.aeval_algebraMap_apply Kb gen (b i)
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hCK, map_mul,
          ← Polynomial.aeval_def, ha, mul_comm, map_pow]
        rfl
      simp only [hterm, ← map_sum]
      rw [hb, map_zero]
    · intro j
      rw [Polynomial.finsetSum_coeff]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C, add_zero]
      exact Nat.lt_succ_iff.mp i.2
    · linear_combination (-1 : ℝ) * hh
  · have halg : IsAlgebraic Fq gen := not_not.mp htr
    rw [ffLogHeight_eq_zero_of_isAlgebraic hF _ _ halg] at hh
    have hy : IsAlgebraic Fq y := by rw [← hgenval]; exact halg.algebraMap
    refine ⟨0, (minpoly Fq y).map Polynomial.C, ?_, ?_, ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr
        (minpoly.ne_zero hy.isIntegral)
    · rw [Polynomial.eval₂_map, hCK, ← Polynomial.aeval_def, minpoly.aeval]
    · intro j; rw [Polynomial.coeff_map, Polynomial.natDegree_C]
    · have : ratFuncAbsLogHeight Fq Kb y = 0 := by
        rcases mul_eq_zero.mp hh with h | h
        · exact h
        · exact absurd h hL0
      rw [this]; simp

/-- **Roots with multiplicity.** `∑_{P(r) = 0} log⁺ |r| ≤ deg P · h(y)` in `Ki`. -/
theorem sum_aroots_logPlus_le (y : Kb) :
    (((minpoly (RatFunc Fq) y).aroots Ki).map fun r => max 0 (Real.log ‖r‖)).sum ≤
      (minpoly (RatFunc Fq) y).natDegree * stdHeight Fq Kb y := by
  haveI : IsUltrametricDist Ki := CinfField.ultrametric (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
  have hint : IsIntegral (RatFunc Fq) y := Algebra.IsIntegral.isIntegral y
  set P := minpoly (RatFunc Fq) y with hPdef
  have hP0 : P ≠ 0 := minpoly.ne_zero hint
  obtain ⟨D, G, hG0, hGy, hGD, hDh⟩ := exists_polyA_annihilating (Fq := Fq) y
  -- the primitive multiple `F` of `P`
  obtain ⟨b, hb, hbP⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (Polynomial Fq)) P
  set F₀ := IsLocalization.integerNormalization (nonZeroDivisors (Polynomial Fq)) P
  have hF₀ : F₀ ≠ 0 := (IsLocalization.integerNormalization_eq_zero_iff le_rfl P).not.mpr hP0
  set F := F₀.primPart
  have hFprim : F.IsPrimitive := isPrimitive_primPart F₀
  have hc0 : F₀.content ≠ 0 := (content_eq_zero_iff).not.mpr hF₀
  have hb0 : (b : Polynomial Fq) ≠ 0 := nonZeroDivisors.ne_zero hb
  set ιA : Polynomial Fq →+* RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq)
  have hιA : Function.Injective ιA := IsFractionRing.injective _ _
  have hFmap : F.map ιA = C (ιA b / ιA F₀.content) * P := by
    have h1 : F₀.map ιA = C (ιA F₀.content) * F.map ιA := by
      conv_lhs => rw [eq_C_content_mul_primPart F₀]
      rw [Polynomial.map_mul, map_C]
    have h2 : F₀.map ιA = C (ιA b) * P := by
      rw [hbP]; ext n; simp [coeff_C_mul, Algebra.smul_def, ιA]
    have hc : ιA F₀.content ≠ 0 := (map_ne_zero_iff _ hιA).mpr hc0
    rw [h2] at h1
    calc F.map ιA = C (ιA F₀.content)⁻¹ * (C (ιA F₀.content) * F.map ιA) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      _ = C (ιA F₀.content)⁻¹ * (C (ιA b) * P) := by rw [← h1]
      _ = _ := by rw [← mul_assoc, ← C_mul, div_eq_mul_inv, mul_comm (ιA b)]
  have ha0 : ιA b / ιA F₀.content ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ hιA).mpr hb0) ((map_ne_zero_iff _ hιA).mpr hc0)
  -- `F ∣ G`
  have hGP : P ∣ G.map ιA := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map]
    exact hGy
  have hFG : F ∣ G := by
    apply hFprim.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc Fq)
    change F.map ιA ∣ G.map ιA
    rw [hFmap]
    exact ((isUnit_C.mpr (Ne.isUnit ha0)).mul_left_dvd).mpr hGP
  obtain ⟨H, hH⟩ := hFG
  have hH0 : H ≠ 0 := by rintro rfl; rw [mul_zero] at hH; exact hG0 hH
  have hF0 : F ≠ 0 := hFprim.ne_zero
  -- map to `Ki`
  set φ : Polynomial Fq →+* Ki := (algebraMap (RatFunc Fq) Ki).comp ιA
  have hφinj : Function.Injective φ := (algebraMap (RatFunc Fq) Ki).injective.comp hιA
  have hφnorm : ∀ a : Polynomial Fq, a ≠ 0 → ‖φ a‖ = (Fintype.card Fq : ℝ) ^ a.natDegree :=
    fun a ha => CinfField.norm_algebraMap_polynomial a ha
  have hφ1 : ∀ a : Polynomial Fq, a ≠ 0 → 1 ≤ ‖φ a‖ := fun a ha => by
    rw [hφnorm a ha]; exact one_le_pow₀ hq1.le
  set v := NormedField.toAbsoluteValue Ki
  have hGle : (G.map φ).gaussNorm v 1 ≤ (Fintype.card Fq : ℝ) ^ D := by
    obtain ⟨i, hi⟩ := (G.map φ).exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one, coeff_map]
    by_cases h : G.coeff i = 0
    · rw [h, map_zero]; simp
    · change ‖φ (G.coeff i)‖ ≤ _
      rw [hφnorm _ h]; exact pow_le_pow_right₀ hq1.le (hGD i)
  have hH1 : 1 ≤ (H.map φ).gaussNorm v 1 := by
    obtain ⟨j, hj⟩ : ∃ j, H.coeff j ≠ 0 := by
      by_contra hc; push Not at hc; exact hH0 (Polynomial.ext fun j => by simp [hc j])
    refine (hφ1 _ hj).trans ?_
    have := (H.map φ).le_gaussNorm v zero_le_one j
    rw [one_pow, mul_one, coeff_map] at this
    exact this
  have hmul : (G.map φ).gaussNorm v 1 = (F.map φ).gaussNorm v 1 * (H.map φ).gaussNorm v 1 := by
    rw [hH, Polynomial.map_mul, gaussNorm_mul isNonarchimedean_normAbv one_pos]
  have hFn : 0 ≤ (F.map φ).gaussNorm v 1 := gaussNorm_nonneg _ _ zero_le_one
  have hFle : (F.map φ).gaussNorm v 1 ≤ (Fintype.card Fq : ℝ) ^ D := by
    rw [hmul] at hGle; nlinarith
  have hFφ0 : F.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφinj).mpr hF0
  have hlc : 1 ≤ ‖(F.map φ).leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective hφinj]
    exact hφ1 _ (leadingCoeff_ne_zero.mpr hF0)
  have hroots : (F.map φ).roots = P.aroots Ki := by
    have : F.map φ = C (algebraMap (RatFunc Fq) Ki (ιA b / ιA F₀.content)) *
        P.map (algebraMap (RatFunc Fq) Ki) := by
      rw [← Polynomial.map_map, hFmap, Polynomial.map_mul, map_C]
    rw [this, roots_C_mul _ ((map_ne_zero_iff _ (algebraMap (RatFunc Fq) Ki).injective).mpr ha0),
      aroots_def]
  have key := sum_roots_logPlus_le (F.map φ) hFφ0
  rw [hroots] at key
  have hFpos : 0 < (F.map φ).gaussNorm v 1 := lt_of_lt_of_le zero_lt_one (by
    have := (F.map φ).le_gaussNorm v zero_le_one (F.map φ).natDegree
    rw [one_pow, mul_one, coeff_natDegree] at this
    exact hlc.trans this)
  have h1 : Real.log ((F.map φ).gaussNorm v 1) ≤ D * Real.log (Fintype.card Fq) := by
    rw [← Real.log_pow]; exact Real.log_le_log hFpos hFle
  have h2 : 0 ≤ Real.log ‖(F.map φ).leadingCoeff‖ := Real.log_nonneg hlc
  rw [← hDh]
  linarith

/-- **Distinct roots.** `∑_{r} log⁺ |r| ≤ [k(y):k]_sep · h(y)` over the distinct roots in `Ki`. -/
theorem sum_aroots_toFinset_logPlus_le (y : Kb) :
    ∑ r ∈ ((minpoly (RatFunc Fq) y).aroots Ki).toFinset, max 0 (Real.log ‖r‖) ≤
      (((minpoly (RatFunc Fq) y).aroots Ki).toFinset.card : ℝ) * stdHeight Fq Kb y := by
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hint : IsIntegral (RatFunc Fq) y := Algebra.IsIntegral.isIntegral y
  set P := minpoly (RatFunc Fq) y with hPdef
  set q := ringExpChar (RatFunc Fq)
  haveI : ExpChar (RatFunc Fq) q := ringExpChar.expChar _
  haveI : ExpChar Ki q := expChar_of_injective_algebraMap (algebraMap (RatFunc Fq) Ki).injective q
  haveI : PerfectRing Ki q := PerfectField.toPerfectRing q
  obtain ⟨g, hgsep, m, hgm⟩ := (minpoly.irreducible hint).hasSeparableContraction q
  set S := (g.map (algebraMap (RatFunc Fq) Ki)).roots.map (iterateFrobeniusEquiv Ki q m).symm
  have hroots : P.aroots Ki = q ^ m • S := by
    rw [aroots_def, hPdef, ← hgm, map_expand, roots_expand_pow]
  have hnodup : S.Nodup :=
    (nodup_roots (hgsep.map)).map (iterateFrobeniusEquiv Ki q m).symm.injective
  have hqm : 0 < q ^ m := expChar_pow_pos (RatFunc Fq) q m
  have hfs : (P.aroots Ki).toFinset = S.toFinset := by
    rw [hroots]; exact Multiset.toFinset_nsmul _ _ hqm.ne'
  have hcard : P.natDegree = q ^ m * S.card := by
    have h := IsAlgClosed.card_roots_eq_natDegree (p := P.map (algebraMap (RatFunc Fq) Ki))
    rw [natDegree_map] at h
    rw [← h, ← aroots_def, hroots, Multiset.card_nsmul]
  have hsumS : ∑ r ∈ S.toFinset, max 0 (Real.log ‖r‖) = (S.map fun r => max 0 (Real.log ‖r‖)).sum := by
    rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have key := sum_aroots_logPlus_le (Fq := Fq) (Ki := Ki) y
  rw [← hPdef] at key
  rw [hroots, Multiset.map_nsmul, Multiset.sum_nsmul, hcard, nsmul_eq_mul] at key
  rw [hfs, hsumS, Multiset.toFinset_card_of_nodup hnodup]
  have hq : (0 : ℝ) < (q ^ m : ℕ) := by exact_mod_cast hqm
  push_cast at key hq
  have : (q : ℝ) ^ m * (S.map fun r => max 0 (Real.log ‖r‖)).sum ≤
      (q : ℝ) ^ m * (S.card * stdHeight Fq Kb y) := by linarith
  exact le_of_mul_le_mul_left this hq

/-- Roots in `Ki` are images of roots in `k̄`. -/
theorem aroots_Ki_eq (P : Polynomial (RatFunc Fq)) :
    P.aroots Ki = (P.aroots Kb).map (algebraMap Kb Ki) := by
  rw [← aroots_map P (S := Kb) (R := Ki), aroots_def, aroots_def]
  exact (roots_map_of_injective_of_card_eq_natDegree (algebraMap Kb Ki).injective
    IsAlgClosed.card_roots_eq_natDegree).symm

/-- A root of the minimal polynomial over `k` is a conjugate over `k`. -/
theorem mem_conj1_bot_of_root {y y' : Kb} (h : Polynomial.aeval y' (minpoly (RatFunc Fq) y) = 0) :
    y' ∈ conj1 (⊥ : IntermediateField (RatFunc Fq) Kb) y := by
  have hint : IsIntegral (RatFunc Fq) y := Algebra.IsIntegral.isIntegral y
  have heq : minpoly (RatFunc Fq) y' = minpoly (RatFunc Fq) y :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h (minpoly.monic hint)).symm
  have : Normal (RatFunc Fq) Kb := by
    haveI : IsAlgClosure (RatFunc Fq) Kb := ⟨inferInstance, inferInstance⟩
    exact IsAlgClosure.normal (RatFunc Fq) Kb
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := RatFunc Fq) (E := Kb)).mp heq
  refine ⟨{ σ.toRingEquiv with commutes' := fun r => ?_ }, ?_⟩
  · obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp r.2
    change σ (r : Kb) = r
    rw [← ha]; exact σ.commutes a
  · exact hσ.symm

/-- A conjugate over `K` is a root of the minimal polynomial over `k`. -/
theorem mem_aroots_of_mem_conj1 (K : IntermediateField (RatFunc Fq) Kb) {y y' : Kb}
    (h : y' ∈ conj1 K y) :
    algebraMap Kb Ki y' ∈ ((minpoly (RatFunc Fq) y).aroots Ki).toFinset := by
  obtain ⟨τ, rfl⟩ := h
  have hint : IsIntegral (RatFunc Fq) y := Algebra.IsIntegral.isIntegral y
  rw [Multiset.mem_toFinset, mem_aroots]
  refine ⟨minpoly.ne_zero hint, ?_⟩
  let τ' : Kb →ₐ[RatFunc Fq] Kb := (τ : Kb →ₐ[K] Kb).restrictScalars (RatFunc Fq)
  let ι : Kb →ₐ[RatFunc Fq] Ki := IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki
  have : algebraMap Kb Ki (τ y) = (ι.comp τ') y := rfl
  rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- The number of distinct roots in `Ki` is at most `[K : k]` times the number of conjugates over
`K`. -/
theorem card_aroots_le (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K]
    (y : Kb) :
    ((minpoly (RatFunc Fq) y).aroots Ki).toFinset.card ≤
      Module.finrank (RatFunc Fq) K * (conj1 K y).ncard := by
  have hint : IsIntegral (RatFunc Fq) y := Algebra.IsIntegral.isIntegral y
  have hsub : ((minpoly (RatFunc Fq) y).aroots Ki).toFinset ⊆
      (conj1_finite (⊥ : IntermediateField (RatFunc Fq) Kb) y).toFinset.image (algebraMap Kb Ki) := by
    intro r hr
    rw [Multiset.mem_toFinset, aroots_Ki_eq (Kb := Kb), Multiset.mem_map] at hr
    obtain ⟨y', hy', rfl⟩ := hr
    rw [mem_aroots] at hy'
    exact Finset.mem_image_of_mem _ ((conj1_finite _ y).mem_toFinset.mpr
      (mem_conj1_bot_of_root hy'.2))
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (conj1_finite (⊥ : IntermediateField (RatFunc Fq) Kb) y).toFinset.card :=
        Finset.card_image_le
    _ = (conj1 (⊥ : IntermediateField (RatFunc Fq) Kb) y).ncard :=
        (Set.ncard_eq_toFinset_card _ _).symm
    _ ≤ _ := by
        rw [ncard_conj1, ncard_conj1]
        exact ncard_conjSet_le_mul bot_le _

/-! ## 3. Conjugates over `K` -/

/-- `∑_{y' ∈ conj_K(y)} log⁺|y'| ≤ [K : k] · #conj_K(y) · h(y)`. -/
theorem sum_conj1_logPlus_le (K : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K] (y : Kb) :
    ∑ y' ∈ (conj1_finite K y).toFinset, max 0 (Real.log ‖algebraMap Kb Ki y'‖) ≤
      Module.finrank (RatFunc Fq) K * (conj1 K y).ncard * stdHeight Fq Kb y := by
  have hinj : Function.Injective (algebraMap Kb Ki) := (algebraMap Kb Ki).injective
  have hsub : (conj1_finite K y).toFinset.image (algebraMap Kb Ki) ⊆
      ((minpoly (RatFunc Fq) y).aroots Ki).toFinset := by
    intro r hr
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr
    exact mem_aroots_of_mem_conj1 K ((conj1_finite K y).mem_toFinset.mp hy')
  have h1 : ∑ y' ∈ (conj1_finite K y).toFinset, max 0 (Real.log ‖algebraMap Kb Ki y'‖) =
      ∑ r ∈ (conj1_finite K y).toFinset.image (algebraMap Kb Ki), max 0 (Real.log ‖r‖) :=
    (Finset.sum_image (f := fun r : Ki => max 0 (Real.log ‖r‖)) fun a _ b _ h => hinj h).symm
  rw [h1]
  have hh := stdHeight_nonneg (Fq := Fq) (Kb := Kb) y
  calc _ ≤ ∑ r ∈ ((minpoly (RatFunc Fq) y).aroots Ki).toFinset, max 0 (Real.log ‖r‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
    _ ≤ _ := sum_aroots_toFinset_logPlus_le y
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hh
        exact_mod_cast card_aroots_le (Ki := Ki) K y

/-- `∑_{w' ∈ conj_K(w)} log|w'| ≥ -[K : k] · #conj_K(w) · h(w)` (apply the upper bound to `w⁻¹`). -/
theorem sum_conj1_log_ge (K : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K] (w : Kb) :
    -(Module.finrank (RatFunc Fq) K * (conj1 K w).ncard * stdHeight Fq Kb w) ≤
      ∑ w' ∈ (conj1_finite K w).toFinset, Real.log ‖algebraMap Kb Ki w'‖ := by
  have himg : conj1 K w⁻¹ = (fun t => t⁻¹) '' conj1 K w := by
    ext u
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ w, ⟨τ, rfl⟩, (map_inv₀ τ w).symm⟩
    · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
      exact ⟨τ, (map_inv₀ τ w).symm⟩
  have hinj : Function.Injective fun t : Kb => t⁻¹ := inv_injective
  have hcard : (conj1 K w⁻¹).ncard = (conj1 K w).ncard := by
    rw [himg]; exact Set.ncard_image_of_injective _ hinj
  have hfs : (conj1_finite K w⁻¹).toFinset = (conj1_finite K w).toFinset.image fun t => t⁻¹ := by
    ext u
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, himg, Set.mem_image]
  have hB := sum_conj1_logPlus_le (Ki := Ki) K w⁻¹
  rw [hfs, Finset.sum_image fun a _ b _ h => hinj h, hcard] at hB
  have hh : stdHeight Fq Kb w⁻¹ = stdHeight Fq Kb w := by
    letI : Algebra Fq Kb :=
      ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
    haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [stdHeight_eq, stdHeight_eq]
    exact absLogHeight_inv _ _ _ w
  rw [hh] at hB
  have : ∀ w' ∈ (conj1_finite K w).toFinset,
      -(max 0 (Real.log ‖algebraMap Kb Ki w'⁻¹‖)) ≤ Real.log ‖algebraMap Kb Ki w'‖ := by
    intro w' _
    rw [map_inv₀, norm_inv, Real.log_inv]
    have := le_max_right 0 (-Real.log ‖algebraMap Kb Ki w'‖)
    linarith
  have hsum := Finset.sum_le_sum this
  rw [Finset.sum_neg_distrib] at hsum
  linarith

/-- `h(g(x)) ≤ c_g (1 + ∑_i h(x_i))`. -/
theorem stdHeight_eval_le {n : ℕ} (g : MvPolynomial (Fin n) Kb) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Fin n → Kb,
      stdHeight Fq Kb (MvPolynomial.eval x g) ≤ c * (1 + ∑ i, stdHeight Fq Kb (x i)) := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hn : ∀ t : Kb, 0 ≤ ratFuncAbsLogHeight Fq Kb t := fun t => absLogHeight_nonneg _ _ _ t
  have hB : 0 ≤ ∑ e ∈ g.support, ratFuncAbsLogHeight Fq Kb (g.coeff e) :=
    Finset.sum_nonneg fun _ _ => hn _
  have hD : 0 ≤ ∑ e ∈ g.support, ∑ i, (e i : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨_, add_nonneg hB hD, fun x => ?_⟩
  simp only [stdHeight_eq]
  have hS : 0 ≤ ∑ i, ratFuncAbsLogHeight Fq Kb (x i) := Finset.sum_nonneg fun _ _ => hn _
  rw [MvPolynomial.eval_eq']
  refine (absLogHeight_sum_le _ _ _ _ _).trans ?_
  have hterm : ∀ e ∈ g.support, ratFuncAbsLogHeight Fq Kb (g.coeff e * ∏ i, x i ^ e i) ≤
      ratFuncAbsLogHeight Fq Kb (g.coeff e) +
        (∑ i, (e i : ℝ)) * ∑ i, ratFuncAbsLogHeight Fq Kb (x i) := by
    intro e _
    have h1 := absLogHeight_mul_le (TauCeti.IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ)
      (one_lt_card Fq) (g.coeff e) (∏ i, x i ^ e i)
    have h2 := absLogHeight_prod_le (TauCeti.IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ)
      (one_lt_card Fq) Finset.univ (fun i => x i ^ e i)
    have h3 : ∀ i, ratFuncAbsLogHeight Fq Kb (x i ^ e i) ≤
        (e i : ℝ) * ∑ i, ratFuncAbsLogHeight Fq Kb (x i) := fun i => by
      rw [ratFuncAbsLogHeight, absLogHeight_pow]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun i => ratFuncAbsLogHeight Fq Kb (x i)) (fun _ _ => hn _) (Finset.mem_univ i))
        (Nat.cast_nonneg _)
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
    rw [← Finset.sum_mul] at h4
    change ratFuncAbsLogHeight Fq Kb _ ≤ ratFuncAbsLogHeight Fq Kb _ +
      ratFuncAbsLogHeight Fq Kb _ at h1
    change ratFuncAbsLogHeight Fq Kb _ ≤ ∑ i, ratFuncAbsLogHeight Fq Kb _ at h2
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have := mul_nonneg hB hS
  linarith

/-- The value of `g` (coefficients in `K`) at a conjugate `τ x` is `τ (g x)`. -/
theorem eval_conj_aux (K : IntermediateField (RatFunc Fq) Kb) {n : ℕ}
    (g : MvPolynomial (Fin n) Kb) (hgK : ∀ e, g.coeff e ∈ K) (τ : Kb ≃ₐ[K] Kb) (x : Fin n → Kb) :
    MvPolynomial.eval (fun i => τ (x i)) g = τ (MvPolynomial.eval x g) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, map_mul, map_finsuppProd, map_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  exact (τ.commutes ⟨g.coeff e, hgK e⟩).symm

theorem evalKb_embPt_aux {n : ℕ} (g : MvPolynomial (Fin n) Kb) (x : Fin n → Kb) :
    evalKb (Ki := Ki) g (embPt x) = algebraMap Kb Ki (MvPolynomial.eval x g) := by
  unfold evalKb
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

end

end ZilberPinkLowDim.Rigid
