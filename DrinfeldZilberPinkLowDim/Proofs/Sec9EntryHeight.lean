module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9DetKernel
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-!
# Heights of the entries of the derivative matrix (`CstarSpan.entry_height`)

"`𝔥(D^{(ν)}(β 𝔪(s_N, a))) ≤ C q^{-N}` with `C` independent of `ν`, `N` and `β ∈ K^sep`."

The proof is the local pole-order argument of `lem:hasseheight`, run in the finite extension
`K' = K(β)`:

* `exists_ext`: the Hasse structure `D` of `K^sep` is also a Hasse structure on
  `K'^sep = K^sep` (same carrier), with the same Taylor property, so `Sec9HasseHeight.hasse_poles_le`
  applies to `K'`.
* `height_hasse_le`: if every pole of `g ∈ K'` lies in a fixed finite set `T` of places or is a
  pole of one of `A_1, …, A_t`, then `h(D^{(ν)} g) ≤ h(g) + ν ∑ h(A_k) + O_{ν,T}(1)` (the pole order
  rises by `ν` only at poles of `g`).
* `exists_poles_finite`: the poles in `K'` of elements of `K` with poles in a finite set `S` of
  places of `K` lie in a finite set of places of `K'`.

With `g = β 𝔪(s_N, a)` and `A = a` (`𝔥(a) = 0`) the limit gives
`𝔥(D^{(ν)}(β 𝔪(s_N, a))) ≤ ∑ m_j 𝔥(s_{j,N}) ≤ (d₀+1) max 𝔥(Y_j) q^{-N}/(q-1)`.

Author: `opus-zpl-f9d` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs.EntryHeight

open TauCeti ZilberPink.Infra.FFHeight WeakZilberPink Filter

noncomputable section

section General

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra Fq Kb] [Algebra (RatFunc Fq) Kb]
  [IsScalarTower Fq (RatFunc Fq) Kb]

/-- The subfield `𝔽_q(t_0)` of `k̄`. -/
abbrev F0 (t₀ : Kb) : Subfield Kb := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})

/-- Elements of `K^sep` are separable over `𝔽_q(t_0)`. -/
theorem isSeparable_F0_of_mem_ksep (K : IntermediateField (RatFunc Fq) Kb) (t₀ : Kb)
    (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (F0 (Fq := Fq) t₀) x) {x : Kb} (hx : x ∈ separableClosure K Kb) :
    IsSeparable (F0 (Fq := Fq) t₀) x := by
  have hF0K : ∀ z ∈ F0 (Fq := Fq) t₀, z ∈ K := by
    intro z hz
    have : F0 (Fq := Fq) t₀ ≤ K.toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | h)
      · exact K.algebraMap_mem _
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact ht₀.1
    exact this hz
  let _ : Algebra (F0 (Fq := Fq) t₀) K := RingHom.toAlgebra
    { toFun := fun c => ⟨c, hF0K c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have : IsScalarTower (F0 (Fq := Fq) t₀) K Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsSeparable (F0 (Fq := Fq) t₀) K := ⟨fun y =>
    IsSeparable.of_algHom _ (IsScalarTower.toAlgHom (F0 (Fq := Fq) t₀) K Kb) (ht₀.2.2 y y.2)⟩
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable (F0 (Fq := Fq) t₀)
    ((mem_separableClosure_iff).1 hx)

/-- **The extension `K' = K(β)`.** The Hasse structure `D` on `K^sep` is a Hasse structure on
`K'^sep` (the same subfield of `k̄`), Taylor for `t_0`, and it computes the same derivatives. -/
theorem exists_ext [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K] (t₀ : Kb)
    (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (F0 (Fq := Fq) t₀) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (β : Kb) (hβ : β ∈ separableClosure K Kb) :
    ∃ (K' : IntermediateField (RatFunc Fq) Kb) (_ : FiniteDimensional (RatFunc Fq) K')
      (ht₀' : t₀ ∈ K' ∧ Transcendental (Subfield.closure
        (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
        ∀ x ∈ K', IsSeparable (F0 (Fq := Fq) t₀) x)
      (D' : HasseStr ℤ (separableClosure K' Kb))
      (_ : D'.IsTaylor (algebraMap K' (separableClosure K' Kb) ⟨t₀, ht₀'.1⟩)),
      K ≤ K' ∧ β ∈ K' ∧ ∀ (ν : ℕ) (x : K'),
        Sec9Proofs.hasseKK K' D' ν x = Sec9Draft.hasseKb K D ν (x : Kb) := by
  classical
  set K' : IntermediateField (RatFunc Fq) Kb := K ⊔ IntermediateField.adjoin (RatFunc Fq) {β}
    with hK'
  have hβi : IsIntegral (RatFunc Fq) β := (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
  haveI : FiniteDimensional (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) {β}) :=
    IntermediateField.adjoin.finiteDimensional hβi
  haveI hK'f : FiniteDimensional (RatFunc Fq) K' := IntermediateField.finiteDimensional_sup _ _
  have hKK' : K ≤ K' := le_sup_left
  have hβK' : β ∈ K' :=
    (le_sup_right : IntermediateField.adjoin (RatFunc Fq) {β} ≤ K')
      (IntermediateField.mem_adjoin_simple_self _ β)
  have hK'sep : ∀ x ∈ K', x ∈ separableClosure K Kb := by
    have : K' ≤ (separableClosure K Kb).restrictScalars (RatFunc Fq) := by
      refine sup_le (fun x hx => ?_) ?_
      · rw [IntermediateField.mem_restrictScalars]
        exact Sec9Proofs.mem_ksep_of_mem K hx
      · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]
        exact hβ
    exact fun x hx => (IntermediateField.mem_restrictScalars _).1 (this hx)
  -- the tower `K ⊆ K'`
  letI : Algebra K K' := (IntermediateField.inclusion hKK').toRingHom.toAlgebra
  haveI : IsScalarTower K K' Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable K K' := ⟨fun y =>
    IsSeparable.of_algHom _ (IsScalarTower.toAlgHom K K' Kb)
      ((mem_separableClosure_iff).1 (hK'sep y y.2))⟩
  have hsc : ∀ x : Kb, x ∈ separableClosure K' Kb ↔ x ∈ separableClosure K Kb := by
    intro x
    rw [mem_separableClosure_iff, mem_separableClosure_iff]
    exact ⟨fun h => IsSeparable.of_algebra_isSeparable_of_isSeparable K h,
      fun h => IsSeparable.tower_top K' h⟩
  let e : separableClosure K' Kb ≃+* separableClosure K Kb :=
    { toFun := fun x => ⟨x, (hsc x).1 x.2⟩
      invFun := fun y => ⟨y, (hsc y).2 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have ht₀' : t₀ ∈ K' ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
      ∀ x ∈ K', IsSeparable (F0 (Fq := Fq) t₀) x :=
    ⟨hKK' ht₀.1, ht₀.2.1, fun x hx => isSeparable_F0_of_mem_ksep K t₀ ht₀ (hK'sep x hx)⟩
  let D' : HasseStr ℤ (separableClosure K' Kb) :=
    { toRingHom := (MvPowerSeries.map e.symm.toRingHom).comp (D.toRingHom.comp e.toRingHom)
      constantCoeff_apply' := fun f => by
        simp only [RingHom.comp_apply, MvPowerSeries.constantCoeff_map]
        rw [D.constantCoeff_apply']
        exact e.symm_apply_apply f
      map_algebraMap' := fun c => by
        simp only [algebraMap_int_eq, eq_intCast, map_intCast] }
  have hD' : D'.IsTaylor (algebraMap K' (separableClosure K' Kb) ⟨t₀, ht₀'.1⟩) := by
    show (MvPowerSeries.map e.symm.toRingHom) (D (e _)) = _
    have he : e (algebraMap K' (separableClosure K' Kb) ⟨t₀, ht₀'.1⟩) =
        algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩ := rfl
    rw [he, hD, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rfl
  refine ⟨K', hK'f, ht₀', D', hD', hKK', hβK', fun ν x => ?_⟩
  have hx : (x : Kb) ∈ separableClosure K Kb := hK'sep x x.2
  simp only [Sec9Proofs.hasseKK, Sec9Draft.hasseKb, dif_pos hx, HasseStr.hasse]
  show ((e.symm (MvPowerSeries.coeff (Finsupp.single () ν) (D (e _))) :
    separableClosure K' Kb) : Kb) = _
  rfl

/-- **The pole-order bound for `D^{(ν)}` in heights.** If every pole of `g` lies in the finite set
`T` or is a pole of one of the `A_k`, then `h(D^{(ν)} g) ≤ h(g) + ν ∑ h(A_k) + O_{ν,T}(1)`. -/
theorem height_hasse_le [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (K' : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K'] (t₀ : Kb)
    (ht₀ : t₀ ∈ K' ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K', IsSeparable (F0 (Fq := Fq) t₀) x)
    (D : HasseStr ℤ (separableClosure K' Kb))
    (hD : D.IsTaylor (algebraMap K' (separableClosure K' Kb) ⟨t₀, ht₀.1⟩)) (ν : ℕ)
    (T : Set (Place Fq K')) (hT : T.Finite) {ι : Type*} (s : Finset ι) :
    ∃ C : ℝ, ∀ (g : K') (A : ι → K'),
      (∀ P : Place Fq K', P.ord g < 0 → P ∈ T ∨ ∃ k ∈ s, A k ≠ 0 ∧ P.ord (A k) < 0) →
      ratFuncAbsLogHeight Fq Kb (Sec9Proofs.hasseKK K' D ν g) ≤
        ratFuncAbsLogHeight Fq Kb (g : Kb) +
          ν * ∑ k ∈ s, ratFuncAbsLogHeight Fq Kb (A k : Kb) + C := by
  classical
  obtain ⟨C₀, hC₀⟩ := Sec9Proofs.hasse_poles_le K' t₀ ht₀ D hD ν
  let E : Divisor Fq K' := ∑ P ∈ hT.toFinset, Finsupp.single P 1
  have hE : ∀ P : Place Fq K', P ∈ T → E.coeff P = 1 := by
    intro P hP
    show (∑ Q ∈ hT.toFinset, Finsupp.single Q (1 : ℤ)) P = 1
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single P]
    · simp
    · intro Q _ hQ; simp [Finsupp.single_apply, hQ]
    · intro h; exact absurd (hT.mem_toFinset.2 hP) h
  have hE0 : ∀ P : Place Fq K', 0 ≤ E.coeff P := by
    intro P
    show (0 : ℤ) ≤ (∑ Q ∈ hT.toFinset, Finsupp.single Q (1 : ℤ)) P
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun Q _ => by simp [Finsupp.single_apply]; split_ifs <;> omega
  have hL : 0 ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
  have hn := Sec9Proofs.finrank_pos' K' (Fq := Fq) (Kb := Kb)
  refine ⟨Real.log (Fintype.card Fq) * ((ν : ℝ) * |(Divisor.degree E : ℝ)| +
    |(Divisor.degree C₀ : ℝ)|) / Module.finrank (RatFunc Fq) K', fun g A hgA => ?_⟩
  have hC : 0 ≤ Real.log (Fintype.card Fq) * ((ν : ℝ) * |(Divisor.degree E : ℝ)| +
    |(Divisor.degree C₀ : ℝ)|) / Module.finrank (RatFunc Fq) K' := by positivity
  have hA0 : 0 ≤ (ν : ℝ) * ∑ k ∈ s, ratFuncAbsLogHeight Fq Kb (A k : Kb) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ =>
      Sec9Proofs.ratFuncAbsLogHeight_nonneg' _)
  obtain ⟨y, hyx⟩ : ∃ y : K', (y : Kb) = Sec9Proofs.hasseKK K' D ν g :=
    ⟨⟨_, Sec9Proofs.hasse_mem K' t₀ ht₀ D hD ν g⟩, rfl⟩
  rw [← hyx]
  by_cases hy : y = 0
  · rw [hy, IntermediateField.coe_zero, Sec9Proofs.ratFuncAbsLogHeight_zero]
    have := Sec9Proofs.ratFuncAbsLogHeight_nonneg' (Fq := Fq) (g : Kb)
    linarith
  have hx : g ≠ 0 := by
    rintro rfl
    apply hy
    exact Subtype.ext (hyx.trans (Sec9Proofs.hasseKK_zero K' D ν))
  let pA : ι → Divisor Fq K' := fun k =>
    if h : A k = 0 then 0 else Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 (A k) h)
  have hpA0 : ∀ k (P : Place Fq K'), 0 ≤ (pA k).coeff P := by
    intro k P
    by_cases h : A k = 0
    · simp only [pA, dif_pos h]; exact le_of_eq (AlgebraicGeometry.WeilDivisor.coeff_zero P).symm
    · simp only [pA, dif_neg h, Divisor.coeff_poles]; omega
  have hpA1 : ∀ k (P : Place Fq K'), A k ≠ 0 → P.ord (A k) < 0 → 1 ≤ (pA k).coeff P := by
    intro k P h hP
    simp only [pA, dif_neg h, Divisor.coeff_poles, Units.val_mk0]; omega
  have hdegA : ∀ k, Real.log (Fintype.card Fq) * (Divisor.degree (pA k) : ℝ) /
      Module.finrank (RatFunc Fq) K' = ratFuncAbsLogHeight Fq Kb (A k : Kb) := by
    intro k
    by_cases h : A k = 0
    · simp only [pA, dif_pos h, map_zero, Int.cast_zero, mul_zero, zero_div]
      rw [h, IntermediateField.coe_zero, Sec9Proofs.ratFuncAbsLogHeight_zero]
    · simp only [pA, dif_neg h]
      rw [Sec9Proofs.ratFuncAbsLogHeight_eq_poles K' h]
  set pS : Divisor Fq K' := ∑ k ∈ s, pA k with hpSdef
  have hpS : ∀ P : Place Fq K', pS.coeff P = ∑ k ∈ s, (pA k).coeff P := by
    intro P
    show (∑ k ∈ s, pA k) P = ∑ k ∈ s, (pA k) P
    exact Finsupp.finsetSum_apply _ _ _
  have hle : Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 y hy) ≤
      Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 g hx) + ν • E + ν • pS + C₀ := by
    intro P
    have h1 := hC₀ g y hx hy hyx P
    have e2 : (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 g hx) + ν • E + ν • pS + C₀) P =
        (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 g hx)).coeff P + (ν : ℤ) * E.coeff P +
          (ν : ℤ) * pS.coeff P + C₀.coeff P := by
      rw [← AlgebraicGeometry.WeilDivisor.coeff_nsmul, ← AlgebraicGeometry.WeilDivisor.coeff_nsmul,
        ← AlgebraicGeometry.WeilDivisor.coeff_add, ← AlgebraicGeometry.WeilDivisor.coeff_add,
        ← AlgebraicGeometry.WeilDivisor.coeff_add]; rfl
    show (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 y hy)).coeff P ≤ _
    rw [e2]
    have hS0 : 0 ≤ pS.coeff P := by
      rw [hpS P]; exact Finset.sum_nonneg fun k _ => hpA0 k P
    have hν0 : (0 : ℤ) ≤ ν := Int.natCast_nonneg ν
    split_ifs at h1 with hP
    · have hone : 1 ≤ E.coeff P + pS.coeff P := by
        rcases hgA P hP with hPT | ⟨k, hk, hk0, hkP⟩
        · rw [hE P hPT]; linarith
        · have : (pA k).coeff P ≤ pS.coeff P := by
            rw [hpS P]
            exact Finset.single_le_sum (fun k _ => hpA0 k P) hk
          have := hpA1 k P hk0 hkP
          have := hE0 P
          linarith
      nlinarith
    · have := hE0 P
      nlinarith
  have hdeg := Divisor.degree_le_of_le hle
  rw [map_add, map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hdeg
  have hdegS : (Divisor.degree pS : ℝ) = ∑ k ∈ s, (Divisor.degree (pA k) : ℝ) := by
    show ((Divisor.degree (∑ k ∈ s, pA k) : ℤ) : ℝ) = _
    rw [map_sum]; push_cast; rfl
  have hdeg' : (Divisor.degree (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 y hy)) : ℝ) ≤
      1 * Divisor.degree (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 g hx)) +
        (((ν : ℝ) * |(Divisor.degree E : ℝ)| + |(Divisor.degree C₀ : ℝ)|) +
          (ν : ℝ) * ∑ k ∈ s, (Divisor.degree (pA k) : ℝ)) := by
    have := le_abs_self (Divisor.degree C₀ : ℝ)
    have h3 : (ν : ℝ) * (Divisor.degree E : ℝ) ≤ (ν : ℝ) * |(Divisor.degree E : ℝ)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
    have h2 : (Divisor.degree (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 y hy)) : ℝ) ≤
        Divisor.degree (Divisor.poles (Sec9Proofs.hFK K') (Units.mk0 g hx)) +
          (ν : ℝ) * Divisor.degree E + (ν : ℝ) * Divisor.degree pS + Divisor.degree C₀ := by
      exact_mod_cast hdeg
    rw [hdegS] at h2
    linarith
  have := Sec9Proofs.height_bound_of_degree K' hx hy _ _ hdeg'
  rw [one_mul] at this
  refine this.trans (le_of_eq ?_)
  have hsum : Real.log (Fintype.card Fq) * ((ν : ℝ) * ∑ k ∈ s, (Divisor.degree (pA k) : ℝ)) /
      Module.finrank (RatFunc Fq) K' = (ν : ℝ) * ∑ k ∈ s, ratFuncAbsLogHeight Fq Kb (A k : Kb) := by
    rw [← Finset.sum_congr rfl fun k _ => hdegA k, ← Finset.sum_div, ← Finset.mul_sum]
    field_simp
  rw [mul_add, add_div, hsum]
  ring

/-- **Poles over a finite set of places.** The poles in `K' ⊇ K` of `β` and of the elements of `K`
with poles in a finite set `S` of places of `K` lie in a finite set of places of `K'`. -/
theorem exists_poles_finite (K K' : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K'] (hKK' : K ≤ K') (S : Finset (ValuationSubring K))
    (β : K') :
    ∃ T : Set (Place Fq K'), T.Finite ∧ (∀ P : Place Fq K', P.ord β < 0 → P ∈ T) ∧
      ∀ y : K, (∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → y ∈ O) →
        ∀ P : Place Fq K', P.ord (IntermediateField.inclusion hKK' y) < 0 → P ∈ T := by
  classical
  have hz : ∀ O : ValuationSubring K, ∃ z : K, O ≠ ⊤ → z ∉ O := by
    intro O
    by_cases hO : O = ⊤
    · exact ⟨0, fun h => absurd hO h⟩
    · by_contra h
      push_neg at h
      exact hO (eq_top_iff.2 fun z _ => (h z).2)
  choose zO hzO using hz
  let ι : K →+* K' := (IntermediateField.inclusion hKK' : K →ₐ[RatFunc Fq] K')
  refine ⟨{P | P.ord β < 0} ∪ ⋃ O ∈ (S : Set (ValuationSubring K)), {P | P.ord (ι (zO O)) < 0},
    ?_, fun P hP => Or.inl hP, fun y hy P hP => Or.inr ?_⟩
  · refine Set.Finite.union ?_ (S.finite_toSet.biUnion fun O _ => ?_)
    · exact (Place.finite_setOf_ord_ne_zero (Sec9Proofs.hFK K') β).subset
        fun P hP => ne_of_lt hP
    · exact (Place.finite_setOf_ord_ne_zero (Sec9Proofs.hFK K') (ι (zO O))).subset
        fun P hP => ne_of_lt hP
  · set O : ValuationSubring K := P.integers.comap ι with hO
    have hyO : y ∉ O := by
      rw [hO, ValuationSubring.mem_comap, Place.mem_integers_iff_ord_nonneg]
      show ¬ 0 ≤ P.ord (IntermediateField.inclusion hKK' y)
      omega
    have hOt : O ≠ ⊤ := fun h => hyO (h ▸ ValuationSubring.mem_top y)
    have hOS : O ∈ S := by
      by_contra h
      exact hyO (hy O hOt h)
    have hzO' : ι (zO O) ∉ P.integers := by
      have := hzO O hOt
      rwa [hO, ValuationSubring.mem_comap] at this
    rw [Place.mem_integers_iff_ord_nonneg] at hzO'
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨O, Finset.mem_coe.2 hOS, by omega⟩

theorem stdH_prod_le [Algebra.IsAlgebraic (RatFunc Fq) Kb] {ι : Type*} (s : Finset ι) (x : ι → Kb) :
    stdHeight Fq Kb (∏ i ∈ s, x i) ≤ ∑ i ∈ s, stdHeight Fq Kb (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Sec9Proofs.stdH_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Sec9Proofs.stdH_mul_le _ _).trans (by linarith)

/-- **The componentwise bound.** For `g = β ∏ r_i^{m_i}` with `r_{inl j} ∈ K` having poles in `S`
and `r_{inr k} ∈ K`: `h(D^{(ν)} g) ≤ ∑_i (m_i + ν [i = inr k]) h(r_i) + O_{ν,β,m,S}(1)`. -/
theorem comp_bound [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (K : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) K] (t₀ : Kb)
    (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (F0 (Fq := Fq) t₀) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (S : Finset (ValuationSubring K)) {g t : ℕ} (ν : ℕ) (β : Kb)
    (hβ : β ∈ separableClosure K Kb) (m : Fin g ⊕ Fin t →₀ ℕ) :
    ∃ C : ℝ, ∀ r : Fin g ⊕ Fin t → Kb,
      (∀ j, ∃ h : r (Sum.inl j) ∈ K, Sec9Draft.PolesIn K S ⟨_, h⟩) → (∀ k, r (Sum.inr k) ∈ K) →
      stdHeight Fq Kb (Sec9Draft.hasseKb K D ν (β * m.prod fun i e => r i ^ e)) ≤
        ∑ i, ((m i : ℝ) + Sum.elim (fun _ => (0 : ℝ)) (fun _ => (ν : ℝ)) i) *
          stdHeight Fq Kb (r i) + C := by
  classical
  obtain ⟨K', hK'f, ht₀', D', hD', hKK', hβK', hDD'⟩ := exists_ext K t₀ ht₀ D hD β hβ
  haveI := hK'f
  obtain ⟨T, hT, hTβ, hTS⟩ := exists_poles_finite K K' hKK' S ⟨β, hβK'⟩
  obtain ⟨C, hC⟩ := height_hasse_le K' t₀ ht₀' D' hD' ν T hT (Finset.univ : Finset (Fin t))
  refine ⟨C + stdHeight Fq Kb β, fun r hr1 hr2 => ?_⟩
  have hrK : ∀ i, r i ∈ K := by
    rintro (j | k)
    · exact (hr1 j).1
    · exact hr2 k
  let rK : Fin g ⊕ Fin t → K := fun i => ⟨r i, hrK i⟩
  let ι : K →+* K' := (IntermediateField.inclusion hKK' : K →ₐ[RatFunc Fq] K')
  let rK' : Fin g ⊕ Fin t → K' := fun i => ι (rK i)
  have hrK' : ∀ i, ((rK' i : K') : Kb) = r i := fun i => rfl
  let G' : K' := ⟨β, hβK'⟩ * ∏ i ∈ m.support, rK' i ^ m i
  have hG' : ((G' : K') : Kb) = β * m.prod fun i e => r i ^ e := by
    have hp : ((∏ i ∈ m.support, rK' i ^ m i : K') : Kb) = ∏ i ∈ m.support, r i ^ m i := by
      have := map_prod K'.val (fun i => rK' i ^ m i) m.support
      simpa [hrK'] using this
    simp only [G', Finsupp.prod, IntermediateField.coe_mul, hp]
  have hpol : ∀ P : Place Fq K', P.ord G' < 0 →
      P ∈ T ∨ ∃ k ∈ (Finset.univ : Finset (Fin t)), rK' (Sum.inr k) ≠ 0 ∧
        P.ord (rK' (Sum.inr k)) < 0 := by
    intro P hP
    have hG0 : G' ≠ 0 := by rintro h; rw [h, Place.ord_zero] at hP; exact lt_irrefl _ hP
    have hβ0 : (⟨β, hβK'⟩ : K') ≠ 0 := left_ne_zero_of_mul hG0
    have hprod0 : ∏ i ∈ m.support, rK' i ^ m i ≠ 0 := right_ne_zero_of_mul hG0
    have hfac0 : ∀ i ∈ m.support, rK' i ^ m i ≠ 0 := fun i hi =>
      (Finset.prod_ne_zero_iff.1 hprod0) i hi
    have hord : P.ord G' = P.ord (⟨β, hβK'⟩ : K') + ∑ i ∈ m.support, (m i : ℤ) * P.ord (rK' i) := by
      rw [Place.ord_mul P hβ0 hprod0, Place.ord_prod P _ hfac0]
      simp only [Place.ord_pow]
    by_cases hβP : P.ord (⟨β, hβK'⟩ : K') < 0
    · exact Or.inl (hTβ P hβP)
    · obtain ⟨i, hi, hiP⟩ : ∃ i ∈ m.support, P.ord (rK' i) < 0 := by
        by_contra h
        push_neg at h
        have : 0 ≤ ∑ i ∈ m.support, (m i : ℤ) * P.ord (rK' i) :=
          Finset.sum_nonneg fun i hi => mul_nonneg (Int.natCast_nonneg _) (h i hi)
        omega
      rcases i with j | k
      · exact Or.inl (hTS (rK (Sum.inl j)) (hr1 j).2 P hiP)
      · refine Or.inr ⟨k, Finset.mem_univ _, fun h0 => ?_, hiP⟩
        apply hfac0 _ hi
        rw [h0, zero_pow (Finsupp.mem_support_iff.1 hi)]
  have h1 := hC G' (fun k => rK' (Sum.inr k)) hpol
  rw [hDD', hG'] at h1
  rw [stdHeight_eq, stdHeight_eq]
  have h2 : ratFuncAbsLogHeight Fq Kb ((G' : K') : Kb) ≤ ratFuncAbsLogHeight Fq Kb β +
      ∑ i ∈ m.support, (m i : ℝ) * ratFuncAbsLogHeight Fq Kb (r i) := by
    rw [← stdHeight_eq, ← stdHeight_eq, hG']
    refine (Sec9Proofs.stdH_mul_le _ _).trans (add_le_add le_rfl ?_)
    rw [Finsupp.prod]
    refine (stdH_prod_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [Sec9Proofs.stdH_pow, stdHeight_eq]
  have h3 : ∑ i ∈ m.support, (m i : ℝ) * ratFuncAbsLogHeight Fq Kb (r i) +
      (ν : ℝ) * ∑ k, ratFuncAbsLogHeight Fq Kb (r (Sum.inr k)) =
      ∑ i, ((m i : ℝ) + Sum.elim (fun _ => (0 : ℝ)) (fun _ => (ν : ℝ)) i) *
        stdHeight Fq Kb (r i) := by
    simp only [add_mul, Finset.sum_add_distrib, stdHeight_eq]
    congr 1
    · exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        rw [Finsupp.notMem_support_iff.1 hi]; simp
    · rw [Fintype.sum_sum_type, Finset.mul_sum]; simp
  have h1' : ratFuncAbsLogHeight Fq Kb (Sec9Draft.hasseKb K D ν (β * m.prod fun i e => r i ^ e)) ≤
      ratFuncAbsLogHeight Fq Kb ((G' : K') : Kb) +
        ν * ∑ k, ratFuncAbsLogHeight Fq Kb (r (Sum.inr k)) + C := by
    rw [hG']; exact h1
  rw [← h3]
  linarith

end General

/-! ### The ultrapower statement -/

section Frozen

open DenisAxSchanuel WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
open ZilberPinkLowDim.Sec9Proofs.DetKernel
open scoped ENNReal Topology

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- `𝔥`-comparison with nonnegative real weights and a bounded error. -/
theorem seqHt_le_lin (hU : UltraSetting U M) (a : ℕ → Kb) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (b : ι → ℕ → Kb) (C : ℝ)
    (h : ∀ᶠ n in (U : Filter ℕ), stdHeight Fq Kb (a n) ≤
      ∑ i ∈ s, c i * stdHeight Fq Kb (b i n) + C) :
    seqHt (stdHeight Fq Kb) M U a ≤
      ∑ i ∈ s, ENNReal.ofReal (c i) * seqHt (stdHeight Fq Kb) M U (b i) := by
  unfold seqHt
  have h0 : Tendsto (fun n => ENNReal.ofReal (max C 0 / M n)) (U : Filter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun n => max C 0 / M n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hU.2.2
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal h1).mono_left (hU.1.trans Nat.cofinite_eq_atTop.le)
  have ht := (tendsto_finsetSum s fun i _ =>
    ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (c i))
      (Sec9Proofs.tendsto_limsup_ultra U
        (fun n => ENNReal.ofReal (stdHeight Fq Kb (b i n) / M n)))
      (Or.inr ENNReal.ofReal_ne_top)).add h0
  rw [add_zero] at ht
  rw [← ht.limsup_eq]
  refine limsup_le_limsup (h.mono fun n hn => ?_)
  have hM := hU.2.1 n
  rw [Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (hc i)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      mul_nonneg (hc i) (div_nonneg (Sec9Proofs.stdH_nonneg _) hM.le),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc i) (div_nonneg (Sec9Proofs.stdH_nonneg _) hM.le))
      (div_nonneg (le_max_right _ _) hM.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hM.le
  linarith [le_max_left C 0]

set_option maxHeartbeats 1000000 in
/-- **`CstarSpan.entry_height`** (exact statement). -/
theorem entry_height_proof (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N ν : ℕ) (β : Kb), β ∈ Ksep K → ∀ m : Fin G.n ⊕ Fin t →₀ ℕ,
      m.degree ≤ d₀ + 1 →
      hgt (Fq := Fq) U M (Dst U K D ν (dg U β * m.prod fun i e =>
        (Sum.elim (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
          (fun j => Zc (G.cd.cls j)) c Y j N) a i) ^ e)) ≤
        ENNReal.ofReal (C * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) := by
  classical
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional (RatFunc Fq) K := hK.1
  obtain ⟨S, -, hS⟩ := hTr.2.2.2.1
  have hYh : ∀ j, hgt (Fq := Fq) U M (Y j) < ⊤ := fun j => (hTr.1 j).2
  have hsh := hTr.2.2.2.2.1
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < q := one_lt_card Fq
  set yt : ℝ := ∑ j, (hgt (Fq := Fq) U M (Y j)).toReal with hyt
  have hyt0 : 0 ≤ yt := Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg
  refine ⟨(d₀ + 1) * yt / (q - 1), by have : 0 < q - 1 := by linarith
                                      positivity, fun N ν β hβ m hm => ?_⟩
  -- representatives
  have hs := fun j => hS j N
  choose sq hsq hsqK using hs
  choose aq haq haqK using fun k => (ha k).1
  let r : ℕ → Fin G.n ⊕ Fin t → Kb := fun n => Sum.elim (fun j => sq j n) (fun k => aq k n)
  have hrep : ∀ i, Sum.elim (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
      (fun j => Zc (G.cd.cls j)) c Y j N) a i = Ultraproduct.mk U _ (fun n => r n i) := by
    rintro (j | k)
    · exact hsq j
    · exact haq k
  have helt : dg U β * (m.prod fun i e => (Sum.elim (fun j => x j - uTrunc p w U G
      (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a i) ^ e) =
      Ultraproduct.mk U _ (fun n => β * m.prod fun i e => r n i ^ e) := by
    simp only [hrep]
    have hpi : (fun n => m.prod fun i e => r n i ^ e) = m.prod fun i e => (fun n => r n i) ^ e := by
      funext n; simp [Finsupp.prod, Finset.prod_apply, Pi.pow_apply]
    rw [show (fun n => β * m.prod fun i e => r n i ^ e) =
      (fun _ => β) * (fun n => m.prod fun i e => r n i ^ e) from rfl, map_mul, hpi,
      map_finsuppProd]
    simp only [map_pow]
    rfl
  rw [helt, Dst_mk, hgt, frakH_mk]
  obtain ⟨C, hC⟩ := comp_bound K t₀ ht₀ D hD S ν β hβ m
  have hev : ∀ᶠ n in (U : Filter ℕ), (∀ j, ∃ h : r n (Sum.inl j) ∈ K,
      Sec9Draft.PolesIn K S ⟨_, h⟩) ∧ ∀ k, r n (Sum.inr k) ∈ K := by
    filter_upwards [(Filter.eventually_all.2 hsqK), (Filter.eventually_all.2 haqK)] with n h1 h2
    exact ⟨fun j => h1 j, fun k => h2 k⟩
  have hbd := seqHt_le_lin U M hU _ (Finset.univ : Finset (Fin G.n ⊕ Fin t))
    (fun i => (m i : ℝ) + Sum.elim (fun _ => (0 : ℝ)) (fun _ => (ν : ℝ)) i)
    (fun i => add_nonneg (Nat.cast_nonneg _) (by rcases i with j | k <;> simp))
    (fun i n => r n i) C (hev.mono fun n hn => hC (r n) hn.1 hn.2)
  refine hbd.trans ?_
  have hq0 : (0 : ℝ) < q - 1 := by linarith
  set ε : ℝ := q ^ (-(N : ℤ)) / (q - 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεE : ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ / ((Fintype.card Fq : ℝ≥0∞) - 1) =
      ENNReal.ofReal ε := by
    rw [hε, ENNReal.ofReal_div_of_pos hq0, zpow_neg, zpow_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by linarith),
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, hqdef, ENNReal.ofReal_natCast]
  have ha0 : ∀ k, seqHt (stdHeight Fq Kb) M U (fun n => r n (Sum.inr k)) = 0 := by
    intro k
    have := (ha k).2
    rw [hgt, haq k, frakH_mk] at this
    exact this
  have hs0 : ∀ j, seqHt (stdHeight Fq Kb) M U (fun n => r n (Sum.inl j)) ≤
      ENNReal.ofReal ((hgt (Fq := Fq) U M (Y j)).toReal * ε) := by
    intro j
    have h1 := hsh j N
    rw [show (fun n => r n (Sum.inl j)) = sq j from rfl, ← frakH_mk, ← hsq j]
    refine h1.trans (le_of_eq ?_)
    rw [mul_div_assoc, hεE, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_of_lt (hYh j))]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ha0, mul_zero, Finset.sum_const_zero]
  calc ∑ j, ENNReal.ofReal (m (Sum.inl j) : ℝ) *
        seqHt (stdHeight Fq Kb) M U (fun n => r n (Sum.inl j))
      ≤ ∑ j, ENNReal.ofReal ((m (Sum.inl j) : ℝ) * ((hgt (Fq := Fq) U M (Y j)).toReal * ε)) :=
        Finset.sum_le_sum fun j _ => by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact mul_le_mul_right (hs0 j) _
    _ = ENNReal.ofReal (∑ j, (m (Sum.inl j) : ℝ) * ((hgt (Fq := Fq) U M (Y j)).toReal * ε)) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmj : ∀ j, (m (Sum.inl j) : ℝ) ≤ d₀ + 1 := fun j => by
          exact_mod_cast (Finsupp.le_degree (Sum.inl j) m).trans hm
        calc ∑ j, (m (Sum.inl j) : ℝ) * ((hgt (Fq := Fq) U M (Y j)).toReal * ε)
            ≤ ∑ j, ((d₀ : ℝ) + 1) * ((hgt (Fq := Fq) U M (Y j)).toReal * ε) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (hmj j) (by positivity)
          _ = (d₀ + 1) * yt / (q - 1) * q ^ (-(N : ℤ)) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul, hε, hyt]
              ring

end Frozen

end

end ZilberPinkLowDim.Sec9Proofs.EntryHeight
