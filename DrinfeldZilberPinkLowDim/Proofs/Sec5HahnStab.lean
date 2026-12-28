module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnTheta

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `E_X(g) = 0` forces `F(y + Θ(g)(Y)) = F(y)` (for `HahnC.hahnPt_stab`)

Task ZL-19 (`opus-zpl-f5d`). The exponents of `Θ(g)(Y)` are positive, so `F(p + Θ(g)(Y))` has
exponents `≥ 0` and constant term `F(p)` (`coeff0`, a ring homomorphism on series with
exponents `≥ 0`). If `F ≠ 0` and `E_X(g) = -v(F(p + Θ(g)(Y))) = 0`, then
`F(p + Θ(g)(Y)) = F(p)`, and specializing `p ↦ x` over `k̄[p]` gives
`F(x + Θ(g)(Y)) = F(x)` (`stab_of_EX_zero`).

No `sorry`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open HahnShift HahnSeries OrderDual

noncomputable section

namespace HahnStab

/-! ### Series with exponents `≥ 0` and their constant term -/

section Nonneg

variable {R : Type*} [CommRing R]

/-- Series with exponents `≥ 0`. -/
def nonnegSub : Subring (HahnSeries ℚᵒᵈ R) where
  carrier := {x | ∀ f ∈ x.support, 0 ≤ ofDual f}
  zero_mem' := fun f hf => by simp at hf
  one_mem' := fun f hf => by
    rw [← single_zero_one] at hf
    rw [support_single_subset hf]; rfl
  add_mem' := fun {x y} hx hy f hf => by
    rcases HahnSeries.support_add_subset x y hf with h | h
    · exact hx f h
    · exact hy f h
  neg_mem' := fun {x} hx f hf => hx f (by rwa [support_neg] at hf)
  mul_mem' := fun {x y} hx hy f hf => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hf)
    have := hx a ha
    have := hy b hb
    change 0 ≤ ofDual a + ofDual b
    linarith

theorem coeff_mul_zero_of_nonneg {x y : HahnSeries ℚᵒᵈ R} (hx : x ∈ nonnegSub (R := R))
    (hy : y ∈ nonnegSub (R := R)) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  by_cases h0 : x.coeff 0 * y.coeff 0 = 0
  · rw [h0]
    refine Finset.sum_eq_zero fun ab hab => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hab
    have ha := hx _ h1
    have hb := hy _ h2
    have : ofDual ab.1 + ofDual ab.2 = 0 := congrArg ofDual h3
    have ha0 : ab.1 = 0 := ofDual.injective (by change ofDual ab.1 = 0; linarith)
    have hb0 : ab.2 = 0 := ofDual.injective (by change ofDual ab.2 = 0; linarith)
    rw [ha0, hb0, h0]
  · rw [Finset.sum_eq_single (0, 0)]
    · intro ab hab hne
      obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hab
      have ha := hx _ h1
      have hb := hy _ h2
      have : ofDual ab.1 + ofDual ab.2 = 0 := congrArg ofDual h3
      have ha0 : ab.1 = 0 := ofDual.injective (by change ofDual ab.1 = 0; linarith)
      have hb0 : ab.2 = 0 := ofDual.injective (by change ofDual ab.2 = 0; linarith)
      exact absurd (Prod.ext ha0 hb0) hne
    · intro h
      exfalso
      apply h
      refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, by simp⟩
      · exact (HahnSeries.mem_support _ _).mpr (left_ne_zero_of_mul h0)
      · exact (HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul h0)

/-- The constant term on series with exponents `≥ 0`. -/
def coeff0 : nonnegSub (R := R) →+* R where
  toFun x := (x : HahnSeries ℚᵒᵈ R).coeff 0
  map_one' := by simp [HahnSeries.coeff_one]
  map_mul' x y := coeff_mul_zero_of_nonneg x.2 y.2
  map_zero' := rfl
  map_add' x y := rfl

end Nonneg

/-! ### `F(p + Θ(h)(Y))` -/

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-- **`F(p + θ) = F(p)` when `E = 0`**, for `θ` with positive exponents. -/
theorem SR_eq_C {N : ℕ} (F : MvPolynomial (Fin N) Kb) (θ : Fin N → HahnSeries ℚᵒᵈ Kb)
    (hθ : ∀ i, ∀ f ∈ (θ i).support, 0 < ofDual f) (hE : ee (SR F θ) = 0) :
    SR F θ = HahnSeries.C F := by
  classical
  let S := nonnegSub (R := Rp N Kb)
  have hC : ∀ c : Rp N Kb, HahnSeries.C c ∈ S := fun c f hf => by
    rw [C_apply] at hf
    rw [support_single_subset hf]; rfl
  have hiota : ∀ i, iota N Kb (θ i) ∈ S := fun i f hf => by
    have : f ∈ (θ i).support := by
      intro h0
      apply hf
      change algebraMap Kb (Rp N Kb) ((θ i).coeff f) = 0
      rw [h0, map_zero]
    exact (hθ i f this).le
  let gS : Kb →+* S := ((HahnSeries.C : Rp N Kb →+* HahnSeries ℚᵒᵈ (Rp N Kb)).comp
    (algebraMap Kb (Rp N Kb))).codRestrict S fun c => hC _
  let vS : Fin N → S := fun i => ⟨HahnSeries.C (MvPolynomial.X i) + iota N Kb (θ i),
    S.add_mem (hC _) (hiota i)⟩
  have hSR : SR F θ = S.subtype (MvPolynomial.eval₂ gS vS F) := by
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  have hc0 : (SR F θ).coeff 0 = F := by
    rw [hSR]
    change coeff0 (MvPolynomial.eval₂ gS vS F) = F
    rw [MvPolynomial.eval₂_comp_left]
    conv_rhs => rw [← MvPolynomial.eval₂_eta F]
    congr 1
    · refine RingHom.ext fun c => ?_
      change (HahnSeries.C (algebraMap Kb (Rp N Kb) c)).coeff 0 = _
      rw [C_apply, coeff_single_same]
      rfl
    · funext i
      change (HahnSeries.C (MvPolynomial.X i) + iota N Kb (θ i)).coeff 0 = _
      rw [HahnSeries.coeff_add, C_apply, coeff_single_same]
      have : (iota N Kb (θ i)).coeff 0 = 0 := by
        change algebraMap Kb (Rp N Kb) ((θ i).coeff 0) = 0
        by_contra h
        have h1 : (θ i).coeff 0 ≠ 0 := fun h' => h (by rw [h', map_zero])
        exact lt_irrefl _ (hθ i 0 ((HahnSeries.mem_support _ _).mpr h1))
      rw [this, add_zero]
  by_cases hF : F = 0
  · subst hF
    unfold SR
    rw [MvPolynomial.eval₂_zero, map_zero]
  have hne : SR F θ ≠ 0 := fun h => hF (by rw [← hc0, h, HahnSeries.coeff_zero])
  have hmem : SR F θ ∈ S := by rw [hSR]; exact (MvPolynomial.eval₂ gS vS F).2
  refine HahnSeries.ext (funext fun f => ?_)
  rw [C_apply, coeff_single]
  split_ifs with hf
  · rw [hf, hc0]
  · by_contra hcf
    have h1 := hmem f ((HahnSeries.mem_support _ _).mpr hcf)
    have h2 : (SR F θ).order ≤ f := order_le_of_coeff_ne_zero hcf
    have h3 : ofDual f ≤ ofDual (SR F θ).order := h2
    have : ofDual (SR F θ).order = 0 := hE
    exact hf (ofDual.injective (by change ofDual f = 0; linarith))

/-- **`E_X(h) = 0` gives `F(x + Θ(h)(Y)) = F(x)`** for every `x ∈ k̄^N`. -/
theorem stab_of_EX_zero (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) (h : BVec G β)
    (hE : EX G β F h = 0) (x : Fin N → Kb) :
    MvPolynomial.aeval (fun i => algebraMap Kb (HahnSeries ℚᵒᵈ (kappa N Kb)) (x i) +
        thetaSeries G (kappa N Kb) (h (β i) ⟨i, rfl⟩)) F =
      algebraMap Kb (HahnSeries ℚᵒᵈ (kappa N Kb)) (MvPolynomial.eval x F) := by
  rw [HahnTheta.EX_eq_ee] at hE
  have hpos : ∀ i, ∀ f ∈ (HahnTheta.thetaVec G β h i).support, 0 < ofDual f := fun i f hf =>
    (ThetaFacts.thetaSeries_exp G hG hmax Kb _ f hf).1
  have hSR := SR_eq_C F _ hpos hE
  let Φ : HahnSeries ℚᵒᵈ (Rp N Kb) →+* HahnSeries ℚᵒᵈ (kappa N Kb) :=
    (mapRH (algebraMap Kb (kappa N Kb))).comp (mapRH (MvPolynomial.eval x))
  have h1 := congrArg Φ hSR
  have hev : (MvPolynomial.eval x).comp (algebraMap Kb (Rp N Kb)) = RingHom.id Kb :=
    RingHom.ext fun c => by simp
  unfold SR at h1
  rw [MvPolynomial.eval₂_comp_left] at h1
  have hΦC : ∀ c : Rp N Kb, Φ (HahnSeries.C c) =
      HahnSeries.C (algebraMap Kb (kappa N Kb) (MvPolynomial.eval x c)) := fun c => by
    simp only [Φ, RingHom.comp_apply, mapRH_C]
  rw [hΦC] at h1
  rw [MvPolynomial.aeval_def, HahnSeries.algebraMap_apply (R := Kb) (A := kappa N Kb), ← h1]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, hΦC, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    rw [HahnSeries.algebraMap_apply]
  · funext i
    simp only [Function.comp_apply, map_add, hΦC, MvPolynomial.eval_X, HahnSeries.algebraMap_apply]
    congr 1
    change _ = mapRH (algebraMap Kb (kappa N Kb)) (mapRH (MvPolynomial.eval x)
      (mapRH (algebraMap Kb (Rp N Kb)) (thetaSeries G Kb (h (β i) ⟨i, rfl⟩))))
    rw [mapRH_comp (algebraMap Kb (Rp N Kb)) (MvPolynomial.eval x), hev,
      ThetaFacts.thetaSeries_map]
    rfl

end HahnStab

end

end ZilberPinkLowDim.Sec5
