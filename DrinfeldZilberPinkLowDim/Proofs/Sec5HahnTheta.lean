module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnShift
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnSigma

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `Θ(x)(Y)` and `E_X` (`lem:hahn`(b), helpers `EX_approx`, `EX_tsmul`)

Task ZL-19 (`opus-zpl-s5q`).

* `twSeriesHahn_map`, `thetaSeries_map`: `Θ(x)(Y)` over `κ` is the image of `Θ(x)(Y)` over `k̄`
  (no `sorry`).
* `EX_eq_ee`: `E_X(g)` computed over `k̄[p]` (no `sorry`).
* `thetaSeries_sub` (additivity) and `thetaSeries_bdd` (exponents `≤ |x|^r`), from
  `Infra/ThetaFacts.lean` (modulo the finite-level facts about `thetaE` there).
* `EX_approx_of`: the ultrametric bound `|E_X(g) - E_X(g')| ≤ D_F max(1, R^r)` from
  `HahnShift.ee_SR_sub_le` and the two open `Θ` properties.
* `exists_sigma` (open): the substitution `σ : Y ↦ Θ(T^n)(Y)` (manuscript, before `lem:hahn`;
  Neumann's lemma), and `EX_tsmul_of`: `E_X(T^n g) = q^{n r} E_X(g)` from it.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open HahnShift

noncomputable section

namespace HahnTheta

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

theorem twSeriesHahn_map (κ : Type*) [Field κ] [Algebra Kb κ] (a : ℤ → Kb) :
    twSeriesHahn Fq κ a = mapRH (algebraMap Kb κ) (twSeriesHahn Fq Kb a) := by
  unfold twSeriesHahn
  split_ifs with h
  · ext e
    rw [mapRH_apply, HahnSeries.map_coeff]
    by_cases he : e ∈ Set.range (expEmb (Fq := Fq) h.choose)
    · obtain ⟨j, rfl⟩ := he
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
      simp [HahnSeries.coeff_toPowerSeries_symm]
    · rw [HahnSeries.embDomain_notin_range he, HahnSeries.embDomain_notin_range he, map_zero]
  · exact (map_zero _).symm

theorem thetaSeries_map (κ : Type*) [Field κ] [Algebra Kb κ] {lam : Fin G.cd.ℓ}
    (x : Einf G lam) :
    thetaSeries G κ x = mapRH (algebraMap Kb κ) (thetaSeries G Kb x) :=
  twSeriesHahn_map κ _

/-- The `Θ`-series of the coordinates of a blockwise vector. -/
def thetaVec {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) : Fin N → HahnSeries ℚᵒᵈ Kb :=
  fun i => thetaSeries G Kb (g (β i) ⟨i, rfl⟩)

/-- **`E_X(g)` over `k̄[p]`**. -/
theorem EX_eq_ee {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (g : BVec G β) : EX G β F g = ee (SR F (thetaVec G β g)) := by
  have hinj : Function.Injective (algebraMap (Rp N Kb) (kappa N Kb)) :=
    IsFractionRing.injective _ _
  rw [← ee_mapRH _ hinj]
  unfold EX ee SR
  congr 2
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, mapRH_C]
    rw [← IsScalarTower.algebraMap_apply]
  · funext i
    simp only [Function.comp_apply, map_add, mapRH_C, iota, mapRH_comp, thetaVec]
    rw [thetaSeries_map G (kappa N Kb), ← IsScalarTower.algebraMap_eq]

/-! ### Properties of `Θ` (from `Infra/ThetaFacts.lean`) -/

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`Θ` is additive**. Manuscript (`sec:height`, "Hahn series"): `c ↦ ψ_{λ,c}` extends to
a ring embedding `E_λ → k̄((τ^{-1}))`, isometric up to the factor `r`, hence to a continuous ring
embedding `Θ` of `E_{λ,∞}`; `thetaCoeff` is its coefficientwise limit. -/
theorem thetaSeries_sub (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (x y : Einf G lam) :
    thetaSeries G Kb (x - y) = thetaSeries G Kb x - thetaSeries G Kb y :=
  ThetaFacts.thetaSeries_sub G hG hmax Kb x y

/-- **The exponents of `Θ(x)(Y)` are at most `|x|^r`**: `deg Θ(x) = r log_q |x|`, and
`Θ(x)(Y) = ∑_{k ≤ deg Θ(x)} Θ(x)_k Y^{q^k}`. -/
theorem thetaSeries_bdd (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (x : Einf G lam) : Bdd (thetaSeries G Kb x) (‖x‖ ^ (G.cd.ψ lam).r) :=
  fun e he => (ThetaFacts.thetaSeries_exp G hG hmax Kb x e he).2

theorem thetaSeries_zero (hG : IsNormalized G) (hmax : HasMaxOrders G) (κ : Type*) [Field κ]
    [Algebra Kb κ] {lam : Fin G.cd.ℓ} : thetaSeries G κ (0 : Einf G lam) = 0 := by
  have h := thetaSeries_sub G hG hmax (0 : Einf G lam) 0
  rw [sub_self, sub_self] at h
  rw [thetaSeries_map, h, map_zero]

/-- **The ultrametric bound** (`lem:hahn`(b)). -/
theorem EX_approx_of (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (g g' : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0)
    (hg' : ∀ lam, lam ≠ lam0 → g' lam = 0) (R : ℝ) (hR : 0 ≤ R)
    (hgg' : ∀ i, ‖g lam0 i - g' lam0 i‖ ≤ R) :
    |(EX G β F g : ℝ) - EX G β F g'| ≤ F.totalDegree * max 1 (R ^ (G.cd.ψ lam0).r) := by
  rw [EX_eq_ee, EX_eq_ee]
  refine ee_SR_sub_le F _ _ _ (le_trans zero_le_one (le_max_left _ _)) fun i => ?_
  simp only [thetaVec]
  rw [← thetaSeries_sub G hG hmax]
  refine (thetaSeries_bdd G hG hmax _).mono ?_
  by_cases hi : β i = lam0
  · have key : ∀ (lam : Fin G.cd.ℓ) (hl : β i = lam), lam = lam0 →
        ‖g lam ⟨i, hl⟩ - g' lam ⟨i, hl⟩‖ ^ (G.cd.ψ lam).r ≤ max 1 (R ^ (G.cd.ψ lam0).r) := by
      rintro lam hl rfl
      exact (pow_le_pow_left₀ (norm_nonneg _) (hgg' _) _).trans (le_max_right _ _)
    exact key _ rfl hi
  · rw [hg _ hi, hg' _ hi, Pi.zero_apply, sub_zero, norm_zero,
      zero_pow (G.cd.ψ (β i)).r_pos.ne']
    exact zero_le_one.trans (le_max_left _ _)

/-- **The substitution `σ : Y ↦ Θ(a)(Y)`** for `0 ≠ a ∈ A` (`HahnSigma.exists_sigma`): a ring
homomorphism on a subring of the Hahn field over `κ` containing the constants and the `Θ(x)(Y)`,
with `deg ∘ σ = |a|^r deg` and `σ(Θ(x)(Y)) = Θ(a x)(Y)`. Manuscript (before `lem:hahn`): the
substitution `Y ↦ Z = Θ(a)(Y)`. -/
theorem exists_sigma (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam0 : Fin G.cd.ℓ) (N : ℕ)
    {a : Polynomial Fq} (ha : a ≠ 0) :
    ∃ (A : Subring (HahnSeries ℚᵒᵈ (kappa N Kb))) (σ : A →+* HahnSeries ℚᵒᵈ (kappa N Kb)),
      (∀ c, ∃ h : HahnSeries.C c ∈ A, σ ⟨_, h⟩ = HahnSeries.C c) ∧
      (∀ S : A, ee (σ S) = (Fintype.card Fq : ℚ) ^ (a.natDegree * (G.cd.ψ lam0).r) *
        ee (S : HahnSeries ℚᵒᵈ (kappa N Kb))) ∧
      ∀ x : Einf G lam0, ∃ h : thetaSeries G (kappa N Kb) x ∈ A,
        σ ⟨_, h⟩ = thetaSeries G (kappa N Kb) (coeE G (HahnSigma.polyE' G lam0 a) * x) :=
  HahnSigma.exists_sigma G hG hmax lam0 (kappa N Kb) ha

/-- **Homogeneity** `E_X(a g) = |a|^r E_X(g)` for `0 ≠ a ∈ A` and `g = (g_{λ₀}, 0)`. -/
theorem EX_asmul_of (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (g : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0) {a : Polynomial Fq} (ha : a ≠ 0) :
    EX G β F (fun lam i => coeE G (HahnSigma.polyE' G lam a) * g lam i) =
      (Fintype.card Fq : ℚ) ^ (a.natDegree * (G.cd.ψ lam0).r) * EX G β F g := by
  obtain ⟨A, σ, hC, hord, hθ⟩ := exists_sigma G hG hmax lam0 N ha
  have hcoord : ∀ i : Fin N, ∃ h : thetaSeries G (kappa N Kb) (g (β i) ⟨i, rfl⟩) ∈ A,
      σ ⟨_, h⟩ = thetaSeries G (kappa N Kb)
        (coeE G (HahnSigma.polyE' G (β i) a) * g (β i) ⟨i, rfl⟩) := by
    intro i
    by_cases hi : β i = lam0
    · have key : ∀ (lam : Fin G.cd.ℓ) (hl : β i = lam), lam = lam0 →
          ∃ h : thetaSeries G (kappa N Kb) (g lam ⟨i, hl⟩) ∈ A,
            σ ⟨_, h⟩ = thetaSeries G (kappa N Kb)
              (coeE G (HahnSigma.polyE' G lam a) * g lam ⟨i, hl⟩) := by
        rintro lam hl rfl
        exact hθ _
      exact key _ rfl hi
    · rw [hg _ hi, Pi.zero_apply, mul_zero, thetaSeries_zero G hG hmax]
      exact ⟨A.zero_mem, by rw [show (⟨0, A.zero_mem⟩ : A) = 0 from rfl, σ.map_zero]⟩
  choose hmem hσ using hcoord
  let gA : Kb →+* A := ((HahnSeries.C : kappa N Kb →+* HahnSeries ℚᵒᵈ (kappa N Kb)).comp
    (algebraMap Kb (kappa N Kb))).codRestrict A fun c => (hC _).1
  let vA : Fin N → A := fun i =>
    ⟨HahnSeries.C (algebraMap (MvPolynomial (Fin N) Kb) (kappa N Kb) (MvPolynomial.X i)) +
      thetaSeries G (kappa N Kb) (g (β i) ⟨i, rfl⟩), A.add_mem (hC _).1 (hmem i)⟩
  have hE : (A.subtype (MvPolynomial.eval₂ gA vA F)) =
      MvPolynomial.eval₂ ((HahnSeries.C : kappa N Kb →+* HahnSeries ℚᵒᵈ (kappa N Kb)).comp
        (algebraMap Kb (kappa N Kb)))
      (fun i => HahnSeries.C (algebraMap (MvPolynomial (Fin N) Kb) (kappa N Kb)
          (MvPolynomial.X i)) + thetaSeries G (kappa N Kb) (g (β i) ⟨i, rfl⟩)) F := by
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  have hσE : σ (MvPolynomial.eval₂ gA vA F) =
      MvPolynomial.eval₂ ((HahnSeries.C : kappa N Kb →+* HahnSeries ℚᵒᵈ (kappa N Kb)).comp
        (algebraMap Kb (kappa N Kb)))
      (fun i => HahnSeries.C (algebraMap (MvPolynomial (Fin N) Kb) (kappa N Kb)
          (MvPolynomial.X i)) + thetaSeries G (kappa N Kb)
            (coeE G (HahnSigma.polyE' G (β i) a) * g (β i) ⟨i, rfl⟩)) F := by
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · refine RingHom.ext fun c => ?_
      exact (hC _).2
    · funext i
      have : vA i = ⟨_, (hC (algebraMap (MvPolynomial (Fin N) Kb) (kappa N Kb)
          (MvPolynomial.X i))).1⟩ + ⟨_, hmem i⟩ := rfl
      simp only [Function.comp_apply]
      rw [this, σ.map_add, (hC _).2, hσ i]
  have h1 := hord (MvPolynomial.eval₂ gA vA F)
  rw [hσE] at h1
  change ee _ = _ * ee (A.subtype (MvPolynomial.eval₂ gA vA F)) at h1
  rw [hE] at h1
  exact h1

/-- **Homogeneity** `E_X(T^n g) = q^{n r} E_X(g)` for `g = (g_{λ₀}, 0)`. -/
theorem EX_tsmul_of (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (g : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (n : ℕ) :
    (EX G β F (fun lam i => coeE G (algebraMap (RatFunc Fq) (G.E lam) (RatFunc.X ^ n)) *
        g lam i) : ℝ) =
      ((Fintype.card Fq : ℝ) ^ n) ^ (G.cd.ψ lam0).r * EX G β F g := by
  have hX : (RatFunc.X : RatFunc Fq) ^ n =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ n) := by
    rw [map_pow, RatFunc.algebraMap_X]
  have h := EX_asmul_of G hG hmax β lam0 F g hg (a := Polynomial.X ^ n)
    (pow_ne_zero _ Polynomial.X_ne_zero)
  simp only [HahnSigma.polyE', ← hX, Polynomial.natDegree_X_pow] at h
  rw [h]
  push_cast
  ring

end HahnTheta

end

end ZilberPinkLowDim.Sec5
