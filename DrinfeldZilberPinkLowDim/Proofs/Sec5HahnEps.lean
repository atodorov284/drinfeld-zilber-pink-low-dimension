module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Proofs.Sec5DeltaLmul

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: continuity of `ε_X` (`lem:hahn`(b), helper `epsX_tendsto`)

Task ZL-19 (`opus-zpl-s5q`). The function `ε_X(g) = δ_X(Ψ) / ∏_λ minorNorm(Ψ_λ)^{r_λ}` of
`sec:height` ("Positivity for points of codimension `n-1`") is computed with an arbitrary kernel
matrix `Ψ` of `g` (`epsX` makes a choice).

* `minorNorm_lmul`: `|ω(RΨ)| = |det R| |ω(Ψ)|` (the maximal minors of `RΨ` are `det R` times those
  of `Ψ`; no `sorry`).
* `deltaExt_lmul`: `δ_X(RΨ) = ∏_λ |det R_λ|^{r_λ} δ_X(Ψ)` for blockwise square `R`
  (`Proofs/Sec5DeltaLmul.lean`: transvections and diagonal matrices over the `E_λ`, with
  `q^{deg_τ ψ_γ} = |γ|^r`, then `prop:continuity`).
* `exists_lmul_of_isKernelMat`: two kernel matrices of `g` differ by a blockwise square `R`
  (linear algebra; no `sorry`).
* `epsX_eq_ratio`: `ε_X(g)` may be computed with any kernel matrix (from the three above).
* `kmat`: an explicit kernel matrix depending continuously on `g` (rows `g_{i₀} e_j - g_j e_{i₀}`
  in block `λ₀`, identity elsewhere), and `epsX_tendsto_of`: sequential continuity of `ε_X` at
  `g = (g_{λ₀}, 0) ≠ 0` (from `epsX_eq_ratio`, `kmat` and `continuity_gen`).
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open Filter Topology

noncomputable section

namespace HahnEps

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

/-- `δ_X(Ψ) / ∏_λ minorNorm(Ψ_λ)^{r_λ}` for a blockwise matrix `Ψ`. -/
def ratio {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {S : Fin G.cd.ℓ → ℕ}
    (Ψ : BMat G β S) : ℝ :=
  deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G Ψ) /
    ∏ lam, minorNorm G (Ψ lam) ^ (G.cd.ψ lam).r

/-- Blockwise left multiplication `RΨ` by square matrices `R_λ`. -/
def lmul {N : ℕ} {β : Fin N → Fin G.cd.ℓ} {S : Fin G.cd.ℓ → ℕ}
    (R : ∀ lam, Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam)) (Ψ : BMat G β S) : BMat G β S :=
  fun lam a i => ∑ b, R lam a b * Ψ lam b i

/-! ### Maximal minors -/

theorem minorNorm_nonneg {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*} [Fintype ι]
    (Ψ : Fin s → ι → Einf G lam) : 0 ≤ minorNorm G Ψ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem le_minorNorm {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*} [Fintype ι]
    (Ψ : Fin s → ι → Einf G lam) (e : Fin s ↪ ι) :
    ‖(Matrix.of fun a b => Ψ a (e b)).det‖ ≤ minorNorm G Ψ := by
  classical
  exact le_ciSup (f := fun e : Fin s ↪ ι => ‖(Matrix.of fun a b => Ψ a (e b)).det‖)
    (Set.finite_range _).bddAbove e

theorem exists_det_ne_zero_of_minorNorm_ne_zero {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*}
    [Fintype ι] (Ψ : Fin s → ι → Einf G lam) (h : minorNorm G Ψ ≠ 0) :
    ∃ e : Fin s ↪ ι, (Matrix.of fun a b => Ψ a (e b)).det ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  unfold minorNorm
  simp [hc]

theorem minorNorm_lmul {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*} [Fintype ι]
    (R : Matrix (Fin s) (Fin s) (Einf G lam)) (Ψ : Fin s → ι → Einf G lam) :
    minorNorm G (fun a i => ∑ b, R a b * Ψ b i) = ‖R.det‖ * minorNorm G Ψ := by
  unfold minorNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  refine iSup_congr fun e => ?_
  have : (Matrix.of fun a b => ∑ c, R a c * Ψ c (e b)) = R * Matrix.of fun a b => Ψ a (e b) := by
    ext a b
    simp [Matrix.mul_apply]
  rw [this, Matrix.det_mul, norm_mul]

theorem continuous_minorNorm {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*} [Fintype ι] :
    Continuous fun Ψ : Fin s → ι → Einf G lam => minorNorm G Ψ := by
  classical
  unfold minorNorm
  by_cases he : IsEmpty (Fin s ↪ ι)
  · simp only [Real.iSup_of_isEmpty]
    exact continuous_const
  · rw [not_isEmpty_iff] at he
    have hne : (Finset.univ : Finset (Fin s ↪ ι)).Nonempty := Finset.univ_nonempty
    have : (fun Ψ : Fin s → ι → Einf G lam =>
        ⨆ e : Fin s ↪ ι, ‖(Matrix.of fun a b => Ψ a (e b)).det‖) =
        fun Ψ => Finset.univ.sup' hne (fun e : Fin s ↪ ι =>
          ‖(Matrix.of fun a b => Ψ a (e b)).det‖) := by
      funext Ψ
      rw [Finset.sup'_univ_eq_ciSup]
    rw [this]
    refine Continuous.finset_sup'_apply hne fun e _ => ?_
    refine (Continuous.matrix_det ?_).norm
    refine continuous_matrix fun a b => ?_
    exact (continuous_apply (e b)).comp (continuous_apply a)

/-! ### `δ_X` under blockwise left multiplication -/

/-- **`δ_X(RΨ) = ∏_λ |det R_λ|^{r_λ} δ_X(Ψ)`** for a blockwise square `R` and `d = dim X` rows
(`DeltaLmul.deltaExt_lmul_proof`). Manuscript (before "Hahn series"): for rational `R` and integral `Ψ`,
`f_{RΨ} = f_R ∘ f_Ψ` and the étale isogeny `f_R` has degree
`#ker f_R = ∏_λ #(B_λ / det R_λ)^{d_λ} = ∏_λ |det R_λ|^{r_λ}` (`0`-th Fitting ideal of
`coker R_λ`, `ker f_{R_λ} ≅ Hom(coker R_λ, ψ_λ)`); the general case by `prop:continuity`
(`continuity_gen`). Both sides vanish when `det R = 0` or `f_Ψ|_X` is not dominant. -/
theorem deltaExt_lmul [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (X : Set (Fin N → Kb)) (hX : IsIrred X) {S : Fin G.cd.ℓ → ℕ}
    (hS : ∑ lam, S lam = vdim X)
    (R : ∀ lam, Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam)) (Ψ : BMat G β S) :
    deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G (lmul G R Ψ)) =
      (∏ lam, ‖(R lam).det‖ ^ (G.cd.ψ lam).r) *
        deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G Ψ) :=
  DeltaLmul.deltaExt_lmul_proof G β X hG hmax hX hS R Ψ

/-! ### Two kernel matrices differ by a square matrix -/

theorem exists_mul_of_rows {K : Type*} [Field K] {ι : Type*} [Fintype ι] {s : ℕ}
    (W : Submodule K (ι → K)) (hW : Module.finrank K W ≤ s) (Ψ1 Ψ2 : Fin s → ι → K)
    (h1 : ∃ e : Fin s ↪ ι, (Matrix.of fun a b => Ψ1 a (e b)).det ≠ 0)
    (hrow1 : ∀ a, Ψ1 a ∈ W) (hrow2 : ∀ a, Ψ2 a ∈ W) :
    ∃ R : Matrix (Fin s) (Fin s) K, ∀ a i, Ψ2 a i = ∑ b, R a b * Ψ1 b i := by
  classical
  obtain ⟨e, he⟩ := h1
  have hli : LinearIndependent K Ψ1 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hv : Matrix.vecMul c (Matrix.of fun a b => Ψ1 a (e b)) = 0 := by
      funext b
      have := congrFun hc (e b)
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
    have := Matrix.eq_zero_of_vecMul_eq_zero he hv
    exact fun a => congrFun this a
  have hle : Submodule.span K (Set.range Ψ1) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hrow1 a
  have hrank : Module.finrank K (Submodule.span K (Set.range Ψ1)) = s := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have heq : Submodule.span K (Set.range Ψ1) = W :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hrank]; exact hW)
  have hmem : ∀ a, ∃ c : Fin s → K, ∑ b, c b • Ψ1 b = Ψ2 a := by
    intro a
    have := hrow2 a
    rw [← heq] at this
    exact (Submodule.mem_span_range_iff_exists_fun K).mp this
  choose R hR using hmem
  refine ⟨Matrix.of R, fun a i => ?_⟩
  have := congrFun (hR a) i
  rw [← this]
  simp [Finset.sum_apply]

theorem card_bidx_sum {N : ℕ} (β : Fin N → Fin G.cd.ℓ) :
    ∑ lam, Fintype.card (BIdx G β lam) = N := by
  rw [← Fintype.card_sigma]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv β), Fintype.card_fin]

theorem sum_S_of_isKernelMat {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G β S) (g : BVec G β) (h : IsKernelMat G β lam0 Ψ g) :
    ∑ lam, S lam + 1 = N := by
  classical
  obtain ⟨h0, h1, -, -⟩ := h
  rw [← card_bidx_sum G β, ← Finset.add_sum_erase _ _ (Finset.mem_univ lam0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ lam0), ← h0]
  rw [Finset.sum_congr rfl fun lam hlam => h1 lam (Finset.ne_of_mem_erase hlam)]
  ring

theorem S_eq_of_isKernelMat {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    {S1 S2 : Fin G.cd.ℓ → ℕ} (Ψ1 : BMat G β S1) (Ψ2 : BMat G β S2) (g : BVec G β)
    (h1 : IsKernelMat G β lam0 Ψ1 g) (h2 : IsKernelMat G β lam0 Ψ2 g) : S1 = S2 := by
  funext lam
  by_cases h : lam = lam0
  · subst h
    have := h1.1
    have := h2.1
    omega
  · rw [h1.2.1 lam h, h2.2.1 lam h]

theorem exists_lmul_of_isKernelMat {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    {S : Fin G.cd.ℓ → ℕ} (Ψ1 Ψ2 : BMat G β S) (g : BVec G β) (hg0 : g lam0 ≠ 0)
    (h1 : IsKernelMat G β lam0 Ψ1 g) (h2 : IsKernelMat G β lam0 Ψ2 g) :
    ∃ R : ∀ lam, Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam), Ψ2 = lmul G R Ψ1 := by
  classical
  have key : ∀ lam, ∃ R : Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam),
      ∀ a i, Ψ2 lam a i = ∑ b, R a b * Ψ1 lam b i := by
    intro lam
    let f : (BIdx G β lam → Einf G lam) →ₗ[Einf G lam] Einf G lam :=
      { toFun := fun x => ∑ i, x i * g lam i
        map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.mul_sum, mul_assoc] }
    have hW : Module.finrank (Einf G lam) (LinearMap.ker f) ≤ S lam := by
      by_cases hl : lam = lam0
      · subst hl
        have hsurj : Module.finrank (Einf G lam) (LinearMap.range f) = 1 := by
          have : LinearMap.range f = ⊤ := by
            obtain ⟨i, hi⟩ : ∃ i, g lam i ≠ 0 := by
              by_contra hc; push_neg at hc; exact hg0 (funext hc)
            refine eq_top_iff.mpr fun y _ => ⟨fun j => if j = i then y / g lam i else 0, ?_⟩
            simp [f, hi]
          rw [this, finrank_top, Module.finrank_self]
        have := LinearMap.finrank_range_add_finrank_ker f
        rw [hsurj, Module.finrank_fintype_fun_eq_card] at this
        have := h1.1
        omega
      · rw [h1.2.1 lam hl]
        calc Module.finrank (Einf G lam) (LinearMap.ker f)
            ≤ Module.finrank (Einf G lam) (BIdx G β lam → Einf G lam) :=
              Submodule.finrank_le _
          _ = _ := Module.finrank_fintype_fun_eq_card _
    exact exists_mul_of_rows (LinearMap.ker f) hW (Ψ1 lam) (Ψ2 lam)
      (exists_det_ne_zero_of_minorNorm_ne_zero G _ (h1.2.2.1 lam))
      (fun a => h1.2.2.2 lam a) (fun a => h2.2.2.2 lam a)
  choose R hR using key
  exact ⟨R, funext fun lam => funext fun a => funext fun i => hR lam a i⟩

/-- **`ε_X` may be computed with any kernel matrix.** -/
theorem ratio_eq_of_isKernelMat [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (lam0 : Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hdim : vdim X + 1 = N)
    {S1 S2 : Fin G.cd.ℓ → ℕ} (Ψ1 : BMat G β S1) (Ψ2 : BMat G β S2) (g : BVec G β)
    (hg0 : g lam0 ≠ 0) (h1 : IsKernelMat G β lam0 Ψ1 g) (h2 : IsKernelMat G β lam0 Ψ2 g) :
    ratio G β X Ψ1 = ratio G β X Ψ2 := by
  obtain rfl := S_eq_of_isKernelMat G β lam0 Ψ1 Ψ2 g h1 h2
  obtain ⟨R, rfl⟩ := exists_lmul_of_isKernelMat G β lam0 Ψ1 Ψ2 g hg0 h1 h2
  have hS : ∑ lam, S1 lam = vdim X := by
    have := sum_S_of_isKernelMat G β lam0 Ψ1 g h1
    omega
  unfold ratio
  rw [deltaExt_lmul G hG hmax β X hX hS R Ψ1]
  have hm : ∀ lam, minorNorm G (lmul G R Ψ1 lam) = ‖(R lam).det‖ * minorNorm G (Ψ1 lam) :=
    fun lam => minorNorm_lmul G (R lam) (Ψ1 lam)
  simp only [hm, mul_pow, Finset.prod_mul_distrib]
  have hne : (∏ lam, ‖(R lam).det‖ ^ (G.cd.ψ lam).r) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun lam _ => pow_ne_zero _ ?_
    intro h0
    apply h2.2.2.1 lam
    rw [hm, h0, zero_mul]
  rw [mul_div_mul_left _ _ hne]

theorem epsX_eq_ratio [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (lam0 : Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hdim : vdim X + 1 = N)
    {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G β S) (g : BVec G β) (hg0 : g lam0 ≠ 0)
    (h : IsKernelMat G β lam0 Ψ g) : epsX G β X lam0 g = ratio G β X Ψ := by
  have hex : ∃ S : Fin G.cd.ℓ → ℕ, ∃ Ψ : BMat G β S, IsKernelMat G β lam0 Ψ g := ⟨S, Ψ, h⟩
  unfold epsX
  rw [dif_pos hex]
  exact ratio_eq_of_isKernelMat G hG hmax β lam0 X hX hdim _ Ψ g hg0
    hex.choose_spec.choose_spec h

/-! ### An explicit kernel matrix depending continuously on `g` -/

section KMat

variable {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (i0 : Fin N)

/-- The coordinates of block `λ` other than `i₀`. -/
abbrev kT (lam : Fin G.cd.ℓ) : Type := {i : BIdx G β lam // i.1 ≠ i0}

/-- The split `s_λ = #(block λ ∖ {i₀})`. -/
def kS (lam : Fin G.cd.ℓ) : ℕ := Fintype.card (kT G β i0 lam)

/-- `u_{i₀}` in block `β i₀`, and `1` in the other blocks. -/
def kA (u : BVec G β) (lam : Fin G.cd.ℓ) : Einf G lam :=
  if h : β i0 = lam then u lam ⟨i0, h⟩ else 1

/-- The kernel matrix: row `t` (a coordinate `t ≠ i₀` of block `λ`) is `kA_λ e_t - u_t e_{i₀}`. -/
def kmat (u : BVec G β) : BMat G β (kS G β i0) := fun lam a i =>
  (if i = ((Fintype.equivFin (kT G β i0 lam)).symm a).1 then kA G β i0 u lam else 0) -
    (if i.1 = i0 then u lam ((Fintype.equivFin (kT G β i0 lam)).symm a).1 else 0)

theorem kS_self : kS G β i0 (β i0) + 1 = Fintype.card (BIdx G β (β i0)) := by
  classical
  unfold kS
  have h1 : Fintype.card {i : BIdx G β (β i0) // i.1 = i0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨i0, rfl⟩, rfl⟩, fun x => Subtype.ext (Subtype.ext x.2)⟩
  have h2 := Fintype.card_subtype_compl (fun i : BIdx G β (β i0) => i.1 = i0)
  have h3 : 0 < Fintype.card (BIdx G β (β i0)) := Fintype.card_pos_iff.mpr ⟨⟨i0, rfl⟩⟩
  simp only [h1] at h2
  rw [h2]
  omega

theorem kS_ne {lam : Fin G.cd.ℓ} (hl : lam ≠ β i0) :
    kS G β i0 lam = Fintype.card (BIdx G β lam) := by
  unfold kS
  refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun i => ?_)
  intro h
  apply hl
  rw [← i.2, h]

theorem card_kSigma :
    Fintype.card (Σ lam, Fin (kS G β i0 lam)) + 1 = N := by
  classical
  have e1 : (Σ lam, Fin (kS G β i0 lam)) ≃ Σ lam, kT G β i0 lam :=
    Equiv.sigmaCongrRight fun lam => (Fintype.equivFin (kT G β i0 lam)).symm
  have e2 : (Σ lam, kT G β i0 lam) ≃ {i : Fin N // i ≠ i0} :=
    { toFun := fun x => ⟨x.2.1.1, x.2.2⟩
      invFun := fun i => ⟨β i.1, ⟨⟨i.1, rfl⟩, i.2⟩⟩
      left_inv := fun x => by
        obtain ⟨lam, ⟨⟨i, rfl⟩, h⟩⟩ := x
        rfl
      right_inv := fun i => rfl }
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]
  have : 0 < N := Fin.pos i0
  omega

theorem kA_ne_zero (u : BVec G β) (hu : u (β i0) ⟨i0, rfl⟩ ≠ 0) (lam : Fin G.cd.ℓ) :
    kA G β i0 u lam ≠ 0 := by
  unfold kA
  split_ifs with h
  · subst h; exact hu
  · exact one_ne_zero

theorem isKernelMat_kmat (u : BVec G β) (hu : u (β i0) ⟨i0, rfl⟩ ≠ 0)
    (hsupp : ∀ lam, lam ≠ β i0 → u lam = 0) : IsKernelMat G β (β i0) (kmat G β i0 u) u := by
  classical
  refine ⟨kS_self G β i0, fun lam hl => kS_ne G β i0 hl, fun lam => ?_, fun lam a => ?_⟩
  · -- the minor on the columns `≠ i₀` is `kA^s`
    intro h0
    let e : Fin (kS G β i0 lam) ↪ BIdx G β lam :=
      (Fintype.equivFin (kT G β i0 lam)).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hdiag : (Matrix.of fun a b => kmat G β i0 u lam a (e b)) =
        Matrix.diagonal fun _ => kA G β i0 u lam := by
      have he : ∀ b, e b = ((Fintype.equivFin (kT G β i0 lam)).symm b).1 := fun b => rfl
      ext a b
      simp only [Matrix.of_apply, kmat, he, Matrix.diagonal_apply]
      have hb := ((Fintype.equivFin (kT G β i0 lam)).symm b).2
      rw [if_neg hb, sub_zero]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg, if_neg hab]
        intro h
        exact hab ((Fintype.equivFin (kT G β i0 lam)).symm.injective (Subtype.ext h.symm))
    have := le_minorNorm G (kmat G β i0 u lam) e
    rw [hdiag, Matrix.det_diagonal, Finset.prod_const, h0, norm_le_zero_iff] at this
    exact pow_ne_zero _ (kA_ne_zero G β i0 u hu lam) this
  · set t := ((Fintype.equivFin (kT G β i0 lam)).symm a).1 with ht
    simp only [kmat, ← ht, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hl : β i0 = lam
    · subst hl
      have : (∑ x : BIdx G β (β i0), if x.1 = i0 then u (β i0) t * u (β i0) x else 0) =
          u (β i0) t * u (β i0) ⟨i0, rfl⟩ := by
        rw [Finset.sum_eq_single ⟨i0, rfl⟩]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro h; exact hb (Subtype.ext h)
        · simp
      rw [this, kA, dif_pos rfl]
      ring
    · rw [hsupp lam (Ne.symm hl)]
      simp

theorem tendsto_kmat (u : ℕ → BVec G β) (g : BVec G β)
    (hconv : ∀ lam i, Tendsto (fun n => u n lam i) atTop (𝓝 (g lam i))) (lam : Fin G.cd.ℓ) :
    Tendsto (fun n => kmat G β i0 (u n) lam) atTop (𝓝 (kmat G β i0 g lam)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun i => ?_
  unfold kmat
  refine Tendsto.sub ?_ ?_
  · split_ifs
    · unfold kA
      split_ifs with h
      · exact hconv lam _
      · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  · split_ifs
    · exact hconv lam _
    · exact tendsto_const_nhds

end KMat

/-! ### Continuity of `δ_X` for any `d` -/

theorem continuous_deltaExt [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) :
    Continuous (deltaExt G β X blk) := by
  by_cases hd : 1 ≤ vdim X
  · exact (continuity_gen G hG hmax β X hX hd hι blk).2.1
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact continuous_of_const fun x y => by rw [Subsingleton.elim x y]

/-- **Sequential continuity of `ε_X`** at `g = (g_{λ₀}, 0) ≠ 0`. -/
theorem epsX_tendsto_of [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (lam0 : Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hdim : vdim X + 1 = N)
    (g : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (u : ℕ → BVec G β) (hu : ∀ n lam, lam ≠ lam0 → u n lam = 0)
    (hlim : ∀ i, Tendsto (fun n => u n lam0 i) atTop (𝓝 (g lam0 i))) :
    Tendsto (fun n => epsX G β X lam0 (u n)) atTop (𝓝 (epsX G β X lam0 g)) := by
  obtain ⟨⟨i0, rfl⟩, hi0⟩ : ∃ i, g lam0 i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hg0 (funext hc)
  have hconv : ∀ lam i, Tendsto (fun n => u n lam i) atTop (𝓝 (g lam i)) := by
    intro lam i
    by_cases hl : lam = β i0
    · subst hl; exact hlim i
    · simp only [hu _ lam hl, hg lam hl]
      exact tendsto_const_nhds
  have hev : ∀ᶠ n in atTop, u n (β i0) ⟨i0, rfl⟩ ≠ 0 :=
    (hconv (β i0) ⟨i0, rfl⟩).eventually_ne hi0
  rw [epsX_eq_ratio G hG hmax β (β i0) X hX hdim (kmat G β i0 g) g hg0
    (isKernelMat_kmat G β i0 g hi0 hg)]
  have hratio : Tendsto (fun n => ratio G β X (kmat G β i0 (u n))) atTop
      (𝓝 (ratio G β X (kmat G β i0 g))) := by
    unfold ratio
    have hcard : Fintype.card (Σ lam, Fin (kS G β i0 lam)) = vdim X := by
      have := card_kSigma G β i0
      omega
    refine Tendsto.div ?_ ?_ ?_
    · refine ((continuous_deltaExt G hG hmax β X hX hcard _).tendsto _).comp ?_
      refine tendsto_pi_nhds.mpr fun j => ?_
      exact tendsto_kmat G β i0 u g hconv j.1 |>.apply_nhds j.2
    · refine tendsto_finsetProd _ fun lam _ => Tendsto.pow ?_ _
      exact ((continuous_minorNorm G).tendsto _).comp (tendsto_kmat G β i0 u g hconv lam)
    · refine Finset.prod_ne_zero_iff.mpr fun lam _ => pow_ne_zero _ ?_
      exact (isKernelMat_kmat G β i0 g hi0 hg).2.2.1 lam
  refine hratio.congr' ?_
  filter_upwards [hev] with n hn
  have hne : u n (β i0) ≠ 0 := fun h => hn (by rw [h]; rfl)
  exact (epsX_eq_ratio G hG hmax β (β i0) X hX hdim (kmat G β i0 (u n)) (u n) hne
    (isKernelMat_kmat G β i0 (u n) hn (hu n))).symm

end HahnEps

end

end ZilberPinkLowDim.Sec5
