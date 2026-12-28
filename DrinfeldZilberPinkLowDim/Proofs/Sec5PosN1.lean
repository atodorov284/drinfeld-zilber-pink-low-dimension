module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5BH
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Continuity
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.Proofs.Polar

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `thm:posn1` (task ZL-19, `opus-zpl-s5d`, `opus-zpl-s5g`)

Statement: `ZilberPinkLowDim.Sec5Draft.posn1` (`StatementSec5Draft.lean`). Discharged by
`posn1_of_deps`, which takes the draft statements `lem:hahn`, `lem:twoineq` and
`prop:continuity` as hypotheses with their exact draft types (specialised to `G`, `hP hT hG hmax`).

**Statement fix (owner, 2026-12-26).** The draft first used `(kerRel G g).specialSet`, which is
`H_{R_{g/β}}` (relation systems act on `ν(x) = (β_i x_i)_i`, while `g` pairs with rows of
differentials) and is false when `β` is not constant on the block `λ_0` (counterexample by
`opus-zpl-s5d`: Carlitz `ψ`, `G = ψ²` with `iso_2 = ψ_T`, `β = (1, θ)`, `X` the diagonal,
`Ψ = (1, -1)`, `g = (1, 1)`). The draft now uses `(kerRel G (betaVec G g)).specialSet`
(`Infra/Sec5Hahn.betaVec`).

Manuscript proof (preprint v1, `0363a53`), split as follows.

* `posn1_stable_beta` (`X + H_{R_g} = X`): a transcendence basis `T` of coordinates
  (`Optimal.exists_indepOn`); for `j ∉ T` every relation of `X` in the coordinates `U = T ∪ {j}`
  holds on `X + H_{R_g}`; then the dimension count `subset_of_dep` applied to `X + H_{R_g}`
  (prime ideal by `isPrime_vanishingIdeal_add`).
  * `proj_vanish_of_zero` (proved): if `g` vanishes on `U`, `H_{R_g}` projects to `0` on `U`
    (`coord_eq_zero_of_g`).
  * `proj_vanish_of_ne` (proved): otherwise, the hypersurface step:
    `projX_hypersurface` (`X_B` irreducible; `projX_dim_principal`, proved by `opus-zpl-s5o`:
    `dim X_B = #U - 1` and `I(X_B)` principal, via a prime element of the UFD `k̄[y_U]`),
    `epsX_projX_eq_zero` (proved by `opus-zpl-s5o`: `ε_{X_B}(Bg) = 0` by `lem:twoineq`(a), (b),
    `δ^{(S)}_X(Ψ) = 0`, `genDeg_projP_pos` and `exists_mulRows_eq`: rows orthogonal to `g` lie in
    the row space of the regular `Ψ`), `lem:hahn`(b), (c), and `projP_mem_HRgSet` (proved:
    `B(H_{R_g}) ⊆ H_{R_{Bg}}`); `rowPolyB_projB` (proved: `f_{B_{i'}} = y_{i'}`).
  * `varDim_le_card_of_dep` (proved, transcendence bases): `dim Y ≤ #T` when `T` is independent on `Y` and
    every other coordinate is dependent on `T`.
* `one_le_dim_kerRel`, `altIWith_of_stable`: `(i)_{n-1}` with `H = H_{R_g}`.
* `Pos(X, n-1)` (`posn1_pos_of_deps`): if some `Ψ ∈ Reg_S` has `δ^{(S)}_X(Ψ) ≤ 0`, then
  `δ^{(S)}_X(Ψ) = 0` (`deltaSX_nonneg`, from `prop:continuity`), `Ψ` has a kernel vector
  `g = (g_{λ_0}, 0)` (`exists_kernel`, `S` is deficient in some block), and `(i)_{n-1}` holds.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

namespace Sec5PosN1

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-! ## 1. Nonnegativity of `δ` -/

theorem absApow_pos (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : 0 < absApow G lam a := by
  unfold absApow
  have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  positivity

theorem deltaE_nonneg {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {ι : Type*}
    [Fintype ι] (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) :
    0 ≤ deltaE G β X blk m :=
  div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ => (absApow_pos G _ _).le)

/-- `δ_X ≥ 0` on rows over the `E_{λ,∞}`, given the conclusions of `prop:continuity`. -/
theorem deltaExt_nonneg (X : Set (Fin G.n → Kb)) {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ)
    (hcont : Continuous (deltaExt G G.cd.cls X blk))
    (hext : ∀ m, deltaExt G G.cd.cls X blk (coeRows G G.cd.cls blk m) =
      deltaE G G.cd.cls X blk m)
    (m : ∀ j, G.Idx (blk j) → Einf G (blk j)) : 0 ≤ deltaExt G G.cd.cls X blk m :=
  (denseRange_coeRows G blk).induction_on m (isClosed_le continuous_const hcont)
    fun m => (hext m).symm ▸ deltaE_nonneg G _ X blk m

/-- The draft statement `prop:continuity`, specialised to `G` and `hG hmax`. -/
abbrev ContinuityHyp : Prop :=
  ∀ (X : Set (Fin G.n → Kb)), IsIrred X → 1 ≤ vdim X → ∀ {ι : Type} [Fintype ι],
    Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ),
    (∀ (m e : ∀ j, G.Idx (blk j) → G.E (blk j)) (η : ℝ), η ≤ 1 →
      (∀ j, (⨆ i, absEAbv G (blk j) (m j i)) ≤ 1) →
      (∀ j, (⨆ i, absEAbv G (blk j) (e j i)) ≤ η) →
      |deltaE G G.cd.cls X blk (m + e) - deltaE G G.cd.cls X blk m| ≤
        ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
          ((1 + η ^ (⨅ lam, (G.cd.ψ lam).r)) ^ vdim X - 1)) ∧
    Continuous (deltaExt G G.cd.cls X blk) ∧
    (∀ m, deltaExt G G.cd.cls X blk (coeRows G G.cd.cls blk m) = deltaE G G.cd.cls X blk m) ∧
    ∀ f : (∀ j, G.Idx (blk j) → Einf G (blk j)) → ℝ, Continuous f →
      (∀ m, f (coeRows G G.cd.cls blk m) = deltaE G G.cd.cls X blk m) →
        f = deltaExt G G.cd.cls X blk

theorem deltaSX_nonneg (hcont : ContinuityHyp G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X)
    (hd : 1 ≤ vdim X) {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G G.cd.cls S) :
    0 ≤ deltaSX G G.cd.cls X Ψ := by
  refine Real.iSup_nonneg fun J => ?_
  have hcard : Fintype.card J.1 = vdim X := by simp [J.2]
  obtain ⟨-, hc, he, -⟩ := hcont X hX hd hcard (fun j : J.1 => j.1.1)
  exact deltaExt_nonneg G X _ hc he _

/-! ## 2. Kernels of matrices of a split of `n - 1` -/

theorem sum_card_BIdx : ∑ lam, Fintype.card (BIdx G G.cd.cls lam) = G.n := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv G.cd.cls),
    Fintype.card_fin]

/-- A split of `n - 1` (with `n ≥ 1`) is deficient in some block. -/
theorem exists_deficient {S : Fin G.cd.ℓ → ℕ} (hS : IsSplit G G.cd.cls (G.n - 1) S)
    (hn : 1 ≤ G.n) : ∃ lam0, S lam0 < Fintype.card (BIdx G G.cd.cls lam0) := by
  by_contra h
  push Not at h
  have hle : ∑ lam, Fintype.card (BIdx G G.cd.cls lam) ≤ ∑ lam, S lam :=
    Finset.sum_le_sum fun lam _ => h lam
  rw [sum_card_BIdx, hS.1] at hle
  omega

/-- A blockwise matrix with a deficient block `λ_0` has a kernel vector `g = (g_{λ_0}, 0)`. -/
theorem exists_kernel {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G G.cd.cls S) (lam0 : Fin G.cd.ℓ)
    (h0 : S lam0 < Fintype.card (BIdx G G.cd.cls lam0)) :
    ∃ g : BVec G G.cd.cls, (∀ lam, lam ≠ lam0 → g lam = 0) ∧ g lam0 ≠ 0 ∧
      ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0 := by
  classical
  have hker : LinearMap.ker (Matrix.mulVecLin (Ψ lam0)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h0)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let g : BVec G G.cd.cls := fun lam => if h : lam0 = lam then h ▸ w else 0
  have hg0 : g lam0 = w := by simp [g]
  refine ⟨g, fun lam hlam => by simp [g, Ne.symm hlam], hg0 ▸ hw0, fun lam a => ?_⟩
  by_cases h : lam0 = lam
  · subst h
    rw [hg0]
    exact congrFun (LinearMap.mem_ker.mp hw) a
  · simp [g, h]

/-! ## 3. `dim H_{R_g} ≥ 1` and alternative `(i)_{n-1}` -/

/-- `dim H_{R_g} ≥ 1` for `g ≠ 0`: the relations of block `λ_0` vanish at `g_{λ_0} ≠ 0`, so
they span a proper subspace of `k̄^{I_{λ_0}}`, and `L = R^⊥` is nonzero. -/
theorem one_le_dim_kerRel (g : BVec G G.cd.cls) (lam0 : Fin G.cd.ℓ) (hg : g lam0 ≠ 0) :
    1 ≤ (kerRel G g).dim := by
  classical
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hg
  set V := annSub G lam0 (g lam0) with hV
  have hVtop : V < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => hi0 ?_
    have hmem : (Pi.single i0 1 : G.Idx lam0 → G.E lam0) ∈ V := htop ▸ Submodule.mem_top
    have h := hmem
    simp only [hV, annSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq] at h
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i0) h)] at h
    simpa using h
  have hk : Module.finrank (G.E lam0) V < Fintype.card (G.Idx lam0) := by
    have := Submodule.finrank_lt hVtop.ne
    simpa using this
  let b := Module.finBasis (G.E lam0) V
  let L : (G.Idx lam0 → Kb) →ₗ[Kb] (Fin (Module.finrank (G.E lam0) V) → Kb) :=
    Matrix.mulVecLin (Matrix.of fun j i => (((b j : G.Idx lam0 → G.E lam0) i : G.E lam0) : Kb))
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hk)
  obtain ⟨v₀, hv₀, hv₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hbv : ∀ j, ∑ i, (((b j : G.Idx lam0 → G.E lam0) i : G.E lam0) : Kb) * v₀ i = 0 := by
    intro j
    have := congrFun (LinearMap.mem_ker.mp hv₀) j
    simpa [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  let φ : (G.Idx lam0 → G.E lam0) →ₗ[G.E lam0] Kb :=
    { toFun := fun c => ∑ i, ((c i : G.E lam0) : Kb) * v₀ i
      map_add' := fun c c' => by
        simp only [Pi.add_apply, IntermediateField.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, RingHom.id_apply,
          Algebra.smul_def, Finset.mul_sum, mul_assoc]
        rfl }
  have hφ : ∀ c ∈ V, φ c = 0 := by
    intro c hc
    have hrep := b.sum_repr ⟨c, hc⟩
    have : c = ∑ j, b.repr ⟨c, hc⟩ j • (b j : G.Idx lam0 → G.E lam0) := by
      have := congrArg Subtype.val hrep
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [this, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    have : φ (b j : G.Idx lam0 → G.E lam0) = 0 := hbv j
    rw [this, smul_zero]
  let v : Fin G.n → Kb := fun i => if h : G.cd.cls i = lam0 then v₀ ⟨i, h⟩ else 0
  have hvmem : v ∈ (kerRel G g).subspace Kb := by
    simp only [RelSys.subspace, Submodule.mem_iInf, LinearMap.mem_ker]
    intro lam c hc
    have key : G.form Kb lam c v = ∑ i : G.Idx lam, ((c i : G.E lam) : Kb) * v i.1 := by
      simp [ProdModule.form]
    rw [key]
    by_cases hl : lam = lam0
    · subst hl
      have := hφ c hc
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [v, i.2]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬ G.cd.cls i.1 = lam0 := fun h => hl (i.2 ▸ h)
      simp [v, this]
  have hv0 : (⟨v, hvmem⟩ : (kerRel G g).subspace Kb) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₀0
    intro h
    have := congrFun (congrArg Subtype.val h) i.1
    simp only [v, i.2, dite_true, ZeroMemClass.coe_zero, Pi.zero_apply] at this
    exact hi (by simpa using this)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hv0⟩

/-- `X + H = X` with `dim H ≥ 1` gives alternative `(i)_{n-1}` with `H`. -/
theorem altIWith_of_stable (X : Set (Fin G.n → Kb)) (R : G.RelSys) (hR : 1 ≤ R.dim)
    (hn : 1 ≤ G.n)
    (hst : ∀ x ∈ X, ∀ h ∈ R.specialSet Kb, x + h ∈ X) : AltIWith G X (G.n - 1) R := by
  intro p hp
  refine ⟨transl p (R.specialSet Kb), OptimalProofs.isIrred_transl_specialSet G p R,
    ⟨0, G.zero_mem_specialSet Kb R, add_zero p⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨hst p hp h hh, h, hh, rfl⟩
  · rw [OptimalProofs.varDim_transl_specialSet]
    exact_mod_cast hR
  · rw [OptimalProofs.varDim_transl_specialSet]
    exact_mod_cast (show G.n - 1 + R.dim + 1 ≤ R.dim + G.n by omega)

/-! ## 4. The main step -/

/-- The draft statement `lem:hahn`, specialised to `G` and `hP hT hG hmax`. -/
abbrev HahnHyp : Prop :=
  ∀ {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ), (∃ i, β i = lam0) →
    ∀ (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb)), IsIrred X →
    MvPolynomial.vanishingIdeal Kb X = Ideal.span {F} → vdim X + 1 = N →
    (∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (∀ i, ∃ c ∈ intE G lam0, g lam0 i = coeE G c) →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g) ∧
    (∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g) ∧
    (∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 → EX G β F g = 0 →
      (∀ x ∈ X, ∀ h ∈ HRgSet G β g, x + h ∈ X) ∧ 1 ≤ varDim (HRgSet G β g))

/-- The draft statement `lem:twoineq`, specialised to `G` and `hG hmax`. -/
abbrev TwoineqHyp : Prop :=
  ∀ {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)), IsIrred X → 1 ≤ vdim X →
    (∀ (s : ℕ) (S : Fin G.cd.ℓ → ℕ), IsSplit G β s S → vdim X ≤ s →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (C : ∀ j, Fin (S (blk j)) → Einf G (blk j)) (Ψ : BMat G β S),
        deltaExt G β X blk (mulRows G C Ψ) ≤
          (s.choose (vdim X) * (vdim X).factorial : ℝ) *
            (∏ j, rowNorm G (C j) ^ (G.cd.ψ (blk j)).r) * deltaS G β X (vdim X) Ψ) ∧
    (∀ {N' : ℕ} (β' : Fin N' → Fin G.cd.ℓ) (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')),
      (∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i'))) →
      0 < genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (Ψ' : ∀ j, BIdx G β' (blk j) → Einf G (blk j)),
        deltaExt G β X blk (composeRows G B Ψ') =
          (genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) : ℝ) *
            deltaExt G β' (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb
              (polyMap (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) Kb '' X))) blk Ψ')

theorem betaVec_apply (hG : IsNormalized G) (g : BVec G G.cd.cls) (lam : Fin G.cd.ℓ)
    (i : BIdx G G.cd.cls lam) :
    betaVec G g lam i = coeEHom G lam ⟨G.β i.1, PointClosureProof.beta_mem_E hG i⟩ * g lam i := by
  simp [betaVec, PointClosureProof.beta_mem_E hG i]

theorem betaVec_ne_zero (hG : IsNormalized G) (g : BVec G G.cd.cls) (lam0 : Fin G.cd.ℓ)
    (hg0 : g lam0 ≠ 0) : betaVec G g lam0 ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hg0
  refine Function.ne_iff.mpr ⟨i, ?_⟩
  rw [betaVec_apply G hG, Pi.zero_apply]
  refine mul_ne_zero ?_ hi
  have hβ : (⟨G.β i.1, PointClosureProof.beta_mem_E hG i⟩ : G.E lam0) ≠ 0 := fun h =>
    G.β_ne_zero i.1 (congrArg Subtype.val h)
  exact (map_ne_zero (coeEHom G lam0)).mpr hβ

/-! ## 5. Coordinates where `g` vanishes -/

/-- If the unit relation `e_i` lies in `R_{λ(i)}`, then `y_i` vanishes on `H_R` (as
`ZL1.coord_eq_zero_of_top`, which assumes `R_{λ(i)} = ⊤`). -/
theorem coord_eq_zero_of_single_mem (R : G.RelSys) (i : Fin G.n)
    (hc : (Pi.single ⟨i, rfl⟩ 1 : G.Idx (G.cd.cls i) → G.E (G.cd.cls i)) ∈ R.R (G.cd.cls i)) :
    ∀ y ∈ R.specialSet Kb, y i = 0 := by
  classical
  intro y hy
  have hX : (MvPolynomial.X i : MvPolynomial (Fin G.n) Kb) ∈ R.specialIdeal Kb := by
    unfold RelSys.specialIdeal
    refine (Submodule.mem_iInf _).2 fun 𝔭 => ?_
    obtain ⟨𝔭, hprime, hsat⟩ := 𝔭
    haveI := hprime
    rw [RingHom.mem_ker, MvPolynomial.eval₂Hom_X']
    let c : G.Idx (G.cd.cls i) → G.E (G.cd.cls i) := Pi.single ⟨i, rfl⟩ 1
    have hform : G.form (SS Kb G.n 𝔭) (G.cd.cls i) c (G.nu (G.xS Kb 𝔭)) = 0 := by
      have h1 := hsat
      unfold RelSys.Sat RelSys.subspace at h1
      have h2 := (Submodule.mem_iInf _).1 h1 (G.cd.cls i)
      have h3 := (Submodule.mem_iInf _).1 h2 c
      exact (Submodule.mem_iInf _).1 h3 hc
    have hval : G.form (SS Kb G.n 𝔭) (G.cd.cls i) c (G.nu (G.xS Kb 𝔭)) =
        G.nu (G.xS Kb 𝔭) i := by
      rw [ProdModule.form, LinearMap.sum_apply,
        Finset.sum_eq_single (⟨i, rfl⟩ : G.Idx (G.cd.cls i))]
      · simp [c]
      · intro j _ hj
        simp [c, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, ProdModule.nu] at hform
    have hβ : algebraMap Kb (SS Kb G.n 𝔭) (G.β i) ≠ 0 := by
      intro h
      exact G.β_ne_zero i ((algebraMap Kb (SS Kb G.n 𝔭)).injective (h.trans (map_zero _).symm))
    haveI : IsDomain (SS Kb G.n 𝔭) := Ideal.Quotient.isDomain 𝔭
    have hx : G.xS Kb 𝔭 i = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hform).resolve_left hβ)
    · have hXp : (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb) ∈ 𝔭 :=
        Ideal.Quotient.eq_zero_iff_mem.1 hx
      show Ideal.Quotient.mk 𝔭 (G.expSeries Kb i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hdvd : (MvPowerSeries.X i : MvPowerSeries (Fin G.n) Kb) ∣ G.expSeries Kb i := by
        rw [MvPowerSeries.X_dvd_iff]
        intro m hm
        show addX (G.φ i).Q0 (G.expCoeffC Kb i) i m = 0
        unfold addX
        rw [dite_eq_right]
        rintro ⟨k, rfl⟩
        simp only [Finsupp.single_eq_same] at hm
        exact pow_ne_zero _ (pow_ne_zero _ Fintype.card_ne_zero) hm
      obtain ⟨g, hg⟩ := hdvd
      rw [hg]
      exact Ideal.mul_mem_right _ _ hXp
  have := (MvPolynomial.mem_zeroLocus_iff.1 hy) _ hX
  simpa using this

/-- Where `g` vanishes, so does every point of `H_{R_g}`. -/
theorem coord_eq_zero_of_g (g : BVec G G.cd.cls) (i : Fin G.n)
    (hgi : g (G.cd.cls i) ⟨i, rfl⟩ = 0) :
    ∀ y ∈ (kerRel G (betaVec G g)).specialSet Kb, y i = 0 := by
  classical
  refine coord_eq_zero_of_single_mem G _ i ?_
  show ∑ k, coeEHom G _ ((Pi.single ⟨i, rfl⟩ 1 : G.Idx (G.cd.cls i) → G.E (G.cd.cls i)) k) *
    betaVec G g _ k = 0
  rw [Finset.sum_eq_single (⟨i, rfl⟩ : G.Idx (G.cd.cls i))]
  · simp [betaVec, hgi]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## 6. The dimension count -/

open MvPolynomial in
/-- If the coordinates `T` are independent on the irreducible `Y` and every
other coordinate is dependent on `T` over `Y`, then `dim Y ≤ #T`. -/
theorem varDim_le_card_of_dep {N : ℕ} {Y : Set (Fin N → Kb)} (hY : IsIrred Y) (T : Finset (Fin N))
    (hT : Optimal.IndepOn Y T) (hdep : ∀ j ∉ T, ¬ Optimal.IndepOn Y (insert j T)) :
    varDim Y ≤ (T.card : WithBot ℕ∞) := by
  classical
  haveI : (vanishingIdeal Kb Y).IsPrime := hY.2
  set A := MvPolynomial (Fin N) Kb ⧸ vanishingIdeal Kb Y
  let mk : MvPolynomial (Fin N) Kb →ₐ[Kb] A := Ideal.Quotient.mkₐ Kb _
  have hmk : ∀ q, mk q = 0 ↔ q ∈ vanishingIdeal Kb Y := fun q => Ideal.Quotient.eq_zero_iff_mem
  let x : T → A := fun t => mk (MvPolynomial.X t.1)
  have haeval : ∀ {ι : Type} (f : ι → Fin N) (p : MvPolynomial ι Kb),
      aeval (fun i => mk (MvPolynomial.X (f i))) p = mk (rename f p) := by
    intro ι f p
    have : (aeval fun i => mk (MvPolynomial.X (f i))) = mk.comp (rename f) :=
      MvPolynomial.algHom_ext fun i => by simp
    rw [this]; rfl
  have hind : AlgebraicIndependent Kb x := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro p hp
    have := haeval (Subtype.val : T → Fin N) p
    exact hT p ((hmk _).1 (this ▸ hp))
  -- each coordinate is algebraic over `k̄[x_T]`
  have halg : ∀ i : Fin N, IsAlgebraic (Algebra.adjoin Kb (Set.range x)) (mk (MvPolynomial.X i)) := by
    intro i
    by_cases hi : i ∈ T
    · have hmem : mk (MvPolynomial.X i) ∈ Algebra.adjoin Kb (Set.range x) :=
        Algebra.subset_adjoin ⟨⟨i, hi⟩, rfl⟩
      exact (isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin Kb (Set.range x)))
    · by_contra hna
      have htr : Transcendental (Algebra.adjoin Kb (Set.range x)) (mk (MvPolynomial.X i)) := hna
      have hopt := (hind.option_iff_transcendental (mk (MvPolynomial.X i))).2 htr
      apply hdep i hi
      intro p hp
      -- transport `p` to `Option T`
      let e : ↥(insert i T) → Option T := fun u =>
        if h : u.1 = i then none else some ⟨u.1, (Finset.mem_insert.1 u.2).resolve_left h⟩
      have he : Function.Injective e := by
        intro u v huv
        simp only [e] at huv
        split_ifs at huv with h1 h2 h2
        · exact Subtype.ext (h1.trans h2.symm)
        · exact Subtype.ext (by simpa using congrArg (fun o => Option.map Subtype.val o) huv)
      have hcomp : (fun o : Option T => o.elim (mk (MvPolynomial.X i)) x) ∘ e =
          fun u => mk (MvPolynomial.X u.1) := by
        funext u
        simp only [Function.comp_apply, e]
        split_ifs with h
        · simp [h]
        · rfl
      have h0 : aeval (fun o : Option T => o.elim (mk (MvPolynomial.X i)) x) (rename e p) = 0 := by
        rw [MvPolynomial.aeval_rename, hcomp, haeval (Subtype.val) p, hmk]
        exact hp
      have := hopt (a₁ := rename e p) (a₂ := 0) (by rw [h0, map_zero])
      exact MvPolynomial.rename_injective e he (by rw [this, map_zero])
  -- `A` is algebraic over `k̄[x_T]`
  set R' := Algebra.adjoin Kb (Set.range x)
  have htop : Algebra.adjoin R' (Set.range fun i : Fin N => mk (MvPolynomial.X i)) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hq : q ∈ Algebra.adjoin Kb (Set.range (MvPolynomial.X : Fin N → MvPolynomial (Fin N) Kb)) := by
      rw [MvPolynomial.adjoin_range_X]; trivial
    have h1 : mk q ∈ Algebra.adjoin Kb (Set.range fun i : Fin N => mk (MvPolynomial.X i)) := by
      have := (Subalgebra.mem_map (f := mk)).2 ⟨q, hq, rfl⟩
      rwa [AlgHom.map_adjoin, ← Set.range_comp] at this
    have h2 : Algebra.adjoin Kb (Set.range fun i : Fin N => mk (MvPolynomial.X i)) ≤
        (Algebra.adjoin R' (Set.range fun i : Fin N => mk (MvPolynomial.X i))).restrictScalars Kb :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact h2 h1
  have hAalg : Algebra.IsAlgebraic R' A := by
    refine ⟨fun a => ?_⟩
    have hle : Algebra.adjoin R' (Set.range fun i : Fin N => mk (MvPolynomial.X i)) ≤
        Subalgebra.algebraicClosure R' A :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact halg i)
    exact hle (htop ▸ Algebra.mem_top)
  have hbasis : IsTranscendenceBasis Kb x :=
    hind.isTranscendenceBasis_iff_isAlgebraic.2 hAalg
  have hcard := hbasis.lift_cardinalMk_eq_trdeg
  have htr : Algebra.trdeg Kb A = (T.card : Cardinal) := by
    have : Cardinal.lift.{v} (Cardinal.mk T) = Cardinal.lift.{0} (Algebra.trdeg Kb A) := hcard
    simp only [Cardinal.mk_coe_finset, Cardinal.lift_natCast, Cardinal.lift_id'] at this
    exact_mod_cast this.symm
  have hdim := (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := A) T.card).2 htr
  unfold varDim
  rw [hdim]

open MvPolynomial in
/-- The dimension count of `thm:posn1`: if `T` is a transcendence basis of `k̄(X)` among the
coordinates and every relation of `X` in the coordinates `T ∪ {j}` holds on `S ⊇ X` (with prime
`I(S)`), then `S ⊆ X`. -/
theorem subset_of_dep {N : ℕ} {X : Set (Fin N → Kb)} (hX : IsIrred X) (T : Finset (Fin N))
    (hT : Optimal.IndepOn X T) (hTc : varDim X = (T.card : WithBot ℕ∞)) (S : Set (Fin N → Kb))
    (hXS : X ⊆ S) (hS : (vanishingIdeal Kb S).IsPrime)
    (hdep : ∀ j ∉ T, ∀ p : MvPolynomial (insert j T : Finset (Fin N)) Kb,
      rename Subtype.val p ∈ vanishingIdeal Kb X → rename Subtype.val p ∈ vanishingIdeal Kb S) :
    S ⊆ X := by
  classical
  set Y := zeroLocus Kb (vanishingIdeal Kb S) with hYdef
  have hYirr : IsIrred Y := DimCoset.isIrred_closure hS
  have hIY : vanishingIdeal Kb Y = vanishingIdeal Kb S := by
    rw [hYdef, vanishingIdeal_zeroLocus_eq_radical, hS.radical]
  have hSY : S ⊆ Y := fun x hx p hp => (mem_vanishingIdeal_iff.1 hp) x hx
  have hXY : X ⊆ Y := hXS.trans hSY
  have hIYX : vanishingIdeal Kb Y ≤ vanishingIdeal Kb X := vanishingIdeal_anti_mono hXY
  have hTY : Optimal.IndepOn Y T := fun p hp => hT p (hIYX hp)
  have hdepY : ∀ j ∉ T, ¬ Optimal.IndepOn Y (insert j T) := by
    intro j hj hind
    have hindX : ¬ Optimal.IndepOn X (insert j T) := by
      intro h
      have := Optimal.card_le_varDim_of_indepOn hX h
      rw [hTc, Finset.card_insert_of_notMem hj] at this
      have : T.card + 1 ≤ T.card := by exact_mod_cast this
      omega
    apply hindX
    intro p hp
    exact hind p (hIY ▸ hdep j hj p hp)
  have hle := varDim_le_card_of_dep hYirr T hTY hdepY
  have heq : X = Y := Sec5BH.eq_of_subset_of_varDim_le hX hYirr hXY (hTc ▸ hle)
  exact heq ▸ hSY

/-! ## 7. The main step -/

open MvPolynomial in
/-- Projection onto coordinates `U` where `g` vanishes: `H_{R_g}` projects to `0`, so every
relation of `X` in the coordinates `U` holds on `X + H_{R_g}`. -/
theorem proj_vanish_of_zero (X : Set (Fin G.n → Kb)) (g : BVec G G.cd.cls)
    (U : Finset (Fin G.n)) (hz : ∀ i ∈ U, g (G.cd.cls i) ⟨i, rfl⟩ = 0)
    (p : MvPolynomial U Kb) (hp : rename Subtype.val p ∈ vanishingIdeal Kb X) :
    ∀ x ∈ X, ∀ h ∈ (kerRel G (betaVec G g)).specialSet Kb,
      eval (x + h) (rename Subtype.val p) = 0 := by
  intro x hx h hh
  have hxh : (x + h) ∘ (Subtype.val : U → Fin G.n) = x ∘ Subtype.val := by
    funext i
    simp [coord_eq_zero_of_g G g i.1 (hz i.1 i.2) h hh]
  rw [eval_rename, hxh, ← eval_rename]
  exact (mem_vanishingIdeal_iff.1 hp) x hx

/-! ### Coordinate projections onto a set `U` of coordinates -/

/-- The `i'`-th coordinate of `U` (in the order of `U.equivFin`). -/
def projIdx (U : Finset (Fin G.n)) (i' : Fin U.card) : Fin G.n := (U.equivFin.symm i').1

/-- The block map of the sub-product on `U`. -/
def projBeta (U : Finset (Fin G.n)) (i' : Fin U.card) : Fin G.cd.ℓ := G.cd.cls (projIdx G U i')

/-- The coordinate projection `B` onto `U`, a blockwise integral matrix (rows `e_{i'}`). -/
def projB (U : Finset (Fin G.n)) :
    ∀ i' : Fin U.card, BIdx G G.cd.cls (projBeta G U i') → G.E (projBeta G U i') :=
  fun i' i => if i.1 = projIdx G U i' then 1 else 0

/-- `f_B`: the coordinate functions of `U`. -/
def projP (U : Finset (Fin G.n)) (i' : Fin U.card) : MvPolynomial (Fin G.n) Kb :=
  MvPolynomial.X (projIdx G U i')

/-- `X_B = closure(f_B(X))`. -/
def projX (U : Finset (Fin G.n)) (X : Set (Fin G.n → Kb)) : Set (Fin U.card → Kb) :=
  MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap (projP G U) Kb '' X))

/-- `Bg`, as a blockwise vector of the sub-product on `U`. -/
def projG (U : Finset (Fin G.n)) (g : BVec G G.cd.cls) : BVec G (projBeta G U) :=
  fun lam i' => g lam ⟨projIdx G U i'.1, i'.2⟩

theorem projIdx_equivFin (U : Finset (Fin G.n)) (u : U) : projIdx G U (U.equivFin u) = u.1 := by
  simp [projIdx]

theorem endoOf_one (lam : Fin G.cd.ℓ) : endoOf G lam 1 = (addIdG : ℕ → Kb) :=
  Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam (PointClosureProof.one_mem_endDiffs lam)).1
    (isMorphG_id _ (G.cd.ψ_s lam)).1
    (by rw [(Sec5PolarProof.endoOf_spec G lam (PointClosureProof.one_mem_endDiffs lam)).2]; simp [addIdG])

theorem zero_mem_endDiffs' (lam : Fin G.cd.ℓ) : (0 : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  ⟨0, QuotientProof.isMorphG_zero' _ (G.cd.ψ_s lam), rfl⟩

theorem endoOf_zero (lam : Fin G.cd.ℓ) : endoOf G lam 0 = 0 :=
  Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam (zero_mem_endDiffs' G lam)).1
    (QuotientProof.isMorphG_zero' _ (G.cd.ψ_s lam))
    (by rw [(Sec5PolarProof.endoOf_spec G lam (zero_mem_endDiffs' G lam)).2]; rfl)

/-- The rows of `B` have `f_{B_{i'}} = y_{i'}` (`ψ_{λ,1} = id`, `ψ_{λ,0} = 0`). -/
theorem rowPolyB_projB (U : Finset (Fin G.n)) (i' : Fin U.card) :
    rowPolyB G G.cd.cls (fun i => ((projB G U i' i : G.E (projBeta G U i')) : Kb)) =
      projP G U i' := by
  classical
  unfold rowPolyB projP
  rw [Finset.sum_eq_single (⟨projIdx G U i', rfl⟩ : BIdx G G.cd.cls (projBeta G U i'))]
  · have h1 : ((projB G U i' ⟨projIdx G U i', rfl⟩ : G.E (projBeta G U i')) : Kb) = 1 := by
      simp [projB]
    beta_reduce
    rw [h1, endoOf_one, finsum_eq_single _ 0]
    · simp [addIdG]
    · intro e he
      simp [addIdG, he]
  · intro i _ hi
    have h0 : ((projB G U i' i : G.E (projBeta G U i')) : Kb) = 0 := by
      have : i.1 ≠ projIdx G U i' := fun h => hi (Subtype.ext h)
      simp [projB, this]
    beta_reduce
    simp [h0, endoOf_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem projX_isIrred (U : Finset (Fin G.n)) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) :
    IsIrred (projX G U X) := by
  have hpm : polyMap (projP G U) Kb = WeakZilberPink.polyMap (projP G U) := by
    funext y i'; simp [polyMap, WeakZilberPink.polyMap]
  refine DimCoset.isIrred_closure ?_
  rw [hpm]
  exact DimCoset.isPrime_image_polyMap _ hX.2

/-! ### Dimension of `X_B` and the principal ideal `I(X_B)` (`opus-zpl-s5o`) -/

theorem projIdx_injective (U : Finset (Fin G.n)) : Function.Injective (projIdx G U) := by
  intro a b h
  exact U.equivFin.symm.injective (Subtype.ext h)

/-- Points of `X` project into `X_B`. -/
theorem comp_projIdx_mem (U : Finset (Fin G.n)) (X : Set (Fin G.n → Kb)) {x : Fin G.n → Kb}
    (hx : x ∈ X) : x ∘ projIdx G U ∈ projX G U X := by
  intro q hq
  have : polyMap (projP G U) Kb x = x ∘ projIdx G U := by
    funext i'; simp [polyMap, projP]
  exact (MvPolynomial.mem_vanishingIdeal_iff.1 hq) _ ⟨x, hx, this⟩

open MvPolynomial in
/-- Coordinates independent on `X_B` are independent on `X`. -/
theorem indepOn_of_projX (U : Finset (Fin G.n)) (X : Set (Fin G.n → Kb)) (s : Finset (Fin U.card))
    (hs : Optimal.IndepOn (projX G U X) s) :
    Optimal.IndepOn X (s.map ⟨projIdx G U, projIdx_injective G U⟩) := by
  classical
  intro p hp
  let f : s → (s.map ⟨projIdx G U, projIdx_injective G U⟩ : Finset (Fin G.n)) :=
    fun i' => ⟨projIdx G U i'.1, Finset.mem_map_of_mem _ i'.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (projIdx_injective G U (by
      have := congrArg Subtype.val h; exact this)), fun u => ?_⟩
    obtain ⟨i', hi's, hi'⟩ := Finset.mem_map.1 u.2
    exact ⟨⟨i', hi's⟩, Subtype.ext hi'⟩
  let e := (Equiv.ofBijective f hf).symm
  have he : ∀ u, projIdx G U (e u).1 = u.1 := fun u =>
    congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply u)
  have h0 : rename e p = 0 := by
    apply hs
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [rename_rename]
    have hq : rename (Subtype.val ∘ e) p ∈ vanishingIdeal Kb (polyMap (projP G U) Kb '' X) := by
      rw [mem_vanishingIdeal_iff]
      rintro _ ⟨x, hx, rfl⟩
      have h1 := (mem_vanishingIdeal_iff.1 hp) x hx
      rw [aeval_rename] at h1
      rw [aeval_rename]
      have : polyMap (projP G U) Kb x ∘ (Subtype.val ∘ e) = x ∘ Subtype.val := by
        funext u; simp [polyMap, projP, he]
      rw [this]
      exact h1
    exact hy _ hq
  exact rename_injective e e.injective (by rw [h0, map_zero])


/-- For coordinates `T ⊆ U` independent on `X` with `#T = dim X`, `dim X_B = #T`. -/
theorem varDim_projX (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (T U : Finset (Fin G.n))
    (hT : Optimal.IndepOn X T) (hTc : T.card = vdim X) (hTU : T ⊆ U) :
    varDim (projX G U X) = (T.card : WithBot ℕ∞) := by
  classical
  set T' : Finset (Fin U.card) := Finset.univ.filter fun i' => projIdx G U i' ∈ T with hT'def
  have hmap : T'.map ⟨projIdx G U, projIdx_injective G U⟩ = T := by
    ext x
    simp only [Finset.mem_map, hT'def, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i', hi', rfl⟩; exact hi'
    · intro hx
      exact ⟨U.equivFin ⟨x, hTU hx⟩, by rw [projIdx_equivFin]; exact hx,
        projIdx_equivFin G U ⟨x, hTU hx⟩⟩
  have hcard : T'.card = T.card := by rw [← hmap, Finset.card_map]
  have hirr := projX_isIrred G U X hX
  have hvX : varDim X = (vdim X : WithBot ℕ∞) := Sec5BH.varDim_eq_vdim hX
  have hind : Optimal.IndepOn (projX G U X) T' := by
    refine Optimal.indepOn_restrict (projIdx G U) (fun x hx => comp_projIdx_mem G U X hx)
      (s := T) (t := T') (fun i' => ⟨projIdx G U i'.1, (Finset.mem_filter.1 i'.2).2⟩)
      (fun a b h => Subtype.ext (projIdx_injective G U (by
        have := congrArg Subtype.val h; exact this)))
      (fun _ => rfl) hT
  have hdep : ∀ i' ∉ T', ¬ Optimal.IndepOn (projX G U X) (insert i' T') := by
    intro i' hi' hindi
    have h1 := Optimal.card_le_varDim_of_indepOn hX (indepOn_of_projX G U X _ hindi)
    rw [Finset.card_map, Finset.card_insert_of_notMem hi', hcard, hvX, ← hTc] at h1
    have : T.card + 1 ≤ T.card := by exact_mod_cast h1
    omega
  refine le_antisymm ?_ ?_
  · rw [← hcard]; exact varDim_le_card_of_dep hirr T' hind hdep
  · rw [← hcard]; exact Optimal.card_le_varDim_of_indepOn hirr hind



open MvPolynomial in
/-- If the coordinates `T ⊆ U` form a transcendence basis of `k̄(X)`, then `k̄(X)` is finite over
`k̄(y_U)`: `deg(f_B|_X) > 0`. -/
theorem genDeg_projP_pos (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (T U : Finset (Fin G.n))
    (hT : Optimal.IndepOn X T) (hTc : T.card = vdim X) (hTU : T ⊆ U) :
    0 < genDeg X (projP G U) := by
  classical
  have : Fact (vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  unfold genDeg
  rw [dif_pos hX.2]
  set c : Fin G.n → funField X := fun i => toFun X (MvPolynomial.X i) with hcdef
  set L := IntermediateField.adjoin Kb (Set.range fun i' => toFun X (projP G U i')) with hLdef
  -- `trdeg k̄(X) = dim X`
  have hfin : Algebra.trdeg Kb (coordRing X) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing X)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing X) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing X) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing X) e).2 hcard
  have hv : vdim X = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  have htrK : Algebra.trdeg Kb (funField X) = (vdim X : Cardinal) := by
    have h := trdeg_add_eq (R := Kb) (S := coordRing X) (A := funField X)
    haveI : Algebra.IsAlgebraic (coordRing X) (funField X) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (coordRing X))
    rw [trdeg_eq_zero (R := coordRing X) (A := funField X), add_zero] at h
    rw [← h, hcard, hv]
  -- the coordinates of `T` are independent in `k̄(X)`
  let x : T → funField X := fun t => c t.1
  have hmk : ∀ q : MvPolynomial (Fin G.n) Kb, toFun X q =
      aeval c q := by
    intro q
    have hφ : aeval c = (IsScalarTower.toAlgHom Kb (coordRing X) (funField X)).comp
        (Ideal.Quotient.mkₐ Kb (vanishingIdeal Kb X)) := MvPolynomial.algHom_ext fun i => by
      rw [aeval_X]; rfl
    rw [hφ]
    rfl
  have hind : AlgebraicIndependent Kb x := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro p hp
    apply hT p
    have h1 : aeval x p = toFun X (rename Subtype.val p) := by
      rw [hmk, aeval_rename]; rfl
    rw [hp] at h1
    have h2 := IsFractionRing.injective (coordRing X) (funField X) (h1.symm.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  have hbasis : IsTranscendenceBasis Kb x := by
    refine hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
    rw [htrK, Cardinal.mk_coe_finset, hTc]
    simp
  have halg := hbasis.isAlgebraic
  have hle : Algebra.adjoin Kb (Set.range x) ≤ L.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨t, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨U.equivFin ⟨t.1, hTU t.2⟩, ?_⟩
    simp only [projP, projIdx_equivFin, x, hcdef]
  have hint : ∀ z : funField X, IsIntegral L z := fun z =>
    ((halg.isAlgebraic z).tower_top_of_subalgebra_le hle).isIntegral
  -- `k̄(X) = L(y)`
  have htop : IntermediateField.adjoin L (Set.range c) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := coordRing X) z
    have hmem : ∀ q : MvPolynomial (Fin G.n) Kb, toFun X q ∈ IntermediateField.adjoin L (Set.range c) := by
      intro q
      rw [hmk]
      induction q using MvPolynomial.induction_on with
      | C a =>
        rw [aeval_C, IsScalarTower.algebraMap_apply Kb L (funField X)]
        exact IntermediateField.algebraMap_mem _ _
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, aeval_X]
        exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    obtain ⟨qa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨qb, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact div_mem (hmem qa) (hmem qb)
  haveI : FiniteDimensional L (IntermediateField.adjoin L (Set.range c)) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => hint z
  haveI : FiniteDimensional L (funField X) := by
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := L) (E := funField X)).toLinearEquiv.finiteDimensional
  exact Module.finrank_pos

open MvPolynomial in
/-- For a transcendence basis `T` of coordinates and `j ∉ T`,
`dim X_B = dim X = #U - 1` and `I(X_B)` is principal: it is a nonzero prime of the UFD `k̄[y_U]`,
so it contains a prime `p`; `V(p)` is an irreducible proper subvariety of `𝔸^U` containing `X_B`,
so `dim V(p) ≤ #U - 1 = dim X_B` and `X_B = V(p)`. -/
theorem projX_dim_principal (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (T : Finset (Fin G.n))
    (hT : Optimal.IndepOn X T) (hTc : T.card = vdim X) (j : Fin G.n) (hj : j ∉ T) :
    vdim (projX G (insert j T) X) + 1 = (insert j T).card ∧
      ∃ F : MvPolynomial (Fin (insert j T).card) Kb,
        MvPolynomial.vanishingIdeal Kb (projX G (insert j T) X) = Ideal.span {F} := by
  classical
  set U := insert j T with hUdef
  set Y := projX G U X with hYdef
  have hYirr : IsIrred Y := projX_isIrred G U X hX
  have hvY : varDim Y = (T.card : WithBot ℕ∞) :=
    varDim_projX G X hX T U hT hTc (Finset.subset_insert _ _)
  have hUc : U.card = T.card + 1 := Finset.card_insert_of_notMem hj
  have hvdY : vdim Y = T.card := by
    have := Sec5BH.varDim_eq_vdim hYirr
    rw [hvY] at this
    exact_mod_cast this.symm
  refine ⟨by omega, ?_⟩
  -- the whole space
  set A : Set (Fin U.card → Kb) := zeroLocus Kb (vanishingIdeal Kb (Set.univ : Set (Fin U.card → Kb))) with hAdef
  have hIuniv : vanishingIdeal Kb (Set.univ : Set (Fin U.card → Kb)) = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Ideal.mem_bot]
    exact MvPolynomial.funext fun y => by
      simpa using (mem_vanishingIdeal_iff.1 hq) y (Set.mem_univ y)
  have hIA : vanishingIdeal Kb A = ⊥ := by
    rw [hAdef, vanishingIdeal_zeroLocus_eq_radical, hIuniv, Ideal.radical_bot_of_isReduced]
  have hAirr : IsIrred A := DimCoset.isIrred_closure (hIuniv ▸ Ideal.isPrime_bot)
  have hmemA : ∀ y, y ∈ A := fun y q hq => by
    rw [hIuniv, Ideal.mem_bot] at hq
    simp [hq]
  have hAdim : varDim A ≤ ((Finset.univ : Finset (Fin U.card)).card : WithBot ℕ∞) := by
    refine varDim_le_card_of_dep hAirr Finset.univ (fun q hq => ?_) fun i hi => absurd
      (Finset.mem_univ i) hi
    rw [hIA, Ideal.mem_bot] at hq
    exact rename_injective _ Subtype.val_injective (by rw [hq, map_zero])
  rw [Finset.card_univ, Fintype.card_fin] at hAdim
  -- `I(Y) ≠ 0`
  have hne : vanishingIdeal Kb Y ≠ ⊥ := by
    intro h0
    have hind : Optimal.IndepOn Y (Finset.univ : Finset (Fin U.card)) := by
      intro q hq
      rw [h0, Ideal.mem_bot] at hq
      exact rename_injective _ Subtype.val_injective (by rw [hq, map_zero])
    have := Optimal.card_le_varDim_of_indepOn hYirr hind
    rw [hvY, Finset.card_univ, Fintype.card_fin, hUc] at this
    have : T.card + 1 ≤ T.card := by exact_mod_cast this
    omega
  obtain ⟨p, hpI, hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hYirr.2 hne
  refine ⟨p, ?_⟩
  set V := zeroLocus Kb (Ideal.span {p}) with hVdef
  have hspan : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hIV : vanishingIdeal Kb V = Ideal.span {p} := by
    rw [hVdef, vanishingIdeal_zeroLocus_eq_radical, hspan.radical]
  have hVirr : IsIrred V := by
    have := DimCoset.isIrred_closure (X := V) (hIV ▸ hspan)
    rwa [hIV, ← hVdef] at this
  have hYV : Y ⊆ V := by
    intro y hy q hq
    have : q ∈ vanishingIdeal Kb Y := (Ideal.span_le.2 (Set.singleton_subset_iff.2 hpI)) hq
    exact (mem_vanishingIdeal_iff.1 this) y hy
  have hVA : V ≠ A := by
    intro h
    have : p ∈ vanishingIdeal Kb V := hIV ▸ Ideal.subset_span rfl
    rw [h, hIA, Ideal.mem_bot] at this
    exact hp.ne_zero this
  have hlt := Infra.varDim_lt_of_ssubset hVirr hAirr (ssubset_of_subset_of_ne (fun y _ => hmemA y) hVA)
  rw [Sec5BH.varDim_eq_vdim hVirr, Sec5BH.varDim_eq_vdim hAirr] at hlt
  rw [Sec5BH.varDim_eq_vdim hAirr] at hAdim
  have hlt' : vdim V < vdim A := by exact_mod_cast hlt
  have hAdim' : vdim A ≤ U.card := by exact_mod_cast hAdim
  have hle : varDim V ≤ varDim Y := by
    rw [Sec5BH.varDim_eq_vdim hVirr, Sec5BH.varDim_eq_vdim hYirr]
    exact_mod_cast (show vdim V ≤ vdim Y by omega)
  have heq := Sec5BH.eq_of_subset_of_varDim_le hYirr hVirr hYV hle
  rw [heq, hIV]

/-- For a transcendence basis `T` of coordinates and `j ∉ T`, `X_B` is an irreducible
hypersurface of the sub-product on `U = T ∪ {j}`. -/
theorem projX_hypersurface (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (T : Finset (Fin G.n))
    (hT : Optimal.IndepOn X T) (hTc : T.card = vdim X) (j : Fin G.n) (hj : j ∉ T) :
    IsIrred (projX G (insert j T) X) ∧ vdim (projX G (insert j T) X) + 1 = (insert j T).card ∧
      ∃ F : MvPolynomial (Fin (insert j T).card) Kb,
        MvPolynomial.vanishingIdeal Kb (projX G (insert j T) X) = Ideal.span {F} :=
  ⟨projX_isIrred G _ X hX, projX_dim_principal G X hX T hT hTc j hj⟩

/-! ### `ε_{X_B}(Bg) = 0` (`opus-zpl-s5o`) -/

/-- A row annihilating the kernel of `M` lies in the row space of `M`. -/
theorem exists_row_comb {K : Type*} [Field K] {s : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Fin s → ι → K) (r : ι → K)
    (h : ∀ v : ι → K, (∀ a, ∑ i, M a i * v i = 0) → ∑ i, r i * v i = 0) :
    ∃ c : Fin s → K, ∀ i, r i = ∑ a, c a * M a i := by
  classical
  let f : (ι → K) →ₗ[K] (Fin s → K) := Matrix.mulVecLin (Matrix.of M)
  let φ : Module.Dual K (ι → K) :=
    { toFun := fun v => ∑ i, r i * v i
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by simp [Finset.mul_sum, mul_left_comm] }
  have hφ : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    apply h v
    intro a
    have := congrFun (LinearMap.mem_ker.mp hv) a
    simpa [f, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun a => ψ (Pi.single a 1), fun i => ?_⟩
  have h1 := congrArg (fun χ : Module.Dual K (ι → K) => χ (Pi.single i 1)) hψ
  simp only [LinearMap.dualMap_apply] at h1
  have h2 : φ (Pi.single i 1) = r i := by
    simp [φ, Pi.single_apply]
  rw [← h2, ← h1]
  have h3 : f (Pi.single i 1) = ∑ a, (M a i) • (Pi.single a 1 : Fin s → K) := by
    funext b
    simp [f, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h3, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A matrix with a nonzero maximal minor has kernel of dimension `#ι - s`. -/
theorem finrank_ker_of_minor {K : Type*} [Field K] {s : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Fin s → ι → K)
    (e : Fin s ↪ ι) (he : (Matrix.of fun a b => M a (e b)).det ≠ 0) :
    Module.finrank K (LinearMap.ker (Matrix.mulVecLin (Matrix.of M))) + s = Fintype.card ι := by
  have hli' := Matrix.linearIndependent_rows_of_det_ne_zero he
  have hli : LinearIndependent K (Matrix.of M).row := by
    refine LinearIndependent.of_comp (LinearMap.funLeft K K e) ?_
    convert hli' using 1
    funext a b
    rfl
  have hrank : (Matrix.of M).rank = s := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]
  have := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Matrix.of M))
  rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card] at this
  omega

/-- For `Ψ ∈ Reg_S` of a split of `n - 1` with `Ψ g = 0`, `g = (g_{λ_0}, 0) ≠ 0`, the kernel of
each block `Ψ_λ` lies on the line of `g_λ`. -/
theorem ker_sub_line {S : Fin G.cd.ℓ → ℕ} (hS : IsSplit G G.cd.cls (G.n - 1) S)
    (Ψ : BMat G G.cd.cls S) (hΨ : IsReg G Ψ) (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls)
    (hg0 : g lam0 ≠ 0) (hΨg : ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0)
    (lam : Fin G.cd.ℓ) (v : BIdx G G.cd.cls lam → Einf G lam)
    (hv : ∀ a, ∑ i, Ψ lam a i * v i = 0) : ∃ c : Einf G lam, ∀ i, v i = c * g lam i := by
  classical
  let d : Fin G.cd.ℓ → ℕ := fun l =>
    Module.finrank (Einf G l) (LinearMap.ker (Matrix.mulVecLin (Matrix.of (Ψ l))))
  have hmemker : ∀ l (w : BIdx G G.cd.cls l → Einf G l), (∀ a, ∑ i, Ψ l a i * w i = 0) →
      w ∈ LinearMap.ker (Matrix.mulVecLin (Matrix.of (Ψ l))) := by
    intro l w hw
    rw [LinearMap.mem_ker]
    funext a
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hw a
  have hd : ∀ l, d l + S l = Fintype.card (BIdx G G.cd.cls l) := by
    intro l
    obtain ⟨-, e, he⟩ := hΨ l
    refine finrank_ker_of_minor (Ψ l) e ?_
    intro h0
    rw [h0, norm_zero] at he
    exact zero_ne_one he
  have hn : 1 ≤ G.n := by
    obtain ⟨i, -⟩ := Function.ne_iff.mp hg0
    have : 0 < Fintype.card (BIdx G G.cd.cls lam0) := Fintype.card_pos_iff.mpr ⟨i⟩
    have h2 := sum_card_BIdx G
    have : Fintype.card (BIdx G G.cd.cls lam0) ≤ ∑ l, Fintype.card (BIdx G G.cd.cls l) :=
      Finset.single_le_sum (f := fun l => Fintype.card (BIdx G G.cd.cls l))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ lam0)
    omega
  have hsum : ∑ l, d l = 1 := by
    have h1 : ∑ l, (d l + S l) = G.n :=
      (Finset.sum_congr rfl fun l _ => hd l).trans (sum_card_BIdx G)
    rw [Finset.sum_add_distrib, hS.1] at h1
    omega
  have hd0 : 1 ≤ d lam0 := by
    have hgk := hmemker lam0 (g lam0) (hΨg lam0)
    have : (⟨g lam0, hgk⟩ : LinearMap.ker (Matrix.mulVecLin (Matrix.of (Ψ lam0)))) ≠ 0 :=
      fun h => hg0 (congrArg Subtype.val h)
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, this⟩
  have hvk := hmemker lam v hv
  by_cases hl : lam = lam0
  · subst hl
    have hd1 : d lam = 1 := by
      have : d lam ≤ ∑ l, d l :=
        Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ lam)
      omega
    have hgk := hmemker lam (g lam) (hΨg lam)
    have hne : (⟨g lam, hgk⟩ : LinearMap.ker (Matrix.mulVecLin (Matrix.of (Ψ lam)))) ≠ 0 :=
      fun h => hg0 (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hd1 ⟨v, hvk⟩
    refine ⟨c, fun i => ?_⟩
    have := congrFun (congrArg Subtype.val hc) i
    simpa using this.symm
  · have hdl : d lam = 0 := by
      have : d lam0 + d lam ≤ ∑ l, d l := by
        rw [← Finset.sum_pair (f := d) (Ne.symm hl)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    have hbot := Submodule.finrank_eq_zero.mp hdl
    have : v = 0 := by
      have := hbot ▸ hvk
      simpa using this
    exact ⟨0, fun i => by simp [this]⟩


theorem bEntry_projB (U : Finset (Fin G.n)) {lam : Fin G.cd.ℓ} (i' : BIdx G (projBeta G U) lam)
    (i : BIdx G G.cd.cls lam) :
    bEntry G (projB G U) i' i = if i.1 = projIdx G U i'.1 then 1 else 0 := by
  obtain ⟨i', rfl⟩ := i'
  by_cases h : i.1 = projIdx G U i'
  · simp only [bEntry, projB, h, ite_true]
    exact (coeEHom G _).map_one
  · simp only [bEntry, projB, h, ite_false]
    exact (coeEHom G _).map_zero

/-- `(Ψ' B) · g = Ψ' · (B g)`. -/
theorem composeRows_projB_dot (U : Finset (Fin G.n)) (g : BVec G G.cd.cls) {ι : Type*}
    {blk : ι → Fin G.cd.ℓ} (Ψ' : ∀ j, BIdx G (projBeta G U) (blk j) → Einf G (blk j)) (j : ι) :
    ∑ i, composeRows G (projB G U) Ψ' j i * g (blk j) i =
      ∑ i', Ψ' j i' * projG G U g (blk j) i' := by
  classical
  simp only [composeRows, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [bEntry_projB, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_eq_single (⟨projIdx G U i'.1, i'.2⟩ : BIdx G G.cd.cls (blk j))]
  · simp [projG]
  · intro i _ hi
    have : i.1 ≠ projIdx G U i'.1 := fun h => hi (Subtype.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The rows of `Ψ' B` are combinations `C Ψ` of the rows of `Ψ`. -/
theorem exists_mulRows_eq {S : Fin G.cd.ℓ → ℕ} (hS : IsSplit G G.cd.cls (G.n - 1) S)
    (Ψ : BMat G G.cd.cls S) (hΨ : IsReg G Ψ) (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls)
    (hg0 : g lam0 ≠ 0) (hΨg : ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0)
    (U : Finset (Fin G.n)) {ι : Type} {blk : ι → Fin G.cd.ℓ}
    (Ψ' : ∀ j, BIdx G (projBeta G U) (blk j) → Einf G (blk j))
    (hΨ' : ∀ j, ∑ i', Ψ' j i' * projG G U g (blk j) i' = 0) :
    ∃ C : ∀ j, Fin (S (blk j)) → Einf G (blk j),
      composeRows G (projB G U) Ψ' = mulRows G C Ψ := by
  classical
  have key : ∀ j, ∃ c : Fin (S (blk j)) → Einf G (blk j),
      ∀ i, composeRows G (projB G U) Ψ' j i = ∑ a, c a * Ψ (blk j) a i := by
    intro j
    refine exists_row_comb (Ψ (blk j)) _ fun v hv => ?_
    obtain ⟨c, hc⟩ := ker_sub_line G hS Ψ hΨ lam0 g hg0 hΨg (blk j) v hv
    have : ∀ i, composeRows G (projB G U) Ψ' j i * v i =
        c * (composeRows G (projB G U) Ψ' j i * g (blk j) i) := fun i => by
      rw [hc i]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, composeRows_projB_dot, hΨ',
      mul_zero]
  choose C hC using key
  exact ⟨C, funext fun j => funext fun i => hC j i⟩

/-- `ε_{X_B}(Bg) = 0`: for any kernel matrix `Ψ'` of `Bg`, the rows of
`Ψ' B` are orthogonal to `g`, hence of the form `C Ψ`, so `lem:twoineq`(a) and
`δ^{(S)}_X(Ψ) = 0` give `δ_X(Ψ' B) = 0`, and `lem:twoineq`(b) (with `deg(f_B|_X) > 0`) gives
`δ_{X_B}(Ψ') = 0`. -/
theorem epsX_projX_eq_zero (htwo : TwoineqHyp G) (hcont : ContinuityHyp G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    (hdn : vdim X + 1 ≤ G.n) (S : Fin G.cd.ℓ → ℕ) (hS : IsSplit G G.cd.cls (G.n - 1) S)
    (Ψ : BMat G G.cd.cls S) (hΨ : IsReg G Ψ) (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls)
    (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (hΨg : ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0) (hδ : deltaSX G G.cd.cls X Ψ = 0)
    (T : Finset (Fin G.n)) (hT : Optimal.IndepOn X T) (hTc : T.card = vdim X)
    (j : Fin G.n) (hj : j ∉ T) :
    epsX G (projBeta G (insert j T)) (projX G (insert j T) X) lam0 (projG G (insert j T) g) = 0 := by
  classical
  set U := insert j T with hUdef
  have hdimB := (projX_dim_principal G X hX T hT hTc j hj).1
  have hUc : U.card = T.card + 1 := Finset.card_insert_of_notMem hj
  unfold epsX
  split_ifs with h
  swap
  · rfl
  obtain ⟨hS0, hSo, -, hker⟩ := h.choose_spec.choose_spec
  set S' := h.choose with hS'def
  set Ψ' := h.choose_spec.choose with hΨ'def
  suffices hz : deltaExt G (projBeta G U) (projX G U X) (fun j : (Σ lam, Fin (S' lam)) => j.1)
      (allRows G Ψ') = 0 by
    rw [hz, zero_div]
  have hsum : ∑ lam, Fintype.card (BIdx G (projBeta G U) lam) = U.card := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv _), Fintype.card_fin]
  have hsum' : ∑ lam, S' lam + 1 = ∑ lam, Fintype.card (BIdx G (projBeta G U) lam) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lam0),
      ← Finset.add_sum_erase _ (fun lam => Fintype.card (BIdx G (projBeta G U) lam))
        (Finset.mem_univ lam0),
      Finset.sum_congr rfl (fun lam hl => hSo lam (Finset.ne_of_mem_erase hl))]
    omega
  have hcardι : Fintype.card (Σ lam, Fin (S' lam)) = vdim X := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    omega
  have hpos := genDeg_projP_pos G X hX T U hT hTc (Finset.subset_insert _ _)
  have hrow : (fun i' => rowPolyB G G.cd.cls
      (fun i => ((projB G U i' i : G.E (projBeta G U i')) : Kb))) = projP G U :=
    funext (rowPolyB_projB G U)
  have hB : ∀ i' i, ((projB G U i' i : G.E (projBeta G U i')) : Kb) ∈
      endDiffs (G.cd.ψ (projBeta G U i')) := by
    intro i' i
    unfold projB
    split_ifs
    · simpa using PointClosureProof.one_mem_endDiffs (projBeta G U i')
    · simpa using zero_mem_endDiffs' G (projBeta G U i')
  have htb := (htwo G.cd.cls X hX hd).2 (projBeta G U) (projB G U) hB (by rw [hrow]; exact hpos)
    hcardι (fun j => j.1) (allRows G Ψ')
  rw [hrow] at htb
  obtain ⟨C, hC⟩ := exists_mulRows_eq G hS Ψ hΨ lam0 g hg0 hΨg U (allRows G Ψ')
    (fun j => hker j.1 j.2)
  have hta := (htwo G.cd.cls X hX hd).1 (G.n - 1) S hS (by omega) hcardι (fun j => j.1) C Ψ
  rw [← hC] at hta
  have hds : deltaS G G.cd.cls X (vdim X) Ψ = 0 := hδ
  rw [hds, mul_zero] at hta
  obtain ⟨-, hc, he, -⟩ := hcont X hX hd hcardι (fun j => j.1)
  have hnn := deltaExt_nonneg G X (fun j : (Σ lam, Fin (S' lam)) => j.1) hc he
    (composeRows G (projB G U) (allRows G Ψ'))
  have h0 := le_antisymm hta hnn
  rw [h0] at htb
  exact (mul_eq_zero.1 htb.symm).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

/-- The coordinate of `U` of block `λ` as a coordinate of `G'`. -/
def projEmb (U : Finset (Fin G.n)) {lam : Fin G.cd.ℓ} (i' : BIdx G (projBeta G U) lam) :
    G.Idx lam :=
  ⟨projIdx G U i'.1, i'.2⟩

theorem projEmb_injective (U : Finset (Fin G.n)) (lam : Fin G.cd.ℓ) :
    Function.Injective (projEmb G U (lam := lam)) := by
  intro a b h
  have h1 : (U.equivFin.symm a.1).1 = (U.equivFin.symm b.1).1 :=
    congrArg (fun i : G.Idx lam => i.1) h
  exact Subtype.ext (U.equivFin.symm.injective (Subtype.ext h1))

theorem projIdx_mem (U : Finset (Fin G.n)) (i' : Fin U.card) : projIdx G U i' ∈ U :=
  (U.equivFin.symm i').2

/-- The coordinate `i ∈ U` of block `λ` as a coordinate of the sub-product. -/
def projInv (U : Finset (Fin G.n)) {lam : Fin G.cd.ℓ} (i : G.Idx lam) (hi : i.1 ∈ U) :
    BIdx G (projBeta G U) lam :=
  ⟨U.equivFin ⟨i.1, hi⟩, by simp [projBeta, projIdx_equivFin, i.2]⟩

theorem projEmb_projInv (U : Finset (Fin G.n)) {lam : Fin G.cd.ℓ} (i : G.Idx lam) (hi : i.1 ∈ U) :
    projEmb G U (projInv G U i hi) = i :=
  Subtype.ext (projIdx_equivFin G U ⟨i.1, hi⟩)

theorem projInv_projEmb (U : Finset (Fin G.n)) {lam : Fin G.cd.ℓ}
    (i' : BIdx G (projBeta G U) lam) :
    projInv G U (projEmb G U i') (projIdx_mem G U i'.1) = i' :=
  Subtype.ext (by simp [projInv, projEmb, projIdx])

/-- Sums over the block `λ` of `G'` supported on `U` are sums over the block `λ` of the
sub-product on `U`. -/
theorem sum_projEmb {M : Type*} [AddCommMonoid M] (U : Finset (Fin G.n)) (lam : Fin G.cd.ℓ)
    (f : G.Idx lam → M) (hf : ∀ i, i.1 ∉ U → f i = 0) :
    ∑ i' : BIdx G (projBeta G U) lam, f (projEmb G U i') = ∑ i, f i := by
  refine Fintype.sum_of_injective _ (projEmb_injective G U lam) _ _ (fun i hi => ?_) fun _ => rfl
  by_cases hU : i.1 ∈ U
  · exact absurd ⟨projInv G U i hU, projEmb_projInv G U i hU⟩ hi
  · exact hf i hU

open MvPolynomial in
/-- `B(H_{R_g}) ⊆ H_{R_{Bg}}`: a row `c` of the sub-product with `c · Bg = 0` extends by zero to
a row `c̃` with `c̃ · g = 0`, i.e. `c̃ / β ∈ R_λ` for `kerRel G (β ⊙ g)`, so `f_c ∘ f_B = f_{c̃}`
vanishes on `H_{R_g}` (`rowMap_eq_zero_of_mem`); the closure of `f_B(H_{R_g})` is irreducible
and contains `0`, so it lies in the identity component. -/
theorem projP_mem_HRgSet (hG : IsNormalized G) (U : Finset (Fin G.n)) (g : BVec G G.cd.cls) :
    ∀ h ∈ (kerRel G (betaVec G g)).specialSet Kb,
      polyMap (projP G U) Kb h ∈ HRgSet G (projBeta G U) (projG G U g) := by
  classical
  set H := (kerRel G (betaVec G g)).specialSet Kb with hHdef
  have hproj : ∀ y : Fin G.n → Kb, polyMap (projP G U) Kb y = y ∘ projIdx G U := by
    intro y; funext i'; simp [polyMap, projP]
  -- the key vanishing
  have key : ∀ h ∈ H, ∀ (lam : Fin G.cd.ℓ) (c : BIdx G (projBeta G U) lam → G.E lam),
      (∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) →
      ∑ i, coeEHom G lam (c i) * projG G U g lam i = 0 →
      rowEvalB G (projBeta G U) (fun i => (c i : Kb)) (polyMap (projP G U) Kb h) = 0 := by
    intro h hh lam c hc hcg
    -- the extended row `c̃`
    let ct : G.Idx lam → G.E lam := fun i => if hi : i.1 ∈ U then c (projInv G U i hi) else 0
    have hct : ∀ i' , ct (projEmb G U i') = c i' := by
      intro i'
      simp only [ct]
      rw [dif_pos (show (projEmb G U i').1 ∈ U from projIdx_mem G U i'.1)]
      exact congrArg c (projInv_projEmb G U i')
    have hctD : ∀ i, (ct i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
      intro i
      by_cases hi : i.1 ∈ U
      · simp only [ct, dif_pos hi]; exact hc _
      · simp only [ct, dif_neg hi]; exact zero_mem_endDiffs' G lam
    let b : G.Idx lam → ℕ → Kb := fun i => endoOf G lam (ct i)
    have hb : IsRow G lam b := fun i => (Sec5PolarProof.endoOf_spec G lam (hctD i)).1
    -- the relation `c̃ / β`
    let c' : G.Idx lam → G.E lam := fun i => ct i / ⟨G.β i.1, PointClosureProof.beta_mem_E hG i⟩
    have hβne : ∀ i : G.Idx lam, (⟨G.β i.1, PointClosureProof.beta_mem_E hG i⟩ : G.E lam) ≠ 0 :=
      fun i h0 => G.β_ne_zero i.1 (congrArg Subtype.val h0)
    have hc'R : c' ∈ (kerRel G (betaVec G g)).R lam := by
      show ∑ i, coeEHom G lam (c' i) * betaVec G g lam i = 0
      have : ∀ i, coeEHom G lam (c' i) * betaVec G g lam i = coeEHom G lam (ct i) * g lam i := by
        intro i
        rw [betaVec_apply G hG, ← mul_assoc, ← map_mul]
        congr 2
        exact div_mul_cancel₀ _ (hβne i)
      simp_rw [this]
      rw [← sum_projEmb G U lam _ (fun i hi => by simp [ct, dif_neg hi])]
      rw [← hcg]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hct]
      rfl
    have hbc : ∃ c'' ∈ (kerRel G (betaVec G g)).R lam, ∀ i, b i 0 = (c'' i : Kb) * G.β i.1 := by
      refine ⟨c', hc'R, fun i => ?_⟩
      show endoOf G lam (ct i) 0 = _
      rw [(Sec5PolarProof.endoOf_spec G lam (hctD i)).2]
      have : (c' i : Kb) * G.β i.1 = ((c' i * ⟨G.β i.1, PointClosureProof.beta_mem_E hG i⟩ :
          G.E lam) : Kb) := rfl
      rw [this, div_mul_cancel₀ _ (hβne i)]
    have hrow := QuotientProof.rowMap_eq_zero_of_mem G hG _ hb hbc hh
    rw [← QuotientProof.aeval_rowPoly G hb] at hrow
    -- compare `f_c(f_B(h))` with `f_{c̃}(h)`
    rw [rowEvalB, hproj, ← MvPolynomial.coe_aeval_eq_eval, ← hrow]
    change (MvPolynomial.aeval (h ∘ projIdx G U)) _ = _
    rw [← MvPolynomial.aeval_rename]
    congr 1
    unfold rowPolyB rowPoly
    rw [map_sum, ← sum_projEmb G U lam]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      rw [map_finsum _ (Sec5PolarProof.endoOf_support_finite G lam (hc j') j'.1)]
      refine finsum_congr fun e => ?_
      simp only [map_mul, MvPolynomial.rename_C, map_pow, MvPolynomial.rename_X, b, hct]
      rfl
    · intro i hi
      have : b i = 0 := by
        show endoOf G lam (ct i) = 0
        simp only [ct, dif_neg hi]
        exact_mod_cast endoOf_zero G lam
      simp [this]
  intro h hh
  set Y := zeroLocus Kb (vanishingIdeal Kb (polyMap (projP G U) Kb '' H)) with hYdef
  have hpm : polyMap (projP G U) Kb = WeakZilberPink.polyMap (projP G U) := by
    funext y i'; simp [polyMap, WeakZilberPink.polyMap]
  have hYirr : IsIrred Y := by
    refine DimCoset.isIrred_closure ?_
    rw [hpm]
    exact DimCoset.isPrime_image_polyMap _ (OptimalProofs.isIrred_specialSet G _).2
  have himY : ∀ y ∈ H, polyMap (projP G U) Kb y ∈ Y := fun y hy q hq =>
    (mem_vanishingIdeal_iff.1 hq) _ ⟨y, hy, rfl⟩
  have h0Y : (0 : Fin (U.card) → Kb) ∈ Y := by
    have := himY 0 (G.zero_mem_specialSet Kb _)
    have h0 : polyMap (projP G U) Kb (0 : Fin G.n → Kb) = 0 := by
      funext i'; simp [polyMap, projP]
    rwa [h0] at this
  refine Set.mem_sUnion.2 ⟨Y, ⟨hYirr, h0Y, fun y hy => ?_⟩, himY h hh⟩
  intro lam c hc hcg
  have hmem : rowPolyB G (projBeta G U) (fun i => (c i : Kb)) ∈
      vanishingIdeal Kb (polyMap (projP G U) Kb '' H) := by
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact key z hz lam c hc hcg
  exact hy _ hmem

open MvPolynomial in
/-- The hypersurface step of the manuscript proof. Let `T` be a transcendence basis of `k̄(X)`
among the coordinates, `j ∉ T`, and assume that `g` does not vanish on `U = T ∪ {j}`. Then
`X_B` is a hypersurface (`projX_hypersurface`), `ε_{X_B}(Bg) = 0` (`epsX_projX_eq_zero`),
`lem:hahn`(b), (c) give `X_B + H_{R_{Bg}} = X_B`, and `B(H_{R_g}) ⊆ H_{R_{Bg}}`
(`projP_mem_HRgSet`). Conclusion: every relation of `X` in the coordinates `U` holds on
`X + H_{R_g}`. -/
theorem proj_vanish_of_ne (hhahn : HahnHyp G) (htwo : TwoineqHyp G) (hcont : ContinuityHyp G)
    (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    (hdn : vdim X + 1 ≤ G.n) (S : Fin G.cd.ℓ → ℕ) (hS : IsSplit G G.cd.cls (G.n - 1) S)
    (Ψ : BMat G G.cd.cls S) (hΨ : IsReg G Ψ) (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls)
    (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (hΨg : ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0) (hδ : deltaSX G G.cd.cls X Ψ = 0)
    (T : Finset (Fin G.n)) (hT : Optimal.IndepOn X T) (hTc : T.card = vdim X)
    (j : Fin G.n) (hj : j ∉ T) (hnz : ∃ i ∈ insert j T, g (G.cd.cls i) ⟨i, rfl⟩ ≠ 0)
    (p : MvPolynomial (insert j T : Finset (Fin G.n)) Kb)
    (hp : rename Subtype.val p ∈ vanishingIdeal Kb X) :
    ∀ x ∈ X, ∀ h ∈ (kerRel G (betaVec G g)).specialSet Kb,
      eval (x + h) (rename Subtype.val p) = 0 := by
  classical
  obtain ⟨hXBirr, hXBdim, F, hF⟩ := projX_hypersurface G X hX T hT hTc j hj
  obtain ⟨i, hiU, hgi⟩ := hnz
  have hcls : G.cd.cls i = lam0 := by
    by_contra hne
    exact hgi (by rw [hg _ hne]; rfl)
  set g' := projG G (insert j T) g with hg'def
  have hg' : ∀ lam, lam ≠ lam0 → g' lam = 0 := fun lam hlam => by
    funext i'
    simp [hg'def, projG, hg lam hlam]
  have hg'0 : g' lam0 ≠ 0 := by
    intro h0
    subst hcls
    have := congrFun h0 ⟨(insert j T).equivFin ⟨i, hiU⟩, by simp [projBeta, projIdx_equivFin]⟩
    simp only [hg'def, projG, Pi.zero_apply] at this
    exact hgi (by convert this using 2; exact Subtype.ext (projIdx_equivFin G (insert j T) ⟨i, hiU⟩).symm)
  have hβ' : ∃ i', projBeta G (insert j T) i' = lam0 :=
    ⟨(insert j T).equivFin ⟨i, hiU⟩, by simp [projBeta, projIdx_equivFin, hcls]⟩
  have hH := hhahn (projBeta G (insert j T)) lam0 hβ' F (projX G (insert j T) X) hXBirr hF hXBdim
  have hEX : EX G (projBeta G (insert j T)) F g' = 0 := by
    have h1 := hH.2.1 g' hg' hg'0
    rw [epsX_projX_eq_zero G htwo hcont X hX hd hdn S hS Ψ hΨ lam0 g hg hg0 hΨg hδ T hT hTc j hj,
      mul_zero] at h1
    exact_mod_cast h1
  have hstab := (hH.2.2 g' hg' hg'0 hEX).1
  intro x hx h hh
  have hadd : polyMap (projP G (insert j T)) Kb (x + h) = polyMap (projP G (insert j T)) Kb x + polyMap (projP G (insert j T)) Kb h := by
    funext i'
    simp [polyMap, projP]
  have hxB : polyMap (projP G (insert j T)) Kb x ∈ projX G (insert j T) X :=
    fun q hq => (mem_vanishingIdeal_iff.1 hq) _ ⟨x, hx, rfl⟩
  have hmem : polyMap (projP G (insert j T)) Kb (x + h) ∈ projX G (insert j T) X := by
    rw [hadd]
    exact hstab _ hxB _ (projP_mem_HRgSet G hG (insert j T) g h hh)
  -- transport `p` to the coordinates of the sub-product
  have hev : ∀ y : Fin G.n → Kb, eval (polyMap (projP G (insert j T)) Kb y) (rename (insert j T).equivFin p) =
      eval y (rename Subtype.val p) := by
    intro y
    rw [eval_rename, eval_rename]
    have : (polyMap (projP G (insert j T)) Kb y ∘ ⇑(insert j T).equivFin) = y ∘ Subtype.val := by
      funext u
      simp [polyMap, projP, projIdx_equivFin]
    rw [this]
  have hp' : rename (insert j T).equivFin p ∈ vanishingIdeal Kb (polyMap (projP G (insert j T)) Kb '' X) := by
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨y, hy, rfl⟩
    change eval _ _ = 0
    rw [hev y]
    exact (mem_vanishingIdeal_iff.1 hp) y hy
  rw [← hev]
  exact hmem _ hp'

open MvPolynomial in
/-- `X + H` has prime vanishing ideal for irreducible `X` and `H`. -/
theorem isPrime_vanishingIdeal_add {N : ℕ} {X H : Set (Fin N → Kb)} (hX : IsIrred X)
    (hH : IsIrred H) :
    (vanishingIdeal Kb ((fun z : Fin N ⊕ Fin N → Kb => z ∘ Sum.inl + z ∘ Sum.inr) ''
      DimCoset.prodPts X H)).IsPrime := by
  have hP := DimCoset.isIrred_prodPts hX hH (DimCoset.nonempty_of_irred hX)
    (DimCoset.nonempty_of_irred hH)
  have heq : (fun z : Fin N ⊕ Fin N → Kb => z ∘ Sum.inl + z ∘ Sum.inr) =
      WeakZilberPink.polyMap (fun i => (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i) :
        MvPolynomial (Fin N ⊕ Fin N) Kb)) := by
    funext z i
    simp [WeakZilberPink.polyMap]
  rw [heq]
  exact DimCoset.isPrime_image_polyMap _ hP.2

/-- **Main step of `thm:posn1`** (corrected form of the draft's first conjunct). If `Ψ ∈ Reg_S`
for a split `S` of `n - 1` has kernel `g = (g_{λ_0}, 0)` (acting on row differentials) and
`δ^{(S)}_X(Ψ) = 0`, then `X + H_{R_g} = X`, where in the relation-system convention `R_g` is
`kerRel G (β ⊙ g)`. Manuscript proof: a transcendence basis `T` of coordinates; for `j ∉ T` the
relations of `X` in the coordinates `T ∪ {j}` hold on `X + H_{R_g}` (`proj_vanish_of_zero` if
`g` vanishes there, `proj_vanish_of_ne` otherwise); dimension count `subset_of_dep` for
`closure(X + H_{R_g})`. -/
theorem posn1_stable_beta (hhahn : HahnHyp G) (htwo : TwoineqHyp G) (hcont : ContinuityHyp G)
    (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    (hdn : vdim X + 1 ≤ G.n) (S : Fin G.cd.ℓ → ℕ) (hS : IsSplit G G.cd.cls (G.n - 1) S)
    (Ψ : BMat G G.cd.cls S) (hΨ : IsReg G Ψ) (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls)
    (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (hΨg : ∀ lam a, ∑ i, Ψ lam a i * g lam i = 0) (hδ : deltaSX G G.cd.cls X Ψ = 0) :
    ∀ x ∈ X, ∀ h ∈ (kerRel G (betaVec G g)).specialSet Kb, x + h ∈ X := by
  classical
  set H := (kerRel G (betaVec G g)).specialSet Kb with hHdef
  have hvX : varDim X = (vdim X : WithBot ℕ∞) := Sec5BH.varDim_eq_vdim hX
  obtain ⟨T, hTc, hTi⟩ := Optimal.exists_indepOn (Z := X) (k := vdim X) hvX.ge
  set Sset := (fun z : Fin G.n ⊕ Fin G.n → Kb => z ∘ Sum.inl + z ∘ Sum.inr) ''
    DimCoset.prodPts X H with hSdef
  have hHirr : IsIrred H := OptimalProofs.isIrred_specialSet G _
  have h0H : (0 : Fin G.n → Kb) ∈ H := G.zero_mem_specialSet Kb _
  have hXS : X ⊆ Sset := fun x hx =>
    ⟨Sum.elim x 0, DimCoset.elim_mem_prodPts hx h0H, by funext i; simp⟩
  have key : Sset ⊆ X := by
    refine subset_of_dep hX T hTi (by rw [hvX, hTc]) Sset hXS
      (isPrime_vanishingIdeal_add hX hHirr) fun j hj p hp => ?_
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    by_cases hz : ∀ i ∈ insert j T, g (G.cd.cls i) ⟨i, rfl⟩ = 0
    · exact proj_vanish_of_zero G X g _ hz p hp _ hz1 _ hz2
    · push Not at hz
      exact proj_vanish_of_ne G hhahn htwo hcont hG X hX hd hdn S hS Ψ hΨ lam0 g hg hg0 hΨg hδ
        T hTi hTc j hj hz p hp _ hz1 _ hz2
  intro x hx h hh
  exact key ⟨Sum.elim x h, DimCoset.elim_mem_prodPts hx hh, by funext i; simp⟩

/-- **`Pos(X, n-1)`** (the part of `thm:posn1` used by `thm:bh`), from `posn1_stable_beta`. -/
theorem posn1_pos_of_deps (hhahn : HahnHyp G) (htwo : TwoineqHyp G) (hcont : ContinuityHyp G)
    (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    (hdn : vdim X + 1 ≤ G.n) : Pos G X (G.n - 1) := by
  by_cases hA : AltI G X (G.n - 1)
  · exact Or.inl hA
  refine Or.inr fun S hS Ψ hΨ => ?_
  by_contra hpos
  have hδ : deltaSX G G.cd.cls X Ψ = 0 :=
    le_antisymm (not_lt.mp hpos) (deltaSX_nonneg G hcont X hX hd Ψ)
  obtain ⟨lam0, h0⟩ := exists_deficient G hS (by omega)
  obtain ⟨g, hg, hg0, hΨg⟩ := exists_kernel G Ψ lam0 h0
  have hst := posn1_stable_beta G hhahn htwo hcont hG X hX hd hdn S hS Ψ hΨ lam0 g hg hg0 hΨg hδ
  exact hA ⟨_, altIWith_of_stable G X _
    (one_le_dim_kerRel G _ lam0 (betaVec_ne_zero G hG g lam0 hg0)) (by omega) hst⟩

/-- **`thm:posn1`** from `lem:hahn`, `lem:twoineq` and `prop:continuity` (draft types,
specialised to `G`). -/
theorem posn1_of_deps (hhahn : HahnHyp G) (htwo : TwoineqHyp G) (hcont : ContinuityHyp G)
    (hG : IsNormalized G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    (hdn : vdim X + 1 ≤ G.n) :
    (∀ (S : Fin G.cd.ℓ → ℕ), IsSplit G G.cd.cls (G.n - 1) S → ∀ Ψ : BMat G G.cd.cls S,
      IsReg G Ψ → ∀ (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls),
      (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 → (∀ lam a, ∑ i, Ψ lam a i * g lam i = 0) →
      deltaSX G G.cd.cls X Ψ = 0 →
        (∀ x ∈ X, ∀ h ∈ (kerRel G (betaVec G g)).specialSet Kb, x + h ∈ X) ∧
          AltIWith G X (G.n - 1) (kerRel G (betaVec G g))) ∧
    Pos G X (G.n - 1) := by
  have main : ∀ (S : Fin G.cd.ℓ → ℕ), IsSplit G G.cd.cls (G.n - 1) S → ∀ Ψ : BMat G G.cd.cls S,
      IsReg G Ψ → ∀ (lam0 : Fin G.cd.ℓ) (g : BVec G G.cd.cls),
      (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 → (∀ lam a, ∑ i, Ψ lam a i * g lam i = 0) →
      deltaSX G G.cd.cls X Ψ = 0 →
        (∀ x ∈ X, ∀ h ∈ (kerRel G (betaVec G g)).specialSet Kb, x + h ∈ X) ∧
          AltIWith G X (G.n - 1) (kerRel G (betaVec G g)) := by
    intro S hS Ψ hΨ lam0 g hg hg0 hΨg hδ
    have hst := posn1_stable_beta G hhahn htwo hcont hG X hX hd hdn S hS Ψ hΨ lam0 g hg hg0 hΨg hδ
    exact ⟨hst, altIWith_of_stable G X _
      (one_le_dim_kerRel G _ lam0 (betaVec_ne_zero G hG g lam0 hg0)) (by omega) hst⟩
  exact ⟨main, posn1_pos_of_deps G hhahn htwo hcont hG X hX hd hdn⟩

end Sec5PosN1

end

end ZilberPinkLowDim
