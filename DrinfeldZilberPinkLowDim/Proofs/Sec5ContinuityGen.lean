module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel
public import DrinfeldZilberPinkLowDim.Infra.PolarScaling
public import DrinfeldZilberPinkLowDim.Infra.GenDegMultilin
public import Mathlib.Topology.DenseEmbedding

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `prop:continuity` for general block data `(N, β)`

Task ZL-19. `Proofs/Sec5Continuity.lean` proves `prop:continuity` for the block map `G.cd.cls` of
`G'`. `lem:twoineq` and `lem:hahn`(b) use `deltaExt G β X` for arbitrary block data `(N, β)`
(images `X_B` in sub-products), so this file redoes the argument with `G.cd.cls` replaced by `β`.

## Contents

* `ext_of_locUnifB`: parts (2)-(4) for any locally uniformly continuous function (no `sorry`).
* `normDeg_smul_gen`: `Δ((c_j m_j)_j) = ∏ |c_j|^{r} Δ(𝐦)` for general `β` and any index type
  `ι` with `#ι = dim X` (reindexing `PolarScaling.genDeg_aeval`; no `sorry`).
* `exists_clearing`, `deltaE_eq_of_clearing`: `δ_X` may be computed with any clearing
  (no `sorry`).
* `deltaE_smul_T_gen`: homogeneity under `T^{-N}` (no `sorry`).
* `continuity_ineq_gen` (no `sorry`, `opus-zpl-s5m`): part (1), the estimate
  `|δ_X(𝐦 + 𝐞) - δ_X(𝐦)| ≤ deg X̄ ((1 + η^{r_min})^d - 1)`. With a common clearing `c`,
  `f_{c(m_j+e_j)} = f_{cm_j} + f_{ce_j}`, `deg f_{cm_j} ≤ |c_j|^{r}` and
  `deg f_{ce_j} ≤ |c_j|^{r} η^{r_min}` (`q^{deg_τ ψ_x} ≤ |x|^r`, `Infra/EndoHeight`). The
  manuscript's `Δ(c(𝐦+𝐞)) ≤ ∏_j (P_{cm_j} + w(ce_j)H)` expanded by `lem:polar` is replaced by its
  field-degree form `GenDegMultilin.genDeg_add_le_real` (one coordinate at a time:
  `[k̄(X) : L(u+v)] ≤ [k̄(X) : L(u)] + [k̄(X) : L(v)]`, plus Bezout). The reverse inequality is
  the same bound for `(𝐦 + 𝐞, -𝐞)`.
* `continuity_gen`: the four parts of `prop:continuity` for `(N, β)`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open Filter Topology Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section ExtB

variable (G : ProdModule Fq Kb) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {ι : Type} [Fintype ι]
  (blk : ι → Fin G.cd.ℓ)

/-- Rows over the `E_λ` (block map `G.cd.cls`). -/
abbrev RowsEB := ∀ j, BIdx G β (blk j) → G.E (blk j)

/-- Rows over the `E_{λ,∞}`. -/
abbrev RowsInfB := ∀ j, BIdx G β (blk j) → Einf G (blk j)

/-- Local uniform continuity of `f` on rows over the `E_λ` for the norms of the `E_{λ,∞}`. -/
def LocUnifB (f : RowsEB G β blk → ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ x y : RowsEB G β blk,
    ‖coeRows G β blk x‖ ≤ M →
      ‖coeRows G β blk x - coeRows G β blk y‖ ≤ η → |f x - f y| ≤ ε

/-- Rows over the `E_λ` are dense in rows over the `E_{λ,∞}`. -/
theorem denseRange_coeRowsB : DenseRange (coeRows G β blk) := by
  refine Metric.denseRange_iff.mpr fun m r hr => ?_
  have h : ∀ j (i : BIdx G β (blk j)), ∃ e : G.E (blk j), ‖m j i - coeE G e‖ < r / 2 :=
    fun j i => exists_coeE_near G (m j i) (half_pos hr)
  choose x hx using h
  refine ⟨x, ?_⟩
  refine (dist_pi_lt_iff hr).mpr fun j => (dist_pi_lt_iff hr).mpr fun i => ?_
  rw [dist_eq_norm]
  exact (hx j i).trans (half_lt_self hr)

/-- `coeRows` is a dense inducing map for the induced topology. -/
theorem isDenseInducing_coeRowsB :
    @IsDenseInducing (RowsEB G β blk) (RowsInfB G β blk)
      (TopologicalSpace.induced (coeRows G β blk) inferInstance) inferInstance
      (coeRows G β blk) :=
  letI : TopologicalSpace (RowsEB G β blk) :=
    TopologicalSpace.induced (coeRows G β blk) inferInstance
  { toIsInducing := ⟨rfl⟩
    dense := denseRange_coeRowsB G β blk }

/-- Limits along `coeRows` of a locally uniformly continuous function exist. -/
theorem tendsto_of_locUnifB (f : RowsEB G β blk → ℝ) (hf : LocUnifB G β blk f) (b : RowsInfB G β blk) :
    ∃ c, Tendsto f (comap (coeRows G β blk) (𝓝 b)) (𝓝 c) := by
  let _ : TopologicalSpace (RowsEB G β blk) :=
    TopologicalSpace.induced (coeRows G β blk) inferInstance
  have di := isDenseInducing_coeRowsB G β blk
  have : (comap (coeRows G β blk) (𝓝 b)).NeBot := di.comap_nhds_neBot b
  refine cauchy_map_iff_exists_tendsto.mp ?_
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη'⟩ := hf (‖b‖ + 1) (ε / 2) (half_pos hε)
  set ρ := min 1 (η / 2) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (half_pos hη)
  refine ⟨f '' (coeRows G β blk ⁻¹' Metric.ball b ρ), ?_, ?_⟩
  · refine mem_map.mpr (mem_of_superset (preimage_mem_comap (Metric.ball_mem_nhds b hρ0)) ?_)
    intro x hx
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx hy
    have hxM : ‖coeRows G β blk x‖ ≤ ‖b‖ + 1 := by
      have := norm_le_insert' (coeRows G β blk x) b
      have h1 : ρ ≤ 1 := min_le_left _ _
      linarith
    have hxy : ‖coeRows G β blk x - coeRows G β blk y‖ ≤ η := by
      have := norm_sub_le (coeRows G β blk x - b) (coeRows G β blk y - b)
      rw [sub_sub_sub_cancel_right] at this
      have h2 : ρ ≤ η / 2 := min_le_right _ _
      linarith
    rw [Real.dist_eq]
    exact (hη' x y hxM hxy).trans_lt (half_lt_self hε)

/-- **Parts (2)-(4) of `prop:continuity`** for any locally uniformly continuous `f`: the limit
extension `limUnder (comap coeRows (𝓝 m)) f` is continuous, extends `f`, and is the unique
continuous extension. -/
theorem ext_of_locUnifB (f : RowsEB G β blk → ℝ) (hf : LocUnifB G β blk f) :
    Continuous (fun m : RowsInfB G β blk => limUnder (comap (coeRows G β blk) (𝓝 m)) f) ∧
    (∀ m, limUnder (comap (coeRows G β blk) (𝓝 (coeRows G β blk m))) f = f m) ∧
    ∀ g : RowsInfB G β blk → ℝ, Continuous g → (∀ m, g (coeRows G β blk m) = f m) →
      g = fun m => limUnder (comap (coeRows G β blk) (𝓝 m)) f := by
  let _ : TopologicalSpace (RowsEB G β blk) :=
    TopologicalSpace.induced (coeRows G β blk) inferInstance
  have di := isDenseInducing_coeRowsB G β blk
  have hlim := tendsto_of_locUnifB G β blk f hf
  have hext : (fun m : RowsInfB G β blk => limUnder (comap (coeRows G β blk) (𝓝 m)) f) =
      di.extend f := rfl
  rw [hext]
  refine ⟨di.continuous_extend hlim, di.extend_eq' hlim, fun g hg hgf => ?_⟩
  exact (di.extend_unique hgf hg).symm

end ExtB

section Delta

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem genDeg_comp_equiv {N : ℕ} (X : Set (Fin N → Kb)) {ι κ : Type*} (e : κ ≃ ι)
    (g : ι → MvPolynomial (Fin N) Kb) :
    genDeg X (fun k => g (e k)) = genDeg X g := by
  unfold genDeg
  have h : (Set.range fun k => toFun X (g (e k))) = Set.range fun i => toFun X (g i) :=
    e.surjective.range_comp (fun i => toFun X (g i))
  split_ifs with hp
  · rw [h]
  · rfl

/-- **Scaling of the normalized degree** for general block data and index type. -/
theorem normDeg_smul_gen (G : ProdModule Fq Kb) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → Kb)
    (hm : ∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j)))
    (c : ι → Polynomial Fq) (hc : ∀ j, c j ≠ 0) :
    (normDeg G β X blk (fun j i => polyToK (c j) * m j i) : ℝ) =
      (∏ j, absApow G (blk j) (c j)) * normDeg G β X blk m := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  set e := Fintype.equivFinOfCardEq hι
  have hdeg : ∀ j, (Invariant.phiAPoly (G.cd.ψ (blk j)) (c j)).natDegree =
      Fintype.card Fq ^ ((G.cd.ψ (blk j)).r * (c j).natDegree) := fun j =>
    PolarScaling.natDegree_phiAPoly _ (hc j)
  have h := PolarScaling.genDeg_aeval X hX (fun k => rowPolyB G β (m (e.symm k)))
    (fun k => rowPolyB G β (fun i => polyToK (c (e.symm k)) * m (e.symm k) i))
    (fun k => Invariant.phiAPoly (G.cd.ψ (blk (e.symm k))) (c (e.symm k)))
    (fun k => by rw [hdeg]; exact pow_pos Fintype.card_pos _)
    (fun k => PolarScaling.toFun_rowPolyB_smul G X β (m (e.symm k)) (hm _) (c _))
  unfold normDeg
  rw [← genDeg_comp_equiv X e.symm (fun j => rowPolyB G β (m j)),
    ← genDeg_comp_equiv X e.symm (fun j => rowPolyB G β (fun i => polyToK (c j) * m j i)), h,
    Nat.cast_mul, mul_comm]
  congr 1
  push_cast
  rw [← e.symm.prod_comp (fun j => absApow G (blk j) (c j))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hdeg, absApow]
  push_cast
  rfl

/-- Every tuple of rows over the `E_λ` has a clearing (maximal orders). -/
theorem exists_clearing (G : ProdModule Fq Kb) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) {ι : Type} (blk : ι → Fin G.cd.ℓ)
    (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) : ∃ a, IsClearing G β blk m a := by
  classical
  have h : ∀ j, ∃ c : Polynomial Fq, c ≠ 0 ∧
      ∀ i, polyToK c * (m j i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
    intro j
    haveI : FiniteDimensional (RatFunc Fq) (G.E (blk j)) :=
      endField_finiteDimensional_rel _ (G.cd.ψ_s _)
    letI := polyAlg (G.E (blk j))
    haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E (blk j)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨c, hc0, hc⟩ :=
      exists_integral_multiples (Polynomial Fq) (RatFunc Fq) (Finset.univ.image (m j))
    refine ⟨c, hc0, fun i => ?_⟩
    have hint := (isIntegral_iff_elem _
      (algebraMap (Polynomial Fq) (G.E (blk j)) c * m j i)).mp (by
        rw [← Algebra.smul_def]; exact hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    exact hmax (blk j) _ (algebraMap (Polynomial Fq) (G.E (blk j)) c * m j i).2 hint
  choose a ha using h
  exact ⟨a, fun j => ha j⟩

theorem absApow_prod_pos (G : ProdModule Fq Kb) {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ)
    (c : ι → Polynomial Fq) : 0 < ∏ j, absApow G (blk j) (c j) :=
  Finset.prod_pos fun j _ => by
    unfold absApow
    have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
    positivity

/-- **`δ_X` is independent of the clearing** (`lem:polar`, last claim). -/
theorem deltaE_eq_of_clearing (G : ProdModule Fq Kb) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) (a : ι → Polynomial Fq)
    (ha : IsClearing G β blk m a) :
    deltaE G β X blk m = (normDeg G β X blk (fun j i => polyToK (a j) * (m j i : Kb)) : ℝ) /
      ∏ j, absApow G (blk j) (a j) := by
  have hex : ∃ a, IsClearing G β blk m a := ⟨a, ha⟩
  have ha0 := Classical.epsilon_spec hex
  set a0 := Classical.epsilon (IsClearing G β blk m) with ha0def
  show (normDeg G β X blk (fun j i => polyToK (a0 j) * (m j i : Kb)) : ℝ) /
      ∏ j, absApow G (blk j) (a0 j) = _
  have h1 := normDeg_smul_gen G β X hX hι blk (fun j i => polyToK (a0 j) * (m j i : Kb))
    (fun j i => (ha0 j).2 i) a (fun j => (ha j).1)
  have h2 := normDeg_smul_gen G β X hX hι blk (fun j i => polyToK (a j) * (m j i : Kb))
    (fun j i => (ha j).2 i) a0 (fun j => (ha0 j).1)
  have e : (fun j (i : BIdx G β (blk j)) => polyToK (a j) * (polyToK (a0 j) * (m j i : Kb))) =
      fun j i => polyToK (a0 j) * (polyToK (a j) * (m j i : Kb)) := by
    funext j i; ring
  rw [e, h2] at h1
  rw [div_eq_div_iff (absApow_prod_pos G blk a0).ne' (absApow_prod_pos G blk a).ne']
  linear_combination (-1 : ℝ) * h1

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `T^{-N}` as an element of `E_λ`. -/
abbrev tInvEB (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (N : ℕ) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (RatFunc.X ^ N)⁻¹

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `|T^{-N}| = q^{-N}` in `E_λ`. -/
theorem absEAbv_tInvEB (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (N : ℕ) :
    absEAbv G lam (tInvEB G lam N) = (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hX : (RatFunc.X : RatFunc Fq) ^ N =
      algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ N) := by
    rw [map_pow, RatFunc.algebraMap_X]
  have hne : ((RatFunc.X : RatFunc Fq) ^ N)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
  change absE (G.E lam) (algebraMap (RatFunc Fq) Kb ((RatFunc.X : RatFunc Fq) ^ N)⁻¹) = _
  rw [absE_algebraMap _ _ hne, RatFunc.intDegree_inv, hX, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_pow]

/-- **Homogeneity of `δ_X` under `T^{-N}`** for general block data. -/
theorem deltaE_smul_T_gen (G : ProdModule Fq Kb) (hmax : HasMaxOrders G) {N₀ : ℕ}
    (β : Fin N₀ → Fin G.cd.ℓ) (X : Set (Fin N₀ → Kb)) (hX : IsIrred X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) (N : ℕ)
    (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) :
    deltaE G β X blk (fun j i => tInvEB G (blk j) N * m j i) =
      (Fintype.card Fq : ℝ) ^ (-(N * ∑ j, (G.cd.ψ (blk j)).r : ℤ)) *
        deltaE G β X blk m := by
  classical
  obtain ⟨a, ha⟩ := exists_clearing G hmax β blk m
  have hXN : polyToK (Fq := Fq) (Kb := Kb) (Polynomial.X ^ N) *
      ((algebraMap (RatFunc Fq) Kb) ((RatFunc.X : RatFunc Fq) ^ N)⁻¹) = 1 := by
    change algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq)
      (Polynomial.X ^ N)) * _ = 1
    rw [← map_mul, map_pow, RatFunc.algebraMap_X,
      mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), map_one]
  have key : (fun j (i : BIdx G β (blk j)) => polyToK (Polynomial.X ^ N * a j) *
      ((tInvEB G (blk j) N * m j i : G.E (blk j)) : Kb)) =
      fun j i => polyToK (a j) * (m j i : Kb) := by
    funext j i
    rw [map_mul]
    change _ * (((algebraMap (RatFunc Fq) Kb) ((RatFunc.X : RatFunc Fq) ^ N)⁻¹) *
      (m j i : Kb)) = _
    linear_combination (polyToK (a j) * (m j i : Kb)) * hXN
  have ha' : IsClearing G β blk (fun j i => tInvEB G (blk j) N * m j i)
      (fun j => Polynomial.X ^ N * a j) := by
    intro j
    refine ⟨mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (ha j).1, fun i => ?_⟩
    rw [congrFun (congrFun key j) i]
    exact (ha j).2 i
  rw [deltaE_eq_of_clearing G β X hX hι blk _ _ ha', deltaE_eq_of_clearing G β X hX hι blk _ _ ha,
    key]
  have hq0 : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hprod : ∏ j, absApow G (blk j) (Polynomial.X ^ N * a j) =
      (Fintype.card Fq : ℝ) ^ (N * ∑ j, (G.cd.ψ (blk j)).r) * ∏ j, absApow G (blk j) (a j) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold absApow
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) (ha j).1,
      Polynomial.natDegree_X_pow, ← pow_add]
    ring_nf
  rw [hprod]
  rw [← Nat.cast_mul, zpow_neg, zpow_natCast]
  have hP := absApow_prod_pos G blk a
  have hQ : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (N * ∑ j, (G.cd.ψ (blk j)).r) := by positivity
  field_simp


/-! ### Part (1): the multilinear estimate (`opus-zpl-s5m`)

`P_{c(m+e)} ≤ P_{cm} + w(ce) H` and the expansion of `∏_j (P_{cm_j} + w(ce_j) H)` are replaced by
their elementary consequence for field degrees, `GenDegMultilin.genDeg_add_le_real`:
`Δ(f + g) ≤ Δ(f) + deg X̄ (∏ (A_j + B_j) - ∏ A_j)` when `deg f_j ≤ A_j`, `deg g_j ≤ B_j`. -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem endDiffs_add' {ψ : DrinfeldData Fq Kb} {x y : Kb} (hx : x ∈ endDiffs ψ)
    (hy : y ∈ endDiffs ψ) : x + y ∈ endDiffs ψ := by
  obtain ⟨b, hb, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨_, isMorphG_add hb hc, by simp⟩

/-- A common clearing of two tuples of rows. -/
theorem exists_common_clearing (G : ProdModule Fq Kb) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) {ι : Type} (blk : ι → Fin G.cd.ℓ)
    (m e : ∀ j, BIdx G β (blk j) → G.E (blk j)) :
    ∃ c : ι → Polynomial Fq, ∀ j, c j ≠ 0 ∧
      (∀ i, polyToK (c j) * (m j i : Kb) ∈ endDiffs (G.cd.ψ (blk j))) ∧
      (∀ i, polyToK (c j) * (e j i : Kb) ∈ endDiffs (G.cd.ψ (blk j))) := by
  classical
  have h : ∀ j, ∃ c : Polynomial Fq, c ≠ 0 ∧
      (∀ i, polyToK c * (m j i : Kb) ∈ endDiffs (G.cd.ψ (blk j))) ∧
      (∀ i, polyToK c * (e j i : Kb) ∈ endDiffs (G.cd.ψ (blk j))) := by
    intro j
    haveI : FiniteDimensional (RatFunc Fq) (G.E (blk j)) :=
      endField_finiteDimensional_rel _ (G.cd.ψ_s _)
    letI := polyAlg (G.E (blk j))
    haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E (blk j)) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨c, hc0, hc⟩ := exists_integral_multiples (Polynomial Fq) (RatFunc Fq)
      (Finset.univ.image (m j) ∪ Finset.univ.image (e j))
    have hmem : ∀ x ∈ Finset.univ.image (m j) ∪ Finset.univ.image (e j),
        polyToK c * (x : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
      intro x hx
      have hint := (isIntegral_iff_elem _
        (algebraMap (Polynomial Fq) (G.E (blk j)) c * x)).mp (by
          rw [← Algebra.smul_def]; exact hc _ hx)
      exact hmax (blk j) _ (algebraMap (Polynomial Fq) (G.E (blk j)) c * x).2 hint
    exact ⟨c, hc0, fun i => hmem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i))), fun i => hmem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))⟩
  choose c hc using h
  exact ⟨c, hc⟩

/-- `|p x| = q^{deg p} |x|` for `p ∈ A ∖ 0`. -/
theorem absE_polyToK_mul (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) {p : Polynomial Fq}
    (hp : p ≠ 0) (x : G.E lam) :
    absE (G.E lam) (polyToK p * (x : Kb)) =
      (Fintype.card Fq : ℝ) ^ p.natDegree * absEAbv G lam x := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hK : algebraMap (Polynomial Fq) (RatFunc Fq) p ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hp
  change absEAbv G lam (algebraMap (RatFunc Fq) (G.E lam)
    (algebraMap (Polynomial Fq) (RatFunc Fq) p) * x) = _
  rw [map_mul]
  congr 1
  change absE (G.E lam) (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) p)) = _
  rw [absE_algebraMap _ _ hK, RatFunc.intDegree_polynomial, zpow_natCast]

/-- `deg f_b ≤ M` if `|b_i|^{r_λ} ≤ M` for all `i` (`q^{deg_τ ψ_x} ≤ |x|^r`). -/
theorem totalDegree_rowPolyB_le_of_abs (G : ProdModule Fq Kb) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    {lam : Fin G.cd.ℓ} (b : BIdx G β lam → Kb) (hb : ∀ i, b i ∈ endDiffs (G.cd.ψ lam)) {M : ℝ}
    (hM : 0 ≤ M) (hbM : ∀ i, absE (G.E lam) (b i) ^ (G.cd.ψ lam).r ≤ M) :
    ((rowPolyB G β b).totalDegree : ℝ) ≤ M := by
  classical
  have key : ∀ j : BIdx G β lam, ((∑ᶠ e : ℕ, MvPolynomial.C (endoOf G lam (b j) e) *
      MvPolynomial.X j.1 ^ (Fintype.card Fq ^ e) : MvPolynomial (Fin N) Kb).totalDegree : ℝ) ≤
      M := by
    intro j
    obtain ⟨hmor, h0⟩ := Sec5PolarProof.endoOf_spec G lam (hb j)
    by_cases hbj : b j = 0
    · have hz : ∀ e, endoOf G lam (b j) e = 0 := fun e =>
        morph_eq_zero_of_diff _ hmor (by rw [h0, hbj]) e
      simp only [hz, map_zero, zero_mul, finsum_zero, MvPolynomial.totalDegree_zero,
        Nat.cast_zero]
      exact hM
    · set S := {e : ℕ | endoOf G lam (b j) e ≠ 0} with hS
      have hne : S.Nonempty := ⟨0, by simp [S, h0, hbj]⟩
      obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam (hb j)
      have hbdd : BddAbove S := ⟨A, fun e he => by
        by_contra h
        exact he (hA e (by omega))⟩
      have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
      have htop : ∀ i, sSup S < i → endoOf G lam (b j) i = 0 := fun i hi => by
        by_contra h
        have := le_csSup hbdd (show i ∈ S from h)
        omega
      have h1 := Infra.EndoHeight.card_pow_le_absE_pow (G.cd.ψ lam) hmor htop hmem
      rw [h0] at h1
      refine le_trans (Nat.cast_le.mpr (Sec5PolarProof.totalDegree_addPoly_le j.1 _)) ?_
      push_cast
      exact h1.trans (hbM j)
  have key' : ∀ j : BIdx G β lam, (∑ᶠ e : ℕ, MvPolynomial.C (endoOf G lam (b j) e) *
      MvPolynomial.X j.1 ^ (Fintype.card Fq ^ e) : MvPolynomial (Fin N) Kb).totalDegree ≤
      ⌊M⌋₊ := fun j => Nat.le_floor (key j)
  unfold rowPolyB
  refine le_trans (Nat.cast_le.mpr ((MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun j _ => key' j))) (Nat.floor_le hM)

/-- **One half of part (1)**: `δ_X(𝐦 + 𝐞) ≤ δ_X(𝐦) + deg X̄ ((1 + η^{r_min})^d - 1)`. -/
theorem deltaE_add_le (G : ProdModule Fq Kb) (hmax : HasMaxOrders G)
    {N₀ : ℕ} (β : Fin N₀ → Fin G.cd.ℓ) (X : Set (Fin N₀ → Kb)) (hX : IsIrred X)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m e : ∀ j, BIdx G β (blk j) → G.E (blk j)) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1)
    (hm : ∀ j i, absEAbv G (blk j) (m j i) ≤ 1) (he : ∀ j i, absEAbv G (blk j) (e j i) ≤ η) :
    deltaE G β X blk (m + e) ≤ deltaE G β X blk m +
      ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
        ((1 + η ^ (⨅ lam, (G.cd.ψ lam).r)) ^ vdim X - 1) := by
  classical
  obtain ⟨c, hc⟩ := exists_common_clearing G hmax β blk m e
  have hcm : IsClearing G β blk m c := fun j => ⟨(hc j).1, (hc j).2.1⟩
  have hadd : ∀ j i, polyToK (c j) * (((m + e) j i : G.E (blk j)) : Kb) =
      polyToK (c j) * (m j i : Kb) + polyToK (c j) * (e j i : Kb) := by
    intro j i
    simp only [Pi.add_apply, IntermediateField.coe_add]
    ring
  have hcme : IsClearing G β blk (m + e) c := fun j => ⟨(hc j).1, fun i => by
    rw [hadd]; exact endDiffs_add' ((hc j).2.1 i) ((hc j).2.2 i)⟩
  rw [deltaE_eq_of_clearing G β X hX hι blk _ c hcme,
    deltaE_eq_of_clearing G β X hX hι blk _ c hcm]
  set P := ∏ j, absApow G (blk j) (c j) with hPdef
  have hP := absApow_prod_pos G blk c
  set F : ι → MvPolynomial (Fin N₀) Kb :=
    fun j => rowPolyB G β (fun i => polyToK (c j) * (m j i : Kb)) with hFdef
  set Gp : ι → MvPolynomial (Fin N₀) Kb :=
    fun j => rowPolyB G β (fun i => polyToK (c j) * (e j i : Kb)) with hGdef
  have hsum : normDeg G β X blk (fun j i => polyToK (c j) * (((m + e) j i : G.E (blk j)) : Kb)) =
      genDeg X (F + Gp) := by
    unfold normDeg
    congr 1
    funext j
    simp only [Pi.add_apply, hFdef, hGdef]
    rw [← Sec5PolarProof.rowPolyB_add G β _ _ (fun i => (hc j).2.1 i) (fun i => (hc j).2.2 i)]
    congr 1
    funext i
    simp only [Pi.add_apply]
    push_cast
    ring
  have hF : normDeg G β X blk (fun j i => polyToK (c j) * (m j i : Kb)) = genDeg X F := rfl
  rw [hsum, hF]
  set rmin : ℕ := ⨅ lam, (G.cd.ψ lam).r with hrmin
  set ε : ℝ := η ^ rmin with hε
  have hε0 : 0 ≤ ε := pow_nonneg hη0 _
  set q : ℝ := (Fintype.card Fq : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have habs : ∀ j, absApow G (blk j) (c j) = (q ^ (c j).natDegree) ^ (G.cd.ψ (blk j)).r := by
    intro j; unfold absApow; rw [← pow_mul, mul_comm]
  have hA : ∀ j, ((F j).totalDegree : ℝ) ≤ absApow G (blk j) (c j) := by
    intro j
    refine totalDegree_rowPolyB_le_of_abs G β _ (fun i => (hc j).2.1 i)
      (absApow_prod_pos G (fun _ : Unit => blk j) (fun _ => c j) |>.le |>.trans_eq
        (by simp)) fun i => ?_
    rw [absE_polyToK_mul G (blk j) (hc j).1, habs]
    refine pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0 _) ((absEAbv G _).nonneg _)) ?_ _
    calc q ^ (c j).natDegree * absEAbv G (blk j) (m j i) ≤ q ^ (c j).natDegree * 1 :=
          mul_le_mul_of_nonneg_left (hm j i) (pow_nonneg hq0 _)
      _ = _ := mul_one _
  have hB : ∀ j, ((Gp j).totalDegree : ℝ) ≤ absApow G (blk j) (c j) * ε := by
    intro j
    have hr : rmin ≤ (G.cd.ψ (blk j)).r := ciInf_le (OrderBot.bddBelow _) _
    refine totalDegree_rowPolyB_le_of_abs G β _ (fun i => (hc j).2.2 i)
      (mul_nonneg (absApow_prod_pos G (fun _ : Unit => blk j) (fun _ => c j) |>.le |>.trans_eq
        (by simp)) hε0) fun i => ?_
    rw [absE_polyToK_mul G (blk j) (hc j).1, habs, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (pow_nonneg hq0 _) _)
    calc absEAbv G (blk j) (e j i) ^ (G.cd.ψ (blk j)).r ≤ η ^ (G.cd.ψ (blk j)).r :=
          pow_le_pow_left₀ ((absEAbv G _).nonneg _) (he j i) _
      _ ≤ ε := pow_le_pow_of_le_one hη0 hη hr
  have hbound := GenDegMultilin.genDeg_add_le_real X hX hι F Gp
    (fun j => absApow G (blk j) (c j)) (fun j => absApow G (blk j) (c j) * ε) hA hB
  have hprod : ∏ j, (absApow G (blk j) (c j) + absApow G (blk j) (c j) * ε) =
      P * (1 + ε) ^ vdim X := by
    rw [← hι, ← Finset.card_univ, ← Finset.prod_const, hPdef, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hprod] at hbound
  set D : ℝ := ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ)
  calc (genDeg X (F + Gp) : ℝ) / P ≤ (genDeg X F + D * (P * (1 + ε) ^ vdim X - P)) / P :=
        div_le_div_of_nonneg_right hbound hP.le
    _ = (genDeg X F : ℝ) / P + D * ((1 + ε) ^ vdim X - 1) := by
        have hP' : P ≠ 0 := hP.ne'
        rw [add_div, show D * (P * (1 + ε) ^ vdim X - P) = P * (D * ((1 + ε) ^ vdim X - 1)) by
          ring, mul_div_cancel_left₀ _ hP']

/-- **Part (1) of `prop:continuity`** for general block data. -/
theorem continuity_ineq_gen (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {N₀ : ℕ} (β : Fin N₀ → Fin G.cd.ℓ) (X : Set (Fin N₀ → Kb)) (hX : IsIrred X)
    (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m e : ∀ j, BIdx G β (blk j) → G.E (blk j)) (η : ℝ) (hη : η ≤ 1)
    (hm : ∀ j, (⨆ i, absEAbv G (blk j) (m j i)) ≤ 1)
    (he : ∀ j, (⨆ i, absEAbv G (blk j) (e j i)) ≤ η) :
    |deltaE G β X blk (m + e) - deltaE G β X blk m| ≤
      ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
        ((1 + η ^ (⨅ lam, (G.cd.ψ lam).r)) ^ vdim X - 1) := by
  have hm' : ∀ j i, absEAbv G (blk j) (m j i) ≤ 1 := fun j i =>
    (le_ciSup (Set.finite_range _).bddAbove i).trans (hm j)
  have he' : ∀ j i, absEAbv G (blk j) (e j i) ≤ η := fun j i =>
    (le_ciSup (Set.finite_range _).bddAbove i).trans (he j)
  have hne : Nonempty ι := by
    rw [← Fintype.card_pos_iff, hι]; omega
  obtain ⟨j0⟩ := hne
  have hη0 : 0 ≤ η := (Real.iSup_nonneg fun i => (absEAbv G (blk j0)).nonneg (e j0 i)).trans (he j0)
  have h1 := deltaE_add_le G hmax β X hX hι blk m e η hη0 hη hm' he'
  have hme : ∀ j i, absEAbv G (blk j) ((m + e) j i) ≤ 1 := fun j i =>
    (absEAbv_add_le G (blk j) _ _).trans (max_le (hm' j i) ((he' j i).trans hη))
  have h2 := deltaE_add_le G hmax β X hX hι blk (m + e) (-e) η hη0 hη hme
    (fun j i => by rw [Pi.neg_apply, Pi.neg_apply, AbsoluteValue.map_neg]; exact he' j i)
  rw [add_neg_cancel_right] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- `deltaE` is locally uniformly continuous (from part (1) and homogeneity). -/
theorem locUnif_deltaE_gen (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {N₀ : ℕ} (β : Fin N₀ → Fin G.cd.ℓ) (X : Set (Fin N₀ → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) :
    LocUnifB G β blk (deltaE G β X blk) := by
  classical
  intro M ε hε
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 < q := by
    have : (1 : ℕ) < Fintype.card Fq := Fintype.one_lt_card
    rw [hqdef]; exact_mod_cast this
  have hq0 : 0 < q := zero_lt_one.trans hq1
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M hq1
  set S : ℕ := ∑ j, (G.cd.ψ (blk j)).r with hS
  set D : ℝ := ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) with hD
  set rmin : ℕ := ⨅ lam, (G.cd.ψ lam).r with hrmin
  set d : ℕ := vdim X with hd'
  have hne : Nonempty ι := by
    rw [← Fintype.card_pos_iff, hι]; omega
  obtain ⟨j0⟩ := hne
  have hrmin1 : 1 ≤ rmin := by
    have : Nonempty (Fin G.cd.ℓ) := ⟨blk j0⟩
    exact le_ciInf fun lam => (G.cd.ψ lam).r_pos
  let g : ℝ → ℝ := fun η => q ^ (N * S) * (D * ((1 + η ^ rmin) ^ d - 1))
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = 0 := by simp [g, zero_pow (by omega : rmin ≠ 0)]
  obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.continuous_iff.mp hg 0 ε hε
  set η := min 1 (δ0 / 2) with hηdef
  have hη0 : 0 < η := lt_min one_pos (half_pos hδ0)
  refine ⟨η, hη0, fun x y hx hxy => ?_⟩
  have habs : ∀ lam (z : G.E lam), absEAbv G lam (tInvEB G lam N * z) =
      q ^ (-(N : ℤ)) * absEAbv G lam z := by
    intro lam z; rw [map_mul, absEAbv_tInvEB]
  have hcoe : ∀ (z : RowsEB G β blk) j i,
      absEAbv G (blk j) (z j i) ≤ ‖coeRows G β blk z‖ := by
    intro z j i
    have h1 := norm_le_pi_norm (coeRows G β blk z j) i
    have h2 := norm_le_pi_norm (coeRows G β blk z) j
    have h3 : ‖coeRows G β blk z j i‖ = absEAbv G (blk j) (z j i) := norm_coeE G _
    linarith
  have hqN : q ^ (-(N : ℤ)) * q ^ N = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq0 N).ne']
  have hqNpos : 0 < q ^ (-(N : ℤ)) := zpow_pos hq0 _
  set x' : RowsEB G β blk := fun j i => tInvEB G (blk j) N * x j i
  set e' : RowsEB G β blk := fun j i => tInvEB G (blk j) N * (y j i - x j i)
  have hm' : ∀ j, (⨆ i, absEAbv G (blk j) (x' j i)) ≤ 1 := by
    intro j
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [habs]
    have := hcoe x j i
    have hM : ‖coeRows G β blk x‖ ≤ q ^ N := hx.trans hN.le
    calc q ^ (-(N : ℤ)) * absEAbv G (blk j) (x j i) ≤ q ^ (-(N : ℤ)) * q ^ N :=
          mul_le_mul_of_nonneg_left (this.trans hM) hqNpos.le
      _ = 1 := hqN
  have he' : ∀ j, (⨆ i, absEAbv G (blk j) (e' j i)) ≤ η := by
    intro j
    refine Real.iSup_le (fun i => ?_) hη0.le
    rw [habs]
    have h1 : absEAbv G (blk j) (y j i - x j i) ≤
        ‖coeRows G β blk x - coeRows G β blk y‖ := by
      have := hcoe (y - x) j i
      have hc : coeRows G β blk (y - x) =
          -(coeRows G β blk x - coeRows G β blk y) := by
        funext j' i'
        simp only [coeRows, Pi.sub_apply, Pi.neg_apply, neg_sub]
        exact (AbsoluteValue.Completion.coe_sub (WithAbs.toAbs _ _) (WithAbs.toAbs _ _))
      rw [hc, norm_neg] at this
      exact this
    have hq1' : q ^ (-(N : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ hq1.le (by omega)
    calc q ^ (-(N : ℤ)) * absEAbv G (blk j) (y j i - x j i)
        ≤ 1 * absEAbv G (blk j) (y j i - x j i) :=
          mul_le_mul_of_nonneg_right hq1' ((absEAbv G (blk j)).nonneg _)
      _ ≤ η := by rw [one_mul]; exact h1.trans hxy
  have key := continuity_ineq_gen G hG hmax β X hX hd hι blk x' e' η (min_le_left _ _) hm' he'
  have hsum : x' + e' = fun j i => tInvEB G (blk j) N * y j i := by
    funext j i
    simp only [x', e', Pi.add_apply, mul_sub]
    ring
  rw [hsum, deltaE_smul_T_gen G hmax β X hX hι blk N y,
    deltaE_smul_T_gen G hmax β X hX hι blk N x] at key
  set A : ℝ := q ^ (-((N : ℤ) * (S : ℤ))) with hA
  have hApos : 0 < A := zpow_pos hq0 _
  have hAinv : A * q ^ (N * S) = 1 := by
    rw [hA, zpow_neg, ← Nat.cast_mul, zpow_natCast, inv_mul_cancel₀ (pow_pos hq0 _).ne']
  have hS' : (∑ j, ((G.cd.ψ (blk j)).r : ℤ)) = (S : ℤ) := by rw [hS]; push_cast; rfl
  have key' : A * |deltaE G β X blk x - deltaE G β X blk y| ≤
      D * ((1 + η ^ rmin) ^ d - 1) := by
    have : A * deltaE G β X blk y - A * deltaE G β X blk x =
        -(A * (deltaE G β X blk x - deltaE G β X blk y)) := by ring
    rw [← abs_of_pos hApos, ← abs_mul]
    rw [this, abs_neg] at key
    exact key
  have hgη : g η < ε := by
    have := hδ0' η (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ0))
    rw [hg0, Real.dist_eq, sub_zero, abs_lt] at this
    exact this.2
  have : |deltaE G β X blk x - deltaE G β X blk y| ≤ g η := by
    have h := mul_le_mul_of_nonneg_left key' (pow_pos hq0 (N * S)).le
    rw [← mul_assoc, mul_comm (q ^ (N * S)) A, hAinv, one_mul] at h
    exact h
  exact this.trans hgη.le

end Delta

/-- **`prop:continuity`** for general block data `(N, β)`. -/
theorem continuity_gen {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) {N₀ : ℕ}
    (β : Fin N₀ → Fin G.cd.ℓ) (X : Set (Fin N₀ → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) :
    (∀ (m e : ∀ j, BIdx G β (blk j) → G.E (blk j)) (η : ℝ), η ≤ 1 →
      (∀ j, (⨆ i, absEAbv G (blk j) (m j i)) ≤ 1) →
      (∀ j, (⨆ i, absEAbv G (blk j) (e j i)) ≤ η) →
      |deltaE G β X blk (m + e) - deltaE G β X blk m| ≤
        ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
          ((1 + η ^ (⨅ lam, (G.cd.ψ lam).r)) ^ vdim X - 1)) ∧
    Continuous (deltaExt G β X blk) ∧
    (∀ m, deltaExt G β X blk (coeRows G β blk m) = deltaE G β X blk m) ∧
    ∀ f : (∀ j, BIdx G β (blk j) → Einf G (blk j)) → ℝ, Continuous f →
      (∀ m, f (coeRows G β blk m) = deltaE G β X blk m) →
        f = deltaExt G β X blk := by
  obtain ⟨h2, h3, h4⟩ := ext_of_locUnifB G β blk (deltaE G β X blk)
    (locUnif_deltaE_gen G hG hmax β X hX hd hι blk)
  exact ⟨fun m e η hη hm he => continuity_ineq_gen G hG hmax β X hX hd hι blk m e η hη hm he,
    h2, h3, h4⟩

end

end ZilberPinkLowDim.Sec5
