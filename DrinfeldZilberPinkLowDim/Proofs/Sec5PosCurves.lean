module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosN1
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Dirichlet
public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.Infra.GenDegSubadd
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BHPos
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:poscurves` (task ZL-19, `opus-zpl-s5d`)

Statement: `ZilberPinkLowDim.Sec5Draft.poscurves` (`StatementSec5Draft.lean`, under audit
AUDIT2). Discharged by `poscurves_of_deps`.

Manuscript proof (preprint v1, `0363a53`), split into three helpers and a proved assembly.
`N_{C,λ} ⊗ E_λ` is `constSub Cv λ` (the `E_λ`-span of the rows `b` over `R_λ = B_λ` with `f_b|_C`
constant), and `dist(b, N_{C,λ} ⊗ E_{λ,∞})` is `distInf` (infimum over the dense subset
`N_{C,λ} ⊗ E_λ`).

* `rank_lt_of_not_altI` (proved): a curve failing `(i)_s` has `∑_λ rk N_{C,λ} < s`. Otherwise the
  relations `c` with `c β ∈ N_{C,λ} ⊗ E_λ` (relation systems act on `ν = β x`) define `H_R` of
  dimension `n - ∑_λ rk N_{C,λ} ≤ n - s` (`RelSys.dim_add_card`), and `C - p ⊆ (ker f_N)^0 = H_R`
  for the pivot rows `N` of `R` (`exists_pivot_package`): `f_{D N_k}` is a combination of rows
  constant on `C`, so `f_{N_k}` takes finitely many values on the irreducible `C - p`.
* `deltaExt_row_ge` (proved, `opus-zpl-s5k`; depends on `prop:continuity`, whose helpers
  `continuity_ineq`, `deltaE_smul_T` are still sorried in `Sec5Continuity`): `δ_C(b) ≥ c_λ
  dist(b, N_{C,λ} ⊗ E_{λ,∞})^{r_λ}` for single rows `b` of block `λ`. Instead of pole orders at the
  points at infinity we use subadditivity of the degree on a curve (`GenDegSubadd.genDeg_add_le`,
  Gauss's lemma for plane curves), `A`-homogeneity (`lem:polar`), boundedness on the unit ball and
  integrality (`GenDegSubadd.const_of_genDeg_eq_zero`), and a pigeonhole argument as in
  `lem:dirichlet` (`core_bound`). The constant depends only on `q, r_λ, deg C̄, λ`.
* `exists_far_row` (proved): if `s_λ > rk N_{C,λ}` and `Ψ_λ ∈ Reg_{s_λ}(λ)`, some row of `Ψ_λ`
  has distance `≥ 1` from `N_{C,λ} ⊗ E_{λ,∞}` (ultrametric perturbation of a unit minor;
  `E_{λ,∞}` is ultrametric, `isUltrametricDist_einf`).
* Assembly (`poscurves_of_deps`, proved): for `d = 1`, `δ^{(S)}_C(Ψ)` is at least `δ_C` of that row.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

namespace Sec5PosCurves

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-- `N_{C,λ} ⊗ E_λ`: the `E_λ`-span of the rows `b ∈ B_λ^{n_λ}` (given by differentials) with
`f_b|_C` constant. -/
def constSub (Cv : Set (Fin G.n → Kb)) (lam : Fin G.cd.ℓ) :
    Submodule (G.E lam) (G.Idx lam → G.E lam) :=
  Submodule.span (G.E lam) {c | (∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) ∧
    ∃ z : Kb, ∀ y ∈ Cv, rowEvalB G G.cd.cls (fun i => (c i : Kb)) y = z}

/-- `dist(b, V ⊗ E_{λ,∞})` for an `E_λ`-subspace `V`, as the infimum of `|b - v|` over `v ∈ V`
(dense in `V ⊗ E_{λ,∞}`). -/
def distInf {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam))
    (b : G.Idx lam → Einf G lam) : ℝ :=
  sInf {t | ∃ c ∈ V, t = rowNorm G (fun i => b i - coeE G (c i))}

/-! ### `codim J_C ≤ ∑_λ rk N_{C,λ}` -/

/-- The row of endomorphisms of `ψ_λ` with differentials `c`. -/
def endoRow (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb) : G.Idx lam → ℕ → Kb :=
  fun j => endoOf G lam (c j)

theorem isRow_endoRow {lam : Fin G.cd.ℓ} {c : G.Idx lam → Kb}
    (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) :
    IsRow G lam (endoRow G lam c) ∧ ∀ j, endoRow G lam c j 0 = c j := by
  have h : ∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (endoOf G lam (c j)) ∧
      endoOf G lam (c j) 0 = c j := fun j => Classical.epsilon_spec (hc j)
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem rowEvalB_eq_rowMap {lam : Fin G.cd.ℓ} {c : G.Idx lam → Kb}
    (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls c y = rowMap G (endoRow G lam c) y := by
  rw [← QuotientProof.aeval_rowPoly G (isRow_endoRow G hc).1 y]
  rfl

/-- A row whose differential vector lies in `N_{C,λ} ⊗ E_λ` vanishes on `C - p` for `p ∈ C`
(`f_{D b}` is a combination of rows constant on `C`, so `f_b` takes finitely many values on the
irreducible `C - p`, hence is `f_b(0) = 0` there). -/
theorem rowMap_eq_zero_of_constSub (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv)
    {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    {d : G.Idx lam → G.E lam} (hdS : d ∈ constSub G Cv lam) (hbd : ∀ j, b j 0 = (d j : Kb))
    {p : Fin G.n → Kb} (hp : p ∈ Cv) :
    ∀ y ∈ transl (-p) Cv, rowMap G b y = 0 := by
  classical
  obtain ⟨k, e, v, hsum⟩ := Submodule.mem_span_set'.mp hdS
  have hv : ∀ i, (∀ j, (((v i : G.Idx lam → G.E lam) j : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam)) ∧
      ∃ z : Kb, ∀ y ∈ Cv,
        rowEvalB G G.cd.cls (fun j => (((v i : G.Idx lam → G.E lam) j : G.E lam) : Kb)) y = z :=
    fun i => (v i).2
  choose hvE z hz using hv
  let w : Fin k → G.Idx lam → ℕ → Kb := fun i =>
    endoRow G lam (fun j => (((v i : G.Idx lam → G.E lam) j : G.E lam) : Kb))
  have hw : ∀ i, IsRow G lam (w i) := fun i => (isRow_endoRow G (hvE i)).1
  have hw0 : ∀ i j, w i j 0 = (((v i : G.Idx lam → G.E lam) j : G.E lam) : Kb) :=
    fun i => (isRow_endoRow G (hvE i)).2
  obtain ⟨D, hD, hD0, hDe⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) e
  obtain ⟨dD, hdD, hdD0⟩ := hD
  choose a ha ha0 using hDe
  have hdj : ∀ j, (d j : Kb) = ∑ i, (e i : Kb) * (((v i : G.Idx lam → G.E lam) j : G.E lam) : Kb) := by
    intro j
    have := congrFun hsum j
    rw [← this]
    simp [Finset.sum_apply, IntermediateField.coe_sum, IntermediateField.coe_mul]
  have hendo : ∀ j, addCompG (Fintype.card Fq) dD (b j) =
      ∑ i, addCompG (Fintype.card Fq) (a i) (w i j) := by
    intro j
    refine PointClosureProof.endo_eq_of_diff (isMorphG_comp_any (hb j) hdD)
      (PointClosureProof.isMorphG_finset_sum (G.cd.ψ_s lam) _ _
        fun i => isMorphG_comp_any (hw i j) (ha i)) ?_
    rw [addCompG_zero_apply, Finset.sum_apply]
    simp_rw [addCompG_zero_apply, ha0, hdD0, hw0, hbd, hdj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hwz : ∀ i, ∀ y ∈ transl (-p) Cv, rowMap G (w i) y = 0 := by
    rintro i _ ⟨x, hx, rfl⟩
    rw [QuotientProof.rowMap_add G (hw i), QuotientProof.rowMap_neg G (hw i),
      ← rowEvalB_eq_rowMap G (hvE i), ← rowEvalB_eq_rowMap G (hvE i), hz i x hx, hz i p hp,
      neg_add_cancel]
  have hzero : ∀ y ∈ transl (-p) Cv, evalAdd (Fintype.card Fq) dD (rowMap G b y) = 0 := by
    intro y hy
    rw [← PointClosureProof.rowMap_comp G hdD hb, show (fun j => addCompG (Fintype.card Fq) dD (b j)) =
      fun j => ∑ i, addCompG (Fintype.card Fq) (a i) (w i j) from funext hendo]
    unfold rowMap
    simp_rw [PointClosureProof.evalAdd_finset_sum (G.cd.ψ_s lam) _ _
      (fun i => isMorphG_comp_any (hw i _) (ha i))]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := PointClosureProof.rowMap_comp G (ha i) (hw i) y
    unfold rowMap at h
    rw [h]
    have hy' := hwz i y hy
    unfold rowMap at hy'
    rw [hy', QuotientProof.evalAdd_zero_right]
  have hY : IsIrred (transl (-p) Cv) := Periodic.isIrred_transl hC (-p)
  have hfin := QuotientProof.finite_evalAdd_eq_zero (Fq := Fq) (C := Kb) hdD.2.2.1.choose_spec
    (by rw [hdD0]; exact hD0)
  obtain ⟨z0, -, hYz⟩ := QuotientProof.subset_of_subset_biUnion_irred hY _ hfin
    (fun z => {u : Fin G.n → Kb | rowMap G b u = z})
    (fun z _ => PointClosureProof.isZarClosed_rowMap_eq G hb z)
    (fun y hy => Set.mem_iUnion₂.2 ⟨_, hzero y hy, rfl⟩)
  have h0 : (0 : Fin G.n → Kb) ∈ transl (-p) Cv := ⟨p, hp, neg_add_cancel p⟩
  have hz0 : z0 = 0 := by
    have := hYz h0
    simp only [Set.mem_ofPred_eq] at this
    rw [← this, PointClosureProof.rowMap_zero']
  intro y hy
  have := hYz hy
  simp only [Set.mem_ofPred_eq] at this
  rw [this, hz0]

/-- `β` on the coordinates of block `λ` as an element of `E_λ` (normalized `G`). -/
def betaE (hG : IsNormalized G) {lam : Fin G.cd.ℓ} (j : G.Idx lam) : G.E lam :=
  ⟨G.β j.1, PointClosureProof.beta_mem_E hG j⟩

theorem betaE_ne_zero (hG : IsNormalized G) {lam : Fin G.cd.ℓ} (j : G.Idx lam) :
    betaE G hG j ≠ 0 := fun h => G.β_ne_zero j.1 (congrArg Subtype.val h)

/-- Multiplication by `β` on rows of block `λ`. -/
def betaEquiv (hG : IsNormalized G) (lam : Fin G.cd.ℓ) :
    (G.Idx lam → G.E lam) ≃ₗ[G.E lam] (G.Idx lam → G.E lam) :=
  LinearEquiv.piCongrRight fun j =>
    LinearEquiv.smulOfNeZero (G.E lam) (G.E lam) (betaE G hG j) (betaE_ne_zero G hG j)

/-- **`codim J_C = ∑_λ rk N_{C,λ}`, consequence.** A curve failing `(i)_s` has
`∑_λ rk N_{C,λ} < s`: otherwise the relations `c` with `c β ∈ N_{C,λ} ⊗ E_λ` define a special
subgroup `H` of dimension `≤ n - s` with `C ⊆ p + H`. -/
theorem rank_lt_of_not_altI (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (s : ℕ) (hA : ¬ AltI G Cv s) :
    ∑ lam, Module.finrank (G.E lam) (constSub G Cv lam) < s := by
  classical
  by_contra hlt
  push Not at hlt
  let R : G.RelSys := ⟨fun lam => (constSub G Cv lam).comap (betaEquiv G hG lam).toLinearMap⟩
  have hcard : R.card = ∑ lam, Module.finrank (G.E lam) (constSub G Cv lam) := by
    refine Finset.sum_congr rfl fun lam _ => ?_
    show Module.finrank (G.E lam) ((constSub G Cv lam).comap (betaEquiv G hG lam).toLinearMap) = _
    rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have hdim := R.dim_add_card
  obtain ⟨s', Nr, pc, hpc, hrow, hrel, -, -, -, -, -, hid⟩ :=
    QuotientProof.exists_pivot_package G (C := Kb) hG R
  have hsub : ∀ p ∈ Cv, Cv ⊆ transl p (R.specialSet Kb) := by
    intro p hp x hx
    have hY : IsIrred (transl (-p) Cv) := Periodic.isIrred_transl hC (-p)
    have hmem : -p + x ∈ idComp (kerRows G Kb Nr) := by
      refine Set.mem_sUnion.2 ⟨transl (-p) Cv, ⟨hY, ⟨p, hp, neg_add_cancel p⟩, ?_⟩, ⟨x, hx, rfl⟩⟩
      intro y hy lam k
      obtain ⟨c, hc, hcN⟩ := hrel lam k
      refine rowMap_eq_zero_of_constSub G Cv hC (hrow lam k) (d := betaEquiv G hG lam c) hc
        (fun j => ?_) hp y hy
      rw [hcN j]
      simp [betaEquiv, betaE, mul_comm]
    rw [hid] at hmem
    exact ⟨-p + x, hmem, by simp⟩
  refine hA ⟨R, fun p hp => ⟨Cv, hC, hp, fun x hx => ⟨hx, hsub p hp hx⟩, by rw [hd], ?_⟩⟩
  rw [hd]
  have : s + R.dim + 1 ≤ 1 + G.n := by omega
  exact_mod_cast this

/-! ### `δ_C(b) ≥ c_λ dist(b, N_{C,λ})^{r_λ}`: the pigeonhole core (`opus-zpl-s5k`)

The manuscript argues with pole orders at the points at infinity of the smooth model of `C`. We use
instead the four properties of `F = δ_C` on single rows of block `λ` that the manuscript's
argument needs: `F ≥ 0`, subadditivity (`GenDegSubadd.genDeg_add_le`), `A`-homogeneity
(`lem:polar`), boundedness on the unit ball (`prop:continuity`), and integrality (`F(γ) < 1` for
`γ ∈ B_λ^{n_λ}` forces `f_γ|_C` constant, `GenDegSubadd.const_of_genDeg_eq_zero`). A pigeonhole
argument as in `lem:dirichlet` (with `T^j u = γ_j + r_j`, `lem:approx`) gives `F ≥ c₀` on
`dist ≥ 1`, and scaling by powers of `T` gives the power law. The constant depends only on
`q, r_λ, D` and `λ`. -/

/-- `a ∈ A` as an element of `E_λ`. -/
def polyE (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)

theorem norm_coeE_polyE (lam : Fin G.cd.ℓ) (a : Polynomial Fq) (ha : a ≠ 0) :
    ‖coeE G (polyE G lam a)‖ = (Fintype.card Fq : ℝ) ^ a.natDegree := by
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hK : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha
  rw [norm_coeE]
  change absE (G.E lam) (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) a)) = _
  rw [absE_algebraMap _ _ hK, RatFunc.intDegree_polynomial, zpow_natCast]

theorem rowNorm_eq_norm {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) : rowNorm G b = ‖b‖ := by
  unfold rowNorm
  rcases isEmpty_or_nonempty (G.Idx lam) with h | h
  · rw [Real.iSup_of_isEmpty, Subsingleton.elim b 0, norm_zero]
  · apply le_antisymm
    · exact ciSup_le fun j => norm_le_pi_norm b j
    · exact (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun j => norm_nonneg _)).2 fun j =>
        le_ciSup (f := fun j => ‖b j‖) (Set.finite_range _).bddAbove j

theorem distInf_set_bdd {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam))
    (b : G.Idx lam → Einf G lam) :
    BddBelow {t | ∃ c ∈ V, t = rowNorm G (fun i => b i - coeE G (c i))} :=
  ⟨0, by rintro t ⟨c, -, rfl⟩; rw [rowNorm_eq_norm]; exact norm_nonneg _⟩

theorem distInf_le {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam))
    (b : G.Idx lam → Einf G lam) {c : G.Idx lam → G.E lam} (hc : c ∈ V) :
    distInf G V b ≤ rowNorm G (fun i => b i - coeE G (c i)) :=
  csInf_le (distInf_set_bdd G V b) ⟨c, hc, rfl⟩

theorem distInf_nonneg {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam))
    (b : G.Idx lam → Einf G lam) : 0 ≤ distInf G V b :=
  Real.sInf_nonneg (by rintro t ⟨c, -, rfl⟩; rw [rowNorm_eq_norm]; exact norm_nonneg _)

theorem le_distInf_smul {lam : Fin G.cd.ℓ} (V : Submodule (G.E lam) (G.Idx lam → G.E lam))
    (b : G.Idx lam → Einf G lam) {s : G.E lam} (hs : s ≠ 0) :
    ‖coeE G s‖ * distInf G V b ≤ distInf G V (coeE G s • b) := by
  refine le_csInf ⟨_, 0, V.zero_mem, rfl⟩ ?_
  rintro t ⟨c, hc, rfl⟩
  have hmem : s⁻¹ • c ∈ V := V.smul_mem _ hc
  have h1 := distInf_le G V b hmem
  have heq : (fun i => (coeE G s • b) i - coeE G (c i)) =
      coeE G s • (fun i => b i - coeE G ((s⁻¹ • c) i)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    change coeEHom G lam s * b i - coeEHom G lam (c i) =
      coeEHom G lam s * (b i - coeEHom G lam (s⁻¹ * c i))
    rw [mul_sub, ← map_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [heq, rowNorm_eq_norm, norm_smul, ← rowNorm_eq_norm]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **The pigeonhole core** (`opus-zpl-s5k`). -/
theorem core_bound (Cv : Set (Fin G.n → Kb)) (lam : Fin G.cd.ℓ) (D : ℝ) (hD : 0 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : (G.Idx lam → Einf G lam) → ℝ,
      (∀ x, 0 ≤ F x) → (∀ x y, F (x + y) ≤ F x + F y) →
      (∀ a : Polynomial Fq, a ≠ 0 → ∀ x,
        F (coeE G (polyE G lam a) • x) = ‖coeE G (polyE G lam a)‖ ^ (G.cd.ψ lam).r * F x) →
      (∀ x, ‖x‖ < 1 → F x ≤ D) →
      (∀ γ : G.Idx lam → G.E lam, (∀ i, γ i ∈ intE G lam) →
        F (fun i => coeE G (γ i)) < 1 → γ ∈ constSub G Cv lam) →
      ∀ x, c * distInf G (constSub G Cv lam) x ^ (G.cd.ψ lam).r ≤ F x := by
  classical
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have := einf_properSpace G lam
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  set r : ℕ := (G.cd.ψ lam).r with hrdef
  have hq1 : 1 < q := by
    have : (1 : ℕ) < Fintype.card Fq := Fintype.one_lt_card
    rw [hqdef]; exact_mod_cast this
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr : 1 ≤ r := (G.cd.ψ lam).r_pos
  obtain ⟨ρ, hρ, hρapprox⟩ := approx_core G lam
  set D' : ℝ := D * q ^ r with hD'
  have hD'0 : 0 ≤ D' := mul_nonneg hD (pow_nonneg hq0.le _)
  set ε : ℝ := 1 / (2 * (D' + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hεdef, div_lt_one (by positivity)]; linarith
  have hεD : D' * ε ^ r ≤ 1 / 2 := by
    have h1 : ε ^ r ≤ ε := pow_le_of_le_one hε0.le hε1.le (by omega)
    calc D' * ε ^ r ≤ D' * ε := mul_le_mul_of_nonneg_left h1 hD'0
      _ = D' / (2 * (D' + 1)) := by rw [hεdef]; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0 : G.Idx lam → Einf G lam) ρ).totallyBounded (ε / 2) (half_pos hε0)
  set M := ht.toFinset.card with hM
  set c0 : ℝ := 1 / (2 * q ^ (r * M)) with hc0
  have hc00 : 0 < c0 := by positivity
  refine ⟨c0 / q ^ r, by positivity, ?_⟩
  intro F hF0 hFadd hFhom hFD hFγ
  have hX0 : (Polynomial.X : Polynomial Fq) ≠ 0 := Polynomial.X_ne_zero
  have hnX : ‖coeE G (polyE G lam Polynomial.X)‖ = q := by
    rw [norm_coeE_polyE G lam _ hX0, Polynomial.natDegree_X, pow_one]
  -- `F 0 = 0`
  have hF00 : F 0 = 0 := by
    have h := hFhom Polynomial.X hX0 0
    rw [smul_zero, hnX] at h
    have hqr : q ^ r ≠ 1 := (one_lt_pow₀ hq1 (by omega)).ne'
    have : (q ^ r - 1) * F 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hqr)
  -- small rows
  have hsmall : ∀ e, ‖e‖ < 1 → F e ≤ D' * ‖e‖ ^ r := by
    intro e he
    rcases eq_or_ne e 0 with rfl | hne
    · rw [hF00]; positivity
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hne
    have hex : ∃ k : ℕ, 1 ≤ q ^ (k + 1) * ‖e‖ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖e‖) hq1
      refine ⟨k, ?_⟩
      have : q ^ k ≤ q ^ (k + 1) := pow_le_pow_right₀ hq1.le (by omega)
      rw [div_lt_iff₀ hpos] at hk
      nlinarith
    set k := Nat.find hex with hkdef
    have hk1 : 1 ≤ q ^ (k + 1) * ‖e‖ := Nat.find_spec hex
    have hk2 : q ^ k * ‖e‖ < 1 := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos'
      · rw [h0, pow_zero, one_mul]; exact he
      · have := Nat.find_min hex (show k - 1 < k by omega)
        rw [show k - 1 + 1 = k by omega] at this
        push Not at this; exact this
    have hak : (Polynomial.X ^ k : Polynomial Fq) ≠ 0 := pow_ne_zero _ hX0
    have hnk : ‖coeE G (polyE G lam (Polynomial.X ^ k))‖ = q ^ k := by
      rw [norm_coeE_polyE G lam _ hak, Polynomial.natDegree_X_pow]
    have h1 := hFhom _ hak e
    have h2 : F (coeE G (polyE G lam (Polynomial.X ^ k)) • e) ≤ D := by
      apply hFD; rw [norm_smul, hnk]; exact hk2
    rw [h1, hnk] at h2
    have hqk : 0 < (q ^ k) ^ r := by positivity
    have h3 : F e ≤ D / (q ^ k) ^ r := by rw [le_div_iff₀ hqk]; linarith
    have h4 : 1 / q ^ k ≤ q * ‖e‖ := by
      rw [div_le_iff₀ (by positivity)]; rw [pow_succ] at hk1; linarith
    have h5 : D / (q ^ k) ^ r ≤ D' * ‖e‖ ^ r := by
      rw [hD']
      calc D / (q ^ k) ^ r = D * (1 / q ^ k) ^ r := by rw [one_div_pow]; ring
        _ ≤ D * (q * ‖e‖) ^ r := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h4 r) hD
        _ = D * q ^ r * ‖e‖ ^ r := by rw [mul_pow]; ring
    linarith
  -- `F ≥ c₀` on `dist ≥ 1`
  have hA : ∀ u, 1 ≤ distInf G (constSub G Cv lam) u → c0 ≤ F u := by
    intro u hu
    by_contra hlt
    push Not at hlt
    let xs : Fin (M + 1) → G.E lam := fun j => polyE G lam (Polynomial.X ^ (j : ℕ))
    have happ : ∀ j, ∃ γ : G.Idx lam → G.E lam, (∀ i, γ i ∈ intE G lam) ∧
        ‖coeE G (xs j) • u - fun i => coeE G (γ i)‖ ≤ ρ := by
      intro j
      have h := fun i => hρapprox ((coeE G (xs j) • u) i)
      choose γ hγ hγρ using h
      exact ⟨γ, hγ, (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => hγρ i⟩
    choose γs hγint hγR using happ
    set rr : Fin (M + 1) → G.Idx lam → Einf G lam :=
      fun j => coeE G (xs j) • u - fun i => coeE G (γs j i) with hrr
    have hmem : ∀ j, rr j ∈ Metric.closedBall (0 : G.Idx lam → Einf G lam) ρ := by
      intro j; rw [Metric.mem_closedBall, dist_zero_right]; exact hγR j
    have hy : ∀ j, ∃ y : ht.toFinset, rr j ∈ Metric.ball (y : G.Idx lam → Einf G lam) (ε / 2) := by
      intro j
      have := hcov (hmem j)
      simp only [Set.mem_iUnion] at this
      obtain ⟨y, hyt, hy⟩ := this
      exact ⟨⟨y, ht.mem_toFinset.mpr hyt⟩, hy⟩
    choose ys hys using hy
    obtain ⟨i, j, hij, hyij⟩ : ∃ i j, i ≠ j ∧ ys i = ys j := by
      apply Fintype.exists_ne_map_eq_of_card_lt
      simp [hM]
    have hclose : ‖rr i - rr j‖ < ε := by
      have h1 := hys i
      have h2 := hys j
      rw [hyij] at h1
      rw [Metric.mem_ball] at h1 h2
      calc ‖rr i - rr j‖ = dist (rr i) (rr j) := (dist_eq_norm _ _).symm
        _ ≤ dist (rr i) (ys j) + dist (rr j) (ys j) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    set a : Polynomial Fq := Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) with ha
    have ha0 : a ≠ 0 := by
      rw [ha, sub_ne_zero]
      intro h
      have := congrArg Polynomial.natDegree h
      simp only [Polynomial.natDegree_X_pow] at this
      exact hij (Fin.ext this)
    have hadeg : a.natDegree ≤ M := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      simp only [Polynomial.natDegree_X_pow]
      have := i.2; have := j.2
      omega
    have hpa : polyE G lam a = xs i - xs j := by simp [polyE, ha, xs, map_sub]
    set γ : G.Idx lam → G.E lam := γs i - γs j with hγ
    have hγi : ∀ k, γ k ∈ intE G lam := by
      intro k
      have h1 := hγint i k
      have h2 := hγint j k
      simp only [intE, Set.mem_setOf_eq] at h1 h2 ⊢
      simp only [hγ, Pi.sub_apply, AddSubgroupClass.coe_sub]
      exact RingHom.IsIntegralElem.sub _ h1 h2
    have hcoe : ∀ x y : G.E lam, coeE G (x - y) = coeE G x - coeE G y := fun x y =>
      map_sub (coeEHom G lam) x y
    have hγeq : (fun k => coeE G (γ k)) =
        coeE G (polyE G lam a) • u + -(rr i - rr j) := by
      funext k
      simp only [hγ, Pi.sub_apply, hcoe, hpa, hrr, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, sub_mul]
      ring
    have hFγlt : F (fun k => coeE G (γ k)) < 1 := by
      rw [hγeq]
      refine lt_of_le_of_lt (hFadd _ _) ?_
      rw [hFhom a ha0 u, norm_coeE_polyE G lam a ha0]
      have h1 : (q ^ a.natDegree) ^ r * F u < 1 / 2 := by
        have hle : (q ^ a.natDegree) ^ r ≤ q ^ (r * M) := by
          rw [← pow_mul, mul_comm]; exact pow_le_pow_right₀ hq1.le (Nat.mul_le_mul_left r hadeg)
        calc (q ^ a.natDegree) ^ r * F u ≤ q ^ (r * M) * F u :=
              mul_le_mul_of_nonneg_right hle (hF0 u)
          _ < q ^ (r * M) * c0 := mul_lt_mul_of_pos_left hlt (by positivity)
          _ = 1 / 2 := by rw [hc0]; field_simp
      have h2 : F (-(rr i - rr j)) ≤ 1 / 2 := by
        have hn : ‖-(rr i - rr j)‖ < 1 := by rw [norm_neg]; exact hclose.trans hε1
        refine (hsmall _ hn).trans (le_trans ?_ hεD)
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hclose.le r) hD'0
      linarith
    have hγN : γ ∈ constSub G Cv lam := hFγ γ hγi hFγlt
    have hd1 := distInf_le G (constSub G Cv lam) (coeE G (polyE G lam a) • u) hγN
    have hd2 : rowNorm G (fun k => (coeE G (polyE G lam a) • u) k - coeE G (γ k)) =
        ‖rr i - rr j‖ := by
      rw [rowNorm_eq_norm]
      congr 1
      funext k
      have := congrFun hγeq k
      simp only [Pi.add_apply, Pi.neg_apply] at this
      rw [this, Pi.sub_apply]
      abel
    have hpa0 : polyE G lam a ≠ 0 := by
      intro h
      have h1 := norm_coeE_polyE G lam a ha0
      rw [h, show coeE G (0 : G.E lam) = 0 from map_zero (coeEHom G lam), norm_zero] at h1
      exact (pow_pos hq0 _).ne h1
    have hd3 := le_distInf_smul G (constSub G Cv lam) u hpa0
    have hn1 : 1 ≤ ‖coeE G (polyE G lam a)‖ := by
      rw [norm_coeE_polyE G lam a ha0]; exact one_le_pow₀ hq1.le
    have h1 : 1 ≤ ‖coeE G (polyE G lam a)‖ * distInf G (constSub G Cv lam) u :=
      one_le_mul_of_one_le_of_one_le hn1 hu
    linarith
  intro x
  rcases (distInf_nonneg G (constSub G Cv lam) x).eq_or_lt with h | h
  · rw [← h, zero_pow (by omega), mul_zero]; exact hF0 x
  set td := distInf G (constSub G Cv lam) x with htd
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow h hq1
  set s1 := polyE G lam Polynomial.X with hs1def
  have hs1 : s1 ≠ 0 := by
    intro h0
    have h1 := hnX
    rw [h0, show coeE G (0 : G.E lam) = 0 from map_zero (coeEHom G lam), norm_zero] at h1
    exact hq0.ne h1
  have hnat : ∀ m : ℕ, ∀ y, F (coeE G (s1 ^ m) • y) = (q ^ m) ^ r * F y := by
    intro m y
    have hp : s1 ^ m = polyE G lam (Polynomial.X ^ m) := by simp [hs1def, polyE, map_pow]
    rw [hp, hFhom _ (pow_ne_zero _ hX0), norm_coeE_polyE G lam _ (pow_ne_zero _ hX0),
      Polynomial.natDegree_X_pow]
  have hzp : ∀ (k : ℤ) (y : G.Idx lam → Einf G lam),
      F (coeE G (s1 ^ k) • y) = (q ^ k) ^ r * F y := by
    intro k y
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, zpow_natCast]; exact hnat m y
    · have hyy : y = coeE G (s1 ^ m) • (coeE G (s1 ^ (-(m : ℤ))) • y) := by
        rw [smul_smul]
        change y = (coeEHom G lam (s1 ^ m) * coeEHom G lam (s1 ^ (-(m : ℤ)))) • y
        rw [← map_mul, ← zpow_natCast, ← zpow_add₀ hs1, add_neg_cancel, zpow_zero, map_one,
          one_smul]
      have h1 := hnat m (coeE G (s1 ^ (-(m : ℤ))) • y)
      rw [← hyy] at h1
      have hqm : 0 < (q ^ m) ^ r := by positivity
      rw [show q ^ (-(m : ℤ)) = (q ^ m)⁻¹ by rw [zpow_neg, zpow_natCast], inv_pow, h1]
      field_simp
  set u := coeE G (s1 ^ (-n)) • x with hu
  have hnu : ‖coeE G (s1 ^ (-n))‖ = q ^ (-n) := by
    change ‖coeEHom G lam (s1 ^ (-n))‖ = _
    rw [map_zpow₀, norm_zpow]
    change ‖coeE G s1‖ ^ (-n) = _
    rw [hs1def, hnX]
  have hu1 : 1 ≤ distInf G (constSub G Cv lam) u := by
    have h1 := le_distInf_smul G (constSub G Cv lam) x (zpow_ne_zero (-n) hs1)
    rw [hnu] at h1
    have : 1 ≤ q ^ (-n) * td := by
      rw [zpow_neg, ← div_eq_inv_mul, le_div_iff₀ (zpow_pos hq0 n), one_mul]; exact hn1
    linarith
  have hFu := hA u hu1
  rw [hu, hzp] at hFu
  have h2 : td / q ≤ q ^ n := by
    rw [div_le_iff₀ hq0, ← zpow_add_one₀ hq0.ne']; exact hn2.le
  have h3 : (td / q) ^ r ≤ (q ^ n) ^ r := pow_le_pow_left₀ (by positivity) h2 r
  have h4 : (q ^ n) ^ r * (q ^ (-n)) ^ r = 1 := by
    rw [← mul_pow, ← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero, one_pow]
  calc c0 / q ^ r * td ^ r = c0 * (td / q) ^ r := by rw [div_pow]; ring
    _ ≤ c0 * (q ^ n) ^ r := mul_le_mul_of_nonneg_left h3 hc00.le
    _ ≤ (q ^ n) ^ r * ((q ^ (-n)) ^ r * F x) := by
        rw [mul_comm c0]; exact mul_le_mul_of_nonneg_left hFu (by positivity)
    _ = F x := by rw [← mul_assoc, h4, one_mul]

/-! ### Wiring `δ_C` on single rows into `core_bound` (`opus-zpl-s5k`) -/

open Classical in
/-- A row over `E_{λ,∞}` placed at the index `j` (the other rows are `0`). -/
def singleInf {ι : Type} (blk : ι → Fin G.cd.ℓ) (j : ι) (x : G.Idx (blk j) → Einf G (blk j)) :
    ∀ j', G.Idx (blk j') → Einf G (blk j') :=
  Function.update (0 : ∀ j', G.Idx (blk j') → Einf G (blk j')) j x

open Classical in
/-- A row over `E_λ` placed at the index `j`. -/
def singleE {ι : Type} (blk : ι → Fin G.cd.ℓ) (j : ι) (y : G.Idx (blk j) → G.E (blk j)) :
    ∀ j', G.Idx (blk j') → G.E (blk j') :=
  Function.update (0 : ∀ j', G.Idx (blk j') → G.E (blk j')) j y

theorem singleInf_coe {ι : Type} (blk : ι → Fin G.cd.ℓ) (j : ι) (hj : ∀ j', j' = j)
    (y : G.Idx (blk j) → G.E (blk j)) :
    singleInf G blk j (fun i => coeE G (y i)) = coeRows G G.cd.cls blk (singleE G blk j y) := by
  funext j' i
  obtain rfl := hj j'
  simp [singleInf, singleE, coeRows]

theorem singleInf_self {ι : Type} (blk : ι → Fin G.cd.ℓ) (j : ι) (hj : ∀ j', j' = j)
    (m : ∀ j', G.Idx (blk j') → Einf G (blk j')) : singleInf G blk j (m j) = m := by
  funext j'
  obtain rfl := hj j'
  simp [singleInf]

theorem denseRange_coeRow (lam : Fin G.cd.ℓ) :
    DenseRange (fun y : G.Idx lam → G.E lam => fun i => coeE G (y i)) := by
  have h : DenseRange (coeE G (lam := lam)) :=
    Metric.denseRange_iff.mpr fun z r hr => by
      obtain ⟨e, he⟩ := exists_coeE_near G z hr
      exact ⟨e, by rw [dist_eq_norm]; exact he⟩
  exact DenseRange.piMap (fun _ : G.Idx lam => h)

theorem absApow_eq_norm (lam : Fin G.cd.ℓ) (a : Polynomial Fq) (ha : a ≠ 0) :
    absApow G lam a = ‖coeE G (polyE G lam a)‖ ^ (G.cd.ψ lam).r := by
  rw [norm_coeE_polyE G lam a ha, absApow, ← pow_mul, mul_comm]

theorem polyToK_mul_mem_endDiffs {lam : Fin G.cd.ℓ} {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (c : Polynomial Fq) : polyToK (Fq := Fq) (Kb := Kb) c * x ∈ endDiffs (G.cd.ψ lam) := by
  obtain ⟨hmx, hx0⟩ := PolarScaling.endoOf_spec' G lam hx
  have hs : (G.cd.ψ lam).s = 1 := hmx.1
  refine ⟨_, isMorphG_comp_any hmx (SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) hs c), ?_⟩
  rw [addCompG_zero_apply, hx0]
  have h : WeakZilberPink.phiAG (G.cd.ψ lam) c 0 = polyToK c := by
    rw [show WeakZilberPink.phiAG (G.cd.ψ lam) c 0 = Invariant.phiAG (G.cd.ψ lam) c 0 from rfl,
      Invariant.phiAG_zero]
    rfl
  rw [h]

/-- `δ_C` with an arbitrary clearing of denominators (`lem:polar` part 4). -/
theorem deltaE_eq_of_clearing (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hv1 : vdim Cv = 1) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim Cv) (blk : ι → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk j) → G.E (blk j))
    (a : ι → Polynomial Fq) (ha : IsClearing G G.cd.cls blk m a) :
    deltaE G G.cd.cls Cv blk m =
      (normDeg G G.cd.cls Cv blk (fun j i => polyToK (a j) * (m j i : Kb)) : ℝ) /
        ∏ j, absApow G (blk j) (a j) := by
  have ha0 := Classical.epsilon_spec (p := IsClearing G G.cd.cls blk m) ⟨a, ha⟩
  set a0 := Classical.epsilon (IsClearing G G.cd.cls blk m) with ha0def
  have h1 := Sec5BHPos.normDeg_smul_gen G hG hmax Cv hC (by omega) hι blk
    (fun j i => polyToK (a0 j) * (m j i : Kb)) (fun j i => (ha0 j).2 i) a (fun j => (ha j).1)
  have h2 := Sec5BHPos.normDeg_smul_gen G hG hmax Cv hC (by omega) hι blk
    (fun j i => polyToK (a j) * (m j i : Kb)) (fun j i => (ha j).2 i) a0 (fun j => (ha0 j).1)
  have hfun : (fun j (i : G.Idx (blk j)) => polyToK (a j) * (polyToK (a0 j) * (m j i : Kb))) =
      fun j i => polyToK (a0 j) * (polyToK (a j) * (m j i : Kb)) := by
    funext j i; ring
  rw [hfun, h2] at h1
  have hp : 0 < ∏ j, absApow G (blk j) (a j) :=
    Finset.prod_pos fun j _ => Sec5PosN1.absApow_pos G _ _
  have hp0 : 0 < ∏ j, absApow G (blk j) (a0 j) :=
    Finset.prod_pos fun j _ => Sec5PosN1.absApow_pos G _ _
  show (normDeg G G.cd.cls Cv blk (fun j i => polyToK (a0 j) * (m j i : Kb)) : ℝ) /
      ∏ j, absApow G (blk j) (a0 j) = _
  rw [div_eq_div_iff hp0.ne' hp.ne']
  linarith

theorem exists_clearing_single (hmax : HasMaxOrders G) {ι : Type} (blk : ι → Fin G.cd.ℓ) (j : ι)
    (hj : ∀ j', j' = j) (y : G.Idx (blk j) → G.E (blk j)) :
    ∃ A : Polynomial Fq, A ≠ 0 ∧ ∀ i, polyToK A * (y i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
  obtain ⟨A, hA, h⟩ := ParamConstr.exists_A_denom G hmax (fun _ : G.Idx (blk j) => blk j)
    (fun i => (y i : Kb)) (fun i => (y i).2)
  exact ⟨A, hA, h⟩

theorem isClearing_single {ι : Type} (blk : ι → Fin G.cd.ℓ) (j : ι) (hj : ∀ j', j' = j)
    (y : G.Idx (blk j) → G.E (blk j)) (A : Polynomial Fq) (hA : A ≠ 0)
    (h : ∀ i, polyToK A * (y i : Kb) ∈ endDiffs (G.cd.ψ (blk j))) :
    IsClearing G G.cd.cls blk (singleE G blk j y) (fun _ => A) := by
  intro j'
  obtain rfl := hj j'
  refine ⟨hA, fun i => ?_⟩
  simpa [singleE] using h i

theorem prod_single {ι : Type} [Fintype ι] (j : ι) (hj : ∀ j', j' = j) (f : ι → ℝ) :
    ∏ j', f j' = f j := by
  haveI : Subsingleton ι := ⟨fun a b => (hj a).trans (hj b).symm⟩
  exact Fintype.prod_subsingleton f j

/-- Subadditivity of `δ_C` on single rows over `E_λ` (sorried helper). -/
theorem deltaE_single_add (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hv1 : vdim Cv = 1) {ι : Type} [Fintype ι]
    (blk : ι → Fin G.cd.ℓ) (j : ι) (hj : ∀ j', j' = j) (y y' : G.Idx (blk j) → G.E (blk j)) :
    deltaE G G.cd.cls Cv blk (singleE G blk j (y + y')) ≤
      deltaE G G.cd.cls Cv blk (singleE G blk j y) + deltaE G G.cd.cls Cv blk (singleE G blk j y') := by
  classical
  have : Fact (MvPolynomial.vanishingIdeal Kb Cv).IsPrime := ⟨hC.2⟩
  have hι : Fintype.card ι = vdim Cv := by rw [hv1]; exact Fintype.card_eq_one_iff.mpr ⟨j, hj⟩
  obtain ⟨A1, hA1, h1⟩ := exists_clearing_single G hmax blk j hj y
  obtain ⟨A2, hA2, h2⟩ := exists_clearing_single G hmax blk j hj y'
  set A := A1 * A2 with hAdef
  have hA : A ≠ 0 := mul_ne_zero hA1 hA2
  have hAy : ∀ i, polyToK A * (y i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
    intro i
    rw [hAdef, map_mul, mul_comm (polyToK A1), mul_assoc]
    exact polyToK_mul_mem_endDiffs G (h1 i) A2
  have hAy' : ∀ i, polyToK A * (y' i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
    intro i
    rw [hAdef, map_mul, mul_assoc]
    exact polyToK_mul_mem_endDiffs G (h2 i) A1
  have hAyy : ∀ i, polyToK A * ((y + y') i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
    intro i
    rw [Pi.add_apply, IntermediateField.coe_add, mul_add]
    exact endDiffs_add (hAy i) (hAy' i)
  have c1 := isClearing_single G blk j hj _ A hA hAyy
  have c2 := isClearing_single G blk j hj _ A hA hAy
  have c3 := isClearing_single G blk j hj _ A hA hAy'
  rw [deltaE_eq_of_clearing G hG hmax Cv hC hv1 hι blk _ _ c1,
    deltaE_eq_of_clearing G hG hmax Cv hC hv1 hι blk _ _ c2,
    deltaE_eq_of_clearing G hG hmax Cv hC hv1 hι blk _ _ c3, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => (Sec5PosN1.absApow_pos G _ _).le)
  have hfam : (fun j' => rowPolyB G G.cd.cls
      (fun i => polyToK A * ((singleE G blk j (y + y') j' i : G.E (blk j')) : Kb))) =
      fun j' => rowPolyB G G.cd.cls
          (fun i => polyToK A * ((singleE G blk j y j' i : G.E (blk j')) : Kb)) +
        rowPolyB G G.cd.cls (fun i => polyToK A * ((singleE G blk j y' j' i : G.E (blk j')) : Kb)) := by
    funext j'
    rw [← Sec5PolarProof.rowPolyB_add G _ _ _ (c2 j').2 (c3 j').2]
    congr 1
    funext i
    obtain rfl := hj j'
    simp [singleE, mul_add]
  have key := GenDegSubadd.genDeg_add_le Cv hv1 j hj
    (fun j' => rowPolyB G G.cd.cls
      (fun i => polyToK A * ((singleE G blk j y j' i : G.E (blk j')) : Kb)))
    (fun j' => rowPolyB G G.cd.cls
      (fun i => polyToK A * ((singleE G blk j y' j' i : G.E (blk j')) : Kb)))
  rw [← hfam] at key
  unfold normDeg
  exact_mod_cast key

/-- `A`-homogeneity of `δ_C` on single rows over `E_λ` (sorried helper). -/
theorem deltaE_single_smul (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hv1 : vdim Cv = 1) {ι : Type} [Fintype ι]
    (blk : ι → Fin G.cd.ℓ) (j : ι) (hj : ∀ j', j' = j) (a : Polynomial Fq) (ha : a ≠ 0)
    (y : G.Idx (blk j) → G.E (blk j)) :
    deltaE G G.cd.cls Cv blk (singleE G blk j (fun i => polyE G (blk j) a * y i)) =
      absApow G (blk j) a * deltaE G G.cd.cls Cv blk (singleE G blk j y) := by
  classical
  have hι : Fintype.card ι = vdim Cv := by rw [hv1]; exact Fintype.card_eq_one_iff.mpr ⟨j, hj⟩
  obtain ⟨A, hA, hAy⟩ := exists_clearing_single G hmax blk j hj y
  have hpe : ((polyE G (blk j) a : G.E (blk j)) : Kb) = polyToK a := rfl
  have hAay : ∀ i, polyToK A * ((polyE G (blk j) a * y i : G.E (blk j)) : Kb) ∈
      endDiffs (G.cd.ψ (blk j)) := by
    intro i
    rw [IntermediateField.coe_mul, hpe, mul_left_comm]
    exact polyToK_mul_mem_endDiffs G (hAy i) a
  have c1 := isClearing_single G blk j hj _ A hA hAay
  have c2 := isClearing_single G blk j hj _ A hA hAy
  rw [deltaE_eq_of_clearing G hG hmax Cv hC hv1 hι blk _ _ c1,
    deltaE_eq_of_clearing G hG hmax Cv hC hv1 hι blk _ _ c2]
  have hsm := Sec5BHPos.normDeg_smul_gen G hG hmax Cv hC (by omega) hι blk
    (fun j' i => polyToK A * ((singleE G blk j y j' i : G.E (blk j')) : Kb)) (fun j' i => (c2 j').2 i)
    (fun _ => a) (fun _ => ha)
  have hfun : (fun j' (i : G.Idx (blk j')) => polyToK A *
      ((singleE G blk j (fun i => polyE G (blk j) a * y i) j' i : G.E (blk j')) : Kb)) =
      fun j' i => polyToK a * (polyToK A * ((singleE G blk j y j' i : G.E (blk j')) : Kb)) := by
    funext j' i
    obtain rfl := hj j'
    simp only [singleE, Function.update_self]
    rw [IntermediateField.coe_mul, hpe, mul_left_comm]
  rw [hfun, hsm, prod_single j hj (fun j' => absApow G (blk j') a), mul_div_assoc]

/-- Integrality: `δ_C(γ) < 1` for `γ ∈ B_λ^{n_λ}` forces `f_γ|_C` constant (sorried helper). -/
theorem mem_constSub_of_deltaE_lt (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hv1 : vdim Cv = 1) {ι : Type} [Fintype ι]
    (blk : ι → Fin G.cd.ℓ) (j : ι) (hj : ∀ j', j' = j) (γ : G.Idx (blk j) → G.E (blk j))
    (hγ : ∀ i, γ i ∈ intE G (blk j))
    (hlt : deltaE G G.cd.cls Cv blk (singleE G blk j γ) < 1) : γ ∈ constSub G Cv (blk j) := by
  classical
  have : Fact (MvPolynomial.vanishingIdeal Kb Cv).IsPrime := ⟨hC.2⟩
  have hι : Fintype.card ι = vdim Cv := by rw [hv1]; exact Fintype.card_eq_one_iff.mpr ⟨j, hj⟩
  have hγE : ∀ i, (γ i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := fun i => hmax (blk j) _ (γ i).2 (hγ i)
  have h1 : ∀ i, polyToK (1 : Polynomial Fq) * (γ i : Kb) ∈ endDiffs (G.cd.ψ (blk j)) := by
    intro i; rw [map_one, one_mul]; exact hγE i
  rw [deltaE_eq_of_clearing G hG hmax Cv hC hv1 hι blk _ _
    (isClearing_single G blk j hj γ 1 one_ne_zero h1), prod_single j hj (fun j' => absApow G (blk j') 1)] at hlt
  have habs : absApow G (blk j) 1 = 1 := by simp [absApow]
  rw [habs, div_one] at hlt
  have hN : (normDeg G G.cd.cls Cv blk (fun j' i => polyToK (1 : Polynomial Fq) *
      ((singleE G blk j γ j' i : G.E (blk j')) : Kb)) : ℝ) < 1 := hlt
  have hN0 : normDeg G G.cd.cls Cv blk (fun j' i => polyToK (1 : Polynomial Fq) *
      ((singleE G blk j γ j' i : G.E (blk j')) : Kb)) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hN)
  obtain ⟨z, hz⟩ := GenDegSubadd.const_of_genDeg_eq_zero Cv hv1 j hj _ hN0
  refine Submodule.subset_span ⟨fun i => hγE i, z, fun y hy => ?_⟩
  have := hz y hy
  change MvPolynomial.eval y (rowPolyB G G.cd.cls (fun i => polyToK (1 : Polynomial Fq) *
    ((singleE G blk j γ j i : G.E (blk j)) : Kb))) = z at this
  have hp : rowPolyB G G.cd.cls (fun i => polyToK (1 : Polynomial Fq) *
      ((singleE G blk j γ j i : G.E (blk j)) : Kb)) = rowPolyB G G.cd.cls (fun i => (γ i : Kb)) := by
    congr 1
    funext i
    rw [map_one, one_mul]
    simp only [singleE, Function.update_self]
  rw [hp] at this
  exact this

/-- **Lower bound for single rows**: there are `c_λ > 0` with
`δ_C(b) ≥ c_λ dist(b, N_{C,λ} ⊗ E_{λ,∞})^{r_λ}` for every single row `b` of block `λ`. -/
theorem deltaExt_row_ge (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1) :
    ∃ c : Fin G.cd.ℓ → ℝ, (∀ lam, 0 < c lam) ∧ ∀ {ι : Type} [Fintype ι], Fintype.card ι = 1 →
      ∀ (blk : ι → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk j) → Einf G (blk j)) (j : ι),
        c (blk j) * distInf G (constSub G Cv (blk j)) (m j) ^ (G.cd.ψ (blk j)).r ≤
          deltaExt G G.cd.cls Cv blk m := by
  classical
  have hv1 : vdim Cv = 1 := by
    have := Sec5BH.varDim_eq_vdim hC
    rw [hd] at this
    exact_mod_cast this.symm
  set D : ℝ := ((DenisAxSchanuel.Var.degIrr Cv).toNat : ℝ) with hDdef
  have hD : 0 ≤ D := Nat.cast_nonneg _
  choose c hc hcF using fun lam => core_bound G Cv lam D hD
  refine ⟨c, hc, ?_⟩
  intro ι _ hι blk m j
  have hj : ∀ j', j' = j := fun j' => Fintype.card_le_one_iff.mp hι.le j' j
  obtain ⟨hineq, hcont, hext, -⟩ :=
    continuity_proof G hG hmax Cv hC (by omega) (hι.trans hv1.symm) blk
  set lam := blk j with hlam
  set F : (G.Idx (blk j) → Einf G (blk j)) → ℝ :=
    fun x => deltaExt G G.cd.cls Cv blk (singleInf G blk j x) with hF
  have hFc : Continuous F := hcont.comp (continuous_const.update j continuous_id)
  have hFE : ∀ y, F (fun i => coeE G (y i)) = deltaE G G.cd.cls Cv blk (singleE G blk j y) := by
    intro y
    simp only [hF]
    rw [singleInf_coe G blk j hj, hext]
  have hden := denseRange_coeRow G (blk j)
  have hcoe_add : ∀ y y' : G.Idx (blk j) → G.E (blk j),
      (fun i => coeE G (y i)) + (fun i => coeE G (y' i)) = fun i => coeE G ((y + y') i) := by
    intro y y'
    funext i
    exact (map_add (coeEHom G (blk j)) _ _).symm
  have hP1 : ∀ x, 0 ≤ F x := fun x => Sec5PosN1.deltaExt_nonneg G Cv blk hcont hext _
  have hP2 : ∀ x y, F (x + y) ≤ F x + F y := by
    intro x y
    refine (hden.prodMap hden).induction_on
      (p := fun z => F (z.1 + z.2) ≤ F z.1 + F z.2) (x, y)
      (isClosed_le (hFc.comp (continuous_fst.add continuous_snd))
        ((hFc.comp continuous_fst).add (hFc.comp continuous_snd))) ?_
    rintro ⟨y, y'⟩
    simp only [Prod.map]
    rw [hcoe_add, hFE, hFE, hFE]
    exact deltaE_single_add G hG hmax Cv hC hv1 blk j hj y y'
  have hP3 : ∀ a : Polynomial Fq, a ≠ 0 → ∀ x,
      F (coeE G (polyE G (blk j) a) • x) =
        ‖coeE G (polyE G (blk j) a)‖ ^ (G.cd.ψ (blk j)).r * F x := by
    intro a ha x
    refine hden.induction_on (p := fun z => F (coeE G (polyE G (blk j) a) • z) =
        ‖coeE G (polyE G (blk j) a)‖ ^ (G.cd.ψ (blk j)).r * F z) x
      (isClosed_eq (hFc.comp (continuous_const_smul _)) (continuous_const.mul hFc)) ?_
    intro y
    have h1 : coeE G (polyE G (blk j) a) • (fun i => coeE G (y i)) =
        fun i => coeE G (polyE G (blk j) a * y i) := by
      funext i
      exact (map_mul (coeEHom G (blk j)) _ _).symm
    rw [h1, hFE, hFE, deltaE_single_smul G hG hmax Cv hC hv1 blk j hj a ha y,
      absApow_eq_norm G _ a ha]
  have hF00 : F 0 = 0 := by
    have hX0 : (Polynomial.X : Polynomial Fq) ≠ 0 := Polynomial.X_ne_zero
    have h := hP3 Polynomial.X hX0 0
    rw [smul_zero, norm_coeE_polyE G _ _ hX0, Polynomial.natDegree_X, pow_one] at h
    have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    have hqr : (Fintype.card Fq : ℝ) ^ (G.cd.ψ (blk j)).r ≠ 1 :=
      (one_lt_pow₀ hq1 (G.cd.ψ (blk j)).r_pos.ne').ne'
    have : ((Fintype.card Fq : ℝ) ^ (G.cd.ψ (blk j)).r - 1) * F 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hqr)
  have hP4 : ∀ x, ‖x‖ < 1 → F x ≤ D := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hU : IsOpen ({z | D < F z} ∩ Metric.ball (0 : G.Idx (blk j) → Einf G (blk j)) 1) :=
      (isOpen_lt continuous_const hFc).inter Metric.isOpen_ball
    obtain ⟨y, hy1, hy2⟩ := hden.exists_mem_open hU ⟨x, hlt, by simpa using hx⟩
    simp only [Set.mem_setOf_eq] at hy1
    rw [Metric.mem_ball, dist_zero_right] at hy2
    have h0 : deltaE G G.cd.cls Cv blk (singleE G blk j 0) = 0 := by
      rw [← hFE]
      have : (fun i => coeE G ((0 : G.Idx (blk j) → G.E (blk j)) i)) = 0 := by
        funext i; exact map_zero (coeEHom G (blk j))
      rw [this, hF00]
    have hm0 : ∀ j', (⨆ i, absEAbv G (blk j') (singleE G blk j 0 j' i)) ≤ 1 := by
      intro j'
      refine Real.iSup_le (fun i => ?_) zero_le_one
      simp [singleE]
    have he : ∀ j', (⨆ i, absEAbv G (blk j') (singleE G blk j y j' i)) ≤ 1 := by
      intro j'
      obtain rfl := hj j'
      refine Real.iSup_le (fun i => ?_) zero_le_one
      have h1 : singleE G blk j' y j' i = y i := by simp [singleE]
      rw [h1]
      have h2 := norm_le_pi_norm (fun i => coeE G (y i)) i
      have h3 : ‖coeE G (y i)‖ = absEAbv G (blk j') (y i) := norm_coeE G _
      linarith
    have key := hineq (singleE G blk j 0) (singleE G blk j y) 1 le_rfl hm0 he
    have hsum : singleE G blk j 0 + singleE G blk j y = singleE G blk j y := by
      funext j' i
      simp [singleE, Function.update_apply]
    rw [hsum, h0, sub_zero, hv1, one_pow, pow_one] at key
    have : deltaE G G.cd.cls Cv blk (singleE G blk j y) ≤ D := by
      have := (abs_le.mp key).2
      rw [hDdef]; linarith
    rw [hFE] at hy1
    linarith
  have hP5 : ∀ γ : G.Idx (blk j) → G.E (blk j), (∀ i, γ i ∈ intE G (blk j)) →
      F (fun i => coeE G (γ i)) < 1 → γ ∈ constSub G Cv (blk j) := by
    intro γ hγ hlt
    rw [hFE] at hlt
    exact mem_constSub_of_deltaE_lt G hG hmax Cv hC hv1 blk j hj γ hγ hlt
  have key := hcF (blk j) F hP1 hP2 hP3 hP4 hP5 (m j)
  have hFm : F (m j) = deltaExt G G.cd.cls Cv blk m := by
    simp only [hF]; rw [singleInf_self G blk j hj]
  rw [hFm] at key
  exact key

/-! ### Ultrametric facts on `E_{λ,∞}` -/

/-- `E_{λ,∞}` is ultrametric (density of `E_λ` and the ultrametric inequality of `absE`). -/
theorem norm_add_le_max_einf (lam : Fin G.cd.ℓ) (x y : Einf G lam) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have hd := (AbsoluteValue.Completion.denseRange_coe (v := absEAbv G lam)).prodMap
    (AbsoluteValue.Completion.denseRange_coe (v := absEAbv G lam))
  refine hd.induction_on (p := fun z : Einf G lam × Einf G lam => ‖z.1 + z.2‖ ≤ max ‖z.1‖ ‖z.2‖)
    (x, y) ?_ ?_
  · exact isClosed_le (continuous_norm.comp (continuous_fst.add continuous_snd))
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · rintro ⟨a, b⟩
    simp only [Prod.map]
    rw [← AbsoluteValue.Completion.coe_add, AbsoluteValue.Completion.norm_coe,
      AbsoluteValue.Completion.norm_coe, AbsoluteValue.Completion.norm_coe]
    exact Sec5.absE_add_le G lam (WithAbs.ofAbs a) (WithAbs.ofAbs b)

theorem isUltrametricDist_einf (lam : Fin G.cd.ℓ) : IsUltrametricDist (Einf G lam) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (norm_add_le_max_einf G lam)

/-- In an ultrametric normed field, products of entries of norm `≤ 1` that are pairwise closer
than `1` are closer than `1`. -/
theorem norm_prod_sub_prod_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    (s : Finset ι) (a b : ι → K) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hab : ∀ i, ‖a i - b i‖ < 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ 1 * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
            gcongr; exact ha j
        _ < 1 := by rw [one_mul]; exact ih
    · rw [norm_mul, norm_prod]
      have h1 : ∏ i ∈ s, ‖b i‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => hb i)
      calc ‖a j - b j‖ * ∏ i ∈ s, ‖b i‖ ≤ ‖a j - b j‖ * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact hab j

/-- In an ultrametric normed field, determinants of matrices with entries of norm `≤ 1` that are
entrywise closer than `1` are closer than `1`. -/
theorem norm_det_sub_det_lt {K : Type*} [NormedField K] [IsUltrametricDist K] {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n K) (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (hAB : ∀ i j, ‖A i j - B i j‖ < 1) : ‖A.det - B.det‖ < 1 := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  obtain ⟨σ, -, hσ⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty (α := Equiv.Perm n))
    (fun σ : Equiv.Perm n => Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)
  refine lt_of_le_of_lt hσ ?_
  rw [← smul_sub]
  have key := norm_prod_sub_prod_lt Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i)
    (fun i => hA _ _) (fun i => hB _ _) (fun i => hAB _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact key
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact key

/-- **A row far from `N_{C,λ}`**: if `s_λ > rk N_{C,λ}` and `Ψ_λ ∈ Reg_{s_λ}(λ)`, some row of
`Ψ_λ` has distance `≥ 1` from `N_{C,λ} ⊗ E_{λ,∞}`. Otherwise rows `c_a ∈ N_{C,λ} ⊗ E_λ` with
`|Ψ_a - c_a| < 1` would have a unit `s × s` minor (ultrametric perturbation of the unit minor of
`Ψ_λ`), but `s > rk N_{C,λ}` rows of `N_{C,λ} ⊗ E_λ` are linearly dependent. -/
theorem exists_far_row (Cv : Set (Fin G.n → Kb)) (lam : Fin G.cd.ℓ) {s : ℕ}
    (Ψ : Fin s → G.Idx lam → Einf G lam) (hΨ : IsRegMat G Ψ)
    (hs : Module.finrank (G.E lam) (constSub G Cv lam) < s) :
    ∃ a, 1 ≤ distInf G (constSub G Cv lam) (Ψ a) := by
  classical
  have := isUltrametricDist_einf G lam
  by_contra hcon
  push Not at hcon
  have hc : ∀ a, ∃ c ∈ constSub G Cv lam, ∀ i, ‖Ψ a i - coeE G (c i)‖ < 1 := by
    intro a
    have hne : {t | ∃ c ∈ constSub G Cv lam, t = rowNorm G (fun i => Ψ a i - coeE G (c i))}.Nonempty :=
      ⟨_, 0, Submodule.zero_mem _, rfl⟩
    obtain ⟨t, ⟨c, hcV, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hne (hcon a)
    refine ⟨c, hcV, fun i => lt_of_le_of_lt ?_ ht⟩
    exact le_ciSup (f := fun i => ‖Ψ a i - coeE G (c i)‖) (Set.finite_range _).bddAbove i
  choose c hcV hcl using hc
  obtain ⟨hle, e, hdet⟩ := hΨ
  have hdep : ¬ LinearIndependent (G.E lam) c := by
    intro hli
    have h1 := finrank_span_eq_card hli
    have h2 : Submodule.span (G.E lam) (Set.range c) ≤ constSub G Cv lam :=
      Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hcV a)
    have h3 := Submodule.finrank_mono h2
    rw [h1, Fintype.card_fin] at h3
    omega
  obtain ⟨μ, hμsum, a0, ha0⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let Cm : Matrix (Fin s) (Fin s) (G.E lam) := Matrix.of fun a b => c a (e b)
  have hCdet : Cm.det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨μ, fun h => ha0 (congrFun h a0), ?_⟩
    funext b
    have h1 := congrFun hμsum (e b)
    simpa [Cm, Matrix.vecMul, dotProduct] using h1
  have hcoe : (Matrix.of fun a b => coeE G (c a (e b))).det = coeEHom G lam Cm.det := by
    rw [RingHom.map_det]; rfl
  have hcb : ∀ a i, ‖coeE G (c a i)‖ ≤ 1 := by
    intro a i
    have : coeE G (c a i) = Ψ a i + -(Ψ a i - coeE G (c a i)) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hle a i) ?_)
    rw [norm_neg]; exact (hcl a i).le
  have hlt := norm_det_sub_det_lt (Matrix.of fun a b => Ψ a (e b))
    (Matrix.of fun a b => coeE G (c a (e b))) (fun a b => hle a (e b)) (fun a b => hcb a (e b))
    (fun a b => hcl a (e b))
  rw [hcoe, hCdet, map_zero, sub_zero, hdet] at hlt
  exact lt_irrefl _ hlt

/-- **`prop:poscurves`** (draft type). -/
theorem poscurves_of_deps (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (s : ℕ) (hs : 1 ≤ s) : Pos G Cv s := by
  classical
  by_cases hA : AltI G Cv s
  · exact Or.inl hA
  refine Or.inr fun S hS Ψ hΨ => ?_
  have hrk := rank_lt_of_not_altI G hP hT hG hmax Cv hC hd s hA
  obtain ⟨lam, hlam⟩ : ∃ lam, Module.finrank (G.E lam) (constSub G Cv lam) < S lam := by
    by_contra h
    push Not at h
    have := Finset.sum_le_sum fun lam (_ : lam ∈ Finset.univ) => h lam
    rw [hS.1] at this
    omega
  obtain ⟨a, ha⟩ := exists_far_row G Cv lam (Ψ lam) (hΨ lam) hlam
  obtain ⟨c, hc, hrow⟩ := deltaExt_row_ge G hG hmax Cv hC hd
  have hv1 : vdim Cv = 1 := by
    have := Sec5BH.varDim_eq_vdim hC
    rw [hd] at this
    exact_mod_cast this.symm
  let J : {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim Cv} :=
    ⟨{⟨lam, a⟩}, by rw [Finset.card_singleton, hv1]⟩
  have hJ1 : Fintype.card J.1 = 1 := by simp [J]
  let j : J.1 := ⟨⟨lam, a⟩, Finset.mem_singleton_self _⟩
  have hterm := hrow hJ1 (fun j : J.1 => j.1.1) (fun j => Ψ j.1.1 j.1.2) j
  have hpos : 0 < c lam * distInf G (constSub G Cv lam) (Ψ lam a) ^ (G.cd.ψ lam).r :=
    mul_pos (hc lam) (pow_pos (lt_of_lt_of_le one_pos ha) _)
  refine lt_of_lt_of_le (lt_of_lt_of_le hpos hterm) ?_
  exact le_ciSup (f := fun J : {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim Cv} =>
      deltaExt G G.cd.cls Cv (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2))
    (Set.finite_range _).bddAbove J

end Sec5PosCurves

end

end ZilberPinkLowDim
