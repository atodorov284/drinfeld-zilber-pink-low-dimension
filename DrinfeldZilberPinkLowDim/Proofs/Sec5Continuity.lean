module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import Mathlib.Topology.DenseEmbedding
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 5: `prop:continuity`

Task ZL-19, label `prop:continuity` of `ZilberPinkLowDim.Sec5Draft`. The statement has four
parts: (1) the estimate `|δ_X(𝐦 + 𝐞) - δ_X(𝐦)| ≤ deg X̄ ((1 + η^{r_min})^d - 1)` for rows over the
`E_λ`; (2) continuity of `deltaExt`; (3) `deltaExt` extends `deltaE`; (4) uniqueness.

## What is proved here

* `ext_of_locUnif`: parts (2), (3), (4) for *any* function `f` on rows over the `E_λ` that is
  locally uniformly continuous for the norms of the `E_{λ,∞}` (`LocUnif`). `deltaExt` is
  `IsDenseInducing.extend` of `deltaE` for the topology induced by `coeRows`, and the limits exist
  because the image of a Cauchy filter under a locally uniformly continuous function is Cauchy.
* `locUnif_of_ineq`: `deltaE` is locally uniformly continuous, given part (1) and the
  homogeneity `δ_X(T^{-N} 𝐦) = q^{-N ∑_j r_{λ(j)}} δ_X(𝐦)` (`deltaE_smul_T`).

## Helpers (from `Proofs/Sec5ContinuityGen.lean`, general block data)

* `continuity_ineq` (part (1)) is `continuity_ineq_gen` for `β = G.cd.cls`; that lemma is still
  open (`sorry`): it needs the divisor inequality `P_{b+b'} ≤ P_b + w(b')H` on a graph model and the
  multilinear expansion of `∏_j (P_{cm_j} + w(ce_j)H)` into intersection numbers.
* `deltaE_smul_T` is `deltaE_smul_T_gen` (proved: clearing independence from `lem:polar` part 4).
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open Filter Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Ext

variable (G : ProdModule Fq Kb) {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ)

/-- Rows over the `E_λ` (block map `G.cd.cls`). -/
abbrev RowsE := ∀ j, G.Idx (blk j) → G.E (blk j)

/-- Rows over the `E_{λ,∞}`. -/
abbrev RowsInf := ∀ j, G.Idx (blk j) → Einf G (blk j)

/-- Local uniform continuity of `f` on rows over the `E_λ` for the norms of the `E_{λ,∞}`. -/
def LocUnif (f : RowsE G blk → ℝ) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ x y : RowsE G blk,
    ‖coeRows G G.cd.cls blk x‖ ≤ M →
      ‖coeRows G G.cd.cls blk x - coeRows G G.cd.cls blk y‖ ≤ η → |f x - f y| ≤ ε

/-- Rows over the `E_λ` are dense in rows over the `E_{λ,∞}`. -/
theorem denseRange_coeRows : DenseRange (coeRows G G.cd.cls blk) := by
  refine Metric.denseRange_iff.mpr fun m r hr => ?_
  have h : ∀ j (i : G.Idx (blk j)), ∃ e : G.E (blk j), ‖m j i - coeE G e‖ < r / 2 :=
    fun j i => exists_coeE_near G (m j i) (half_pos hr)
  choose x hx using h
  refine ⟨x, ?_⟩
  refine (dist_pi_lt_iff hr).mpr fun j => (dist_pi_lt_iff hr).mpr fun i => ?_
  rw [dist_eq_norm]
  exact (hx j i).trans (half_lt_self hr)

/-- `coeRows` is a dense inducing map for the induced topology. -/
theorem isDenseInducing_coeRows :
    @IsDenseInducing (RowsE G blk) (RowsInf G blk)
      (TopologicalSpace.induced (coeRows G G.cd.cls blk) inferInstance) inferInstance
      (coeRows G G.cd.cls blk) :=
  letI : TopologicalSpace (RowsE G blk) :=
    TopologicalSpace.induced (coeRows G G.cd.cls blk) inferInstance
  { toIsInducing := ⟨rfl⟩
    dense := denseRange_coeRows G blk }

/-- Limits along `coeRows` of a locally uniformly continuous function exist. -/
theorem tendsto_of_locUnif (f : RowsE G blk → ℝ) (hf : LocUnif G blk f) (b : RowsInf G blk) :
    ∃ c, Tendsto f (comap (coeRows G G.cd.cls blk) (𝓝 b)) (𝓝 c) := by
  let _ : TopologicalSpace (RowsE G blk) :=
    TopologicalSpace.induced (coeRows G G.cd.cls blk) inferInstance
  have di := isDenseInducing_coeRows G blk
  have : (comap (coeRows G G.cd.cls blk) (𝓝 b)).NeBot := di.comap_nhds_neBot b
  refine cauchy_map_iff_exists_tendsto.mp ?_
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη'⟩ := hf (‖b‖ + 1) (ε / 2) (half_pos hε)
  set ρ := min 1 (η / 2) with hρ
  have hρ0 : 0 < ρ := lt_min one_pos (half_pos hη)
  refine ⟨f '' (coeRows G G.cd.cls blk ⁻¹' Metric.ball b ρ), ?_, ?_⟩
  · refine mem_map.mpr (mem_of_superset (preimage_mem_comap (Metric.ball_mem_nhds b hρ0)) ?_)
    intro x hx
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx hy
    have hxM : ‖coeRows G G.cd.cls blk x‖ ≤ ‖b‖ + 1 := by
      have := norm_le_insert' (coeRows G G.cd.cls blk x) b
      have h1 : ρ ≤ 1 := min_le_left _ _
      linarith
    have hxy : ‖coeRows G G.cd.cls blk x - coeRows G G.cd.cls blk y‖ ≤ η := by
      have := norm_sub_le (coeRows G G.cd.cls blk x - b) (coeRows G G.cd.cls blk y - b)
      rw [sub_sub_sub_cancel_right] at this
      have h2 : ρ ≤ η / 2 := min_le_right _ _
      linarith
    rw [Real.dist_eq]
    exact (hη' x y hxM hxy).trans_lt (half_lt_self hε)

/-- **Parts (2)-(4) of `prop:continuity`** for any locally uniformly continuous `f`: the limit
extension `limUnder (comap coeRows (𝓝 m)) f` is continuous, extends `f`, and is the unique
continuous extension. -/
theorem ext_of_locUnif (f : RowsE G blk → ℝ) (hf : LocUnif G blk f) :
    Continuous (fun m : RowsInf G blk => limUnder (comap (coeRows G G.cd.cls blk) (𝓝 m)) f) ∧
    (∀ m, limUnder (comap (coeRows G G.cd.cls blk) (𝓝 (coeRows G G.cd.cls blk m))) f = f m) ∧
    ∀ g : RowsInf G blk → ℝ, Continuous g → (∀ m, g (coeRows G G.cd.cls blk m) = f m) →
      g = fun m => limUnder (comap (coeRows G G.cd.cls blk) (𝓝 m)) f := by
  let _ : TopologicalSpace (RowsE G blk) :=
    TopologicalSpace.induced (coeRows G G.cd.cls blk) inferInstance
  have di := isDenseInducing_coeRows G blk
  have hlim := tendsto_of_locUnif G blk f hf
  have hext : (fun m : RowsInf G blk => limUnder (comap (coeRows G G.cd.cls blk) (𝓝 m)) f) =
      di.extend f := rfl
  rw [hext]
  refine ⟨di.continuous_extend hlim, di.extend_eq' hlim, fun g hg hgf => ?_⟩
  exact (di.extend_unique hgf hg).symm

end Ext

section Delta

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Part (1) of `prop:continuity`** (sorried: needs `lem:polar` and `w(b) = |b|^{r_λ}`, see the
module docstring). -/
theorem continuity_ineq (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m e : ∀ j, G.Idx (blk j) → G.E (blk j)) (η : ℝ) (hη : η ≤ 1)
    (hm : ∀ j, (⨆ i, absEAbv G (blk j) (m j i)) ≤ 1)
    (he : ∀ j, (⨆ i, absEAbv G (blk j) (e j i)) ≤ η) :
    |deltaE G G.cd.cls X blk (m + e) - deltaE G G.cd.cls X blk m| ≤
      ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
        ((1 + η ^ (⨅ lam, (G.cd.ψ lam).r)) ^ vdim X - 1) :=
  continuity_ineq_gen G hG hmax G.cd.cls X hX hd hι blk m e η hη hm he

/-- `T^{-N}` as an element of `E_λ`. -/
abbrev tInvE (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (N : ℕ) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (RatFunc.X ^ N)⁻¹

/-- **Homogeneity of `δ_X` under `T^{-N}`** (sorried: `lem:polar` part 4 applied to the clearing
denominators). -/
theorem deltaE_smul_T (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) (N : ℕ)
    (m : ∀ j, G.Idx (blk j) → G.E (blk j)) :
    deltaE G G.cd.cls X blk (fun j i => tInvE G (blk j) N * m j i) =
      (Fintype.card Fq : ℝ) ^ (-(N * ∑ j, (G.cd.ψ (blk j)).r : ℤ)) *
        deltaE G G.cd.cls X blk m :=
  deltaE_smul_T_gen G hmax G.cd.cls X hX hι blk N m

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `|T^{-N}| = q^{-N}` in `E_λ`. -/
theorem absEAbv_tInvE (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (N : ℕ) :
    absEAbv G lam (tInvE G lam N) = (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) := by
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

/-- `deltaE` is locally uniformly continuous (from part (1) and homogeneity). -/
theorem locUnif_deltaE (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) :
    LocUnif G blk (deltaE G G.cd.cls X blk) := by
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
  have habs : ∀ lam (z : G.E lam), absEAbv G lam (tInvE G lam N * z) =
      q ^ (-(N : ℤ)) * absEAbv G lam z := by
    intro lam z; rw [map_mul, absEAbv_tInvE]
  have hcoe : ∀ (z : RowsE G blk) j i,
      absEAbv G (blk j) (z j i) ≤ ‖coeRows G G.cd.cls blk z‖ := by
    intro z j i
    have h1 := norm_le_pi_norm (coeRows G G.cd.cls blk z j) i
    have h2 := norm_le_pi_norm (coeRows G G.cd.cls blk z) j
    have h3 : ‖coeRows G G.cd.cls blk z j i‖ = absEAbv G (blk j) (z j i) := norm_coeE G _
    linarith
  have hqN : q ^ (-(N : ℤ)) * q ^ N = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hq0 N).ne']
  have hqNpos : 0 < q ^ (-(N : ℤ)) := zpow_pos hq0 _
  set x' : RowsE G blk := fun j i => tInvE G (blk j) N * x j i
  set e' : RowsE G blk := fun j i => tInvE G (blk j) N * (y j i - x j i)
  have hm' : ∀ j, (⨆ i, absEAbv G (blk j) (x' j i)) ≤ 1 := by
    intro j
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [habs]
    have := hcoe x j i
    have hM : ‖coeRows G G.cd.cls blk x‖ ≤ q ^ N := hx.trans hN.le
    calc q ^ (-(N : ℤ)) * absEAbv G (blk j) (x j i) ≤ q ^ (-(N : ℤ)) * q ^ N :=
          mul_le_mul_of_nonneg_left (this.trans hM) hqNpos.le
      _ = 1 := hqN
  have he' : ∀ j, (⨆ i, absEAbv G (blk j) (e' j i)) ≤ η := by
    intro j
    refine Real.iSup_le (fun i => ?_) hη0.le
    rw [habs]
    have h1 : absEAbv G (blk j) (y j i - x j i) ≤
        ‖coeRows G G.cd.cls blk x - coeRows G G.cd.cls blk y‖ := by
      have := hcoe (y - x) j i
      have hc : coeRows G G.cd.cls blk (y - x) =
          -(coeRows G G.cd.cls blk x - coeRows G G.cd.cls blk y) := by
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
  have key := continuity_ineq G hG hmax X hX hd hι blk x' e' η (min_le_left _ _) hm' he'
  have hsum : x' + e' = fun j i => tInvE G (blk j) N * y j i := by
    funext j i
    simp only [x', e', Pi.add_apply, mul_sub]
    ring
  rw [hsum, deltaE_smul_T G hG hmax X hX hd hι blk N y,
    deltaE_smul_T G hG hmax X hX hd hι blk N x] at key
  set A : ℝ := q ^ (-((N : ℤ) * (S : ℤ))) with hA
  have hApos : 0 < A := zpow_pos hq0 _
  have hAinv : A * q ^ (N * S) = 1 := by
    rw [hA, zpow_neg, ← Nat.cast_mul, zpow_natCast, inv_mul_cancel₀ (pow_pos hq0 _).ne']
  have hS' : (∑ j, ((G.cd.ψ (blk j)).r : ℤ)) = (S : ℤ) := by rw [hS]; push_cast; rfl
  have key' : A * |deltaE G G.cd.cls X blk x - deltaE G G.cd.cls X blk y| ≤
      D * ((1 + η ^ rmin) ^ d - 1) := by
    have : A * deltaE G G.cd.cls X blk y - A * deltaE G G.cd.cls X blk x =
        -(A * (deltaE G G.cd.cls X blk x - deltaE G G.cd.cls X blk y)) := by ring
    rw [← abs_of_pos hApos, ← abs_mul]
    rw [this, abs_neg] at key
    exact key
  have hgη : g η < ε := by
    have := hδ0' η (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ0))
    rw [hg0, Real.dist_eq, sub_zero, abs_lt] at this
    exact this.2
  have : |deltaE G G.cd.cls X blk x - deltaE G G.cd.cls X blk y| ≤ g η := by
    have h := mul_le_mul_of_nonneg_left key' (pow_pos hq0 (N * S)).le
    rw [← mul_assoc, mul_comm (q ^ (N * S)) A, hAinv, one_mul] at h
    exact h
  exact this.trans hgη.le

end Delta

/-- **`prop:continuity`** with the hypotheses (and binder order) of the draft statement. -/
theorem continuity_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) :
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
        f = deltaExt G G.cd.cls X blk := by
  obtain ⟨h2, h3, h4⟩ := ext_of_locUnif G blk (deltaE G G.cd.cls X blk)
    (locUnif_deltaE G hG hmax X hX hd hι blk)
  exact ⟨fun m e η hη hm he => continuity_ineq G hG hmax X hX hd hι blk m e η hη hm he,
    h2, h3, h4⟩

end

end ZilberPinkLowDim.Sec5
