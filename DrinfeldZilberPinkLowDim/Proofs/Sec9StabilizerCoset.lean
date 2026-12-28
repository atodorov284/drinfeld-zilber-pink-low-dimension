module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerAux
public import DrinfeldZilberPinkLowDim.Infra.UltraNullstellensatz

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

/-!
# The coset `δ_N + S_I` has small points (`lem:stabilizer`, second paragraph)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proof of Lemma `lem:stabilizer`: "Since `σI = I`, we have
`σI_N = T_{δ_N} I_N`, and `{v : T_v I_N = σI_N} = δ_N + S_I`. [...] Then this set is cut out by a
system of fixed shape with coefficients of `𝔥 → 0`, by Lemma `lem:smallheight`. In the second
ultrapower [...] the Nullstellensatz gives a solution `(v_N) ∈ F_{00}^g`, and by Łoś's theorem
`δ_N - v_N ∈ S_I` for `𝒱`-most `N`."

* `coset_iff`: for `W' = T_δ W`, `{v : T_v W = W'}` is the zero set of the polynomials
  `v ↦ φ_m(T_v b)`, `b` in an echelon basis of `W`, `φ_m` the pivot functionals of an echelon basis
  of `W'` ("a system of fixed shape").
* `coset_coeff_le`: the coefficients of that system are bounded by the echelon coordinates.
* `htProps_frakH`: `𝔥` satisfies the hypotheses of `UltraNull.small_solution` (root bound).
* `small_coset_core`: the assembled statement for subspaces `I` of `𝒲(L)` with `σI = I`.

Author: `opus-zpl-f9b` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9StabilizerCoset

open MvPolynomial ZilberPinkLowDim.Sec9StabilizerAux

noncomputable section

/-! ## Generic linear algebra -/

section Generic

variable {R : Type*} [Field R] {g t : ℕ}

theorem map_map_trV (X : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R)) (a b : Fin g → R) :
    (X.map (trV a).toLinearMap).map (trV b).toLinearMap = X.map (trV (b + a)).toLinearMap := by
  rw [← Submodule.map_comp, ← AlgHom.comp_toLinearMap, ← trV_add]

/-- The stabilizer of a translate is the stabilizer. -/
theorem stab_map_trV_iff (X : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R)) (u v : Fin g → R) :
    (X.map (trV u).toLinearMap).map (trV v).toLinearMap = X.map (trV u).toLinearMap ↔
      X.map (trV v).toLinearMap = X := by
  constructor
  · intro h
    have := congrArg (fun Y => Y.map (trV (-u)).toLinearMap) h
    simp only [map_map_trV] at this
    rwa [show -u + (v + u) = v by abel, neg_add_cancel, trV_zero, AlgHom.toLinearMap_id,
      Submodule.map_id] at this
  · intro h
    rw [map_map_trV, add_comm, ← map_map_trV X v u, h]

theorem mem_of_phiM_zero (d : ℕ) (W' : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R))
    (B' : Finset (MvPolynomial (Fin g ⊕ Fin t) R))
    (piv' : MvPolynomial (Fin g ⊕ Fin t) R → ((Fin g ⊕ Fin t) →₀ ℕ))
    (hspan' : Submodule.span R (B' : Set (MvPolynomial (Fin g ⊕ Fin t) R)) = W')
    (hB' : ∀ b ∈ B', b.coeff (piv' b) = 1 ∧ (∀ b'' ∈ B', b'' ≠ b → b''.coeff (piv' b) = 0))
    (hB'd : ∀ b ∈ B', b.totalDegree ≤ d) (x : MvPolynomial (Fin g ⊕ Fin t) R)
    (hxd : x.totalDegree ≤ d) (h : ∀ m ∈ monD (Fin g ⊕ Fin t) d, phiM B' piv' m x = 0) :
    x ∈ W' := by
  by_contra hn
  obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hφW : ∀ y ∈ Submodule.span R (B' : Set (MvPolynomial (Fin g ⊕ Fin t) R)), φ y = 0 := by
    intro y hy
    rw [hspan'] at hy
    have : φ y ∈ W'.map φ := Submodule.mem_map_of_mem hy
    rwa [hφ2, Submodule.mem_bot] at this
  apply hφ1
  rw [dual_expand hB' hB'd φ hφW x hxd]
  exact Finset.sum_eq_zero fun m hm => by rw [h m hm, mul_zero]

/-- **The coset as a zero set.** For `W' = T_δ W`, `T_v W = W'` iff all `φ_m(T_v b)` vanish. -/
theorem coset_iff (d : ℕ) (W W' : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R))
    (hW : W ≤ restrictTotalDegree (Fin g ⊕ Fin t) R d)
    (B : Finset (MvPolynomial (Fin g ⊕ Fin t) R))
    (hspan : Submodule.span R (B : Set (MvPolynomial (Fin g ⊕ Fin t) R)) = W)
    (B' : Finset (MvPolynomial (Fin g ⊕ Fin t) R))
    (piv' : MvPolynomial (Fin g ⊕ Fin t) R → ((Fin g ⊕ Fin t) →₀ ℕ))
    (hspan' : Submodule.span R (B' : Set (MvPolynomial (Fin g ⊕ Fin t) R)) = W')
    (hB' : ∀ b ∈ B', b.coeff (piv' b) = 1 ∧ (∀ b'' ∈ B', b'' ≠ b → b''.coeff (piv' b) = 0))
    (hB'd : ∀ b ∈ B', b.totalDegree ≤ d)
    (δ : Fin g → R) (hδ : W.map (trV δ).toLinearMap = W') (v : Fin g → R) :
    (∀ b ∈ B, ∀ m ∈ monD (Fin g ⊕ Fin t) d, eval v (fpoly (phiM B' piv' m) b) = 0) ↔
      W.map (trV v).toLinearMap = W' := by
  constructor
  · intro h
    have hle : W.map (trV v).toLinearMap ≤ W' := by
      rw [Submodule.map_le_iff_le_comap, ← hspan, Submodule.span_le]
      intro b hb
      refine mem_of_phiM_zero d W' B' piv' hspan' hB' hB'd _ ?_ fun m hm => ?_
      · exact (totalDegree_trV_le v b).trans
          ((mem_restrictTotalDegree _ _ _).1 (hW (hspan ▸ Submodule.subset_span hb)))
      · rw [AlgHom.toLinearMap_apply, ← eval_fpoly]; exact h b hb m hm
    rw [← hδ] at hle ⊢
    have : FiniteDimensional R W := Submodule.finiteDimensional_of_le hW
    have hle' : W.map (trV δ).toLinearMap ≤ restrictTotalDegree (Fin g ⊕ Fin t) R d := by
      rw [Submodule.map_le_iff_le_comap]
      intro P hP
      exact trV_mem_restrict δ (hW hP)
    have : FiniteDimensional R (W.map (trV δ).toLinearMap) := Submodule.finiteDimensional_of_le hle'
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← (Submodule.equivMapOfInjective _ (trV_injective v) W).finrank_eq,
      ← (Submodule.equivMapOfInjective _ (trV_injective δ) W).finrank_eq]
  · intro h b hb m hm
    rw [eval_fpoly]
    refine phiM_vanish hB' m _ ?_
    rw [hspan', ← h]
    exact Submodule.mem_map_of_mem (hspan ▸ Submodule.subset_span hb)

theorem map_trV (σ : R →+* R) (u : Fin g → R) (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    MvPolynomial.map σ (trV u P) = trV (fun j => σ (u j)) (MvPolynomial.map σ P) := by
  have : (MvPolynomial.map σ).comp (trV (t := t) u).toRingHom =
      (trV (t := t) (fun j => σ (u j))).toRingHom.comp (MvPolynomial.map σ) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [trV]
    · rintro (j | k) <;> simp [trV]
  exact congrArg (fun φ : MvPolynomial (Fin g ⊕ Fin t) R →+* MvPolynomial (Fin g ⊕ Fin t) R => φ P) this

end Generic

/-! ## Heights -/

section Heights

open ZilberPink.Infra.FFHeight ZilberPinkLowDim.Sec9Proofs Filter
open scoped ENNReal Topology

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "𝔥" => frakH (stdHeight Fq Kb) M U
local notation "𝒦" => UPow Kb U

/-- Heights of the coefficients of the coset system (as `gens_coeff_le`, two bases). -/
theorem coset_coeff_le (hU : (U : Filter ℕ) ≤ cofinite) (hM : ∀ n, 0 < M n)
    (hMt : Tendsto M atTop atTop) {g t : ℕ} (d : ℕ)
    (B' : Finset (MvPolynomial (Fin g ⊕ Fin t) 𝒦))
    (piv' : MvPolynomial (Fin g ⊕ Fin t) 𝒦 → ((Fin g ⊕ Fin t) →₀ ℕ))
    (ε : ℝ≥0∞) (hε' : ∀ b ∈ B', ∀ m, 𝔥 (b.coeff m) ≤ ε)
    (b : MvPolynomial (Fin g ⊕ Fin t) 𝒦) (hbd : b.totalDegree ≤ d) (hε : ∀ m, 𝔥 (b.coeff m) ≤ ε)
    (m : (Fin g ⊕ Fin t) →₀ ℕ) (ν : Fin g →₀ ℕ) :
    𝔥 ((fpoly (phiM B' piv' m) b).coeff ν) ≤
      (((monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card : ℝ≥0∞) *
        ((monD (Fin g ⊕ Fin t) d).card + B'.card)) * ε := by
  classical
  have hint : ∀ z : ℤ, 𝔥 (z : 𝒦) = 0 := frakH_intCast (Fq := Fq) U M hU hMt
  have hc : ∀ μ, 𝔥 ((trGen b).coeff μ) ≤ ((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε := by
    intro μ
    have hb' : b = ∑ m' ∈ b.support, b.coeff m' • monomial m' (1 : 𝒦) := by
      conv_lhs => rw [b.as_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hb', map_sum, coeff_sum]
    refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
    have hterm : ∀ m' ∈ b.support, 𝔥 ((trGen (b.coeff m' • monomial m' (1 : 𝒦))).coeff μ) ≤ ε := by
      intro m' _
      rw [map_smul, coeff_smul, smul_eq_mul]
      refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
      obtain ⟨z, hz⟩ := coeff_trGen_monomial_int (R := 𝒦) m' μ
      rw [hz, hint, add_zero]
      exact hε m'
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact support_subset_monD hbd
  have hφ : ∀ e : (Fin g ⊕ Fin t) → ℕ,
      𝔥 (phiM B' piv' m (∏ i, X i ^ e i)) ≤ (B'.card : ℝ≥0∞) * ε := by
    intro e
    rw [phiM_apply]
    refine (frakH_sub_le U M hM _ _).trans ?_
    obtain ⟨z, hz⟩ := coeff_prod_X_pow_int (R := 𝒦) e m
    rw [hz, hint, zero_add]
    refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
    have hterm : ∀ b' ∈ B', 𝔥 ((∏ i, (X i : MvPolynomial (Fin g ⊕ Fin t) 𝒦) ^ e i).coeff (piv' b') *
        b'.coeff m) ≤ ε := by
      intro b' hb'
      refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
      obtain ⟨z', hz'⟩ := coeff_prod_X_pow_int (R := 𝒦) e (piv' b')
      rw [hz', hint, zero_add]
      exact hε' b' hb' m
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [fpoly, coeff_sum]
  refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
  have hterm : ∀ μ ∈ (trGen b).support, 𝔥 ((C ((trGen b).coeff μ *
      phiM B' piv' m (∏ i, X i ^ μ (Sum.inl i))) *
        ∏ j, (X j : MvPolynomial (Fin g) 𝒦) ^ μ (Sum.inr j)).coeff ν) ≤
      ((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε + (B'.card : ℝ≥0∞) * ε := by
    intro μ _
    rw [coeff_C_mul]
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    obtain ⟨z, hz⟩ := coeff_prod_X_pow_int (R := 𝒦) (fun j => μ (Sum.inr j)) ν
    rw [hz, hint, add_zero]
    exact (frakH_mul_le (Fq := Fq) U M hM _ _).trans (add_le_add (hc μ) (hφ _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((trGen b).support.card : ℝ≥0∞) ≤ (monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card := by
    exact_mod_cast Finset.card_le_card
      (support_subset_monD ((totalDegree_trGen_le b).trans hbd))
  calc ((trGen b).support.card : ℝ≥0∞) * (((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε +
        (B'.card : ℝ≥0∞) * ε)
      ≤ (monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card * (((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε +
        (B'.card : ℝ≥0∞) * ε) := by gcongr
    _ = _ := by ring

variable [IsAlgClosed Kb]

/-- The root bound for `𝔥` on `𝒦`. -/
theorem frakH_root_le (hM : ∀ n, 0 < M n) (b : ℕ → 𝒦) (D : ℕ) (hD : 0 < D) (hbD : b D = 1)
    (x : 𝒦) (hx : ∑ i ∈ Finset.range (D + 1), b i * x ^ i = 0) :
    𝔥 x ≤ ∑ i ∈ Finset.range D, 𝔥 (b i) := by
  classical
  choose β hβ using fun i => exists_mk U (b i)
  let β' : ℕ → ℕ → Kb := fun i => if i = D then fun _ => 1 else β i
  have hβ' : ∀ i, b i = WeakZilberPink.Ultraproduct.mk U _ (β' i) := by
    intro i
    by_cases hi : i = D
    · simp only [β', hi, if_true]
      rw [hbD, ← map_one (WeakZilberPink.Ultraproduct.mk U (fun _ : ℕ => Kb))]
      rfl
    · simp only [β', if_neg hi]; exact hβ i
  obtain ⟨a, rfl⟩ := exists_mk U x
  have hroot : ∀ᶠ n in (U : Filter ℕ), ∑ i ∈ Finset.range (D + 1), β' i n * a n ^ i = 0 := by
    rw [← WeakZilberPink.Ultraproduct.mk_eq_zero_iff]
    rw [← hx, show (fun n => ∑ i ∈ Finset.range (D + 1), β' i n * a n ^ i) =
      ∑ i ∈ Finset.range (D + 1), β' i * a ^ i from by ext n; simp [Finset.sum_apply], map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hβ' i, map_mul, map_pow]
  rw [frakH_mk]
  refine (seqHt_le_sum U M hM a _ β' (hroot.mono fun n hn =>
    stdH_root_le (fun i => β' i n) D hD (by simp [β']) (a n) hn)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hβ' i, frakH_mk]

theorem htProps_frakH (hM : ∀ n, 0 < M n) : UltraNull.HtProps (𝔥 : 𝒦 → ℝ≥0∞) where
  zero := frakH_zero (Fq := Fq) U M
  one := frakH_one (Fq := Fq) U M
  add := frakH_add_le (Fq := Fq) U M hM
  mul := frakH_mul_le (Fq := Fq) U M hM
  neg := frakH_neg (Fq := Fq) U M
  inv := frakH_inv (Fq := Fq) U M
  root := frakH_root_le U M hM

end Heights

/-! ## The assembled statement -/

section Core

open ZilberPink.Infra.FFHeight ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Draft Filter Topology
open scoped ENNReal

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "𝔥" => frakH (stdHeight Fq Kb) M U
local notation "𝒦" => UPow Kb U

/-- `σ I_N = T_{σ u_N - u_N} I_N` at the level of `𝓛`, from `σ I = I` and `I_N = T_{u_N} I`. -/
theorem image_map_idealW {g t : ℕ} (L : Subfield 𝒦) (d : ℕ) (x : Fin g → 𝒦) (a : Fin t → 𝒦)
    (σL : L ≃+* L)
    (hI : MvPolynomial.map (σL : L →+* L) '' (idealW U L d x a : Set (MvPolynomial (Fin g ⊕ Fin t) L)) =
      idealW U L d x a)
    (u : Fin g → L) :
    MvPolynomial.map (σL : L →+* L) '' (idealW U L d (fun j => x j - u j) a :
        Set (MvPolynomial (Fin g ⊕ Fin t) L)) =
      ((idealW U L d (fun j => x j - u j) a).map (trV (fun j => σL (u j) - u j)).toLinearMap :
        Set (MvPolynomial (Fin g ⊕ Fin t) L)) := by
  have hcomp : ∀ P : MvPolynomial (Fin g ⊕ Fin t) L,
      trV (fun j => σL (u j) - u j) (trV u P) = trV (fun j => σL (u j)) P := by
    intro P
    rw [← AlgHom.comp_apply, ← trV_add]
    congr 2
    funext j
    simp
  rw [idealW_sub U L d x a u]
  ext P
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, AlgHom.toLinearMap_apply]
  constructor
  · rintro ⟨Q, ⟨Q0, hQ0, rfl⟩, rfl⟩
    have h1 : MvPolynomial.map (σL : L →+* L) Q0 ∈ idealW U L d x a := by
      rw [← SetLike.mem_coe, ← hI]; exact ⟨Q0, hQ0, rfl⟩
    refine ⟨trV u (MvPolynomial.map (σL : L →+* L) Q0), ⟨_, h1, rfl⟩, ?_⟩
    rw [hcomp, map_trV]
    rfl
  · rintro ⟨_, ⟨Q0, hQ0, rfl⟩, rfl⟩
    have : Q0 ∈ MvPolynomial.map (σL : L →+* L) '' (idealW U L d x a : Set _) := by
      rw [hI]; exact hQ0
    obtain ⟨Q1, hQ1, rfl⟩ := this
    refine ⟨trV u Q1, ⟨Q1, hQ1, rfl⟩, ?_⟩
    rw [hcomp, map_trV]
    rfl

set_option maxHeartbeats 1600000 in
/-- **Small points on the cosets `δ_N + S_I`.** -/
theorem small_coset_core (hU : UltraSetting U M) {g t : ℕ} (L : Subfield 𝒦) (d : ℕ)
    (x : Fin g → 𝒦) (a : Fin t → 𝒦) (σL : L ≃+* L)
    (hI : MvPolynomial.map (σL : L →+* L) '' (idealW U L d x a : Set (MvPolynomial (Fin g ⊕ Fin t) L)) =
      idealW U L d x a)
    (u : ℕ → Fin g → L) (num : ((Fin g ⊕ Fin t) →₀ ℕ) → ℕ) (ε : ℕ → ℝ≥0∞)
    (hε : Tendsto ε atTop (𝓝 0))
    (hsmall : ∀ N (τ : L ≃+* L), (τ = RingEquiv.refl L ∨ τ = σL) → ∀ e ∈ echelonCoords U L num
      (MvPolynomial.map (τ : L →+* L) '' (idealW U L d (fun j => x j - u N j) a :
        Set (MvPolynomial (Fin g ⊕ Fin t) L))), 𝔥 e ≤ ε N) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ᶠ N in atTop, ∃ v : Fin g → 𝒦,
      (fun j => ((σL (u N j) : L) : 𝒦) - (u N j : 𝒦) - v j) ∈
        {v : Fin g → 𝒦 | (spanK U L (idealW U L d x a)).map (translV U v).toLinearMap =
          spanK U L (idealW U L d x a)} ∧
      ∀ j, 𝔥 (v j) ≤ η := by
  classical
  obtain ⟨hUc, hM, hMt⟩ := hU
  set I := idealW U L d x a with hIdef
  set WI := spanK U L I with hWIdef
  set R0 := (monD (Fin g ⊕ Fin t) d).card with hR0
  have hWIle : WI ≤ restrictTotalDegree (Fin g ⊕ Fin t) 𝒦 d := spanK_le U L d x a
  have hmaple : ∀ c : Fin g → 𝒦, WI.map (trV c).toLinearMap ≤ restrictTotalDegree (Fin g ⊕ Fin t) 𝒦 d := by
    intro c
    rw [Submodule.map_le_iff_le_comap]
    intro P hP
    exact trV_mem_restrict c (hWIle hP)
  have hmapid : MvPolynomial.map ((RingEquiv.refl L : L ≃+* L) : L →+* L) =
      RingHom.id (MvPolynomial (Fin g ⊕ Fin t) L) := by
    apply MvPolynomial.ringHom_ext <;> intro _ <;> simp
  -- per-`N` echelon data
  have key : ∀ N, ∃ (B B' : Finset (MvPolynomial (Fin g ⊕ Fin t) 𝒦))
      (piv' : MvPolynomial (Fin g ⊕ Fin t) 𝒦 → ((Fin g ⊕ Fin t) →₀ ℕ)),
      Submodule.span 𝒦 (B : Set (MvPolynomial (Fin g ⊕ Fin t) 𝒦)) =
        WI.map (trV (fun j => (u N j : 𝒦))).toLinearMap ∧
      (∀ b ∈ B, b.totalDegree ≤ d) ∧ (∀ b ∈ B, ∀ m, 𝔥 (b.coeff m) ≤ ε N) ∧ B.card ≤ R0 ∧
      Submodule.span 𝒦 (B' : Set (MvPolynomial (Fin g ⊕ Fin t) 𝒦)) =
        WI.map (trV (fun j => ((σL (u N j) : L) : 𝒦))).toLinearMap ∧
      (∀ b ∈ B', b.coeff (piv' b) = 1 ∧ (∀ b'' ∈ B', b'' ≠ b → b''.coeff (piv' b) = 0)) ∧
      (∀ b ∈ B', b.totalDegree ≤ d) ∧ (∀ b ∈ B', ∀ m, 𝔥 (b.coeff m) ≤ ε N) ∧ B'.card ≤ R0 := by
    intro N
    set uL : Fin g → L := u N with huL
    set IN := idealW U L d (fun j => x j - uL j) a with hINdef
    have hIN : IN = I.map (trV uL).toLinearMap := idealW_sub U L d x a uL
    set δL : Fin g → L := fun j => σL (uL j) - uL j with hδL
    have hS2 := image_map_idealW U L d x a σL hI uL
    have hfd : FiniteDimensional L IN :=
      Submodule.finiteDimensional_of_le (inf_le_left : IN ≤ restrictTotalDegree _ L d)
    have hle' : IN.map (trV δL).toLinearMap ≤ restrictTotalDegree (Fin g ⊕ Fin t) L d := by
      rw [Submodule.map_le_iff_le_comap]
      intro P hP
      exact trV_mem_restrict δL ((inf_le_left : IN ≤ restrictTotalDegree _ L d) hP)
    have hfd' : FiniteDimensional L (IN.map (trV δL).toLinearMap) :=
      Submodule.finiteDimensional_of_le hle'
    obtain ⟨BN, hBN⟩ := exists_isRedEch num IN
    obtain ⟨BN', hBN'⟩ := exists_isRedEch num (IN.map (trV δL).toLinearMap)
    have hBNs : ∀ b ∈ BN, ∀ m, 𝔥 ((b.coeff m : L) : 𝒦) ≤ ε N := by
      intro b hb m
      refine hsmall N _ (Or.inl rfl) _ ⟨BN, ?_, b, hb, m, rfl⟩
      refine ⟨?_, hBN.2⟩
      rw [hBN.1, hmapid, RingHom.coe_id, Set.image_id, Submodule.span_eq]
    have hBN's : ∀ b ∈ BN', ∀ m, 𝔥 ((b.coeff m : L) : 𝒦) ≤ ε N := by
      intro b hb m
      refine hsmall N _ (Or.inr rfl) _ ⟨BN', ?_, b, hb, m, rfl⟩
      refine ⟨?_, hBN'.2⟩
      rw [hBN'.1, hS2, Submodule.span_eq]
    obtain ⟨B, ⟨hspan, piv, hinj, hBp⟩, hBo⟩ := exists_isRedEch_map U L num IN BN hBN
    obtain ⟨B', ⟨hspan', piv', hinj', hBp'⟩, hB'o⟩ := exists_isRedEch_map U L num _ BN' hBN'
    have hWN : spanK U L IN = WI.map (trV (fun j => (uL j : 𝒦))).toLinearMap := by
      rw [hIN, spanK_map_trV]
    have hWN' : spanK U L (IN.map (trV δL).toLinearMap) =
        WI.map (trV (fun j => ((σL (uL j) : L) : 𝒦))).toLinearMap := by
      rw [spanK_map_trV, hWN, map_map_trV]
      congr 3
      funext j
      simp [hδL]
    replace hspan : Submodule.span 𝒦 (B : Set (MvPolynomial (Fin g ⊕ Fin t) 𝒦)) =
        WI.map (trV (fun j => (uL j : 𝒦))).toLinearMap := hspan.trans hWN
    replace hspan' : Submodule.span 𝒦 (B' : Set (MvPolynomial (Fin g ⊕ Fin t) 𝒦)) =
        WI.map (trV (fun j => ((σL (uL j) : L) : 𝒦))).toLinearMap := hspan'.trans hWN'
    have hBd : ∀ b ∈ B, b.totalDegree ≤ d := fun b hb =>
      (mem_restrictTotalDegree _ _ _).1 (hmaple _ (hspan ▸ Submodule.subset_span hb))
    have hB'd : ∀ b ∈ B', b.totalDegree ≤ d := fun b hb =>
      (mem_restrictTotalDegree _ _ _).1 (hmaple _ (hspan' ▸ Submodule.subset_span hb))
    refine ⟨B, B', piv', hspan, hBd, ?_, card_le_monD hinj (fun b hb => (hBp b hb).1) hBd,
      hspan', fun b hb => ⟨(hBp' b hb).1, (hBp' b hb).2.1⟩, hB'd, ?_,
      card_le_monD hinj' (fun b hb => (hBp' b hb).1) hB'd⟩
    · intro b hb m
      obtain ⟨b₀, hb₀, rfl⟩ := hBo b hb
      rw [coeff_map]
      exact hBNs b₀ hb₀ m
    · intro b hb m
      obtain ⟨b₀, hb₀, rfl⟩ := hB'o b hb
      rw [coeff_map]
      exact hBN's b₀ hb₀ m
  choose B B' piv' hspan hBd hBs hBc hspan' hBp' hB'd hB's hB'c using key
  -- the system of fixed shape
  let ι := ↥(monD (Fin g ⊕ Fin t) d) × Fin R0
  let Sys : ℕ → ι → MvPolynomial (Fin g) 𝒦 := fun N i =>
    if h : (i.2 : ℕ) < (B N).card then
      fpoly (phiM (B' N) (piv' N) i.1) (((B N).equivFin.symm ⟨i.2, h⟩ : ↥(B N)) : MvPolynomial _ 𝒦)
    else 0
  set C : ℝ≥0∞ := ((monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card : ℝ≥0∞) * (R0 + R0) with hC
  have hSysS : ∀ N i, (Sys N i).support ⊆ monD (Fin g) d := by
    intro N i
    simp only [Sys]
    split_ifs with h
    · exact support_subset_monD ((totalDegree_fpoly_le _ _).trans (hBd N _ (Subtype.prop _)))
    · simp
  have hSysC : ∀ N i m, 𝔥 ((Sys N i).coeff m) ≤ C * ε N := by
    intro N i m
    simp only [Sys]
    split_ifs with h
    · refine (coset_coeff_le U M hUc hM hMt d (B' N) (piv' N) (ε N) (hB's N) _
        (hBd N _ (Subtype.prop _)) (hBs N _ (Subtype.prop _)) i.1 m).trans ?_
      rw [hC]
      gcongr
      exact_mod_cast hB'c N
    · rw [show (0 : MvPolynomial (Fin g) 𝒦).coeff m = 0 from rfl, frakH_zero]; exact bot_le
  have hUle : (U : Filter ℕ) ≤ atTop := hUc.trans Nat.cofinite_eq_atTop.le
  have hCε : Tendsto (fun N => C * ε N) atTop (𝓝 0) := by
    have hCt : C ≠ ⊤ := by
      rw [hC]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩)
    simpa using ENNReal.Tendsto.const_mul hε (Or.inr hCt)
  have hcoef : ∀ i m, Tendsto (fun N => 𝔥 ((Sys N i).coeff m)) U (𝓝 0) := fun i m =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCε.mono_left hUle)
      (fun _ => bot_le) (fun N => hSysC N i m)
  -- the coset description
  have hWNle : ∀ N, WI.map (trV (fun j => (u N j : 𝒦))).toLinearMap ≤
      restrictTotalDegree (Fin g ⊕ Fin t) 𝒦 d := fun N => hmaple _
  set δ : ℕ → Fin g → 𝒦 := fun N j => ((σL (u N j) : L) : 𝒦) - (u N j : 𝒦) with hδ
  have hδmap : ∀ N, (WI.map (trV (fun j => (u N j : 𝒦))).toLinearMap).map (trV (δ N)).toLinearMap =
      WI.map (trV (fun j => ((σL (u N j) : L) : 𝒦))).toLinearMap := by
    intro N
    rw [map_map_trV]
    congr 3
    funext j
    simp [hδ]
  have hcos : ∀ N v, (∀ i, eval v (Sys N i) = 0) ↔
      (WI.map (trV (fun j => (u N j : 𝒦))).toLinearMap).map (trV v).toLinearMap =
        WI.map (trV (fun j => ((σL (u N j) : L) : 𝒦))).toLinearMap := by
    intro N v
    rw [← coset_iff d _ _ (hWNle N) (B N) (hspan N) (B' N) (piv' N) (hspan' N) (hBp' N) (hB'd N)
      (δ N) (hδmap N) v]
    constructor
    · intro h b hb m hm
      have h' := h (⟨m, hm⟩, ⟨((B N).equivFin ⟨b, hb⟩ : ℕ),
        lt_of_lt_of_le (Fin.isLt _) (hBc N)⟩)
      simp only [Sys] at h'
      rw [dif_pos (Fin.isLt _)] at h'
      simpa using h'
    · intro h i
      simp only [Sys]
      split_ifs with hi
      · exact h _ (Subtype.prop _) _ i.1.2
      · simp
  have hsol : ∀ᶠ N in (U : Filter ℕ), ∃ v : Fin g → 𝒦, ∀ i, eval v (Sys N i) = 0 :=
    Eventually.of_forall fun N => ⟨δ N, (hcos N (δ N)).2 (hδmap N)⟩
  obtain ⟨v, hv, hvt⟩ := UltraNull.small_solution U (htProps_frakH U M hM) (monD (Fin g) d) Sys
    hSysS hcoef hsol
  intro η hη
  have hev : ∀ᶠ N in (U : Filter ℕ), (∀ i, eval (v N) (Sys N i) = 0) ∧ ∀ j, 𝔥 (v N j) ≤ η :=
    hv.and (eventually_all.2 fun j => (hvt j).eventually (eventually_le_nhds hη))
  by_contra hcon
  rw [not_frequently] at hcon
  obtain ⟨N, hN1, hN2, hN3⟩ := ((hcon.filter_mono hUle).and hev).exists
  apply hN1
  refine ⟨v N, ?_, hN3⟩
  -- `δ_N - v_N ∈ S_I`
  have h1 := (hcos N (v N)).1 hN2
  set WN := WI.map (trV (fun j => (u N j : 𝒦))).toLinearMap with hWN
  have h2 : (WN.map (trV (v N)).toLinearMap).map (trV (δ N - v N)).toLinearMap =
      WN.map (trV (v N)).toLinearMap := by
    rw [map_map_trV, sub_add_cancel, hδmap N, h1]
  rw [stab_map_trV_iff, hWN, stab_map_trV_iff] at h2
  show WI.map (translV U _).toLinearMap = WI
  rw [translV_eq_trV]
  convert h2 using 4

end Core

end

end ZilberPinkLowDim.Sec9StabilizerCoset
