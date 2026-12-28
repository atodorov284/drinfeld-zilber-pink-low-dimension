module

public import DrinfeldZilberPinkLowDim.Infra.Sec7LocalGlobal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:truncation`(b) (Section 7 draft, `truncation_b`)

Proves `ZilberPinkLowDim.Sec7Draft.truncation_b` as `truncation_b_proof`, by the manuscript's
argument: choose `j` with `g_j(x) ≠ 0`; the Liouville inequality over the conjugates
(`Rigid.liouville_conj`), the ultrametric upper bound of each term (`Rigid.log_norm_evalKb_le`) and
the local height at `v` over the conjugates (`Rigid.sum_posLog_conj_le`) give
`#{σ : |g_j(σx)|_v < δ₀} log(1/δ₀) ≤ D M`, and `δ₀ = q^{-N}` with `N log q ≥ 4M`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPink.Infra.FFHeight

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A point outside the common zero set of the `g_j` is a non-zero of some `g_j`. -/
theorem exists_eval_ne_zero {n l : ℕ} (g : Fin l → MvPolynomial (Fin n) Kb) (x : Fin n → Kb)
    (hx : x ∉ MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) :
    ∃ j, MvPolynomial.eval x (g j) ≠ 0 := by
  by_contra h
  push Not at h
  apply hx
  intro p hp
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (MvPolynomial.eval x) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact h j
  have := hle hp
  rw [RingHom.mem_ker] at this
  exact this

/-- **`lem:truncation`(b).** -/
theorem truncation_b_proof (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (A : Set (Fin G.n → Kb)) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (h₀ : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ (∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) ∧
      ∀ x : Fin G.n → Kb, x ∉ A → hhat G x ≤ h₀ →
        3 * sepDeg K x ≤ 4 * {x' | x' ∈ conjSet K x ∧
          ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard := by
  classical
  have : FiniteDimensional (RatFunc Fq) K := hK.1
  obtain ⟨c, hc0, hc⟩ := sum_posLog_conj_le (Ki := Ki) K
  obtain ⟨C, hC0, hC⟩ := stdHeight_le_of_hhat_le G
  choose cL hcL0 hcL using fun j => liouville_conj (Ki := Ki) K (g j) (hgK j)
  choose cU hcU0 hcU using fun j => log_norm_evalKb_le (Ki := Ki) (g j)
  set H : ℝ := |h₀| + C with hH
  have hH0 : 0 ≤ H := by positivity
  set cLs : ℝ := ∑ j, cL j
  set cUs : ℝ := ∑ j, cU j
  have hcLs0 : 0 ≤ cLs := Finset.sum_nonneg fun j _ => hcL0 j
  have hcUs0 : 0 ≤ cUs := Finset.sum_nonneg fun j _ => hcU0 j
  have hcLj : ∀ j, cL j ≤ cLs := fun j =>
    Finset.single_le_sum (fun j _ => hcL0 j) (Finset.mem_univ j)
  have hcUj : ∀ j, cU j ≤ cUs := fun j =>
    Finset.single_le_sum (fun j _ => hcU0 j) (Finset.mem_univ j)
  set M : ℝ := 1 + cLs * (1 + G.n * H) + cUs + cUs * (G.n * (c * (1 + H))) with hM
  have hM0 : 0 < M := by positivity
  -- `t = θ`, `|θ| = q > 1`
  set t : Ki := algebraMap (RatFunc Fq) Ki RatFunc.X with ht
  have hq : (1 : ℝ) < Fintype.card Fq := one_lt_card Fq
  have htn : ‖t‖ = Fintype.card Fq := CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hlogq : 0 < Real.log (Fintype.card Fq) := Real.log_pos hq
  set N : ℕ := ⌈4 * M / Real.log (Fintype.card Fq)⌉₊ with hN
  have hNM : 4 * M ≤ N * Real.log (Fintype.card Fq) := by
    rw [← div_le_iff₀ hlogq]; exact Nat.le_ceil _
  set δ₀ : ℝ := ‖algebraMap (RatFunc Fq) Ki ((RatFunc.X ^ N)⁻¹)‖ with hδ₀
  have hδ₀eq : δ₀ = ((Fintype.card Fq : ℝ) ^ N)⁻¹ := by
    rw [hδ₀, map_inv₀, map_pow, norm_inv, norm_pow, ← ht, htn]
  have hδ₀pos : 0 < δ₀ := by rw [hδ₀eq]; positivity
  have hlogδ : Real.log δ₀ = -(N * Real.log (Fintype.card Fq)) := by
    rw [hδ₀eq, Real.log_inv, Real.log_pow]
  refine ⟨δ₀, hδ₀pos, ⟨(RatFunc.X ^ N)⁻¹, inv_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero), rfl⟩,
    fun x hxA hx => ?_⟩
  rw [hgA] at hxA
  obtain ⟨j, hj⟩ := exists_eval_ne_zero g x hxA
  by_cases hfin : (conjSet K x).Finite
  swap
  · rw [← ncard_conjSet K x, Set.Infinite.ncard hfin]
    exact Nat.zero_le _
  set T := hfin.toFinset with hT
  have hTset : (↑T : Set (Fin G.n → Kb)) = conjSet K x := by rw [hT, Set.Finite.coe_toFinset]
  have hTc : T.card = sepDeg K x := by
    rw [← ncard_conjSet K x, Set.ncard_eq_toFinset_card _ hfin]
  set D : ℕ := sepDeg K x with hD
  have hmemT : ∀ x' ∈ T, x' ∈ conjSet K x := fun x' hx' => by rw [← hTset]; exact hx'
  have hne : ∀ x' ∈ T, evalKb (Ki := Ki) (g j) (embPt x') ≠ 0 := fun x' hx' =>
    conj_eval_ne_zero K (g j) (hgK j) x x' (hmemT x' hx') hj
  set f : (Fin G.n → Kb) → ℝ := fun x' => Real.log ‖evalKb (Ki := Ki) (g j) (embPt x')‖
  set U : (Fin G.n → Kb) → ℝ := fun x' =>
    cUs + cUs * ∑ i, logPlus ‖embPt (Ki := Ki) x' i‖
  have hU0 : ∀ x', 0 ≤ U x' := fun x' =>
    add_nonneg hcUs0 (mul_nonneg hcUs0 (Finset.sum_nonneg fun i _ => le_max_left _ _))
  have hfU : ∀ x' ∈ T, f x' ≤ U x' := fun x' hx' => by
    refine (hcU j _ (hne x' hx')).trans ?_
    have hs : 0 ≤ ∑ i, logPlus ‖embPt (Ki := Ki) x' i‖ :=
      Finset.sum_nonneg fun i _ => le_max_left _ _
    exact add_le_add (hcUj j) (mul_le_mul_of_nonneg_right (hcUj j) hs)
  -- the bad conjugates
  set Bad := T.filter fun x' => ‖evalKb (Ki := Ki) (g j) (embPt x')‖ < δ₀ with hBad
  have hbadf : ∀ x' ∈ Bad, f x' ≤ Real.log δ₀ := fun x' hx' => by
    obtain ⟨hxT, hlt⟩ := Finset.mem_filter.mp hx'
    exact Real.log_le_log (norm_pos_iff.mpr (hne x' hxT)) hlt.le
  have hsumU : ∑ x' ∈ T, U x' ≤ D * (cUs + cUs * (G.n * (c * (1 + H)))) := by
    have hi : ∀ i : Fin G.n, ∑ x' ∈ T, logPlus ‖embPt (Ki := Ki) x' i‖ ≤ D * (c * (1 + H)) :=
      fun i => by
        refine (hc G.n x i T (by rw [hTset])).trans ?_
        have := hC x h₀ hx i
        have : stdHeight Fq Kb (x i) ≤ H := this.trans (by rw [hH]; linarith [le_abs_self h₀])
        rw [mul_comm c, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc0)
          (Nat.cast_nonneg _)
    have : ∑ x' ∈ T, U x' = D * cUs + cUs * ∑ i, ∑ x' ∈ T, logPlus ‖embPt (Ki := Ki) x' i‖ := by
      simp only [U, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hTc, Finset.sum_comm]
    rw [this]
    have h2 : cUs * ∑ i, ∑ x' ∈ T, logPlus ‖embPt (Ki := Ki) x' i‖ ≤
        cUs * (G.n * (D * (c * (1 + H)))) := by
      apply mul_le_mul_of_nonneg_left _ hcUs0
      calc ∑ i, ∑ x' ∈ T, logPlus ‖embPt (Ki := Ki) x' i‖ ≤ ∑ _i : Fin G.n, (D * (c * (1 + H))) :=
            Finset.sum_le_sum fun i _ => hi i
        _ = G.n * (D * (c * (1 + H))) := by simp
    nlinarith
  have hlow : -(cLs * D * (1 + G.n * H)) ≤ ∑ x' ∈ T, f x' := by
    refine le_trans ?_ (hcL j x T hTset hj)
    have hs : ∑ i, stdHeight Fq Kb (x i) ≤ G.n * H := by
      calc ∑ i, stdHeight Fq Kb (x i) ≤ ∑ _i : Fin G.n, H := Finset.sum_le_sum fun i _ =>
            (hC x h₀ hx i).trans (by rw [hH]; linarith [le_abs_self h₀])
        _ = G.n * H := by simp
    have hs0 : 0 ≤ ∑ i, stdHeight Fq Kb (x i) := Finset.sum_nonneg fun i _ => stdHeight_nonneg' _
    rw [neg_le_neg_iff]
    have : cL j * D * (1 + ∑ i, stdHeight Fq Kb (x i)) ≤ cLs * D * (1 + G.n * H) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (hcLj j) (Nat.cast_nonneg _)) (by linarith)
        (by linarith) (mul_nonneg hcLs0 (Nat.cast_nonneg _))
    exact this
  have hup : ∑ x' ∈ T, f x' ≤ Bad.card * Real.log δ₀ + ∑ x' ∈ T, U x' := by
    rw [← Finset.sum_filter_add_sum_filter_not T
      (fun x' => ‖evalKb (Ki := Ki) (g j) (embPt x')‖ < δ₀)]
    refine add_le_add ?_ ?_
    · rw [← hBad, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ hbadf
    · refine le_trans (Finset.sum_le_sum fun x' hx' => hfU x' (Finset.mem_filter.mp hx').1) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x' _ _ => hU0 x')
  have hBadc : (Bad.card : ℝ) * (N * Real.log (Fintype.card Fq)) ≤ D * M := by
    rw [hlogδ] at hup
    rw [hM]
    nlinarith
  have hBad4 : (Bad.card : ℝ) * 4 ≤ D := by
    have h1 : (Bad.card : ℝ) * (4 * M) ≤ D * M :=
      hBadc.trans' (mul_le_mul_of_nonneg_left hNM (Nat.cast_nonneg _))
    nlinarith
  -- the good conjugates
  have hsubset : (↑(T \ Bad) : Set (Fin G.n → Kb)) ⊆ {x' | x' ∈ conjSet K x ∧
      ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖} := by
    intro x' hx'
    rw [Finset.mem_coe, Finset.mem_sdiff] at hx'
    refine ⟨hmemT x' hx'.1, j, ?_⟩
    by_contra hlt
    exact hx'.2 (Finset.mem_filter.mpr ⟨hx'.1, lt_of_not_ge hlt⟩)
  have hfin' : {x' | x' ∈ conjSet K x ∧
      ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.Finite := hfin.subset fun _ h => h.1
  have hle := Set.ncard_le_ncard hsubset hfin'
  rw [Set.ncard_coe_finset] at hle
  have hsd : T.card ≤ (T \ Bad).card + Bad.card := by
    have := Finset.le_card_sdiff Bad T; omega
  have hsdR : (T.card : ℝ) ≤ (T \ Bad).card + Bad.card := by exact_mod_cast hsd
  rw [hTc] at hsdR
  have hleR : ((T \ Bad).card : ℝ) ≤ ({x' | x' ∈ conjSet K x ∧
      ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard : ℝ) := by exact_mod_cast hle
  have : (3 * D : ℝ) ≤ 4 * ({x' | x' ∈ conjSet K x ∧
      ∃ j, δ₀ ≤ ‖evalKb (g j) (embPt (Ki := Ki) x')‖}.ncard : ℝ) := by linarith
  exact_mod_cast this

end

end ZilberPinkLowDim.Sec7Proofs
