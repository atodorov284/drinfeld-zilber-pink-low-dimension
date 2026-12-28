module

public import DrinfeldZilberPinkLowDim.Infra.Sec7LocalGlobal
public import DrinfeldZilberPinkLowDim.Proofs.SmallLog

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:smalllog`, third sentence (Section 7 draft, `smalllog_half`)

Proves `ZilberPinkLowDim.Sec7Draft.smalllog_half` as `smalllog_half_proof`, by the manuscript's
Markov argument: for each coordinate `j` at most `D/(2n)` conjugates have `|σ x_j|_v > R`
(`Rigid.sum_posLog_conj_le`, the local height at `v` over the conjugates, sorried standard fact),
and the remaining conjugates have reduced logarithms of absolute value `≤ R` coordinatewise
(`smalllog_exists_proof`).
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

/-- A conjugate all of whose coordinates have absolute value `≤ R` has a logarithm of absolute value
`≤ R` (reduced logarithms coordinatewise, `lem:smalllog`, second sentence). -/
theorem exists_small_log (x' : Fin G.n → Kb) (R : ℝ) (h : ∀ j, ‖embPt (Ki := Ki) x' j‖ ≤ R) :
    ∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R := by
  choose z hz hzw _ using fun i => smalllog_exists_proof G i (embPt (Ki := Ki) x' i)
  exact ⟨z, funext fun i => hz i, fun i => (hzw i).trans (h i)⟩

/-- **`lem:smalllog`, third sentence.** -/
theorem smalllog_half_proof (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (h₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Fin G.n → Kb, hhat G x ≤ h₀ →
      sepDeg K x ≤ 2 * {x' | x' ∈ conjSet K x ∧
        ∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ R}.ncard := by
  classical
  have : FiniteDimensional (RatFunc Fq) K := hK.1
  obtain ⟨c, hc0, hc⟩ := sum_posLog_conj_le (Ki := Ki) K
  obtain ⟨C, hC0, hC⟩ := stdHeight_le_of_hhat_le G
  set B : ℝ := c * (1 + |h₀| + C) with hB
  have hB0 : 0 ≤ B := mul_nonneg hc0 (by positivity)
  set L : ℝ := 2 * (G.n : ℝ) * B + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨Real.exp L, Real.exp_pos _, fun x hx => ?_⟩
  by_cases hfin : (conjSet K x).Finite
  swap
  · rw [← ncard_conjSet K x, Set.Infinite.ncard hfin]
    exact Nat.zero_le _
  set T := hfin.toFinset with hT
  have hTc : T.card = sepDeg K x := by
    rw [← ncard_conjSet K x, Set.ncard_eq_toFinset_card _ hfin]
  set D : ℕ := sepDeg K x with hD
  let Bad : Fin G.n → Finset (Fin G.n → Kb) := fun j =>
    T.filter fun x' => Real.exp L < ‖embPt (Ki := Ki) x' j‖
  have hBad : ∀ j, ((Bad j).card : ℝ) * L ≤ D * B := by
    intro j
    have hsub : (↑(Bad j) : Set (Fin G.n → Kb)) ⊆ conjSet K x := fun x' hx' => by
      have := (Finset.mem_filter.mp hx').1
      rwa [hT, Set.Finite.mem_toFinset] at this
    have h1 := hc G.n x j (Bad j) hsub
    have h2 : ((Bad j).card : ℝ) * L ≤ ∑ x' ∈ Bad j, logPlus ‖algebraMap Kb Ki (x' j)‖ := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x' hx' => ?_
      have hlt := (Finset.mem_filter.mp hx').2
      have : L < Real.log ‖algebraMap Kb Ki (x' j)‖ := by
        rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hlt)]
        exact hlt
      exact (le_of_lt this).trans (le_max_right _ _)
    have h3 : stdHeight Fq Kb (x j) ≤ |h₀| + C := (hC x h₀ hx j).trans (by linarith [le_abs_self h₀])
    have h4 : c * (D : ℝ) * (1 + stdHeight Fq Kb (x j)) ≤ D * B := by
      rw [hB, mul_comm c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hc0) (by positivity)
    linarith
  let BadU : Finset (Fin G.n → Kb) := Finset.univ.biUnion Bad
  have hBadU : (BadU.card : ℝ) * 2 ≤ D := by
    have hcard : (BadU.card : ℝ) ≤ ∑ j, ((Bad j).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum : (∑ j, ((Bad j).card : ℝ)) * L ≤ G.n * (D * B) := by
      rw [Finset.sum_mul]
      calc ∑ j, ((Bad j).card : ℝ) * L ≤ ∑ _j : Fin G.n, (D * B) := Finset.sum_le_sum fun j _ => hBad j
        _ = G.n * (D * B) := by simp
    have hDB : (G.n : ℝ) * (D * B) * 2 ≤ D * L := by
      rw [hL]; nlinarith [hB0, (Nat.cast_nonneg D : (0 : ℝ) ≤ D), (Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
    have : (BadU.card : ℝ) * 2 * L ≤ D * L := by nlinarith
    exact le_of_mul_le_mul_right this hL0
  let Good := T \ BadU
  have hGood : (D : ℝ) ≤ 2 * Good.card := by
    have h := Finset.le_card_sdiff BadU T
    have : (T.card : ℝ) - BadU.card ≤ Good.card := by
      have : T.card ≤ (T \ BadU).card + BadU.card := by omega
      have : (T.card : ℝ) ≤ Good.card + BadU.card := by exact_mod_cast this
      linarith
    rw [hTc] at this
    linarith
  have hsubset : (↑Good : Set (Fin G.n → Kb)) ⊆ {x' | x' ∈ conjSet K x ∧
      ∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ Real.exp L} := by
    intro x' hx'
    rw [Finset.mem_coe, Finset.mem_sdiff] at hx'
    refine ⟨by rw [← Set.Finite.mem_toFinset hfin]; exact hx'.1, exists_small_log G x' _ fun j => ?_⟩
    by_contra hlt
    exact hx'.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hx'.1, lt_of_not_ge hlt⟩⟩)
  have hfin' : {x' | x' ∈ conjSet K x ∧
      ∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ Real.exp L}.Finite :=
    hfin.subset fun _ h => h.1
  have hle := Set.ncard_le_ncard hsubset hfin'
  rw [Set.ncard_coe_finset] at hle
  have : (D : ℝ) ≤ 2 * ({x' | x' ∈ conjSet K x ∧
      ∃ z : Fin G.n → Ki, G.expPt Ki z = embPt x' ∧ ∀ i, ‖z i‖ ≤ Real.exp L}.ncard : ℝ) :=
    hGood.trans (by gcongr)
  exact_mod_cast this

end

end ZilberPinkLowDim.Sec7Proofs
