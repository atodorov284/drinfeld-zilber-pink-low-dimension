module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Infra.Sec7ConjHeight
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
import all Mathlib.Basic.Real.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 7: local heights at `v` summed over conjugates (statement-first)

Infrastructure for `lem:smalllog` (third sentence) and `lem:truncation`(b) of *The Zilber-Pink
Conjecture for Drinfeld Modules in Low Dimension* (`StatementSec7Draft.smalllog_half`,
`truncation_b`). The manuscript uses: "the `D` embeddings over `K` through `v` carry equal weights in
the local height at `v`", and the product formula on `K(x)`. Here the embeddings through `v` are the
conjugates `x' ∈ conjSet K x` composed with the fixed `k̄ → Ki` (deviation E1).

* `sum_posLog_conj_le` (proved, via `Infra/Sec7ConjHeight.lean`): `∑_σ log⁺ |σ x_j|_v ≤ c D (1 + h(x_j))`. Proof: the
  places `w | v` of `L = K(x)` correspond to the `K`-embeddings `L → C_∞` modulo
  `Aut(\overline{K_v}/K_v)`, each with weight `[L_w : K_v]`, so the sum over the `[L:K]_sep`
  distinct embeddings is `[L:K]_insep^{-1} ∑_{w | v} [L_w : K_v] log⁺|y|_w ≤ [L:K]_sep [K:k] h(y)`
  (normalization `|θ| = q`).
* `liouville_conj` (proved, via `Infra/Sec7ConjHeight.lean`; no product formula needed: apply the
  upper bound to `g(x)⁻¹`): for `g` with coefficients in `K` and `g(x) ≠ 0`,
  `∑_σ log |g(σx)|_v ≥ -c_g D (1 + ∑_i h(x_i))`. Proof: product formula on `L` and
  `h(g(x)) ≤ c_g (1 + ∑_i h(x_i))`.
* `log_norm_evalKb_le` (proved): `log |g(y)| ≤ c_g + c_g ∑_i log⁺ |y_i|`.
* Proved: `stdHeight_nonneg'`, `stdHeight_le_of_hhat_le` (from `ĥ = h + O(1)`),
  `conj_eval_ne_zero` (conjugates of a nonzero value of `g` are nonzero).
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPink.Infra.FFHeight

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `log⁺ t = max(0, log t)`. -/
abbrev logPlus (t : ℝ) : ℝ := max 0 (Real.log t)

/-- **Local height at `v` over the conjugates** (see the module docstring). -/
theorem sum_posLog_conj_le (K : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (x : Fin n → Kb) (j : Fin n) (S : Finset (Fin n → Kb)),
      (↑S : Set (Fin n → Kb)) ⊆ conjSet K x →
      ∑ x' ∈ S, logPlus ‖algebraMap Kb Ki (x' j)‖ ≤
        c * sepDeg K x * (1 + stdHeight Fq Kb (x j)) := by
  refine ⟨Module.finrank (RatFunc Fq) K, Nat.cast_nonneg _, fun n x j S hS => ?_⟩
  have hfin := conjSet_finite K x
  have hA := sum_conjSet_comp K x (fun x' => x' j) (fun _ _ => rfl)
    (fun y => logPlus ‖algebraMap Kb Ki y‖)
  have hB := sum_conj1_logPlus_le (Ki := Ki) K (x j)
  have h1 : ∑ x' ∈ S, logPlus ‖algebraMap Kb Ki (x' j)‖ ≤
      ∑ x' ∈ hfin.toFinset, logPlus ‖algebraMap Kb Ki (x' j)‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => hfin.mem_toFinset.mpr (hS ha))
      (fun _ _ _ => le_max_left _ _)
  have hm : (1 : ℝ) ≤ (conj1 K (x j)).ncard := by exact_mod_cast one_le_ncard_conj1 K (x j)
  rw [ncard_conjSet] at hA
  have hh := stdHeight_nonneg (Fq := Fq) (Kb := Kb) (x j)
  have hN : (0 : ℝ) ≤ sepDeg K x := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ Module.finrank (RatFunc Fq) K := Nat.cast_nonneg _
  set F := ∑ x' ∈ hfin.toFinset, logPlus ‖algebraMap Kb Ki (x' j)‖
  set m : ℝ := ((conj1 K (x j)).ncard : ℝ)
  have hF : F ≤ sepDeg K x * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (x j) := by
    have h2 : m * F ≤ m * (sepDeg K x * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (x j)) := by
      rw [hA]
      calc (sepDeg K x : ℝ) * ∑ y' ∈ (conj1_finite K (x j)).toFinset,
            logPlus ‖algebraMap Kb Ki y'‖
          ≤ sepDeg K x * (Module.finrank (RatFunc Fq) K * m * stdHeight Fq Kb (x j)) :=
            mul_le_mul_of_nonneg_left hB hN
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (by linarith)
  have : (sepDeg K x : ℝ) * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (x j) ≤
      Module.finrank (RatFunc Fq) K * sepDeg K x * (1 + stdHeight Fq Kb (x j)) := by
    nlinarith [mul_nonneg hc hN]
  linarith

/-- **Liouville inequality over the conjugates.** -/
theorem liouville_conj (K : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K] {n : ℕ} (g : MvPolynomial (Fin n) Kb)
    (hgK : ∀ e, g.coeff e ∈ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : Fin n → Kb) (S : Finset (Fin n → Kb)),
      (↑S : Set (Fin n → Kb)) = conjSet K x → MvPolynomial.eval x g ≠ 0 →
      -(c * sepDeg K x * (1 + ∑ i, stdHeight Fq Kb (x i))) ≤
        ∑ x' ∈ S, Real.log ‖evalKb (Ki := Ki) g (embPt x')‖ := by
  obtain ⟨cg, hcg, hg⟩ := stdHeight_eval_le (Fq := Fq) g
  refine ⟨Module.finrank (RatFunc Fq) K * cg, mul_nonneg (Nat.cast_nonneg _) hcg,
    fun x S hS hx => ?_⟩
  have hfin := conjSet_finite K x
  have hSeq : S = hfin.toFinset := by ext a; simp [← hS]
  subst hSeq
  set f : (Fin n → Kb) → Kb := fun x' => MvPolynomial.eval x' g
  have hf : ∀ (τ : Kb ≃ₐ[K] Kb) (x' : Fin n → Kb), f (fun i => τ (x' i)) = τ (f x') :=
    fun τ x' => eval_conj_aux K g hgK τ x'
  have hA := sum_conjSet_comp K x f hf (fun y => Real.log ‖algebraMap Kb Ki y‖)
  have hB := sum_conj1_log_ge (Ki := Ki) K (f x)
  have hL : ∑ x' ∈ hfin.toFinset, Real.log ‖evalKb (Ki := Ki) g (embPt x')‖ =
      ∑ x' ∈ hfin.toFinset, Real.log ‖algebraMap Kb Ki (f x')‖ :=
    Finset.sum_congr rfl fun x' _ => by rw [evalKb_embPt_aux]
  rw [hL]
  have hm : (1 : ℝ) ≤ (conj1 K (f x)).ncard := by exact_mod_cast one_le_ncard_conj1 K (f x)
  rw [ncard_conjSet] at hA
  have hN : (0 : ℝ) ≤ sepDeg K x := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ Module.finrank (RatFunc Fq) K := Nat.cast_nonneg _
  have hgx := hg x
  have hh := stdHeight_nonneg (Fq := Fq) (Kb := Kb) (f x)
  set F := ∑ x' ∈ hfin.toFinset, Real.log ‖algebraMap Kb Ki (f x')‖
  set m : ℝ := ((conj1 K (f x)).ncard : ℝ)
  have hF : -(sepDeg K x * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (f x)) ≤ F := by
    have h2 : m * -(sepDeg K x * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (f x)) ≤
        m * F := by
      rw [hA]
      calc m * -(sepDeg K x * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (f x))
          = sepDeg K x * -(Module.finrank (RatFunc Fq) K * m * stdHeight Fq Kb (f x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hB hN
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hS0 : 0 ≤ ∑ i, stdHeight Fq Kb (x i) :=
    Finset.sum_nonneg fun i _ => stdHeight_nonneg (Fq := Fq) (Kb := Kb) (x i)
  have : (sepDeg K x : ℝ) * Module.finrank (RatFunc Fq) K * stdHeight Fq Kb (f x) ≤
      Module.finrank (RatFunc Fq) K * cg * sepDeg K x * (1 + ∑ i, stdHeight Fq Kb (x i)) := by
    have := mul_le_mul_of_nonneg_left hgx (mul_nonneg hN hc)
    nlinarith
  linarith

omit [IsUltrametricDist Ki] in
theorem log_max_one_eq (t : ℝ) (ht : 0 ≤ t) : Real.log (max 1 t) = logPlus t := by
  rcases le_total 1 t with h | h
  · rw [max_eq_right h, logPlus, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, logPlus, max_eq_left (Real.log_nonpos ht h)]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] [Algebra (RatFunc Fq) Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
/-- **Upper bound for a polynomial value**: `log |g(y)| ≤ c + c ∑_i log⁺ |y_i|`. -/
theorem log_norm_evalKb_le {n : ℕ} (g : MvPolynomial (Fin n) Kb) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ y : Fin n → Ki, evalKb g y ≠ 0 →
      Real.log ‖evalKb g y‖ ≤ c + c * ∑ i, logPlus ‖y i‖ := by
  classical
  set B : ℝ := ∑ d ∈ g.support, ‖algebraMap Kb Ki (g.coeff d)‖
  set D : ℕ := ∑ d ∈ g.support, ∑ i, d i
  have hD : ∀ d ∈ g.support, ∀ i, d i ≤ D := fun d hd i =>
    (Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun d : Fin n →₀ ℕ => ∑ i, d i) (fun _ _ => Nat.zero_le _) hd)
  refine ⟨max (Real.log B) 0 + D, by positivity, fun y hy => ?_⟩
  set M : Fin n → ℝ := fun i => max 1 ‖y i‖
  have hM1 : ∀ i, 1 ≤ M i := fun i => le_max_left _ _
  have hbound : ‖evalKb g y‖ ≤ B * ∏ i, M i ^ D := by
    unfold evalKb
    rw [MvPolynomial.eval₂_eq']
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    calc ‖y i‖ ^ d i ≤ M i ^ d i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ M i ^ D := pow_le_pow_right₀ (hM1 i) (hD d hd i)
  have hpos : 0 < ‖evalKb g y‖ := norm_pos_iff.mpr hy
  have hP : 0 < ∏ i, M i ^ D := Finset.prod_pos fun i _ => pow_pos (lt_of_lt_of_le one_pos (hM1 i)) _
  have hB : 0 < B := by
    by_contra hB
    push Not at hB
    have := hbound.trans (mul_nonpos_of_nonpos_of_nonneg hB hP.le)
    linarith
  have hlog : Real.log ‖evalKb g y‖ ≤ Real.log B + D * ∑ i, logPlus ‖y i‖ := by
    refine (Real.log_le_log hpos hbound).trans (le_of_eq ?_)
    rw [Real.log_mul hB.ne' hP.ne', Real.log_prod (fun i _ => (pow_pos
      (lt_of_lt_of_le one_pos (hM1 i)) _).ne'), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, log_max_one_eq _ (norm_nonneg _)]
  have hs : 0 ≤ ∑ i, logPlus ‖y i‖ := Finset.sum_nonneg fun i _ => le_max_left _ _
  have h1 : Real.log B ≤ max (Real.log B) 0 + D := by
    have := le_max_left (Real.log B) 0
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    linarith
  have h2 : (D : ℝ) * ∑ i, logPlus ‖y i‖ ≤ (max (Real.log B) 0 + D) * ∑ i, logPlus ‖y i‖ :=
    mul_le_mul_of_nonneg_right (by have := le_max_right (Real.log B) 0; linarith) hs
  linarith

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem stdHeight_nonneg' (x : Kb) : 0 ≤ stdHeight Fq Kb x := by
  let : Algebra Fq Kb :=
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact absLogHeight_nonneg (TauCeti.IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) x

omit [IsAlgClosed Kb] in
/-- A bound on the canonical height bounds the standard heights of all coordinates. -/
theorem stdHeight_le_of_hhat_le (G : ProdModule Fq Kb) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin G.n → Kb) (h₀ : ℝ), hhat G x ≤ h₀ → ∀ i,
      stdHeight Fq Kb (x i) ≤ h₀ + C := by
  choose C hC using fun i => exists_abs_canHeight_sub_stdHeight_le (G.φ i)
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun x h₀ hx i => ?_⟩
  have hlow : ∀ j, stdHeight Fq Kb (x j) - |C j| ≤ canHeight (G.φ j) (x j) := fun j => by
    have := (abs_le.mp (hC j (x j))).1
    have := le_abs_self (C j)
    linarith
  have hsum : canHeight (G.φ i) (x i) + ∑ j ∈ Finset.univ.erase i, canHeight (G.φ j) (x j) ≤ h₀ := by
    rw [Finset.add_sum_erase _ (fun j => canHeight (G.φ j) (x j)) (Finset.mem_univ i)]
    exact hx
  have hrest : ∑ j ∈ Finset.univ.erase i, (-|C j|) ≤
      ∑ j ∈ Finset.univ.erase i, canHeight (G.φ j) (x j) :=
    Finset.sum_le_sum fun j _ => by
      have := hlow j
      have := stdHeight_nonneg' (Fq := Fq) (x j)
      linarith
  have hCi : |C i| + ∑ j ∈ Finset.univ.erase i, |C j| = ∑ j, |C j| :=
    Finset.add_sum_erase _ _ (Finset.mem_univ i)
  rw [Finset.sum_neg_distrib] at hrest
  have := hlow i
  linarith

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] in
/-- The value of `g` (coefficients in `K`) at a conjugate `τ x` is `τ (g x)`. -/
theorem eval_conj (K : IntermediateField (RatFunc Fq) Kb) {n : ℕ} (g : MvPolynomial (Fin n) Kb)
    (hgK : ∀ e, g.coeff e ∈ K) (τ : Kb ≃ₐ[K] Kb) (x : Fin n → Kb) :
    MvPolynomial.eval (fun i => τ (x i)) g = τ (MvPolynomial.eval x g) := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  simp only [map_sum, MvPolynomial.eval_monomial, map_mul, map_finsuppProd, map_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  exact (τ.commutes ⟨g.coeff e, hgK e⟩).symm

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] in
theorem evalKb_embPt {n : ℕ} (g : MvPolynomial (Fin n) Kb) (x : Fin n → Kb) :
    evalKb (Ki := Ki) g (embPt x) = algebraMap Kb Ki (MvPolynomial.eval x g) := by
  unfold evalKb
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
  rfl

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] in
/-- Conjugates of a nonzero value of `g` (coefficients in `K`) are nonzero. -/
theorem conj_eval_ne_zero (K : IntermediateField (RatFunc Fq) Kb) {n : ℕ}
    (g : MvPolynomial (Fin n) Kb) (hgK : ∀ e, g.coeff e ∈ K) (x x' : Fin n → Kb)
    (hx' : x' ∈ conjSet K x) (h : MvPolynomial.eval x g ≠ 0) :
    evalKb (Ki := Ki) g (embPt x') ≠ 0 := by
  obtain ⟨τ, rfl⟩ := hx'
  rw [evalKb_embPt, eval_conj K g hgK τ x]
  simpa using h

end

end ZilberPinkLowDim.Rigid
