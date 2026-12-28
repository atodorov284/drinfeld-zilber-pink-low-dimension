module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Infra.Sec7Conj
public import DrinfeldZilberPinkLowDim.Infra.Sec7ParamLog
public import DrinfeldZilberPinkLowDim.Infra.Sec7Chart

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:parameters` (Section 7 draft, `parameters`)

`parameters_proof` has the exact type of `ZilberPinkLowDim.Sec7Draft.parameters` and is assembled
from three parts, following the manuscript's proof:

* `parameters_chart` (proved from `Infra/Sec7Chart.lean`: `exists_block_chart`,
  `exists_norm_le_eps`, `exists_denom_eps`): part (a). The chart of the largest minor:
  `[I | M'] = N_1^{-1} ι(N)` blockwise, rows `C` of `N_1^{-1}` with `δ C ∈ B_λ` for
  `δ = ∏_λ N_{E_λ/k}(det N_{λ,1})` (maximal orders: `δ / det N_{λ,1}` is integral in `E_λ`),
  `|M'| ≤ 1` (largest minor), coordinates of `M'` in the basis `ε` of absolute value `≤ c` and height
  `≤ c cx^c`.
* `parameters_log` (proved, from `Infra/Sec7ParamLog.lean`): part (b) and the height bound (c). For a logarithm
  `z` of a point `x' ∈ t' + (ker f_N)^0` with `Φ_a t' = 0`, `e_ψ(ι(N_i) z) = f_{N_i}(x') = f_{N_i}(t')`
  is killed by `a`, so `δ a [I | M'] z = δ a C ι(N) z ∈ Λ^{∑ s_λ}`; the `A`-basis `ω` gives `u`,
  `k_∞`-independence gives uniqueness, norm equivalence gives `|u| ≤ c R`.
* `Rigid.parameters_conj_proof` (proved, `Infra/Sec7Conj.lean`): the conjugates `τ x` share `N`, `a` and the chart
  (`τ t` is the torsion point): the coefficients of the endomorphisms and of `ψ_λ` lie in `K`
  (`IsGoodField`), so `τ` commutes with all `f_b`, `φ_a` and preserves `(ker f_N)^0`.

`cxPair` is defined in the draft statement file (not imported by proof files); it is restated
verbatim as `cxPair'`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- Verbatim copy of `ZilberPinkLowDim.Sec7Draft.cxPair`. -/
def cxPair' {k : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (a : Polynomial Fq) : ℝ :=
  max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem one_le_cxPair' {k : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (a : Polynomial Fq) : 1 ≤ cxPair' G N a :=
  le_max_of_le_right (one_le_pow₀ (ZilberPink.Infra.FFHeight.one_lt_card Fq).le)

/-- **`lem:parameters`(a)**: the chart (proved from the helpers of `Infra/Sec7Chart.lean`). -/
theorem parameters_chart (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (P : PeriodData G Ki) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (x : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ)
      (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq) (t : Fin G.n → Kb),
      IsTorsRelBasis G Kb x k N → a ≠ 0 → G.Phi Kb a t = 0 →
      x ∈ transl t (idComp (kerRows G Kb N)) →
      ∃ (ch : Chart G) (M : ch.MIdx → RatFunc Fq) (δ : Polynomial Fq), (∀ lam, ch.s lam = k lam) ∧
        (∀ lam i c', ‖ch.Mof P (ch.ptK (Sum.elim M 0)) lam i c'‖ ≤ 1) ∧
        (∀ z : Fin G.n → Ki,
          (∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0) ↔
            ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z = 0) ∧
        (∀ b, ‖algebraMap (RatFunc Fq) Ki (M b)‖ ≤ c) ∧
        multHeightT Fq M ≤ c * cxPair' G N a ^ c ∧
        δ ≠ 0 ∧ (Fintype.card Fq : ℝ) ^ δ.natDegree ≤ c * cxPair' G N a ^ c ∧
        ∀ (r : ch.RIdx), ∃ C : Fin (k r.1) → Kb,
          (∀ i, algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i ∈ endDiffs (G.cd.ψ r.1)) ∧
          ∀ z : Fin G.n → Ki, ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r =
            ∑ i, algebraMap Kb Ki (C i) *
              ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1 := by
  classical
  obtain ⟨cε, hcε, hnormε⟩ := exists_norm_le_eps G P
  obtain ⟨d₀, hd₀, hden⟩ := exists_denom_eps G P
  have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
  set q : ℝ := (Fintype.card Fq : ℝ)
  set K₀ : ℕ := G.cd.ℓ * (G.n * ∑ lam, eDeg G lam)
  set Dq : ℝ := q ^ d₀.natDegree
  have hDq : 1 ≤ Dq := one_le_pow₀ hq1.le
  have hDq2 : 1 ≤ Dq ^ 2 := one_le_pow₀ hDq
  set c : ℝ := max (K₀ : ℝ) (Dq ^ 2 * (1 + cε))
  have hc1 : 1 ≤ c := le_max_of_le_right (by nlinarith)
  have hcK : (K₀ : ℝ) ≤ c := le_max_left _ _
  have hcD : Dq ^ 2 * (1 + cε) ≤ c := le_max_right _ _
  refine ⟨c, hc1, fun x k N a t hN ha ht hx => ?_⟩
  -- blocks
  have hA : ∀ lam i j, N lam i j 0 ∈ endDiffs (G.cd.ψ lam) := fun lam i j =>
    ⟨N lam i j, (hN lam).1 i j, rfl⟩
  choose piv W B m₀ hWE hW1 hWpiv hWB hBinv hm₀ hm₀B hm₀deg using fun lam =>
    exists_block_chart (Ki := Ki) G lam (fun i j => N lam i j 0) (hA lam) (hN lam).2.2.1
  let ch : Chart G := ⟨k, piv⟩
  choose coord hcoord using fun lam (w : G.E lam) => eps_coord_exists G P lam w.1 w.2
  let M : ch.MIdx → RatFunc Fq := fun b => coord b.1 ⟨W b.1 b.2.2.1 b.2.2.2.1, hWE _ _ _⟩ b.2.1
  set δ : Polynomial Fq := d₀ * ∏ lam, m₀ lam with hδdef
  have hδ0 : δ ≠ 0 := mul_ne_zero hd₀ (Finset.prod_ne_zero_iff.mpr fun lam _ => hm₀ lam)
  have hMof : ∀ lam i (c' : ch.NP lam), ch.Mof P (ch.ptK (Sum.elim M 0)) lam i c' =
      algebraMap Kb Ki (W lam i c'.1) := by
    intro lam i c'
    have h := hcoord lam ⟨W lam i c'.1, hWE _ _ _⟩
    unfold Chart.Mof
    conv_rhs => rw [show W lam i c'.1 = _ from h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply (RatFunc Fq) Kb Ki, mul_comm]
    rfl
  have hrowEq : ∀ (r : ch.RIdx) (z : Fin G.n → Ki),
      ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r =
        ∑ i', algebraMap Kb Ki (B r.1 r.2 i') *
          ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i' j 0) * z j.1 := fun r z =>
    rowEq_eq_of_block G ch _ r (fun i j => N r.1 i j 0) (W r.1) (B r.1)
      (fun c' => hMof r.1 r.2 c') (fun i' => hWpiv r.1 r.2 i') (fun j => hWB r.1 r.2 j) z
  -- `X = cxPair`
  set X := cxPair' G N a
  have hX1 : 1 ≤ X := one_le_cxPair' G N a
  have hNX : ∀ lam i j, absE (G.E lam) (N lam i j 0) ≤ X := by
    intro lam i j
    refine le_trans ?_ (le_max_left _ _)
    unfold rowsNorm
    refine le_trans ?_ (le_ciSup (f := fun lam : Fin G.cd.ℓ => ⨆ (i : Fin (k lam)) (j : G.Idx lam),
      absE (G.E lam) (N lam i j 0)) (Set.finite_range _).bddAbove lam)
    refine le_trans ?_ (le_ciSup (f := fun i : Fin (k lam) => ⨆ (j : G.Idx lam),
      absE (G.E lam) (N lam i j 0)) (Set.finite_range _).bddAbove i)
    exact le_ciSup (f := fun j : G.Idx lam => absE (G.E lam) (N lam i j 0))
      (Set.finite_range _).bddAbove j
  have hk : ∀ lam, k lam ≤ G.n := fun lam => by
    have h1 := Fintype.card_le_of_embedding (piv lam)
    rw [Fintype.card_fin] at h1
    exact h1.trans ((Fintype.card_subtype_le _).trans (Fintype.card_fin G.n).le)
  have hm₀X : ∀ lam, q ^ (m₀ lam).natDegree ≤ X ^ (G.n * ∑ lam, eDeg G lam) := by
    intro lam
    refine (hm₀deg lam X hX1 (hNX lam)).trans (pow_le_pow_right₀ hX1 ?_)
    exact Nat.mul_le_mul (hk lam) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ lam))
  have hprod : q ^ (∏ lam, m₀ lam).natDegree ≤ X ^ K₀ := by
    rw [Polynomial.natDegree_prod _ _ fun lam _ => hm₀ lam, ← Finset.prod_pow_eq_pow_sum]
    calc ∏ lam, q ^ (m₀ lam).natDegree ≤ ∏ _lam : Fin G.cd.ℓ, X ^ (G.n * ∑ lam, eDeg G lam) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun lam _ => hm₀X lam)
      _ = X ^ K₀ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
            mul_comm]
  have hXK : X ^ K₀ ≤ X ^ c := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hX1 hcK
  have hδdeg : q ^ δ.natDegree ≤ Dq * X ^ K₀ := by
    rw [hδdef, Polynomial.natDegree_mul hd₀ (Finset.prod_ne_zero_iff.mpr fun lam _ => hm₀ lam),
      pow_add]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  -- `δ B` has entries in `B_λ`
  have hpolyK : ∀ (lam : Fin G.cd.ℓ) (f : Polynomial Fq),
      polyToK (Fq := Fq) (Kb := Kb) f ∈ endDiffs (G.cd.ψ lam) :=
    fun lam f => ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) f
  have hδB : ∀ lam i i', polyToK (Fq := Fq) (Kb := Kb) δ * B lam i i' ∈ endDiffs (G.cd.ψ lam) := by
    intro lam i i'
    have : δ = (d₀ * ∏ μ ∈ Finset.univ.erase lam, m₀ μ) * m₀ lam := by
      rw [hδdef, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ lam)]
    rw [this, map_mul, mul_assoc]
    exact endDiffs_mul (hpolyK lam _) (hm₀B lam i i')
  refine ⟨ch, M, δ, fun lam => rfl, ?_, ?_, ?_, ?_, hδ0, ?_, ?_⟩
  · intro lam i c'
    rw [hMof]; exact hW1 lam i c'.1 c'.2
  · intro z
    constructor
    · intro h0
      funext r
      rw [hrowEq]
      simp [h0 r.1]
    · intro h0 lam i
      have hr : ∀ i', ∑ i'', algebraMap Kb Ki (B lam i' i'') *
          ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i'' j 0) * z j.1 = 0 := fun i' => by
        rw [← hrowEq ⟨lam, i'⟩ z]; exact congrFun h0 ⟨lam, i'⟩
      set v : Fin (k lam) → Ki := fun i'' =>
        ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i'' j 0) * z j.1 with hv
      change v i = 0
      calc v i
          = ∑ i'', (∑ i', algebraMap Kb Ki (N lam i (piv lam i') 0) *
              algebraMap Kb Ki (B lam i' i'')) * v i'' := by
            have hAB : ∀ i'', ∑ i', algebraMap Kb Ki (N lam i (piv lam i') 0) *
                algebraMap Kb Ki (B lam i' i'') = if i = i'' then 1 else 0 := fun i'' => by
              have := congrArg (algebraMap Kb Ki) (hBinv lam i i'')
              rw [map_sum] at this
              simp only [map_mul] at this
              rw [this]; split_ifs <;> simp
            simp only [hAB]
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
        _ = ∑ i', algebraMap Kb Ki (N lam i (piv lam i') 0) *
              ∑ i'', algebraMap Kb Ki (B lam i' i'') * v i'' := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i' _ => by
            rw [show (∑ i'', algebraMap Kb Ki (B lam i' i'') * v i'') = 0 from hr i', mul_zero]
  · -- `|M| ≤ c`
    intro b
    obtain ⟨lam, j, i, c'⟩ := b
    have h := hnormε lam (coord lam ⟨W lam i c'.1, hWE _ _ _⟩) j
    have hW : ∑ j, algebraMap Kb Ki (P.ε lam j) *
        algebraMap (RatFunc Fq) Ki (coord lam ⟨W lam i c'.1, hWE _ _ _⟩ j) =
        algebraMap Kb Ki (W lam i c'.1) := by
      rw [← hMof lam i c']; rfl
    rw [hW] at h
    calc ‖algebraMap (RatFunc Fq) Ki (M ⟨lam, j, i, c'⟩)‖ ≤ cε * 1 :=
          h.trans (mul_le_mul_of_nonneg_left (hW1 lam i c'.1 c'.2) hcε.le)
      _ ≤ Dq ^ 2 * (1 + cε) := by nlinarith
      _ ≤ c := hcD
  · -- heights of `M`
    have hterm : ∀ b : ch.MIdx, q ^ max (M b).num.natDegree (M b).denom.natDegree ≤
        Dq ^ 2 * (1 + cε) * X ^ K₀ := by
      intro b
      obtain ⟨lam, j, i, c'⟩ := b
      set w : Kb := W lam i c'.1
      set m := coord lam ⟨w, hWE _ _ _⟩
      have hm : w = ∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j := hcoord lam ⟨w, hWE _ _ _⟩
      have hY : polyToK (Fq := Fq) (Kb := Kb) δ * w ∈ endDiffs (G.cd.ψ lam) := by
        rw [show w = W lam i c'.1 from rfl, hWB, Finset.mul_sum]
        refine Finset.sum_induction _ (· ∈ endDiffs (G.cd.ψ lam)) (fun _ _ => endDiffs_add)
          (by simpa using hpolyK lam 0) fun i' _ => ?_
        rw [← mul_assoc]
        exact endDiffs_mul (hδB lam i i') (hA lam i' c'.1)
      obtain ⟨aa, haa⟩ := hden lam _ hY
      have hcoef : m = fun j => algebraMap (Polynomial Fq) (RatFunc Fq) (aa j) /
          algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ) := by
        have hd : algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mul_ne_zero hd₀ hδ0)
        apply eps_coord_unique G P lam
        have hk2 : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f =
            algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) f) := fun _ => rfl
        apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).mpr hd)
        rw [← hm]
        have hc : algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ)) * w =
            polyToK (Fq := Fq) (Kb := Kb) d₀ * (polyToK (Fq := Fq) (Kb := Kb) δ * w) := by
          simp only [hk2, map_mul]; ring
        rw [hc, haa, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hd]
        rfl
      have hMb : M ⟨lam, j, i, c'⟩ = m j := rfl
      have hmj : algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ) * m j =
          algebraMap (Polynomial Fq) (RatFunc Fq) (aa j) := by
        rw [hcoef]
        exact mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (mul_ne_zero hd₀ hδ0))
      rw [hMb]
      refine (Rigid.pow_max_num_denom_le (d₀ * δ) (aa j) (mul_ne_zero hd₀ hδ0) (m j) hmj).trans ?_
      have hdδ : q ^ (d₀ * δ).natDegree ≤ Dq ^ 2 * X ^ K₀ := by
        rw [Polynomial.natDegree_mul hd₀ hδ0, pow_add]
        calc q ^ d₀.natDegree * q ^ δ.natDegree ≤ Dq * (Dq * X ^ K₀) :=
              mul_le_mul_of_nonneg_left hδdeg (by positivity)
          _ = Dq ^ 2 * X ^ K₀ := by ring
      have hXK0 : 0 ≤ X ^ K₀ := by positivity
      refine max_le ?_ ?_
      · by_cases ha0 : aa j = 0
        · rw [ha0, Polynomial.natDegree_zero, pow_zero]
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hDq2 (by linarith))
            (one_le_pow₀ hX1)
        have hnm : ‖algebraMap (RatFunc Fq) Ki (m j)‖ ≤ cε := by
          have h := hnormε lam m j
          have hW : ∑ j, algebraMap Kb Ki (P.ε lam j) * algebraMap (RatFunc Fq) Ki (m j) =
              algebraMap Kb Ki w := by rw [← hMof lam i c']; rfl
          rw [hW] at h
          exact (h.trans (mul_le_mul_of_nonneg_left (hW1 lam i c'.1 c'.2) hcε.le)).trans
            (le_of_eq (mul_one _))
        have h1 : q ^ (aa j).natDegree =
            q ^ (d₀ * δ).natDegree * ‖algebraMap (RatFunc Fq) Ki (m j)‖ := by
          rw [← CinfField.norm_algebraMap_polynomial (K := Ki) _ ha0,
            ← CinfField.norm_algebraMap_polynomial (K := Ki) _ (mul_ne_zero hd₀ hδ0), ← hmj,
            map_mul, norm_mul]
        rw [h1]
        calc _ ≤ (Dq ^ 2 * X ^ K₀) * cε := mul_le_mul hdδ hnm (norm_nonneg _) (by positivity)
          _ ≤ (Dq ^ 2 * X ^ K₀) * (1 + cε) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      · calc _ ≤ Dq ^ 2 * X ^ K₀ := hdδ
          _ ≤ (Dq ^ 2 * X ^ K₀) * (1 + cε) := le_mul_of_one_le_right (by positivity) (by linarith)
          _ = _ := by ring
    refine max_le (one_le_mul_of_one_le_of_one_le hc1 (Real.one_le_rpow hX1 (by linarith)))
      (Real.iSup_le (fun b => ?_) (by positivity))
    exact (hterm b).trans (mul_le_mul hcD hXK (by positivity) (by linarith))
  · exact hδdeg.trans (mul_le_mul (by nlinarith) hXK (by positivity) (by linarith))
  · intro r
    exact ⟨B r.1 r.2, fun i => hδB r.1 r.2 i, fun z => hrowEq r z⟩

/-- **`lem:parameters`(b), (c)**: logarithms (proved from `Infra/Sec7ParamLog.lean`). -/
theorem parameters_log (hG : IsNormalized G) (hmax : HasMaxOrders G) (P : PeriodData G Ki) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
      (a : Polynomial Fq) (ch : Chart G) (M : ch.MIdx → RatFunc Fq) (δ : Polynomial Fq),
      a ≠ 0 → δ ≠ 0 →
      (∀ lam i c', ‖ch.Mof P (ch.ptK (Sum.elim M 0)) lam i c'‖ ≤ 1) →
      (∀ (r : ch.RIdx), ∃ C : Fin (k r.1) → Kb,
          (∀ i, algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i ∈ endDiffs (G.cd.ψ r.1)) ∧
          ∀ z : Fin G.n → Ki, ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r =
            ∑ i, algebraMap Kb Ki (C i) *
              ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1) →
      ∀ (R : ℝ) (x' t' : Fin G.n → Kb) (z : Fin G.n → Ki), 0 ≤ R →
        IsTorsRelBasis G Kb x' k N → G.Phi Kb a t' = 0 →
        x' ∈ transl t' (idComp (kerRows G Kb N)) →
        G.expPt Ki z = embPt x' → (∀ i, ‖z i‖ ≤ R) →
        (∃! uσ : ch.UIdx → RatFunc Fq,
          ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
            ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b))) ∧
        ∀ uσ : ch.UIdx → RatFunc Fq,
          ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
              ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b)) →
            (∀ b, ‖algebraMap (RatFunc Fq) Ki (uσ b)‖ ≤ c * R) ∧
            (∀ b, ∃ p : Polynomial Fq,
              algebraMap (Polynomial Fq) (RatFunc Fq) (δ * a) * uσ b =
                algebraMap (Polynomial Fq) (RatFunc Fq) p) ∧
            multHeightT Fq (Sum.elim M uσ) ≤ c * (1 + R) ^ c *
              (multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
                (Fintype.card Fq : ℝ) ^ a.natDegree) ^ c := by
  obtain ⟨c₂, hc₂, hnorm⟩ := exists_norm_le_omega G P
  have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
  refine ⟨1 + c₂, by linarith, ?_⟩
  intro k N a ch M δ ha hδ hM1 hrows R x' t' z hR hN ht hx hz hzR
  set Mp := ch.Mof P (ch.ptK (Sum.elim M 0)) with hMp
  choose C hCδ hCrow using hrows
  have hlat : ∀ r : ch.RIdx, polyToKi (δ * a) * ch.rowEq Mp z r ∈
      periodLattice (Ki := Ki) (G.cd.ψ r.1) := fun r =>
    rowEq_mul_mem_periodLattice G hG N a δ ch Mp r (C r) (hCδ r) x' t' z (hCrow r z) hN ht hx hz
  have hcoord : ∀ r : ch.RIdx, ∃ p : Fin (G.cd.ψ r.1).r → Polynomial Fq,
      polyToKi (δ * a) * ch.rowEq Mp z r = ∑ j, polyToKi (p j) * P.ω r.1 j :=
    fun r => ((P.hω r.1).2 _ (hlat r)).exists
  choose p hp using hcoord
  have hδa : δ * a ≠ 0 := mul_ne_zero hδ ha
  set ιA : Polynomial Fq →+* RatFunc Fq := algebraMap (Polynomial Fq) (RatFunc Fq)
  set ι : RatFunc Fq →+* Ki := algebraMap (RatFunc Fq) Ki
  have hdA : ιA (δ * a) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hδa
  have hιdA : ι (ιA (δ * a)) ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hdA
  have hpk : ∀ f : Polynomial Fq, polyToKi f = ι (ιA f) := fun _ => rfl
  -- every solution has `δ a u = p`
  have hsol : ∀ uσ : ch.UIdx → RatFunc Fq,
      ch.rowEq Mp z = ch.omegaMap P (fun b => ι (uσ b)) →
      ∀ b : ch.UIdx, ιA (δ * a) * uσ b = ιA (p ⟨b.1, b.2.1⟩ b.2.2) := by
    intro uσ huσ b
    obtain ⟨lam, i, j⟩ := b
    have hr := congrFun huσ ⟨lam, i⟩
    simp only [Chart.omegaMap] at hr
    have := omega_injective G P lam (fun j => ιA (δ * a) * uσ ⟨lam, i, j⟩)
      (fun j => ιA (p ⟨lam, i⟩ j)) (by
        calc ∑ j, P.ω lam j * ι (ιA (δ * a) * uσ ⟨lam, i, j⟩)
            = ι (ιA (δ * a)) * ∑ j, P.ω lam j * ι (uσ ⟨lam, i, j⟩) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_mul]; ring
          _ = polyToKi (δ * a) * ch.rowEq Mp z ⟨lam, i⟩ := by rw [hr, hpk]
          _ = ∑ j, polyToKi (p ⟨lam, i⟩ j) * P.ω lam j := hp ⟨lam, i⟩
          _ = ∑ j, P.ω lam j * ι (ιA (p ⟨lam, i⟩ j)) :=
              Finset.sum_congr rfl fun j _ => by rw [hpk, mul_comm])
    exact congrFun this j
  set u₀ : ch.UIdx → RatFunc Fq := fun b => ιA (p ⟨b.1, b.2.1⟩ b.2.2) / ιA (δ * a)
  have hu₀ : ch.rowEq Mp z = ch.omegaMap P (fun b => ι (u₀ b)) := by
    funext r
    obtain ⟨lam, i⟩ := r
    simp only [Chart.omegaMap, u₀, map_div₀]
    have h := hp ⟨lam, i⟩
    rw [hpk] at h
    apply mul_left_cancel₀ hιdA
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpk]; field_simp
  refine ⟨⟨u₀, hu₀, fun uσ huσ => funext fun b => ?_⟩, fun uσ huσ => ?_⟩
  · have := hsol uσ huσ b
    simp only [u₀]
    rw [eq_div_iff hdA, mul_comm, this]
  have hbound : ∀ b : ch.UIdx, ‖ι (uσ b)‖ ≤ c₂ * R := by
    intro b
    obtain ⟨lam, i, j⟩ := b
    have hr := congrFun huσ ⟨lam, i⟩
    simp only [Chart.omegaMap] at hr
    calc ‖ι (uσ ⟨lam, i, j⟩)‖ ≤ c₂ * ‖∑ j, P.ω lam j * ι (uσ ⟨lam, i, j⟩)‖ :=
          hnorm lam (fun j => uσ ⟨lam, i, j⟩) j
      _ = c₂ * ‖ch.rowEq Mp z ⟨lam, i⟩‖ := by rw [hr]
      _ ≤ c₂ * R := mul_le_mul_of_nonneg_left (norm_rowEq_le G ch Mp hM1 z hR hzR _) hc₂.le
  refine ⟨fun b => (hbound b).trans (mul_le_mul_of_nonneg_right (by linarith) hR),
    fun b => ⟨p ⟨b.1, b.2.1⟩ b.2.2, hsol uσ huσ b⟩, ?_⟩
  -- heights
  set Q : ℝ := (Fintype.card Fq : ℝ) ^ δ.natDegree * (Fintype.card Fq : ℝ) ^ a.natDegree
  have hQ : (Fintype.card Fq : ℝ) ^ (δ * a).natDegree = Q := by
    rw [Polynomial.natDegree_mul hδ ha, pow_add]
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1.le) (one_le_pow₀ hq1.le)
  set HM := multHeightT Fq M
  have hHM : 1 ≤ HM := le_max_left _ _
  set X : ℝ := (1 + c₂) * (1 + R) * (HM * Q)
  have hX1 : 1 ≤ (1 + c₂) * (1 + R) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hHMQ : 1 ≤ HM * Q := one_le_mul_of_one_le_of_one_le hHM hQ1
  have hHX : HM ≤ X := by
    calc HM = 1 * (HM * 1) := by ring
      _ ≤ (1 + c₂) * (1 + R) * (HM * Q) :=
          mul_le_mul hX1 (mul_le_mul_of_nonneg_left hQ1 (by linarith)) (by positivity) (by positivity)
  have hterm : ∀ b : ch.UIdx, (Fintype.card Fq : ℝ) ^
      max (uσ b).num.natDegree (uσ b).denom.natDegree ≤ X := by
    intro b
    refine (pow_max_num_denom_le (δ * a) (p ⟨b.1, b.2.1⟩ b.2.2) hδa (uσ b)
      (hsol uσ huσ b)).trans (max_le ?_ ?_)
    · have hpn : (Fintype.card Fq : ℝ) ^ (p ⟨b.1, b.2.1⟩ b.2.2).natDegree ≤
          Q * (1 + c₂ * R) := by
        have hcR : 0 ≤ c₂ * R := mul_nonneg hc₂.le hR
        by_cases hp0 : p ⟨b.1, b.2.1⟩ b.2.2 = 0
        · rw [hp0, Polynomial.natDegree_zero, pow_zero]
          nlinarith
        have hle : (Fintype.card Fq : ℝ) ^ (p ⟨b.1, b.2.1⟩ b.2.2).natDegree ≤ Q * (c₂ * R) := by
          rw [← CinfField.norm_algebraMap_polynomial (K := Ki) _ hp0, ← hQ,
            ← CinfField.norm_algebraMap_polynomial (K := Ki) _ hδa]
          change ‖ι (ιA _)‖ ≤ ‖ι (ιA (δ * a))‖ * (c₂ * R)
          rw [← hsol uσ huσ b, map_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hbound b) (norm_nonneg _)
        nlinarith
      refine hpn.trans ?_
      have : 1 + c₂ * R ≤ (1 + c₂) * (1 + R) := by nlinarith
      calc Q * (1 + c₂ * R) ≤ Q * ((1 + c₂) * (1 + R)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ ≤ HM * Q * ((1 + c₂) * (1 + R)) := by nlinarith
        _ = X := by ring
    · rw [hQ]
      calc Q = 1 * (1 * Q) := by ring
        _ ≤ (1 + c₂) * (1 + R) * (HM * Q) :=
            mul_le_mul hX1 (mul_le_mul_of_nonneg_right hHM (by linarith)) (by positivity)
              (by positivity)
  have hX : multHeightT Fq (Sum.elim M uσ) ≤ X := by
    refine max_le (le_trans hX1 (by nlinarith)) (Real.iSup_le (fun b => ?_) (by positivity))
    rcases b with b | b
    · exact (le_trans (le_ciSup (Set.finite_range _).bddAbove b) (le_max_right _ _)).trans hHX
    · exact hterm b
  refine hX.trans ?_
  have hc1 : (1 : ℝ) ≤ 1 + c₂ := by linarith
  have h1 : 1 + R ≤ (1 + R) ^ (1 + c₂) := Real.self_le_rpow_of_one_le (by linarith) hc1
  have h2 : HM * Q ≤ (HM * Q) ^ (1 + c₂) := Real.self_le_rpow_of_one_le hHMQ hc1
  have hHMQ' : HM * Q = HM * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree := by ring
  rw [← hHMQ']
  calc X = (1 + c₂) * (1 + R) * (HM * Q) := rfl
    _ ≤ (1 + c₂) * (1 + R) ^ (1 + c₂) * (HM * Q) ^ (1 + c₂) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) h2 (by positivity)
        positivity

/-- Real-power bookkeeping: `c₁ X^{c₁} ≤ c X^c` for `X ≥ 1`, `1 ≤ c₁ ≤ c`. -/
theorem rpow_bound_mono {X c₁ c : ℝ} (hX : 1 ≤ X) (hc₁ : 1 ≤ c₁) (hc : c₁ ≤ c) :
    c₁ * X ^ c₁ ≤ c * X ^ c :=
  mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hX hc) (by positivity) (by linarith)

/-- **`lem:parameters`.** -/
theorem parameters_proof (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (P : PeriodData G Ki) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ)
      (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq) (t : Fin G.n → Kb),
      IsTorsRelBasis G Kb x k N → a ≠ 0 → G.Phi Kb a t = 0 →
      x ∈ transl t (idComp (kerRows G Kb N)) →
      ∃ (ch : Chart G) (M : ch.MIdx → RatFunc Fq), (∀ lam, ch.s lam = k lam) ∧
        -- (a)
        (∀ lam i c', ‖ch.Mof P (ch.ptK (Sum.elim M 0)) lam i c'‖ ≤ 1) ∧
        (∀ z : Fin G.n → Ki,
          (∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0) ↔
            ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z = 0) ∧
        (∀ b, ‖algebraMap (RatFunc Fq) Ki (M b)‖ ≤ c) ∧
        multHeightT Fq M ≤ c * cxPair' G N a ^ c ∧
        -- (b), (c)
        (∃ δ : Polynomial Fq, δ ≠ 0 ∧
          (Fintype.card Fq : ℝ) ^ δ.natDegree ≤ c * cxPair' G N a ^ c ∧
          ∀ (R : ℝ) (x' : Fin G.n → Kb) (z : Fin G.n → Ki), 0 ≤ R → x' ∈ conjSet K x →
            G.expPt Ki z = embPt x' → (∀ i, ‖z i‖ ≤ R) →
            (∃! uσ : ch.UIdx → RatFunc Fq,
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
                ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b))) ∧
            ∀ uσ : ch.UIdx → RatFunc Fq,
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
                  ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b)) →
                (∀ b, ‖algebraMap (RatFunc Fq) Ki (uσ b)‖ ≤ c * R) ∧
                (∀ b, ∃ p : Polynomial Fq,
                  algebraMap (Polynomial Fq) (RatFunc Fq) (δ * a) * uσ b =
                    algebraMap (Polynomial Fq) (RatFunc Fq) p) ∧
                multHeightT Fq (Sum.elim M uσ) ≤ c * (1 + R) ^ c * cxPair' G N a ^ c) ∧
        -- (c), conjugates
        ∀ x' ∈ conjSet K x, ∃ t' : Fin G.n → Kb, IsTorsRelBasis G Kb x' k N ∧
          G.Phi Kb a t' = 0 ∧ x' ∈ transl t' (idComp (kerRows G Kb N)) := by
  obtain ⟨c₁, hc₁, hchart⟩ := parameters_chart G hG hmax K hK P
  obtain ⟨c₂, hc₂, hlog⟩ := parameters_log G hG hmax P
  set E : ℝ := (2 * c₁ + 1) * c₂ with hEdef
  set c : ℝ := c₁ + c₂ * c₁ ^ (2 * c₂) + E with hc
  have hE1 : 1 ≤ E := by nlinarith
  have hc₂pow : 0 ≤ c₂ * c₁ ^ (2 * c₂) := by positivity
  have hc₁c : c₁ ≤ c := by linarith
  have hc₂c : c₂ ≤ c := by
    have : c₂ ≤ E := by nlinarith
    linarith
  refine ⟨c, by linarith, fun x k N a t hN ha ht hx => ?_⟩
  set X := cxPair' G N a with hXdef
  have hX : 1 ≤ X := one_le_cxPair' G N a
  have hqa : (Fintype.card Fq : ℝ) ^ a.natDegree ≤ X := le_max_right _ _
  obtain ⟨ch, M, δ, hs, hnorm, hrow, hMb, hMh, hδ, hδh, hC⟩ := hchart x k N a t hN ha ht hx
  have hconj := parameters_conj_proof G hG K hK x k N a t hN ht hx
  refine ⟨ch, M, hs, hnorm, hrow, fun b => (hMb b).trans hc₁c,
    hMh.trans (rpow_bound_mono hX hc₁ hc₁c), ⟨δ, hδ, hδh.trans (rpow_bound_mono hX hc₁ hc₁c),
    fun R x' z hR hx' hexp hz => ?_⟩, hconj⟩
  obtain ⟨t', hN', ht', hx''⟩ := hconj x' hx'
  obtain ⟨hex, hall⟩ := hlog k N a ch M δ ha hδ hnorm hC R x' t' z hR hN' ht' hx'' hexp hz
  refine ⟨hex, fun uσ huσ => ?_⟩
  obtain ⟨hub, hden, hht⟩ := hall uσ huσ
  refine ⟨fun b => (hub b).trans (mul_le_mul_of_nonneg_right hc₂c hR), hden, hht.trans ?_⟩
  -- `c₂ (1+R)^{c₂} (h_M q^{deg δ} q^{deg a})^{c₂} ≤ c (1+R)^c X^c`
  have hR1 : 1 ≤ 1 + R := by linarith
  have hM0 : 0 ≤ multHeightT Fq M := le_trans zero_le_one (le_max_left _ _)
  have hprod : multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c₁ ^ 2 * X ^ (2 * c₁ + 1) := by
    have h1 : multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree ≤
        (c₁ * X ^ c₁) * (c₁ * X ^ c₁) :=
      mul_le_mul hMh hδh (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hqa (by positivity) (by positivity)
    calc _ ≤ (c₁ * X ^ c₁) * (c₁ * X ^ c₁) * X := h2
      _ = c₁ ^ 2 * X ^ (2 * c₁ + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, two_mul, Real.rpow_add (by linarith)]
        ring
  have hpos : 0 ≤ multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree := by positivity
  have h3 : (multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree) ^ c₂ ≤ c₁ ^ (2 * c₂) * X ^ E := by
    calc _ ≤ (c₁ ^ 2 * X ^ (2 * c₁ + 1)) ^ c₂ :=
          Real.rpow_le_rpow hpos hprod (by linarith)
      _ = c₁ ^ (2 * c₂) * X ^ E := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c₁ 2,
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), hEdef]
        norm_num
  have h4 : (1 + R) ^ c₂ ≤ (1 + R) ^ c := Real.rpow_le_rpow_of_exponent_le hR1 hc₂c
  have h5 : X ^ E ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hX0 : 0 ≤ X ^ E := by positivity
  have hR0 : 0 ≤ (1 + R) ^ c₂ := by positivity
  calc c₂ * (1 + R) ^ c₂ * (multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
        (Fintype.card Fq : ℝ) ^ a.natDegree) ^ c₂
      ≤ c₂ * (1 + R) ^ c₂ * (c₁ ^ (2 * c₂) * X ^ E) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (c₂ * c₁ ^ (2 * c₂)) * (1 + R) ^ c₂ * X ^ E := by ring
    _ ≤ c * (1 + R) ^ c * X ^ c := by
        apply mul_le_mul (mul_le_mul (by linarith) h4 hR0 (by linarith)) h5 hX0
        positivity

end

end ZilberPinkLowDim.Sec7Proofs
