module

public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.Infra.Sec5AbsE
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Canonical height under an endomorphism

Infrastructure for `lem:approxrel` (task ZL-19, `canHeight_evalAdd_endo_le`). Let `ψ` be a Drinfeld
module over `k̄` of rank `r` and `b` an endomorphism with `τ`-degree `e` (`b_e ≠ 0`).

* `canHeight_evalAdd_endo`: `ĥ(b(z)) = q^e ĥ(z)` (`h(b(z)) = q^e h(z) + O(1)`, `b` commutes with
  `ψ_T`, Tate's semiconjugacy).
* `card_pow_le_absE_pow`: `q^e ≤ |∂b|^r`. Newton polygon argument: let `P = X^d + ∑ p_i X^i` be
  the minimal polynomial of `x = ∂b` over `k` and `Q = D P ∈ A[X]` a clearing of denominators.
  Then `∑_i ψ_{Q_i} ∘ b^i = 0`, and comparing degrees of the additive polynomials there is `i < d`
  with `Q_i ≠ 0` and `r deg D + d e ≤ r deg Q_i + i e`, that is `(d - i) e ≤ r deg p_i`. Since
  `|x|` is the spectral norm of `x` over `k_∞` (`absE_eq_spectralNorm`, unique place above `∞`),
  `|p_i|_∞ ≤ |x|^{d - i}`. Hence `q^{(d-i)e} ≤ |x|^{r(d-i)}`.

No `sorry`.
-/

universe v w

namespace ZilberPinkLowDim.Infra.EndoHeight

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open IntermediateField Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- The polynomial `∑_{i ≤ e} b_i X^{q^i}`. -/
def endoPoly (b : ℕ → Kb) (e : ℕ) : Kb[X] := Invariant.addPoly (Fintype.card Fq) b (e + 1)

theorem endoPoly_eval {b : ℕ → Kb} {e : ℕ} (htop : ∀ i, e < i → b i = 0) (z : Kb) :
    (endoPoly (Fq := Fq) b e).eval z = evalAdd (Fintype.card Fq) b z := by
  rw [endoPoly, Invariant.addPoly_eval, Periodic.evalAdd_eq_range' _ htop]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

theorem endoPoly_natDegree {b : ℕ → Kb} {e : ℕ} (he : b e ≠ 0) :
    (endoPoly (Fq := Fq) b e).natDegree = Fintype.card Fq ^ e := by
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hle : (endoPoly (Fq := Fq) b e).natDegree ≤ Fintype.card Fq ^ e := by
    unfold endoPoly Invariant.addPoly
    refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact pow_le_pow_right₀ hq1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hcoeff : (endoPoly (Fq := Fq) b e).coeff (Fintype.card Fq ^ e) = b e := by
    unfold endoPoly Invariant.addPoly
    rw [finsetSum_coeff, Finset.sum_eq_single e]
    · simp [coeff_C_mul_X_pow]
    · intro n hn hne
      have hlt : n < e := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hne
      have hpowne : Fintype.card Fq ^ e ≠ Fintype.card Fq ^ n :=
        (pow_lt_pow_right₀ hq1 hlt).ne'
      simp [coeff_C_mul_X_pow, hpowne]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self e)) h
  exact natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact he)

/-- Endomorphisms commute with `ψ_a`. -/
theorem evalAdd_endo_comm_phiAG (ψ : DrinfeldData Fq Kb) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    (a : Polynomial Fq) (w : Kb) :
    evalAdd (Fintype.card Fq) b (evalAdd (Fintype.card Fq) (phiAG ψ a) w) =
      evalAdd (Fintype.card Fq) (phiAG ψ a) (evalAdd (Fintype.card Fq) b w) := by
  have ha := SubmoduleLinear.isMorphG_phiAG ψ hb.1 a
  obtain ⟨A, hA⟩ := hb.2.2.1
  obtain ⟨B, hB⟩ := ha.2.2.1
  rw [← evalAdd_addCompG_K hA hB w, ← evalAdd_addCompG_K hB hA w, isMorphG_endo_comm hb ha]

theorem phiAPoly_zero (ψ : DrinfeldData Fq Kb) : Invariant.phiAPoly ψ 0 = 0 := by
  simp [Invariant.phiAPoly, Invariant.addPoly, phiAG, Invariant.phiAG]

section Height

variable [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`ĥ(b(z)) = q^e ĥ(z)`** for an endomorphism `b` of `τ`-degree `e`. -/
theorem canHeight_evalAdd_endo (ψ : DrinfeldData Fq Kb) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    {e : ℕ} (htop : ∀ i, e < i → b i = 0) (he : b e ≠ 0) (z : Kb) :
    ZilberPink.Infra.FFHeight.canHeight ψ (evalAdd (Fintype.card Fq) b z) =
      (Fintype.card Fq : ℝ) ^ e * ZilberPink.Infra.FFHeight.canHeight ψ z := by
  obtain ⟨C, hC⟩ := ZilberPink.Infra.FFHeight.exists_abs_stdHeight_phiEval_X_sub_le ψ
  have hC' : ∃ C', ∀ w, |ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (evalAdd (Fintype.card Fq) b w) -
      (Fintype.card Fq : ℝ) ^ e * ZilberPink.Infra.FFHeight.stdHeight Fq Kb w| ≤ C' := by
    letI : Algebra Fq Kb :=
      ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
    haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨C', hC'⟩ := ZilberPink.Infra.FFHeight.exists_abs_absLogHeight_eval_sub_le
      (TauCeti.IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ)
      (ZilberPink.Infra.FFHeight.one_lt_card Fq) (endoPoly (Fq := Fq) b e)
    refine ⟨C', fun w => ?_⟩
    have h := hC' w
    rw [endoPoly_eval htop, endoPoly_natDegree he] at h
    push_cast at h
    exact h
  obtain ⟨C', hC'⟩ := hC'
  exact ZilberPink.Infra.TateLimit.tateLimit_semiconj
    (ZilberPink.Infra.FFHeight.one_lt_card_pow_r ψ) hC
    (fun w => evalAdd_endo_comm_phiAG ψ hb Polynomial.X w)
    (pow_pos (by exact_mod_cast Fintype.card_pos) _) hC' z

end Height

section Spectral

variable [IsAlgClosed Kb]

/-- `|p_i|_∞ ≤ |x|^{d - i}` for the coefficients of the minimal polynomial over `k` of `x ∈ E`, if
it stays irreducible over `k_∞`. -/
theorem card_zpow_coeff_le_of_irr (E : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) E] (x : E)
    (hirr : Irreducible ((minpoly (RatFunc Fq) x).map (algebraMap (RatFunc Fq) (KInfN Fq))))
    {i : ℕ}
    (hi : i < (minpoly (RatFunc Fq) x).natDegree) (hc : (minpoly (RatFunc Fq) x).coeff i ≠ 0) :
    (Fintype.card Fq : ℝ) ^ ((minpoly (RatFunc Fq) x).coeff i).intDegree ≤
      absE E (x : Kb) ^ ((minpoly (RatFunc Fq) x).natDegree - i) := by
  classical
  rw [Sec5.absE_eq_spectralNorm E x hirr]
  set k := RatFunc Fq
  set K := KInfN Fq
  set Ω := AlgebraicClosure (KInfN Fq)
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  set P := minpoly k x with hP
  set d := P.natDegree with hd
  have hPm : P.Monic := minpoly.monic hint
  have hmin : minpoly K (Sec5.sigmaInf E x) =
      P.map (algebraMap k K) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (hPm.map _)).symm
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdeg : (P.map (algebraMap k K)).natDegree = d := hPm.natDegree_map _
  have h1 : spectralValueTerms (P.map (algebraMap k K)) i ≤
      spectralValue (P.map (algebraMap k K)) :=
    le_ciSup (spectralValueTerms_bddAbove _) i
  rw [spectralValueTerms_of_lt_natDegree _ (by rw [hdeg]; exact hi), hdeg, coeff_map] at h1
  have hn := Sec5.kinf_norm_algebraMap (P.coeff i) hc
  erw [hn] at h1
  have hS : spectralNorm K Ω (Sec5.sigmaInf E x) =
      spectralValue (P.map (algebraMap k K)) := by
    unfold spectralNorm; rw [hmin]
  rw [hS]
  have hm : (d : ℝ) - (i : ℝ) = ((d - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi.le]
  rw [hm, one_div] at h1
  have hm0 : d - i ≠ 0 := by omega
  have hq0 : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ (P.coeff i).intDegree := by positivity
  calc (Fintype.card Fq : ℝ) ^ (P.coeff i).intDegree =
        (((Fintype.card Fq : ℝ) ^ (P.coeff i).intDegree) ^ ((((d - i : ℕ) : ℝ))⁻¹)) ^ (d - i) :=
          (Real.rpow_inv_natCast_pow hq0 hm0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hq0 _) h1 _

/-- `|p_i|_∞ ≤ |x|^{d - i}` for the coefficients of the minimal polynomial over `k` of `x ∈ E_ψ`. -/
theorem card_zpow_coeff_le (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (x : endField ψ) {i : ℕ}
    (hi : i < (minpoly (RatFunc Fq) x).natDegree) (hc : (minpoly (RatFunc Fq) x).coeff i ≠ 0) :
    (Fintype.card Fq : ℝ) ^ ((minpoly (RatFunc Fq) x).coeff i).intDegree ≤
      absE (endField ψ) (x : Kb) ^ ((minpoly (RatFunc Fq) x).natDegree - i) := by
  haveI : FiniteDimensional (RatFunc Fq) (endField ψ) := endField_finiteDimensional_rel ψ hs
  exact card_zpow_coeff_le_of_irr _ x (Sec5.minpoly_map_kinf_irreducible ψ hs x) hi hc

/-- **`q^e ≤ |∂b|^r`** for an endomorphism `b` of `τ`-degree `e`. -/
theorem card_pow_le_absE_pow (ψ : DrinfeldData Fq Kb) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    {e : ℕ} (htop : ∀ i, e < i → b i = 0) (he : b e ≠ 0) :
    (Fintype.card Fq : ℝ) ^ e ≤ absE (endField ψ) (b 0) ^ ψ.r := by
  classical
  have hs : ψ.s = 1 := hb.1
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  set k := RatFunc Fq
  set A := Polynomial Fq
  set E := endField ψ with hEdef
  haveI : FiniteDimensional k E := endField_finiteDimensional_rel ψ hs
  have h0 : b 0 ≠ 0 := fun h => he (morph_eq_zero_of_diff ψ hb h e)
  have hx : b 0 ∈ E := IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩
  set x : E := ⟨b 0, hx⟩ with hxdef
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  set P := minpoly k x with hP
  set d := P.natDegree with hd
  have hPm : P.Monic := minpoly.monic hint
  have hd0 : 0 < d := minpoly.natDegree_pos hint
  -- clearing denominators
  obtain ⟨D, hDmem, hQ⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors A) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors A) P with hQdef
  have hD0 : D ≠ 0 := nonZeroDivisors.ne_zero hDmem
  have hinj : Function.Injective (algebraMap A k) := IsFractionRing.injective A k
  have hQi : ∀ i, algebraMap A k (Q.coeff i) = algebraMap A k D * P.coeff i := by
    intro i
    have := congrArg (fun p : k[X] => p.coeff i) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
    rw [this, Algebra.smul_def]
  have hQd : Q.coeff d = D := by
    apply hinj
    rw [hQi, hPm.coeff_natDegree, mul_one]
  have hQdeg : Q.natDegree < d + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hinj ?_)
    rw [hQi, map_zero, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), mul_zero]
  -- `Q(∂b) = 0`
  have hPx : P.eval₂ (algebraMap k Kb) (b 0) = 0 := by
    have h := congrArg (algebraMap E Kb) (minpoly.aeval k x)
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def] at h
    exact h
  have hQx : Q.eval₂ ((algebraMap k Kb).comp (algebraMap A k)) (b 0) = 0 :=
    IsLocalization.integerNormalization_eval₂_eq_zero (nonZeroDivisors A) (algebraMap k Kb)
      P hPx
  -- `∑_i ψ_{Q_i} ∘ b^i = 0`
  set x' : endDiffSubring ψ hs := ⟨b 0, ⟨b, hb, rfl⟩⟩
  have hw : Q.eval₂ (ZilberPinkLowDim.Infra.EndoDegree.polyD ψ hs) x' = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ Q (ZilberPinkLowDim.Infra.EndoDegree.polyD ψ hs)
      (endDiffSubring ψ hs).subtype x'
    have h2 : ((endDiffSubring ψ hs).subtype).comp
        (ZilberPinkLowDim.Infra.EndoDegree.polyD ψ hs) =
        (algebraMap k Kb).comp (algebraMap A k) := by
      ext a <;> rfl
    rw [h2] at h1
    exact h1.trans hQx
  have h3 := Polynomial.hom_eval₂ Q (ZilberPinkLowDim.Infra.EndoDegree.polyD ψ hs)
    (ZilberPinkLowDim.Infra.EndoDegree.evalEnd ψ hs) x'
  rw [hw, map_zero] at h3
  have hev : ⇑(ZilberPinkLowDim.Infra.EndoDegree.evalEnd ψ hs x') =
      evalAdd (Fintype.card Fq) b := funext fun z =>
    ZilberPinkLowDim.Infra.EndoDegree.evalEnd_apply_of ψ hs hb x' rfl z
  have hfun : ∀ z : Kb, ∑ i ∈ Finset.range (d + 1), evalAdd (Fintype.card Fq)
      (phiAG ψ (Q.coeff i)) ((evalAdd (Fintype.card Fq) b)^[i] z) = 0 := by
    intro z
    have h4 := congrArg (fun f : AddMonoid.End Kb => f z) h3
    simp only [AddMonoid.End.zero_apply] at h4
    rw [Polynomial.eval₂_eq_sum_range' _ hQdeg,
      ZilberPinkLowDim.Infra.EndoDegree.addMonoidEnd_sum_apply] at h4
    refine Eq.trans ?_ h4.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    symm
    rw [AddMonoid.End.coe_mul, Function.comp_apply, RingHom.comp_apply,
      ZilberPinkLowDim.Infra.EndoDegree.evalEnd_polyD, AddMonoid.End.coe_pow, hev]
  -- polynomials
  set Pb := endoPoly (Fq := Fq) b e with hPb
  let B : ℕ → Kb[X] := fun i => (fun p => Pb.comp p)^[i] X
  have hBeval : ∀ i z, (B i).eval z = (evalAdd (Fintype.card Fq) b)^[i] z := by
    intro i z
    induction i with
    | zero => simp [B]
    | succ i ih =>
      simp only [B, Function.iterate_succ_apply'] at ih ⊢
      rw [eval_comp, ih, hPb, endoPoly_eval htop]
  have hBdeg : ∀ i, (B i).natDegree = (q ^ e) ^ i := by
    intro i
    induction i with
    | zero => simp [B]
    | succ i ih =>
      simp only [B, Function.iterate_succ_apply'] at ih ⊢
      rw [natDegree_comp, ih, hPb, endoPoly_natDegree he, pow_succ, mul_comm]
  let T : ℕ → Kb[X] := fun i => (Invariant.phiAPoly ψ (Q.coeff i)).comp (B i)
  have hTeval : ∀ i z, (T i).eval z = evalAdd (Fintype.card Fq) (phiAG ψ (Q.coeff i))
      ((evalAdd (Fintype.card Fq) b)^[i] z) := by
    intro i z
    simp only [T]
    rw [eval_comp, hBeval]
    exact (Invariant.evalAdd_phiAG ψ _ _).symm
  have hTdeg : ∀ i, Q.coeff i ≠ 0 →
      (T i).natDegree = q ^ (ψ.r * (Q.coeff i).natDegree) * (q ^ e) ^ i := by
    intro i hi
    simp only [T]
    rw [natDegree_comp, Invariant.phiAPoly_natDegree' ψ hi, hBdeg]
  have hT0 : ∀ i, Q.coeff i = 0 → T i = 0 := by
    intro i hi
    simp only [T]
    rw [hi, phiAPoly_zero, zero_comp]
  have hsum : ∑ i ∈ Finset.range (d + 1), T i = 0 := by
    refine Polynomial.funext fun z => ?_
    rw [eval_finsetSum, eval_zero, ← hfun z]
    exact Finset.sum_congr rfl fun i _ => hTeval i z
  rw [Finset.sum_range_succ] at hsum
  have hTd : T d = -∑ i ∈ Finset.range d, T i := by linear_combination hsum
  have hTd_deg : (T d).natDegree = q ^ (ψ.r * D.natDegree) * (q ^ e) ^ d := by
    rw [hTdeg d (by rw [hQd]; exact hD0), hQd]
  have hTd_pos : 1 ≤ (T d).natDegree := by
    rw [hTd_deg]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- the Newton polygon step
  obtain ⟨i, hid, hQi0, hineq⟩ : ∃ i < d, Q.coeff i ≠ 0 ∧
      ψ.r * D.natDegree + e * d ≤ ψ.r * (Q.coeff i).natDegree + e * i := by
    by_contra hcon
    push Not at hcon
    have hle : (T d).natDegree ≤ (T d).natDegree - 1 := by
      conv_lhs => rw [hTd, natDegree_neg]
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      by_cases hQ0 : Q.coeff i = 0
      · rw [hT0 i hQ0, natDegree_zero]; exact Nat.zero_le _
      · have hlt := hcon i hi' hQ0
        rw [hTdeg i hQ0, hTd_deg, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        have := pow_lt_pow_right₀ hq1 hlt
        omega
    omega
  -- `(d - i) e ≤ r deg p_i`
  have hPi0 : P.coeff i ≠ 0 := by
    intro h
    apply hQi0
    apply hinj
    rw [hQi, h, mul_zero, map_zero]
  have hDk : algebraMap A k D ≠ 0 := (map_ne_zero_iff _ hinj).mpr hD0
  have hdegQ : ((Q.coeff i).natDegree : ℤ) = D.natDegree + (P.coeff i).intDegree := by
    rw [← RatFunc.intDegree_polynomial, ← RatFunc.intDegree_polynomial (p := D)]
    change RatFunc.intDegree (algebraMap A k (Q.coeff i)) = RatFunc.intDegree (algebraMap A k D) + _
    rw [hQi, RatFunc.intDegree_mul hDk hPi0]
  have hexp : (e * (d - i) : ℕ) ≤ (ψ.r : ℤ) * (P.coeff i).intDegree := by
    have h1 : ((ψ.r * D.natDegree + e * d : ℕ) : ℤ) ≤ ((ψ.r * (Q.coeff i).natDegree + e * i : ℕ) : ℤ) :=
      by exact_mod_cast hineq
    push_cast at h1
    rw [hdegQ] at h1
    rw [Nat.cast_mul, Nat.cast_sub hid.le]
    nlinarith
  -- conclude
  have hcoef := card_zpow_coeff_le ψ hs x hid hPi0
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1.le
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have habs0 : 0 ≤ absE E (b 0) := Sec5.absE_nonneg _ _
  have hmain : ((q : ℝ) ^ e) ^ (d - i) ≤ (absE E (b 0) ^ ψ.r) ^ (d - i) := by
    calc ((q : ℝ) ^ e) ^ (d - i) = (q : ℝ) ^ (((e * (d - i) : ℕ) : ℤ)) := by
          rw [zpow_natCast, pow_mul]
      _ ≤ (q : ℝ) ^ ((ψ.r : ℤ) * (P.coeff i).intDegree) := zpow_le_zpow_right₀ hqR hexp
      _ = ((q : ℝ) ^ (P.coeff i).intDegree) ^ ψ.r := by
          rw [mul_comm, zpow_mul, zpow_natCast]
      _ ≤ (absE E (b 0) ^ (d - i)) ^ ψ.r := pow_le_pow_left₀ (by positivity) hcoef _
      _ = (absE E (b 0) ^ ψ.r) ^ (d - i) := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp hmain

end Spectral

end

end ZilberPinkLowDim.Infra.EndoHeight
