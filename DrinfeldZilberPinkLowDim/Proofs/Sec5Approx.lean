module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 5: `lem:approx` (`B_λ` is cocompact in `E_{λ,∞}`)

Task ZL-19, label `lem:approx` of `ZilberPinkLowDim.Sec5Draft`. The manuscript argues with
Riemann-Roch on the curve of `E_λ`. We use a more elementary argument: choose a `k`-basis
`e_1, …, e_n` of `E_λ` made of elements integral over `A`. Every `z ∈ E_{λ,∞}` is within `1` of
some `e = ∑ g_i e_i ∈ E_λ` (density), and `g_i = a_i + f_i` with `a_i ∈ A` and `f_i = 0` or
`deg f_i < 0`, so `|f_i| < 1`. Then `c = ∑ a_i e_i ∈ B_λ` and
`|z - c| ≤ 1 + ∑ |f_i| |e_i| ≤ 1 + ∑ |e_i|`. Only the triangle inequality is used. If `E_λ` is
not finite over `k` (impossible for a Drinfeld module, but not excluded by the definitions), the
absolute value is `1` on `E_λ ∖ 0`, and `c = 0`, `ρ = 2` work.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Basics

variable (G : ProdModule Fq Kb)

/-- `‖ι(x)‖ = |x|` for `x ∈ E_λ`. -/
theorem norm_coeE {lam : Fin G.cd.ℓ} (x : G.E lam) : ‖coeE G x‖ = absE (G.E lam) (x : Kb) :=
  AbsoluteValue.Completion.norm_coe _

/-- `E_λ` is dense in `E_{λ,∞}`. -/
theorem exists_coeE_near {lam : Fin G.cd.ℓ} (z : Einf G lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : G.E lam, ‖z - coeE G e‖ < ε := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (AbsoluteValue.Completion.denseRange_coe
    (v := absEAbv G lam)) z ε hε
  refine ⟨WithAbs.ofAbs y, ?_⟩
  rw [← dist_eq_norm]
  simpa [coeE] using hy

end Basics

omit [Fintype Fq] in
/-- Every rational function is a polynomial plus `0` or a function of negative degree. -/
theorem ratFunc_split (g : RatFunc Fq) :
    ∃ a : Polynomial Fq, g - algebraMap (Polynomial Fq) (RatFunc Fq) a = 0 ∨
      RatFunc.intDegree (g - algebraMap (Polynomial Fq) (RatFunc Fq) a) < 0 := by
  classical
  refine ⟨g.num / g.denom, ?_⟩
  have hden : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hdenK : algebraMap (Polynomial Fq) (RatFunc Fq) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hden
  have hg : g - algebraMap (Polynomial Fq) (RatFunc Fq) (g.num / g.denom) =
      algebraMap (Polynomial Fq) (RatFunc Fq) (g.num % g.denom) /
        algebraMap (Polynomial Fq) (RatFunc Fq) g.denom := by
    have key : g = algebraMap (Polynomial Fq) (RatFunc Fq) g.num /
        algebraMap (Polynomial Fq) (RatFunc Fq) g.denom := (RatFunc.num_div_denom g).symm
    have e1 : g - algebraMap (Polynomial Fq) (RatFunc Fq) (g.num / g.denom) =
        algebraMap (Polynomial Fq) (RatFunc Fq) g.num /
          algebraMap (Polynomial Fq) (RatFunc Fq) g.denom -
        algebraMap (Polynomial Fq) (RatFunc Fq) (g.num / g.denom) := by rw [← key]
    rw [e1, eq_div_iff hdenK, sub_mul, div_mul_cancel₀ _ hdenK, ← map_mul, ← map_sub]
    congr 1
    have := EuclideanDomain.div_add_mod g.num g.denom
    rw [mul_comm] at this
    linear_combination (-1 : Polynomial Fq) * this
  by_cases hr : g.num % g.denom = 0
  · left; rw [hg, hr, map_zero, zero_div]
  · right
    have hrK : algebraMap (Polynomial Fq) (RatFunc Fq) (g.num % g.denom) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hr
    rw [hg, RatFunc.intDegree_div hrK hdenK, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, sub_neg]
    have h := EuclideanDomain.mod_lt g.num hden
    exact_mod_cast Polynomial.natDegree_lt_natDegree hr h

/-- `|f| = q^{deg f}` on `k ⊆ E` for `E` finite over `k`. -/
theorem absE_algebraMap (E : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) E] (f : RatFunc Fq) (hf : f ≠ 0) :
    absE E (algebraMap (RatFunc Fq) Kb f) = (Fintype.card Fq : ℝ) ^ f.intDegree := by
  have hfE : algebraMap (RatFunc Fq) Kb f ∈ E ∧ algebraMap (RatFunc Fq) Kb f ≠ 0 :=
    ⟨E.algebraMap_mem f, (map_ne_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).mpr hf⟩
  unfold absE
  rw [dif_pos hfE]
  have ex : (⟨algebraMap (RatFunc Fq) Kb f, hfE.1⟩ : E) = algebraMap (RatFunc Fq) E f := rfl
  rw [ex, Algebra.norm_algebraMap]
  have hpow : ∀ j : ℕ, RatFunc.intDegree (f ^ j) = j * RatFunc.intDegree f := by
    intro j
    induction j with
    | zero => simp [RatFunc.intDegree_one]
    | succ j ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hf) hf, ih]; push_cast; ring
  rw [hpow, ← Real.rpow_intCast]
  congr 1
  have hn : (0 : ℝ) < Module.finrank (RatFunc Fq) E := by exact_mod_cast Module.finrank_pos
  push_cast
  field_simp

/-- **`lem:approx`.** "There is `ρ_λ > 0` such that every `z ∈ E_{λ,∞}` is `c + z'` with
`c ∈ B_λ` and `|z'| ≤ ρ_λ`." -/
theorem approx_core (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Einf G lam, ∃ c ∈ intE G lam, ‖z - coeE G c‖ ≤ ρ := by
  classical
  have hsub : ∀ e c : G.E lam, coeE G e - coeE G c = coeE G (e - c) := fun e c =>
    (AbsoluteValue.Completion.coe_sub (WithAbs.toAbs _ e) (WithAbs.toAbs _ c)).symm
  have h0int : (0 : G.E lam) ∈ intE G lam := by
    show (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem ((0 : G.E lam) : Kb)
    exact ⟨Polynomial.X, Polynomial.monic_X, by simp⟩
  by_cases hfin : FiniteDimensional (RatFunc Fq) (G.E lam)
  · let _ : Algebra (Polynomial Fq) (G.E lam) :=
      ((algebraMap (RatFunc Fq) (G.E lam)).comp
        (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra
    have : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨s, b, hb⟩ :=
      FiniteDimensional.exists_is_basis_integral (Polynomial Fq) (RatFunc Fq) (G.E lam)
    refine ⟨1 + ∑ i, absEAbv G lam (b i), by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (absEAbv G lam).nonneg (b i))
      linarith, fun z => ?_⟩
    obtain ⟨e, he⟩ := exists_coeE_near G z one_pos
    choose a ha using fun i => ratFunc_split (b.repr e i)
    set c : G.E lam := ∑ i, algebraMap (Polynomial Fq) (G.E lam) (a i) * b i with hc
    refine ⟨c, ?_, ?_⟩
    · have hci : IsIntegral (Polynomial Fq) c :=
        IsIntegral.sum _ fun i _ => (isIntegral_algebraMap).mul (hb i)
      obtain ⟨p, hpm, hp⟩ := hci
      have := Polynomial.hom_eval₂ p (algebraMap (Polynomial Fq) (G.E lam))
        (G.E lam).val.toRingHom c
      rw [hp, map_zero] at this
      exact ⟨p, hpm, this.symm⟩
    · have hec : e - c = ∑ i, algebraMap (RatFunc Fq) (G.E lam)
          (b.repr e i - algebraMap (Polynomial Fq) (RatFunc Fq) (a i)) * b i := by
        conv_lhs => rw [← b.sum_repr e]
        rw [hc, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sub, sub_mul, Algebra.smul_def]
        rfl
      have hsmall : ∀ i, absEAbv G lam (algebraMap (RatFunc Fq) (G.E lam)
          (b.repr e i - algebraMap (Polynomial Fq) (RatFunc Fq) (a i))) ≤ 1 := by
        intro i
        rcases ha i with h | h
        · rw [h, map_zero, map_zero]; exact zero_le_one
        · have hne : b.repr e i - algebraMap (Polynomial Fq) (RatFunc Fq) (a i) ≠ 0 := by
            intro h0; rw [h0, RatFunc.intDegree_zero] at h; exact lt_irrefl _ h
          change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) ≤ 1
          rw [absE_algebraMap _ _ hne]
          have hq : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
          exact zpow_le_one_of_nonpos₀ hq h.le
      calc ‖z - coeE G c‖ = ‖(z - coeE G e) + (coeE G e - coeE G c)‖ := by abel_nf
        _ ≤ ‖z - coeE G e‖ + ‖coeE G e - coeE G c‖ := norm_add_le _ _
        _ ≤ 1 + ∑ i, absEAbv G lam (b i) := by
          refine add_le_add he.le ?_
          rw [hsub, norm_coeE, hec]
          change absEAbv G lam _ ≤ _
          refine ((absEAbv G lam).sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [map_mul]
          exact mul_le_of_le_one_left ((absEAbv G lam).nonneg _) (hsmall i)
  · have h0 : Module.finrank (RatFunc Fq) (G.E lam) = 0 := Module.finrank_of_not_finite hfin
    have hle : ∀ x : G.E lam, absE (G.E lam) (x : Kb) ≤ 1 := by
      intro x
      unfold absE
      split_ifs
      · rw [h0]; simp
      · exact zero_le_one
    refine ⟨2, two_pos, fun z => ⟨0, h0int, ?_⟩⟩
    obtain ⟨e, he⟩ := exists_coeE_near G z one_pos
    calc ‖z - coeE G 0‖ = ‖(z - coeE G e) + (coeE G e - coeE G 0)‖ := by abel_nf
      _ ≤ ‖z - coeE G e‖ + ‖coeE G e - coeE G 0‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
          refine add_le_add he.le ?_
          rw [hsub, norm_coeE]; exact hle _
      _ = 2 := by norm_num

/-- `lem:approx` with the hypotheses (and binder order) of the draft statement. -/
theorem approx_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Einf G lam, ∃ c ∈ intE G lam, ‖z - coeE G c‖ ≤ ρ :=
  approx_core G lam

end

end ZilberPinkLowDim.Sec5
