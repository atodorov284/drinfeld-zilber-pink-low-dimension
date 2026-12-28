module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructureAux2
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.AtypicalBasic
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.Infra.PivotRadical

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:quotient` (task ZL-4, `opus-zpl-w1b`)

Statement: `ZilberPinkLowDim.quotient` (`Statement.lean`), discharged by `quotient_proof`.

Proof. Let `G` be normalized and `H_R` special. Choose pivots `P_λ` of each relation space `R_λ`
(`WeakZilberPink.SpecialGeneric.piv`, reduced echelon form over `E_λ`); the free coordinates are
`Jset R`, `|Jset R| = dim L`. For a pivot `i ∈ P_λ` with relation `c ∈ R_λ` (`c_i = 1`, `c = 0` on
the other pivots) clear denominators (`exists_common_denom`): `D c_j β_j ∈ R_λ = End ψ_λ` (here
`β_j ∈ End ψ_λ` because `G` is normalized, `beta_mem_endDiffs`). The row of `i` is a tuple of
endomorphisms with differentials `D c_j β_j`, zero at the other pivots. Then

* `H_R ⊆ ker f_N`: `f_b(e_G(X)) = e_ψ(∑ D c_j β_j X_j)` and `D c ∈ R_λ`
  (`SpecialGeneric.mem_specialIdeal_of_aeval_eq`).
* `f_N` is surjective: put the free coordinates to `0` and solve one-variable equations
  `b_{ii}(y_i) = z_i` (`b_{ii}` has nonzero differential).
* `ker f_N = ⋃_{t ∈ T} (t + H_R)` with `T = {t ∈ ker f_N : t_J = 0}` finite: the projection of
  `H_R` to the free coordinates is surjective (`C[H_R]` is integral over `C[X_J]`, lying over), and
  `t ∈ T` has each pivot coordinate a root of a nonzero one-variable polynomial.
* `(ker f_N)^0 = H_R`: an irreducible set through `0` in the finite union lies in one translate.
* The ideal of the `f_b` is radical: Jacobian criterion. In the pivot variables each `f_b` is a
  one-variable separable additive polynomial `b_{ii}(X_i)` plus a polynomial in the free
  variables; see `rowIdeal_isRadical`.
-/

universe u v w

namespace ZilberPinkLowDim

namespace QuotientProof

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-! ## 1. Rows of endomorphisms attached to the pivots -/

/-- In a normalized product, `β_i = dQ_i` is the differential of an endomorphism of `ψ_{λ(i)}`. -/
theorem beta_mem_endDiffs (hG : IsNormalized G) (i : Fin G.n) :
    G.β i ∈ endDiffs (G.cd.ψ (G.cd.cls i)) := by
  have hm : (G.N i).m = 1 := hG.1 i
  have hφ : G.φ i = G.cd.ψ (G.cd.cls i) := hG.2 i
  have hD : (G.N i).D = (G.N i).φ'.phiCoeffsG := by
    have h := (G.N i).D_pow
    rw [hm] at h
    simpa [addCompPowG, addCompG_addIdG_right] using h
  have hnat : (G.N i).φnat.phiCoeffsG = (G.N i).φ'.phiCoeffsG := by
    funext j
    rw [(G.N i).φnat_coeff, hm, pow_one, hD]
  have hiso : IsMorphG (G.N i).φ' (G.cd.ψ (G.cd.cls i)) (G.cd.iso i) := by
    obtain ⟨-, h2, h3⟩ := G.cd.iso_morph i
    refine ⟨(G.N i).P_morph.2.1, h2, ?_⟩
    rw [← hnat]
    exact h3
  have hP : IsMorphG (G.cd.ψ (G.cd.cls i)) (G.N i).φ' (G.N i).P := by
    obtain ⟨-, h2, h3⟩ := (G.N i).P_morph
    refine ⟨G.cd.ψ_s _, h2, ?_⟩
    have := congrArg DrinfeldData.phiCoeffsG hφ
    rw [← this]
    exact h3
  refine ⟨addCompG (Fintype.card Fq) (G.cd.iso i) (G.N i).P, isMorphG_comp_any hP hiso, ?_⟩
  rw [addCompG_zero_apply, (G.N i).P_zero, mul_one]
  rfl

/-- The zero sequence is an endomorphism. -/
theorem isMorphG_zero' (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) : IsMorphG ψ ψ (0 : ℕ → Kb) := by
  refine ⟨hs, hs, ⟨0, fun _ _ => rfl⟩, ?_⟩
  funext n
  simp only [addCompG, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  refine (Finset.sum_eq_zero fun i _ => ?_).symm
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

/-- The row of a pivot `i ∈ P_λ`: endomorphisms `b_j` with `b_j(0) = c_j β_j` for a relation
`c ∈ R_λ`, `b_j = 0` at the other pivots and `b_i(0) ≠ 0`. -/
theorem exists_pivot_row (hG : IsNormalized G) (R : G.RelSys) (lam : Fin G.cd.ℓ) (i : G.Idx lam)
    (hi : i ∈ SpecialGeneric.piv R lam) :
    ∃ b : G.Idx lam → ℕ → Kb, IsRow G lam b ∧
      (∀ j ∈ SpecialGeneric.piv R lam, j ≠ i → b j = 0) ∧ b i 0 ≠ 0 ∧
      ∃ c ∈ R.R lam, ∀ j, b j 0 = (c j : Kb) * G.β j.1 := by
  classical
  obtain ⟨c0, hc0, hc0i, hc0p⟩ := SpecialGeneric.piv_rel R lam i hi
  have hβ : ∀ j : G.Idx lam, G.β j.1 ∈ G.E lam := fun j => by
    have h := beta_mem_endDiffs G hG j.1
    rw [j.2] at h
    exact IntermediateField.subset_adjoin _ _ h
  let v : G.Idx lam → G.E lam := fun j => c0 j * ⟨G.β j.1, hβ j⟩
  obtain ⟨D, hD, hD0, hDv⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) v
  choose bb hbb hbb0 using hDv
  refine ⟨fun j => if j ∈ SpecialGeneric.piv R lam ∧ j ≠ i then 0 else bb j, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact isMorphG_zero' _ (G.cd.ψ_s lam)
    · exact hbb j
  · intro j hj hji
    simp [hj, hji]
  · simp only [ne_eq, not_true_eq_false, and_false, ite_false]
    rw [hbb0]
    simp only [v, hc0i, one_mul]
    exact mul_ne_zero hD0 (G.β_ne_zero i.1)
  · let Dm : G.E lam := ⟨D, IntermediateField.subset_adjoin _ _ hD⟩
    refine ⟨Dm • c0, Submodule.smul_mem _ _ hc0, fun j => ?_⟩
    dsimp only
    split_ifs with hj
    · simp [hc0p j hj.1 hj.2, Dm]
    · rw [hbb0]
      simp only [v, Dm, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
      ring

/-! ## 2. Evaluating rows -/

/-- A finitely supported additive polynomial as a finite sum. -/
theorem finsum_addPoly_eq {σ : Type*} {K : Type*} [Field K] (b : ℕ → K) {B : ℕ}
    (hB : ∀ i, B < i → b i = 0) (j : σ) :
    (∑ᶠ e : ℕ, MvPolynomial.C (b e) * MvPolynomial.X j ^ (Fintype.card Fq ^ e)) =
      ∑ e ∈ Finset.range (B + 1), MvPolynomial.C (b e) * MvPolynomial.X j ^ (Fintype.card Fq ^ e) := by
  apply finsum_eq_sum_of_support_subset
  intro e he
  simp only [Function.mem_support, ne_eq] at he
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact he (by rw [hB e (by omega), map_zero, zero_mul])

/-- `f_b` as a polynomial evaluates to `f_b`. -/
theorem aeval_rowPoly {C : Type u} [Field C] [Algebra Kb C] {lam : Fin G.cd.ℓ}
    {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b) (y : Fin G.n → C) :
    MvPolynomial.aeval y (rowPoly G b) = rowMap G b y := by
  classical
  unfold rowPoly rowMap
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨B, hB⟩ := (hb j).2.2.1
  rw [finsum_addPoly_eq (Fq := Fq) (b j) hB, DenisAxSchanuel.evalAdd_eq_sum hB, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [MvPolynomial.aeval_X]

/-- A row whose differentials are `c_j β_j` for a relation `c ∈ R_λ` lies in `I(H_R)`
(normalized `G`). -/
theorem map_rowPoly_mem_specialIdeal (hG : IsNormalized G) (C : Type u) [Field C] [Algebra Kb C]
    (R : G.RelSys) {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (hc : ∃ c ∈ R.R lam, ∀ j, b j 0 = (c j : Kb) * G.β j.1) :
    MvPolynomial.map (algebraMap Kb C) (rowPoly G b) ∈ R.specialIdeal C := by
  classical
  obtain ⟨c, hcR, hcb⟩ := hc
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  refine SpecialGeneric.mem_specialIdeal_of_aeval_eq C R lam c hcR _ ?_
  unfold rowPoly
  rw [map_sum, map_sum, DenisAxSchanuel.addSubst_sum_arg]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨B, hB⟩ := (hb j).2.2.1
  have hφ : G.φ j.1 = G.cd.ψ lam := by rw [hG.2 j.1, j.2]
  have hbm : IsMorphG (G.φ j.1) (G.cd.ψ lam) (b j) := by rw [hφ]; exact hb j
  have hX0 : MvPowerSeries.constantCoeff (MvPowerSeries.X (R := C) j.1) = 0 :=
    MvPowerSeries.constantCoeff_X _
  have h := FormalCriterion.apE_addSubst_morph (C := C) hbm hB hX0
  rw [finsum_addPoly_eq (Fq := Fq) (b j) hB, map_sum, map_sum, hG.1 j.1, pow_one, ← hcb j, ← h,
    ← FormalCriterion.expSubst_eq, FormalCriterion.expSubst_X]
  simp [FormalCriterion.apE, MvPowerSeries.algebraMap_apply]

/-- `H_R ⊆ {f_b = 0}` for such a row. -/
theorem rowMap_eq_zero_of_mem (hG : IsNormalized G) {C : Type u} [Field C] [Algebra Kb C]
    (R : G.RelSys) {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (hc : ∃ c ∈ R.R lam, ∀ j, b j 0 = (c j : Kb) * G.β j.1) {y : Fin G.n → C}
    (hy : y ∈ R.specialSet C) : rowMap G b y = 0 := by
  have h := hy _ (map_rowPoly_mem_specialIdeal G hG C R hb hc)
  rw [← aeval_rowPoly G hb, ← h, MvPolynomial.aeval_map_algebraMap]

/-! ## 3. One-variable additive polynomials -/

section OneVar

variable {C : Type u} [Field C] [Algebra Kb C]

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The polynomial `∑_{e ≤ B} b_e X^{q^e}` over `C`. -/
def addPoly (b : ℕ → Kb) (B : ℕ) : Polynomial C :=
  ∑ e ∈ Finset.range (B + 1), Polynomial.C (algebraMap Kb C (b e)) *
    Polynomial.X ^ (Fintype.card Fq ^ e)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem evalAdd_eq_eval_addPoly {b : ℕ → Kb} {B : ℕ} (hB : ∀ i, B < i → b i = 0) (x : C) :
    evalAdd (Fintype.card Fq) b x = (addPoly (Fq := Fq) (C := C) b B).eval x := by
  rw [DenisAxSchanuel.evalAdd_eq_sum hB, addPoly, Polynomial.eval_finsetSum]
  simp

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem coeff_one_addPoly (b : ℕ → Kb) (B : ℕ) :
    (addPoly (Fq := Fq) (C := C) b B).coeff 1 = algebraMap Kb C (b 0) := by
  classical
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  rw [addPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro e _ he
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    intro h
    exact he ((Nat.pow_eq_one.1 h.symm).resolve_left hq.ne')
  · simp

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A one-variable additive polynomial with nonzero differential has finitely many roots. -/
theorem finite_evalAdd_eq_zero {b : ℕ → Kb} {B : ℕ} (hB : ∀ i, B < i → b i = 0) (hb0 : b 0 ≠ 0) :
    {x : C | evalAdd (Fintype.card Fq) b x = 0}.Finite := by
  have hp : addPoly (Fq := Fq) (C := C) b B ≠ 0 := by
    intro h
    have := coeff_one_addPoly (Fq := Fq) (C := C) b B
    rw [h, Polynomial.coeff_zero] at this
    exact hb0 ((algebraMap Kb C).injective (by rw [← this, map_zero]))
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun x hx => ?_
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [Polynomial.IsRoot, ← evalAdd_eq_eval_addPoly hB]
  exact hx

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A one-variable additive polynomial with nonzero differential is surjective. -/
theorem evalAdd_surjective [IsAlgClosed C] {b : ℕ → Kb} {B : ℕ} (hB : ∀ i, B < i → b i = 0)
    (hb0 : b 0 ≠ 0) (z : C) : ∃ x : C, evalAdd (Fintype.card Fq) b x = z := by
  set p := addPoly (Fq := Fq) (C := C) b B - Polynomial.C z
  have hc : p.coeff 1 ≠ 0 := by
    rw [Polynomial.coeff_sub, coeff_one_addPoly, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
    exact (map_ne_zero _).2 hb0
  have hdeg : p.degree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_degree_eq_zero h, Polynomial.coeff_C, if_neg one_ne_zero] at hc
    exact hc rfl
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨x, ?_⟩
  rw [evalAdd_eq_eval_addPoly hB]
  have := hx
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at this
  exact this

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem evalAdd_zero_right (b : ℕ → Kb) : evalAdd (Fintype.card Fq) b (0 : C) = 0 := by
  unfold evalAdd
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem evalAdd_zero_left (x : C) : evalAdd (Fintype.card Fq) (0 : ℕ → Kb) x = 0 := by
  unfold evalAdd
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  simp

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `f_b` is additive. -/
theorem rowMap_add {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (y y' : Fin G.n → C) : rowMap G b (y + y') = rowMap G b y + rowMap G b y' := by
  have := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb C
  unfold rowMap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨B, hB⟩ := (hb j).2.2.1
  exact ZilberPink.Infra.evalAdd_add_of_supp C hB _ _

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem rowMap_neg {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (y : Fin G.n → C) : rowMap G b (-y) = -rowMap G b y := by
  have h := rowMap_add G hb y (-y)
  rw [add_neg_cancel] at h
  have h0 : rowMap G b (0 : Fin G.n → C) = 0 := by
    unfold rowMap
    exact Finset.sum_eq_zero fun j _ => evalAdd_zero_right _
  rw [h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

end OneVar

/-! ## 4. The projection of `H_R` to the free coordinates is surjective -/

/-- Lying over for `C[X_J] → C[H_R]` (integral and injective, `SpecialStructureAux2`): every
assignment of the free coordinates `Jset R` extends to a point of `H_R`. -/
theorem exists_specialSet_free {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (R : G.RelSys) (w : Fin G.n → C) :
    ∃ h ∈ R.specialSet C, ∀ j ∈ SpecialGeneric.Jset R, h j = w j := by
  classical
  let φ : MvPolynomial (SpecialGeneric.Jset R) C →ₐ[C] MvPolynomial (Fin G.n) C :=
    MvPolynomial.rename (fun k : SpecialGeneric.Jset R => k.1)
  let J := R.specialIdeal C
  have hgen : ∀ f : MvPolynomial (SpecialGeneric.Jset R) C,
      SpecialGeneric.genHom C R (φ f) =
        MvPolynomial.aeval (fun k : SpecialGeneric.Jset R => SpecialGeneric.genE C R k.1) f := by
    intro f
    simp only [φ, SpecialGeneric.genHom, MvPolynomial.aeval_rename]
    rfl
  have hI : J.comap φ.toRingHom ≤ ⊥ := by
    intro f hf
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
    have h1 : SpecialGeneric.genHom C R (φ f) = 0 := by
      have := hf
      rw [show J = R.specialIdeal C from rfl, SpecialGeneric.specialIdeal_eq_ker] at this
      exact this
    rw [hgen] at h1
    rw [Ideal.mem_bot]
    exact SpecialGeneric.genE_free_injective C R (by rw [h1, map_zero])
  have hint : ∀ i : Fin G.n, ((Ideal.Quotient.mk J).comp φ.toRingHom).IsIntegralElem
      (Ideal.Quotient.mk J (MvPolynomial.X i)) := by
    intro i
    obtain ⟨g, F, hg, hgF⟩ := SpecialGeneric.integral_rel C R i
    refine SpecialGeneric.isIntegralElem_of_aeval_eq (b := Ideal.Quotient.mk J (MvPolynomial.X i))
      ((Ideal.Quotient.mkₐ C J).comp φ) g (Nat.pos_of_ne_zero hg) F ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk C J, Polynomial.aeval_algHom_apply, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq,
      show J = R.specialIdeal C from rfl, SpecialGeneric.specialIdeal_eq_ker, RingHom.mem_ker,
      map_sub, hgen, ← Polynomial.aeval_algHom_apply]
    simp only [SpecialGeneric.genHom, MvPolynomial.aeval_X]
    rw [hgF, sub_self]
  have hz : (fun k : SpecialGeneric.Jset R => w k.1) ∈ MvPolynomial.zeroLocus C
      (⊥ : Ideal (MvPolynomial (SpecialGeneric.Jset R) C)) := by
    intro f hf
    rw [Ideal.mem_bot] at hf
    rw [hf, map_zero]
  obtain ⟨h, hh, hhw⟩ := WeakZilberPink.exists_preimage_of_isIntegralElem φ J ⊥ hI hint hz
  refine ⟨h, hh, fun j hj => ?_⟩
  have := hhw ⟨j, hj⟩
  simpa [φ] using this

/-! ## 5. Radicality (Jacobian criterion) -/

/-- **Radicality of the ideal of `f_N`.** Rows `N_q` (`q = (λ, k)`) with pivot coordinates
`pc q` (injective, in the block of `q`) such that `N_q` is zero at the other pivots and has nonzero
differential at its own pivot. In the pivot variables each `f_{N_q}` is `b_q(X_{pc q})` plus a
polynomial in the free variables, with `b_q` a one-variable additive polynomial with
`b_q'(0) ≠ 0`, so the Jacobian with respect to the pivot variables is an invertible constant
diagonal matrix and the ideal is radical. -/
theorem rowIdeal_isRadical {s : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (s lam) → G.Idx lam → ℕ → Kb)
    (pc : (Σ lam, Fin (s lam)) → Fin G.n) (hrow : ∀ lam i, IsRow G lam (N lam i))
    (hpc : ∀ q, G.cd.cls (pc q) = q.1) (hinj : Function.Injective pc)
    (hdiag : ∀ q, N q.1 q.2 ⟨pc q, hpc q⟩ 0 ≠ 0)
    (hoff : ∀ q q', q ≠ q' → ∀ h : G.cd.cls (pc q') = q.1, N q.1 q.2 ⟨pc q', h⟩ = 0) :
    (Ideal.span (Set.range fun p : Σ lam, Fin (s lam) => rowPoly G (N p.1 p.2))).IsRadical := by
  classical
  set Q0 := Fintype.card Fq
  have hQ0 : 2 ≤ Q0 := by have := Fintype.one_lt_card (α := Fq); omega
  have hQK : (Q0 : Kb) = 0 := by
    have h1 := FiniteField.cast_card_eq_zero Fq
    have h2 := congrArg ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))) h1
    rwa [map_natCast, map_zero] at h2
  let j0 : ∀ q : Σ lam, Fin (s lam), G.Idx q.1 := fun q => ⟨pc q, hpc q⟩
  let a : (Σ lam, Fin (s lam)) → ℕ → Kb := fun q => N q.1 q.2 (j0 q)
  choose B hB using fun q : Σ lam, Fin (s lam) => (hrow q.1 q.2 (j0 q)).2.2.1
  let h : (Σ lam, Fin (s lam)) → MvPolynomial (Fin G.n) Kb := fun q =>
    ∑ j ∈ Finset.univ.erase (j0 q),
      ∑ᶠ e : ℕ, MvPolynomial.C (N q.1 q.2 j e) * MvPolynomial.X j.1 ^ (Fintype.card Fq ^ e)
  have heq : (fun p : Σ lam, Fin (s lam) => rowPoly G (N p.1 p.2)) =
      PivotRadical.pivPoly Q0 pc a B h := by
    funext q
    unfold rowPoly PivotRadical.pivPoly
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (j0 q)),
      finsum_addPoly_eq (Fq := Fq) (N q.1 q.2 (j0 q)) (hB q)]
  have hh : ∀ q, ∀ m ∈ (h q).support, ∀ q', m (pc q') = 0 := by
    intro q
    suffices hmem : h q ∈ MvPolynomial.restrictSupport Kb {m | ∀ q', m (pc q') = 0} from
      fun m hm => ((MvPolynomial.mem_restrictSupport_iff Kb).1 hmem) hm
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨Bj, hBj⟩ := (hrow q.1 q.2 j).2.2.1
    rw [finsum_addPoly_eq (Fq := Fq) (N q.1 q.2 j) hBj]
    refine Submodule.sum_mem _ fun e _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mem_restrictSupport]
    by_cases hjp : ∃ q', pc q' = j.1
    · right
      obtain ⟨q', hq'⟩ := hjp
      have hqq : q ≠ q' := by
        rintro rfl
        exact (Finset.mem_erase.1 hj).1 (Subtype.ext hq'.symm)
      have h0 := hoff q q' hqq (by rw [hq']; exact j.2)
      rw [show (⟨pc q', _⟩ : G.Idx q.1) = j from Subtype.ext hq'] at h0
      rw [h0]
      rfl
    · left
      intro q'
      rw [Finsupp.single_apply, if_neg]
      exact fun h' => hjp ⟨q', h'.symm⟩
  rw [heq]
  exact PivotRadical.isRadical_span_pivPoly Q0 pc a B h hQ0 hQK hinj hB (fun q => hdiag q) hh

/-! ## 6. Assembly -/

/-- An irreducible set inside a finite union of closed sets lies in one of them. -/
theorem subset_of_subset_biUnion_irred {σ : Type*} {C : Type*} [Field C] {Y : Set (σ → C)}
    (hY : IsIrred Y) {ι : Type*} (S : Set ι) (hS : S.Finite) (A : ι → Set (σ → C))
    (hA : ∀ i ∈ S, IsZarClosed (A i)) (h : Y ⊆ ⋃ i ∈ S, A i) : ∃ i ∈ S, Y ⊆ A i := by
  classical
  by_contra hne
  push_neg at hne
  have key : ∀ i ∈ S, ∃ p : MvPolynomial σ C,
      (∀ z ∈ A i, MvPolynomial.aeval z p = 0) ∧ p ∉ MvPolynomial.vanishingIdeal C Y := by
    intro i hi
    obtain ⟨I, hI⟩ := hA i hi
    obtain ⟨x, hxV, hxA⟩ := Set.not_subset.mp (hne i hi)
    rw [hI, MvPolynomial.mem_zeroLocus_iff] at hxA
    push_neg at hxA
    obtain ⟨p, hp, hpx⟩ := hxA
    refine ⟨p, fun z hz => ?_, fun hmem => hpx ?_⟩
    · rw [hI] at hz
      exact hz p hp
    · exact (MvPolynomial.mem_vanishingIdeal_iff).1 hmem x hxV
  choose! p hp1 hp2 using key
  have : (MvPolynomial.vanishingIdeal C Y).IsPrime := hY.2
  have hprod : ∏ i ∈ hS.toFinset, p i ∈ MvPolynomial.vanishingIdeal C Y := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (h hz)
    rw [map_prod]
    exact Finset.prod_eq_zero (hS.mem_toFinset.2 hi) (hp1 i hi z hzi)
  obtain ⟨i, hi, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  exact hp2 i (hS.mem_toFinset.1 hi) hmem

theorem mem_piv_self (R : G.RelSys) {l : Fin G.cd.ℓ} (a : G.Idx l)
    (ha : a ∈ SpecialGeneric.piv R l) :
    (⟨a.1, rfl⟩ : G.Idx (G.cd.cls a.1)) ∈ SpecialGeneric.piv R (G.cd.cls a.1) := by
  obtain ⟨i, rfl⟩ := a
  exact ha

/-- **Pivot rows** for a special subgroup `H_R` of a normalized product: rows of endomorphisms
attached to the pivots, with the evaluation formula on points with vanishing free coordinates and
`(ker f_N)^0 = H_R`. (Shared with `normalized_point_closure`.) -/
theorem exists_pivot_package {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (hG : IsNormalized G) (R : G.RelSys) :
    ∃ (s : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (s lam) → G.Idx lam → ℕ → Kb)
      (pc : (Σ lam, Fin (s lam)) → Fin G.n) (hpc : ∀ q, G.cd.cls (pc q) = q.1),
      (∀ lam i, IsRow G lam (N lam i)) ∧
      (∀ lam k, ∃ c ∈ R.R lam, ∀ j, N lam k j 0 = (c j : Kb) * G.β j.1) ∧
      Function.Injective pc ∧ (∀ q, N q.1 q.2 ⟨pc q, hpc q⟩ 0 ≠ 0) ∧
      (∀ q q', q ≠ q' → ∀ h : G.cd.cls (pc q') = q.1, N q.1 q.2 ⟨pc q', h⟩ = 0) ∧
      (∀ j, j ∈ SpecialGeneric.Jset R ↔ ∀ q, pc q ≠ j) ∧
      (∀ t : Fin G.n → C, (∀ j ∈ SpecialGeneric.Jset R, t j = 0) → ∀ q : Σ lam, Fin (s lam),
        rowMap G (N q.1 q.2) t = evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) (t (pc q))) ∧
      idComp (kerRows G C N) = R.specialSet C := by
  classical
  let P := SpecialGeneric.piv R
  let s : Fin G.cd.ℓ → ℕ := fun lam => (P lam).card
  let e : ∀ lam, Fin (s lam) ≃ P lam := fun lam => (P lam).equivFin.symm
  have hrow : ∀ lam (k : Fin (s lam)), ∃ b : G.Idx lam → ℕ → Kb, IsRow G lam b ∧
      (∀ j ∈ P lam, j ≠ (e lam k).1 → b j = 0) ∧ b (e lam k).1 0 ≠ 0 ∧
      ∃ c ∈ R.R lam, ∀ j, b j 0 = (c j : Kb) * G.β j.1 :=
    fun lam k => exists_pivot_row G hG R lam (e lam k).1 (e lam k).2
  choose N hNrow hNzero hNne hNc using hrow
  -- pivot coordinates
  let pc : (Σ lam, Fin (s lam)) → Fin G.n := fun q => (e q.1 q.2).1.1
  have hpc : ∀ q, G.cd.cls (pc q) = q.1 := fun q => (e q.1 q.2).1.2
  have hpcinj : Function.Injective pc := by
    rintro ⟨l, k⟩ ⟨l', k'⟩ h
    have hl : l = l' := by
      have h1 := hpc ⟨l, k⟩
      have h2 := hpc ⟨l', k'⟩
      rw [h] at h1
      exact h1.symm.trans h2
    subst hl
    have : e l k = e l k' := Subtype.ext (Subtype.ext h)
    rw [(e l).injective this]
  have hJ : ∀ j : Fin G.n, j ∈ SpecialGeneric.Jset R ↔
      (⟨j, rfl⟩ : G.Idx (G.cd.cls j)) ∉ P (G.cd.cls j) := by
    intro j
    simp [SpecialGeneric.Jset, P]
  have hmemP : ∀ q, (⟨pc q, rfl⟩ : G.Idx (G.cd.cls (pc q))) ∈ P (G.cd.cls (pc q)) :=
    fun q => mem_piv_self G R _ (e q.1 q.2).2
  have hpcJ : ∀ q, pc q ∉ SpecialGeneric.Jset R := fun q h => (hJ _).1 h (hmemP q)
  have hJpc : ∀ j, j ∉ SpecialGeneric.Jset R → ∃ q, pc q = j := by
    intro j hj
    have hj' : (⟨j, rfl⟩ : G.Idx (G.cd.cls j)) ∈ P (G.cd.cls j) := by
      by_contra h
      exact hj ((hJ j).2 h)
    exact ⟨⟨G.cd.cls j, (e _).symm ⟨_, hj'⟩⟩, by simp [pc]⟩
  have hoff : ∀ q q', q ≠ q' → ∀ h : G.cd.cls (pc q') = q.1, N q.1 q.2 ⟨pc q', h⟩ = 0 := by
    rintro ⟨l, k⟩ ⟨l', k'⟩ hne h
    have hl : l' = l := (hpc ⟨l', k'⟩).symm.trans h
    subst hl
    have hx : (⟨pc ⟨l', k'⟩, h⟩ : G.Idx l') = (e l' k').1 := Subtype.ext rfl
    refine hNzero l' k _ ?_ ?_
    · rw [hx]; exact (e l' k').2
    · intro heq
      apply hne
      have : e l' k' = e l' k := Subtype.ext (by rw [← hx, heq])
      rw [(e l').injective this]
  have hdiag : ∀ q, N q.1 q.2 ⟨pc q, hpc q⟩ 0 ≠ 0 := fun q => hNne q.1 q.2
  have heval : ∀ t : Fin G.n → C, (∀ j ∈ SpecialGeneric.Jset R, t j = 0) →
      ∀ q : Σ lam, Fin (s lam),
        rowMap G (N q.1 q.2) t = evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) (t (pc q)) := by
    intro t ht q
    unfold rowMap
    rw [Finset.sum_eq_single (⟨pc q, hpc q⟩ : G.Idx q.1)]
    · intro j _ hj
      by_cases hjJ : j.1 ∈ SpecialGeneric.Jset R
      · rw [ht _ hjJ, evalAdd_zero_right]
      · obtain ⟨q', hq'⟩ := hJpc _ hjJ
        have hqq : q ≠ q' := by
          rintro rfl
          exact hj (Subtype.ext hq'.symm)
        have h0 := hoff q q' hqq (by rw [hq']; exact j.2)
        rw [show (⟨pc q', _⟩ : G.Idx q.1) = j from Subtype.ext hq'] at h0
        rw [h0, evalAdd_zero_left]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hHker : R.specialSet C ⊆ kerRows G C N := fun y hy lam k =>
    rowMap_eq_zero_of_mem G hG R (hNrow lam k) (hNc lam k) hy
  -- the finite set of coset representatives
  let T : Set (Fin G.n → C) := {t | t ∈ kerRows G C N ∧ ∀ j ∈ SpecialGeneric.Jset R, t j = 0}
  have hTfin : T.Finite := by
    have hfin : (Set.pi Set.univ fun q : Σ lam, Fin (s lam) =>
        {x : C | evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) x = 0}).Finite := by
      refine Set.Finite.pi fun q => ?_
      obtain ⟨B, hB⟩ := (hNrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
      exact finite_evalAdd_eq_zero hB (hdiag q)
    refine Set.Finite.of_finite_image (f := fun t q => t (pc q)) (hfin.subset ?_) ?_
    · rintro _ ⟨t, ⟨htk, htJ⟩, rfl⟩ q _
      simp only [Set.mem_setOf_eq]
      rw [← heval t htJ q]
      exact htk q.1 q.2
    · rintro t ⟨-, htJ⟩ t' ⟨-, htJ'⟩ h
      funext j
      by_cases hj : j ∈ SpecialGeneric.Jset R
      · rw [htJ j hj, htJ' j hj]
      · obtain ⟨q, rfl⟩ := hJpc j hj
        exact congrFun h q
  have hker : kerRows G C N = ⋃ t ∈ T, transl t (R.specialSet C) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      obtain ⟨h, hh, hhy⟩ := exists_specialSet_free G R y
      refine ⟨y - h, ⟨fun lam k => ?_, fun j hj => by rw [Pi.sub_apply, hhy j hj, sub_self]⟩,
        h, hh, by simp⟩
      rw [sub_eq_add_neg, rowMap_add G (hNrow lam k), rowMap_neg G (hNrow lam k), hy lam k,
        hHker hh lam k, neg_zero, add_zero]
    · rintro ⟨t, ⟨htk, -⟩, h, hh, rfl⟩ lam k
      rw [rowMap_add G (hNrow lam k), htk lam k, hHker hh lam k, add_zero]
  have hHirr := (special_isConnAlgSubgroup_proof G (C := C) R).1
  refine ⟨s, N, pc, hpc, hNrow, hNc, hpcinj, hdiag, hoff, ?_, heval, ?_⟩
  · intro j
    constructor
    · rintro hj q rfl
      exact hpcJ q hj
    · intro h
      by_contra hj
      obtain ⟨q, hq⟩ := hJpc j hj
      exact h q hq
  · -- `(ker f_N)^0 = H_R`
    apply Set.Subset.antisymm
    · rintro x ⟨Y, ⟨hY, hY0, hYM⟩, hxY⟩
      rw [hker] at hYM
      obtain ⟨t, -, hYt⟩ := subset_of_subset_biUnion_irred hY T hTfin
        (fun t => transl t (R.specialSet C))
        (fun t _ => ZilberPink.Infra.isZarClosed_transl t hHirr.1.closed) hYM
      obtain ⟨h0, hh0, h0eq⟩ := hYt hY0
      obtain ⟨h, hh, rfl⟩ := hYt hxY
      have ht : t = -h0 := eq_neg_of_add_eq_zero_left h0eq
      rw [ht]
      exact hHirr.1.add_mem _ (hHirr.1.neg_mem _ hh0) _ hh
    · intro x hx
      exact Set.mem_sUnion.2 ⟨R.specialSet C,
        ⟨⟨hHirr.1.closed, hHirr.2⟩, hHirr.1.zero_mem, hHker⟩, hx⟩


theorem quotient_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G) (R : G.RelSys) :
    ∃ (s : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (s lam) → G.Idx lam → ℕ → Kb),
      (∀ lam, s lam ≤ Fintype.card (G.Idx lam)) ∧ ∑ lam, s lam + R.dim = G.n ∧
      (∀ lam i, IsRow G lam (N lam i)) ∧
      (∀ z : (Σ lam, Fin (s lam)) → C, ∃ y : Fin G.n → C, ∀ lam i, rowMap G (N lam i) y = z ⟨lam, i⟩) ∧
      LinearIndependent Kb (fun p : Σ lam, Fin (s lam) => fun j : Fin G.n =>
        if h : G.cd.cls j = p.1 then N p.1 p.2 ⟨j, h⟩ 0 else 0) ∧
      idComp (kerRows G C N) = R.specialSet C ∧
      (Ideal.span (Set.range fun p : Σ lam, Fin (s lam) => rowPoly G (N p.1 p.2))).IsRadical ∧
      ∃ T : Set (Fin G.n → C), T.Finite ∧ kerRows G C N = ⋃ t ∈ T, transl t (R.specialSet C) := by
  classical
  let P := SpecialGeneric.piv R
  let s : Fin G.cd.ℓ → ℕ := fun lam => (P lam).card
  let e : ∀ lam, Fin (s lam) ≃ P lam := fun lam => (P lam).equivFin.symm
  have hrow : ∀ lam (k : Fin (s lam)), ∃ b : G.Idx lam → ℕ → Kb, IsRow G lam b ∧
      (∀ j ∈ P lam, j ≠ (e lam k).1 → b j = 0) ∧ b (e lam k).1 0 ≠ 0 ∧
      ∃ c ∈ R.R lam, ∀ j, b j 0 = (c j : Kb) * G.β j.1 :=
    fun lam k => exists_pivot_row G hG R lam (e lam k).1 (e lam k).2
  choose N hNrow hNzero hNne hNc using hrow
  -- pivot coordinates
  let pc : (Σ lam, Fin (s lam)) → Fin G.n := fun q => (e q.1 q.2).1.1
  have hpc : ∀ q, G.cd.cls (pc q) = q.1 := fun q => (e q.1 q.2).1.2
  have hpcinj : Function.Injective pc := by
    rintro ⟨l, k⟩ ⟨l', k'⟩ h
    have hl : l = l' := by
      have h1 := hpc ⟨l, k⟩
      have h2 := hpc ⟨l', k'⟩
      rw [h] at h1
      exact h1.symm.trans h2
    subst hl
    have : e l k = e l k' := Subtype.ext (Subtype.ext h)
    rw [(e l).injective this]
  have hJ : ∀ j : Fin G.n, j ∈ SpecialGeneric.Jset R ↔
      (⟨j, rfl⟩ : G.Idx (G.cd.cls j)) ∉ P (G.cd.cls j) := by
    intro j
    simp [SpecialGeneric.Jset, P]
  have hmemP : ∀ q, (⟨pc q, rfl⟩ : G.Idx (G.cd.cls (pc q))) ∈ P (G.cd.cls (pc q)) :=
    fun q => mem_piv_self G R _ (e q.1 q.2).2
  have hpcJ : ∀ q, pc q ∉ SpecialGeneric.Jset R := fun q h => (hJ _).1 h (hmemP q)
  have hJpc : ∀ j, j ∉ SpecialGeneric.Jset R → ∃ q, pc q = j := by
    intro j hj
    have hj' : (⟨j, rfl⟩ : G.Idx (G.cd.cls j)) ∈ P (G.cd.cls j) := by
      by_contra h
      exact hj ((hJ j).2 h)
    exact ⟨⟨G.cd.cls j, (e _).symm ⟨_, hj'⟩⟩, by simp [pc]⟩
  have hoff : ∀ q q', q ≠ q' → ∀ h : G.cd.cls (pc q') = q.1, N q.1 q.2 ⟨pc q', h⟩ = 0 := by
    rintro ⟨l, k⟩ ⟨l', k'⟩ hne h
    have hl : l' = l := (hpc ⟨l', k'⟩).symm.trans h
    subst hl
    have hx : (⟨pc ⟨l', k'⟩, h⟩ : G.Idx l') = (e l' k').1 := Subtype.ext rfl
    refine hNzero l' k _ ?_ ?_
    · rw [hx]; exact (e l' k').2
    · intro heq
      apply hne
      have : e l' k' = e l' k := Subtype.ext (by rw [← hx, heq])
      rw [(e l').injective this]
  have hdiag : ∀ q, N q.1 q.2 ⟨pc q, hpc q⟩ 0 ≠ 0 := fun q => hNne q.1 q.2
  have heval : ∀ t : Fin G.n → C, (∀ j ∈ SpecialGeneric.Jset R, t j = 0) →
      ∀ q : Σ lam, Fin (s lam),
        rowMap G (N q.1 q.2) t = evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) (t (pc q)) := by
    intro t ht q
    unfold rowMap
    rw [Finset.sum_eq_single (⟨pc q, hpc q⟩ : G.Idx q.1)]
    · intro j _ hj
      by_cases hjJ : j.1 ∈ SpecialGeneric.Jset R
      · rw [ht _ hjJ, evalAdd_zero_right]
      · obtain ⟨q', hq'⟩ := hJpc _ hjJ
        have hqq : q ≠ q' := by
          rintro rfl
          exact hj (Subtype.ext hq'.symm)
        have h0 := hoff q q' hqq (by rw [hq']; exact j.2)
        rw [show (⟨pc q', _⟩ : G.Idx q.1) = j from Subtype.ext hq'] at h0
        rw [h0, evalAdd_zero_left]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hHker : R.specialSet C ⊆ kerRows G C N := fun y hy lam k =>
    rowMap_eq_zero_of_mem G hG R (hNrow lam k) (hNc lam k) hy
  -- the finite set of coset representatives
  let T : Set (Fin G.n → C) := {t | t ∈ kerRows G C N ∧ ∀ j ∈ SpecialGeneric.Jset R, t j = 0}
  have hTfin : T.Finite := by
    have hfin : (Set.pi Set.univ fun q : Σ lam, Fin (s lam) =>
        {x : C | evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) x = 0}).Finite := by
      refine Set.Finite.pi fun q => ?_
      obtain ⟨B, hB⟩ := (hNrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
      exact finite_evalAdd_eq_zero hB (hdiag q)
    refine Set.Finite.of_finite_image (f := fun t q => t (pc q)) (hfin.subset ?_) ?_
    · rintro _ ⟨t, ⟨htk, htJ⟩, rfl⟩ q _
      simp only [Set.mem_setOf_eq]
      rw [← heval t htJ q]
      exact htk q.1 q.2
    · rintro t ⟨-, htJ⟩ t' ⟨-, htJ'⟩ h
      funext j
      by_cases hj : j ∈ SpecialGeneric.Jset R
      · rw [htJ j hj, htJ' j hj]
      · obtain ⟨q, rfl⟩ := hJpc j hj
        exact congrFun h q
  have hker : kerRows G C N = ⋃ t ∈ T, transl t (R.specialSet C) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hy
      obtain ⟨h, hh, hhy⟩ := exists_specialSet_free G R y
      refine ⟨y - h, ⟨fun lam k => ?_, fun j hj => by rw [Pi.sub_apply, hhy j hj, sub_self]⟩,
        h, hh, by simp⟩
      rw [sub_eq_add_neg, rowMap_add G (hNrow lam k), rowMap_neg G (hNrow lam k), hy lam k,
        hHker hh lam k, neg_zero, add_zero]
    · rintro ⟨t, ⟨htk, -⟩, h, hh, rfl⟩ lam k
      rw [rowMap_add G (hNrow lam k), htk lam k, hHker hh lam k, add_zero]
  have hHirr := (special_isConnAlgSubgroup_proof G (C := C) R).1
  refine ⟨s, N, fun lam => Finset.card_le_univ _, ?_, hNrow, ?_, ?_, ?_,
    rowIdeal_isRadical G N pc hNrow hpc hpcinj hdiag hoff, T, hTfin, hker⟩
  · -- dimension count
    have h1 : ∑ lam, s lam = R.card :=
      Finset.sum_congr rfl fun lam _ => SpecialGeneric.card_piv R lam
    rw [h1, add_comm]
    exact R.dim_add_card
  · -- surjectivity
    intro z
    have hsol : ∀ q : Σ lam, Fin (s lam), ∃ x : C,
        evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) x = z q := by
      intro q
      obtain ⟨B, hB⟩ := (hNrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
      exact evalAdd_surjective hB (hdiag q) (z q)
    choose x hx using hsol
    let y : Fin G.n → C := fun j => ∑ q, if pc q = j then x q else 0
    have hyJ : ∀ j ∈ SpecialGeneric.Jset R, y j = 0 := by
      intro j hj
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg]
      rintro rfl
      exact hpcJ q hj
    have hypc : ∀ q, y (pc q) = x q := by
      intro q
      simp only [y]
      rw [Finset.sum_eq_single q]
      · simp
      · intro q' _ hq'
        rw [if_neg]
        exact fun h => hq' (hpcinj h)
      · simp
    refine ⟨y, fun lam k => ?_⟩
    rw [heval y hyJ ⟨lam, k⟩, hypc, hx]
  · -- linear independence of the differentials
    rw [Fintype.linearIndependent_iff]
    intro g hg q0
    have h := congrFun hg (pc q0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single q0] at h
    · rw [dif_pos (hpc q0)] at h
      exact (mul_eq_zero.1 h).resolve_right (hdiag q0)
    · intro q _ hq
      split_ifs with hc
      · rw [hoff q q0 hq hc, Pi.zero_apply, mul_zero]
      · rw [mul_zero]
    · simp
  · -- `(ker f_N)^0 = H_R`
    apply Set.Subset.antisymm
    · rintro x ⟨Y, ⟨hY, hY0, hYM⟩, hxY⟩
      rw [hker] at hYM
      obtain ⟨t, -, hYt⟩ := subset_of_subset_biUnion_irred hY T hTfin
        (fun t => transl t (R.specialSet C))
        (fun t _ => ZilberPink.Infra.isZarClosed_transl t hHirr.1.closed) hYM
      obtain ⟨h0, hh0, h0eq⟩ := hYt hY0
      obtain ⟨h, hh, rfl⟩ := hYt hxY
      have ht : t = -h0 := eq_neg_of_add_eq_zero_left h0eq
      rw [ht]
      exact hHirr.1.add_mem _ (hHirr.1.neg_mem _ hh0) _ hh
    · intro x hx
      exact Set.mem_sUnion.2 ⟨R.specialSet C,
        ⟨⟨hHirr.1.closed, hHirr.2⟩, hHirr.1.zero_mem, hHker⟩, hx⟩

end

end QuotientProof

end ZilberPinkLowDim
