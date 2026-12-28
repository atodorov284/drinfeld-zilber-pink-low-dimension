module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.KinfLattice
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 5 infrastructure: the absolute value `absE` of `E_λ` is an absolute value

Task ZL-19 (Section 5 infrastructure). `absE E x = |N_{E/k}(x)|_∞^{1/[E:k]}`. We prove that
`absE` is nonnegative, multiplicative, zero only at zero (`absE_nonneg`, `absE_mul`,
`absE_eq_zero_iff`) and ultrametric on `E_λ` (`absE_add_le`), so that
`ZilberPinkLowDim.Infra.Sec5Basic` can bundle it as an `AbsoluteValue`. The ultrametric inequality
comes from one statement about the infinite place, `minpoly_map_kinf_irreducible`:

> for `x` in the endomorphism field `E_ψ` of a Drinfeld module (finite over `k`), the minimal
> polynomial of `x` over `k` stays irreducible over `k_∞ = 𝔽_q((1/T))`.

This is the elementwise form of "`∞` has a unique place `∞_E` above it in `E_ψ`"
(\cite[Section~4.7]{goss-1996-basic-structures}). We prove it through the analytic
uniformization: after embedding `E_ψ` into `C_∞`, `E_ψ` maps the `k`-span of the period lattice
`Λ` into itself, and an `A`-basis of `Λ` is `k_∞`-linearly independent (`Λ` is discrete and
`k_∞` is locally compact), see `ZilberPinkLowDim.Infra.KinfLattice`. No `sorry`.

## Proof of `absE_add_le`

Let `K = k_∞` (`DenisAxSchanuel.KInfN`, complete and ultrametric, `‖f‖ = q^{deg f}` on `k`),
`Ω` an algebraic closure of `K`, and `σ : E → Ω` a `k`-embedding. For `x ∈ E` with minimal
polynomial `P` of degree `d` over `k`, `N_{E/k}(x) = ((-1)^d P(0))^{[E:k(x)]}`, so
`absE x = ‖P(0)‖^{1/d}`. If `P` stays irreducible over `K`, it is the minimal polynomial of `σ x`
over `K`, and Mathlib's `spectralNorm_eq_norm_coeff_zero_rpow` gives
`spectralNorm K Ω (σ x) = ‖P(0)‖^{1/d}`. The spectral norm is nonarchimedean
(`isNonarchimedean_spectralNorm`), and `σ` is additive.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open IntermediateField Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## `absE` is nonnegative, definite and multiplicative -/

theorem absE_nonneg (E : IntermediateField (RatFunc Fq) Kb) (x : Kb) : 0 ≤ absE E x := by
  unfold absE
  split_ifs <;> positivity

theorem absE_eq_zero_iff (E : IntermediateField (RatFunc Fq) Kb) (x : E) :
    absE E (x : Kb) = 0 ↔ x = 0 := by
  unfold absE
  split_ifs with h
  · have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
    constructor
    · intro h0
      exact absurd h0 (Real.rpow_pos_of_pos hq _).ne'
    · intro hx
      exact absurd (by simp [hx]) h.2
  · constructor
    · intro _
      by_contra hx
      exact h ⟨x.2, by simpa using hx⟩
    · intro _
      rfl

omit [Fintype Fq] in
theorem norm_ne_zero_of_ne_zero (E : IntermediateField (RatFunc Fq) Kb) {x : E} (hx : x ≠ 0) :
    Algebra.norm (RatFunc Fq) x ≠ 0 := by
  by_cases hfin : Module.Finite (RatFunc Fq) E
  · exact Algebra.norm_ne_zero_iff.mpr hx
  · rw [Algebra.norm_eq_one_of_not_module_finite hfin]; exact one_ne_zero

/-- `absE` is multiplicative on `E` (norms are multiplicative and `intDegree` is additive). -/
theorem absE_mul (E : IntermediateField (RatFunc Fq) Kb) (x y : E) :
    absE E ((x * y : E) : Kb) = absE E (x : Kb) * absE E (y : Kb) := by
  by_cases hx : x = 0
  · subst hx; simp [absE]
  by_cases hy : y = 0
  · subst hy; simp [absE]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hx' : (x : Kb) ∈ E ∧ (x : Kb) ≠ 0 := ⟨x.2, by exact_mod_cast hx⟩
  have hy' : (y : Kb) ∈ E ∧ (y : Kb) ≠ 0 := ⟨y.2, by exact_mod_cast hy⟩
  have hxy' : ((x * y : E) : Kb) ∈ E ∧ ((x * y : E) : Kb) ≠ 0 :=
    ⟨(x * y).2, by exact_mod_cast hxy⟩
  unfold absE
  rw [dif_pos hx', dif_pos hy', dif_pos hxy']
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  rw [← Real.rpow_add hq]
  congr 1
  have e1 : (⟨((x * y : E) : Kb), hxy'.1⟩ : E) = x * y := rfl
  have e2 : (⟨(x : Kb), hx'.1⟩ : E) = x := rfl
  have e3 : (⟨(y : Kb), hy'.1⟩ : E) = y := rfl
  rw [e1, e2, e3, map_mul, RatFunc.intDegree_mul (norm_ne_zero_of_ne_zero E hx)
    (norm_ne_zero_of_ne_zero E hy)]
  push_cast
  ring


/-- **Unique place above `∞`** (\cite[Section~4.7]{goss-1996-basic-structures}), elementwise:
the minimal polynomial over `k` of an element of the endomorphism field `E_ψ` stays irreducible
over `k_∞`. Proof: embed the algebraic closure of `k` in `k̄` into `C_∞` (`σ`), transport `ψ` to a
Drinfeld module `ψ'` over `C_∞`; `σ(E_ψ)` maps the `k`-span of the period lattice of `ψ'` into
itself, and `ZilberPinkLowDim.KinfLattice.minpoly_map_irreducible_of_stab` applies. -/
theorem minpoly_map_kinf_irreducible (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)
    [FiniteDimensional (RatFunc Fq) (endField ψ)] (x : endField ψ) :
    Irreducible ((minpoly (RatFunc Fq) x).map (algebraMap (RatFunc Fq) (KInfN Fq))) := by
  classical
  haveI := CinfField.toKinfAlg (Fq := Fq) (K := Cinf Fq)
  set A := algebraicClosure (RatFunc Fq) Kb
  have : IsAlgClosed (Cinf Fq) := CinfField.algClosed (Fq := Fq)
  let σ : A →ₐ[RatFunc Fq] Cinf Fq := IsAlgClosed.lift
  have hσ : Function.Injective σ := σ.toRingHom.injective
  have hc := phiCoeffsG_mem_algebraicClosure ψ
  have hκ : ∀ j, ψ.κ j ∈ A := fun j => mem_algebraicClosure_iff.2 (ψ.κ_alg j)
  let φ' : DrinfeldData Fq (Cinf Fq) :=
    { s := ψ.s, s_pos := ψ.s_pos, r := ψ.r, r_pos := ψ.r_pos
      κ := fun j => σ ⟨ψ.κ j, hκ j⟩
      κ_alg := fun j => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq)
        (⟨ψ.κ j, hκ j⟩ : A)).algHom σ
      κ_top := fun h => ψ.κ_top (by
        have := hσ (h.trans (map_zero σ).symm)
        exact congrArg Subtype.val this)
      κ_supp := fun j hj => by
        have : (⟨ψ.κ j, hκ j⟩ : A) = 0 := Subtype.ext (ψ.κ_supp j hj)
        rw [this, map_zero] }
  have hφ'c : ∀ l, φ'.phiCoeffsG l = σ ⟨ψ.phiCoeffsG l, hc l⟩ := by
    intro l
    by_cases hl : l = 0
    · subst hl
      have : (⟨ψ.phiCoeffsG 0, hc 0⟩ : A) = algebraMap (RatFunc Fq) A RatFunc.X := by
        apply Subtype.ext; simp [DrinfeldData.phiCoeffsG, theta]
      rw [this, AlgHom.commutes]
      simp [DrinfeldData.phiCoeffsG, theta]
    · simp only [DrinfeldData.phiCoeffsG, hl, ite_false]
      rfl
  have hφ's : φ'.s = 1 := hs
  have hdiff : ∀ d ∈ endDiffs ψ, ∃ h : d ∈ A, σ ⟨d, h⟩ ∈ endDiffs φ' := by
    rintro d ⟨b, hb, rfl⟩
    have hbA := morph_coeff_mem_algebraicClosure ψ hb
    refine ⟨hbA 0, fun n => σ ⟨b n, hbA n⟩, ⟨hφ's, hφ's, ?_⟩, rfl⟩
    obtain ⟨-, -, ⟨N, hN⟩, heq⟩ := hb
    refine ⟨⟨N, fun i hi => ?_⟩, ?_⟩
    · have : (⟨b i, hbA i⟩ : A) = 0 := Subtype.ext (hN i hi)
      simp only [this, map_zero]
    · have heqA : addCompG (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
          (fun l => ⟨ψ.phiCoeffsG l, hc l⟩) =
          addCompG (Fintype.card Fq) (fun l => ⟨ψ.phiCoeffsG l, hc l⟩)
            (fun n => (⟨b n, hbA n⟩ : A)) := by
        funext M
        apply A.val.toRingHom.injective
        have h1 := addCompG_map_hom A.val.toRingHom (Fintype.card Fq)
          (fun n => (⟨b n, hbA n⟩ : A)) (fun l => ⟨ψ.phiCoeffsG l, hc l⟩) M
        have h2 := addCompG_map_hom A.val.toRingHom (Fintype.card Fq)
          (fun l => (⟨ψ.phiCoeffsG l, hc l⟩ : A)) (fun n => (⟨b n, hbA n⟩ : A)) M
        rw [← h1, ← h2]
        exact congrFun heq M
      funext M
      have e1 := addCompG_map_hom σ.toRingHom (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
        (fun l => ⟨ψ.phiCoeffsG l, hc l⟩) M
      have e2 := addCompG_map_hom σ.toRingHom (Fintype.card Fq)
        (fun l => (⟨ψ.phiCoeffsG l, hc l⟩ : A)) (fun n => (⟨b n, hbA n⟩ : A)) M
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
      have hfun : φ'.phiCoeffsG = fun l => σ ⟨ψ.phiCoeffsG l, hc l⟩ := funext hφ'c
      rw [hfun, e1, e2, heqA]
  -- `E_ψ ⊆ A` and the embedding `τ : E_ψ → C_∞`
  have hle : endField ψ ≤ A :=
    IntermediateField.adjoin_le_iff.2 fun d hd => (hdiff d hd).1
  let τ : endField ψ →ₐ[RatFunc Fq] Cinf Fq := σ.comp (IntermediateField.inclusion hle)
  have hmin : minpoly (RatFunc Fq) (τ x) = minpoly (RatFunc Fq) x :=
    minpoly.algHom_eq τ τ.injective x
  rw [← hmin]
  have halg : ∀ d ∈ endDiffs ψ, IsAlgebraic (RatFunc Fq) d := fun d hd =>
    mem_algebraicClosure_iff.1 (hdiff d hd).1
  have hxadj : (x : Kb) ∈ Algebra.adjoin (RatFunc Fq) (endDiffs ψ) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact x.2
  have hadjA : ∀ y, y ∈ Algebra.adjoin (RatFunc Fq) (endDiffs ψ) → y ∈ A := fun y hy =>
    hle (by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hy
      exact hy)
  have hstab : ∀ y (hy : y ∈ Algebra.adjoin (RatFunc Fq) (endDiffs ψ)),
      ∀ v ∈ kSpanLattice φ', σ ⟨y, hadjA y hy⟩ * v ∈ kSpanLattice φ' := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem d hd =>
      intro v hv
      obtain ⟨h, hmem⟩ := hdiff d hd
      exact endDiffs_mul_kSpan hmem hv
    | algebraMap c =>
      intro v hv
      have : (⟨algebraMap (RatFunc Fq) Kb c, hadjA _ (Subalgebra.algebraMap_mem _ c)⟩ : A) =
          algebraMap (RatFunc Fq) A c := rfl
      rw [this, AlgHom.commutes, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hv
    | add y z hy hz ihy ihz =>
      intro v hv
      have : (⟨y + z, hadjA _ (add_mem hy hz)⟩ : A) = ⟨y, hadjA y hy⟩ + ⟨z, hadjA z hz⟩ := rfl
      rw [this, map_add, add_mul]
      exact add_mem (ihy v hv) (ihz v hv)
    | mul y z hy hz ihy ihz =>
      intro v hv
      have : (⟨y * z, hadjA _ (mul_mem hy hz)⟩ : A) = ⟨y, hadjA y hy⟩ * ⟨z, hadjA z hz⟩ := rfl
      rw [this, map_mul, mul_assoc]
      exact ihy _ (ihz v hv)
  have hτx : τ x = σ ⟨(x : Kb), hadjA _ hxadj⟩ := rfl
  refine ZilberPinkLowDim.KinfLattice.minpoly_map_irreducible_of_stab φ' hφ's (τ x) ?_ ?_
  · exact (Algebra.IsIntegral.isIntegral x).map τ
  · rw [hτx]
    exact hstab _ hxadj

/-- `‖f‖ = q^{deg f}` for `f ∈ k` in `k_∞`. -/
theorem kinf_norm_algebraMap (f : RatFunc Fq) (hf : f ≠ 0) :
    ‖algebraMap (RatFunc Fq) (KInfN Fq) f‖ = (Fintype.card Fq : ℝ) ^ f.intDegree := by
  rw [← norm_toCompletedAlgCl (L := KInfN Fq)]
  exact CinfField.norm_algebraMap_ratFunc (K := Cinf Fq) f hf

section Spectral

variable (E : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) E]

/-- The `k`-embedding `σ : E → \overline{k_∞}`. -/
def sigmaInf : E →ₐ[RatFunc Fq] AlgebraicClosure (KInfN Fq) :=
  IsAlgClosed.lift

/-- For `x ∈ E` whose minimal polynomial stays irreducible over `k_∞`, `absE x` is the spectral
norm of `σ x`. -/
theorem absE_eq_spectralNorm (x : E)
    (hirr : Irreducible ((minpoly (RatFunc Fq) x).map (algebraMap (RatFunc Fq) (KInfN Fq)))) :
    absE E (x : Kb) = spectralNorm (KInfN Fq) (AlgebraicClosure (KInfN Fq)) (sigmaInf E x) := by
  classical
  by_cases hx0 : x = 0
  · subst hx0
    rw [map_zero, spectralNorm_zero]
    exact (absE_eq_zero_iff E 0).mpr rfl
  set k := RatFunc Fq
  set K := KInfN Fq
  set Ω := AlgebraicClosure (KInfN Fq)
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  set P := minpoly k x with hP
  set d := P.natDegree with hd
  have hPm : P.Monic := minpoly.monic hint
  -- the minimal polynomial of `σ x` over `K`
  have hmin : minpoly K (sigmaInf E x) = P.map (algebraMap k K) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ (hPm.map _)).symm
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdeg : (minpoly K (sigmaInf E x)).natDegree = d := by
    rw [hmin, hPm.natDegree_map]
  have hspec : spectralNorm K Ω (sigmaInf E x) =
      ‖algebraMap k K (P.coeff 0)‖ ^ (1 / (d : ℝ)) := by
    rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow K Ω, hdeg, hmin, Polynomial.coeff_map]
  rw [hspec]
  -- the norm of `x`
  have : Module.Free k⟮x⟯ E := Module.Free.of_divisionRing _ _
  have : Module.Finite k⟮x⟯ E := Module.Finite.of_restrictScalars_finite k _ _
  set m := Module.finrank k⟮x⟯ E with hm
  have hnorm : Algebra.norm k x = ((-1) ^ d * P.coeff 0) ^ m := by
    rw [Algebra.norm_eq_norm_adjoin k x]
    congr 1
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hint)
    simpa [adjoin.powerBasis, minpoly_gen] using this
  have hn : Module.finrank k E = d * m := by
    rw [← Module.finrank_mul_finrank k k⟮x⟯ E, adjoin.finrank hint]
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h0
    have h0' : Algebra.norm k x = 0 := by
      rw [hnorm, h0, mul_zero, zero_pow]
      intro hm0
      have : Module.finrank k E = 0 := by rw [hn, hm0, mul_zero]
      exact absurd this Module.finrank_pos.ne'
    exact Algebra.norm_ne_zero_iff.mpr hx0 h0'
  have hd0 : 0 < d := by
    rw [hd]; exact minpoly.natDegree_pos hint
  have hm0 : 0 < m := Module.finrank_pos
  have hxE : (x : Kb) ∈ E ∧ (x : Kb) ≠ 0 := ⟨x.2, by exact_mod_cast hx0⟩
  unfold absE
  rw [dite_cond_eq_true (eq_true hxE)]
  have ex : (⟨(x : Kb), hxE.1⟩ : E) = x := rfl
  rw [ex, hnorm, hn, kinf_norm_algebraMap _ hc0]
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hdeg' : RatFunc.intDegree (((-1) ^ d * P.coeff 0) ^ m) = m * RatFunc.intDegree (P.coeff 0) := by
    have h1 : ∀ j : ℕ, RatFunc.intDegree ((-1 : k) ^ j) = 0 := by
      intro j
      rcases neg_one_pow_eq_or k j with h | h <;> rw [h]
      · exact RatFunc.intDegree_one
      · rw [RatFunc.intDegree_neg, RatFunc.intDegree_one]
    have hne : ((-1 : k) ^ d * P.coeff 0) ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc0
    have hpow : ∀ (z : k), z ≠ 0 → ∀ j : ℕ, RatFunc.intDegree (z ^ j) = j * RatFunc.intDegree z := by
      intro z hz j
      induction j with
      | zero => simp [RatFunc.intDegree_one]
      | succ j ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hz) hz, ih]; push_cast; ring
    rw [hpow _ hne, RatFunc.intDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc0, h1,
      zero_add]
  rw [hdeg', ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  field_simp

end Spectral

/-- **Unique place above `∞`.** On the endomorphism field `E_λ` of `ψ_λ`, `absE` is ultrametric
(\cite[Section~4.7]{goss-1996-basic-structures}: `∞` has a unique place `∞_λ` above it in `E_λ`,
so `|x|_{∞_λ} = |N_{E/k}(x)|^{1/[E:k]}`), from `minpoly_map_kinf_irreducible`. -/
theorem absE_add_le (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (x y : G.E lam) :
    absE (G.E lam) ((x + y : G.E lam) : Kb) ≤
      max (absE (G.E lam) (x : Kb)) (absE (G.E lam) (y : Kb)) := by
  classical
  by_cases hfin : FiniteDimensional (RatFunc Fq) (G.E lam)
  · rw [absE_eq_spectralNorm _ (x + y) (minpoly_map_kinf_irreducible _ (G.cd.ψ_s lam) _),
      absE_eq_spectralNorm _ x (minpoly_map_kinf_irreducible _ (G.cd.ψ_s lam) _),
      absE_eq_spectralNorm _ y (minpoly_map_kinf_irreducible _ (G.cd.ψ_s lam) _), map_add]
    exact isNonarchimedean_spectralNorm _ _
  · have h0 : Module.finrank (RatFunc Fq) (G.E lam) = 0 := Module.finrank_of_not_finite hfin
    have hone : ∀ z : G.E lam, z ≠ 0 → absE (G.E lam) (z : Kb) = 1 := by
      intro z hz
      have hzE : (z : Kb) ∈ G.E lam ∧ (z : Kb) ≠ 0 := ⟨z.2, by exact_mod_cast hz⟩
      unfold absE
      rw [dif_pos hzE, h0]
      simp
    by_cases hxy : x + y = 0
    · rw [hxy, (absE_eq_zero_iff _ (0 : G.E lam)).mpr rfl]
      exact le_max_of_le_left (absE_nonneg _ _)
    · rw [hone _ hxy]
      by_cases hx : x = 0
      · have hy : y ≠ 0 := by rintro rfl; exact hxy (by rw [hx, add_zero])
        rw [hone _ hy]; exact le_max_right _ _
      · rw [hone _ hx]; exact le_max_left _ _

end

end ZilberPinkLowDim.Sec5
