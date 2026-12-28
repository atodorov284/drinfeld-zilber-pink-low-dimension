module

public import DrinfeldZilberPinkLowDim.Infra.RigidSubfieldTate
public import DrinfeldZilberPinkLowDim.Infra.KinfLocal
public import TauCeti.RingTheory.Affinoid.NoetherNormalization
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.ClosedIdeal
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Tower
public import Mathlib.RingTheory.Frobenius
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.GroupWithZero.Irreducible
public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.Algebra.Module.Torsion.Finite
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.NullFamily
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Module.Basic
public import TauCeti.Analysis.Normed.Module.StrictGenerators
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.Approximation
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Data.Nat.Factorization.MulDvd
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.OrderOfElement.Basic
public import TauCeti.RingTheory.Affinoid.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.NormCoeff
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Groebner
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Subst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.PowerSeries.CoeffProd
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.GaussNorm.Estimates
public import TauCeti.RingTheory.PowerSeries.GaussNorm.NearOne
public import TauCeti.RingTheory.PowerSeries.MulDistinguished
public import TauCeti.RingTheory.PowerSeries.Restricted
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Basis
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DivMod
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Quotient
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
public import TauCeti.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.IsUniformGroup.Defs
public import TauCeti.Topology.Algebra.IsUniformGroup.Quotient
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Topology.Order.OrderClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Finite extensions of `k_∞`: `p`-th root towers, spherical completeness, orthogonal coordinates

Infrastructure (ext-gemini-1, trimmed by opus-zpl-leafa to what `RigidGeomDescent.lean` uses):

1. Characteristic `p` basics for `Fq`, `RatFunc Fq`, `kinf Fq Ki`, `Ki` (`charP_Ki_of_Cinf`).
2. The norm group of `kinf Fq Ki` is contained in `{0} ∪ q^ℤ`, so `θ ∉ (kinf Fq Ki)^p` and
   `kinf Fq Ki = kinf^p(θ)`; for a finite extension `L / k_∞`, `[L : L^p] = p`.
3. The `p^n`-th root tower `L_n = {x ∈ Ki | x^{p^n} ∈ L}` (`pthRootSubfield`), again a finite
   extension of `k_∞` (`isFiniteKinfSubfield_pthRootSubfield`).
4. Finite extensions of `k_∞` are proper and spherically complete
   (`sphComplete_of_isFiniteKinfSubfield`); Ingleton's contractive Hahn-Banach extension
   (`exists_contractive_ext`) and orthogonal coordinates on finite-dimensional subspaces of `Ki`
   (`exists_orthogonal_coord_of_isFiniteKinfSubfield`).
5. Coefficients of `f^p` in characteristic `p` (`coeff_pow_char_mul`, `coeff_pow_char_eq_zero`).
-/

universe u w

namespace ZilberPinkLowDim.Rigid

open _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries DenisAxSchanuel WeakZilberPink
  ZilberPinkLowDim

noncomputable section

section CharPAndKinf

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki]

/-- The norm of a nonzero polynomial over `Fq` evaluated at `θ` is `q ^ natDegree`. -/
theorem norm_algebraMap_polynomial_eq (f : Polynomial Fq) (hf : f ≠ 0) :
    ‖algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) f)‖ =
      (Fintype.card Fq : ℝ) ^ f.natDegree := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hconst : ∀ c : Fq, c ≠ 0 →
      ‖algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) c)‖ = 1 :=
    CinfField.norm_const (Fq := Fq) (K := Ki)
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hsum : algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) f) =
      ∑ i ∈ f.support, algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff i)) *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ i := by
    conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow]
    rfl
  rw [hsum]
  have hd_mem : f.natDegree ∈ f.support := Polynomial.mem_support_iff.mpr hlead
  have hnorm_d : ‖algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff f.natDegree)) *
      (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ f.natDegree‖ =
      (Fintype.card Fq : ℝ) ^ f.natDegree := by
    rw [norm_mul, norm_pow, hconst _ (show f.coeff f.natDegree ≠ 0 from hlead), one_mul, hθ]
  have hlt : ∀ i ∈ f.support.erase f.natDegree,
      ‖algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff i)) *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ i‖ <
      ‖algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff f.natDegree)) *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ f.natDegree‖ := by
    intro i hi
    rw [hnorm_d, norm_mul, norm_pow, hconst _ (Polynomial.mem_support_iff.mp
      (Finset.mem_of_mem_erase hi)), one_mul, hθ]
    have hle : i ≤ f.natDegree := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
    have hne : i ≠ f.natDegree := Finset.ne_of_mem_erase hi
    exact pow_lt_pow_right₀ hq (lt_of_le_of_ne hle hne)
  rw [← Finset.add_sum_erase _ _ hd_mem]
  have hrest : ‖∑ i ∈ f.support.erase f.natDegree,
      algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff i)) *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ i‖ <
      ‖algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff f.natDegree)) *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ f.natDegree‖ := by
    rcases (f.support.erase f.natDegree).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, norm_zero, hnorm_d]; positivity
    · obtain ⟨i₀, hi₀, hmax⟩ := (f.support.erase f.natDegree).exists_max_image
        (fun i => ‖algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff i)) *
          (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ i‖) hne
      have hle := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax
      exact hle.trans_lt (hlt i₀ hi₀)
  have heq := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne'
  rw [heq, max_eq_left hrest.le, hnorm_d]

/-- Every nonzero element of `kinf Fq Ki` has norm `q ^ k` for some `k : ℤ`. -/
theorem exists_zpow_norm_of_mem_kinf {x : Ki} (hx : x ∈ kinf Fq Ki) (hx0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = (Fintype.card Fq : ℝ) ^ k := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hcl : x ∈ closure ((algebraMap (RatFunc Fq) Ki).fieldRange : Set Ki) := hx
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨y, ⟨r, rfl⟩, hdist⟩ := hcl ‖x‖ hpos
  rw [dist_eq_norm] at hdist
  have hnorm : ‖algebraMap (RatFunc Fq) Ki r‖ = ‖x‖ := by
    by_contra hne
    have hx_eq : x = (x - algebraMap (RatFunc Fq) Ki r) + algebraMap (RatFunc Fq) Ki r := by ring
    have h1 : ‖x‖ = max ‖x - algebraMap (RatFunc Fq) Ki r‖ ‖algebraMap (RatFunc Fq) Ki r‖ := by
      rcases eq_or_ne ‖x - algebraMap (RatFunc Fq) Ki r‖ ‖algebraMap (RatFunc Fq) Ki r‖ with heq | hne'
      · exfalso
        have hle := IsUltrametricDist.norm_add_le_max (x - algebraMap (RatFunc Fq) Ki r)
          (algebraMap (RatFunc Fq) Ki r)
        rw [← hx_eq, heq, max_self] at hle
        linarith
      · conv_lhs => rw [hx_eq]
        exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne'
    rcases le_or_gt ‖algebraMap (RatFunc Fq) Ki r‖ ‖x‖ with hle | hgt
    · have hlt : ‖algebraMap (RatFunc Fq) Ki r‖ < ‖x‖ := lt_of_le_of_ne hle hne
      have hmax := max_lt hdist hlt
      linarith
    · have hmax := le_max_right ‖x - algebraMap (RatFunc Fq) Ki r‖ ‖algebraMap (RatFunc Fq) Ki r‖
      linarith
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hnorm; linarith
  rw [← hnorm, ← RatFunc.num_div_denom r, map_div₀, norm_div,
    norm_algebraMap_polynomial_eq _ (RatFunc.num_ne_zero hr0),
    norm_algebraMap_polynomial_eq _ (RatFunc.denom_ne_zero r)]
  refine ⟨(r.num.natDegree : ℤ) - (r.denom.natDegree : ℤ), ?_⟩
  rw [zpow_sub₀ (by positivity), zpow_natCast, zpow_natCast]

/-- Characteristic of `Ki` equals `ringChar Fq`, which is prime. -/
theorem charP_Ki_of_Cinf :
    let p := ringChar Fq
    p.Prime ∧ CharP Fq p ∧ CharP Ki p := by
  let p := ringChar Fq
  have hp : p.Prime := CharP.char_is_prime Fq p
  have h1 : CharP Fq p := ringChar.charP Fq
  have h2 : CharP (RatFunc Fq) p := charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  have h3 : CharP Ki p := charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Ki).injective p
  exact ⟨hp, h1, h3⟩

/-- Norm orthogonality of `1, θ, ..., θ^{p-1}` over `kinf^p`. -/
theorem norm_sum_pow_mul_theta_pow (a : Fin (ringChar Fq) → Ki)
    (ha : ∀ i, a i ∈ kinf Fq Ki) :
    ∀ i : Fin (ringChar Fq),
      ‖a i‖ ^ (ringChar Fq) * (Fintype.card Fq : ℝ) ^ (i : ℕ) ≤
      ‖∑ j : Fin (ringChar Fq), a j ^ (ringChar Fq) *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (j : ℕ)‖ := by
  classical
  obtain ⟨hp, -, -⟩ := charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  let term : Fin (ringChar Fq) → Ki := fun j =>
    a j ^ (ringChar Fq) * (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (j : ℕ)
  have hnorm_term : ∀ j : Fin (ringChar Fq),
      ‖term j‖ = ‖a j‖ ^ (ringChar Fq) * (Fintype.card Fq : ℝ) ^ (j : ℕ) :=
    fun j => by simp [term, norm_mul, norm_pow, hθ]
  -- Nonzero terms have pairwise distinct norms (exponents mod `p` differ)
  have hdist : ∀ j₁ j₂ : Fin (ringChar Fq), j₁ ≠ j₂ → term j₁ ≠ 0 → term j₂ ≠ 0 →
      ‖term j₁‖ ≠ ‖term j₂‖ := by
    intro j₁ j₂ hne h1 h2 heq
    have ha1 : a j₁ ≠ 0 := fun h => h1 (by simp [term, h, zero_pow hp.ne_zero])
    have ha2 : a j₂ ≠ 0 := fun h => h2 (by simp [term, h, zero_pow hp.ne_zero])
    obtain ⟨k₁, hk₁⟩ := exists_zpow_norm_of_mem_kinf (ha j₁) ha1
    obtain ⟨k₂, hk₂⟩ := exists_zpow_norm_of_mem_kinf (ha j₂) ha2
    rw [hnorm_term, hnorm_term, hk₁, hk₂] at heq
    have hpow : (Fintype.card Fq : ℝ) ^ (k₁ * (ringChar Fq : ℤ) + (j₁ : ℤ)) =
        (Fintype.card Fq : ℝ) ^ (k₂ * (ringChar Fq : ℤ) + (j₂ : ℤ)) := by
      have hq0 : (Fintype.card Fq : ℝ) ≠ 0 := by positivity
      simpa only [zpow_add₀ hq0, zpow_mul, zpow_natCast] using heq
    have hinj : k₁ * (ringChar Fq : ℤ) + (j₁ : ℤ) = k₂ * (ringChar Fq : ℤ) + (j₂ : ℤ) :=
      zpow_right_injective₀ (by positivity) hq.ne' hpow
    have hmod_z : ((j₁ : ℤ)) % (ringChar Fq : ℤ) = ((j₂ : ℤ)) % (ringChar Fq : ℤ) := by
      have h1' : (k₁ * (ringChar Fq : ℤ) + (j₁ : ℤ)) % (ringChar Fq : ℤ) =
          (j₁ : ℤ) % (ringChar Fq : ℤ) := by rw [Int.mul_add_emod_self_right]
      have h2' : (k₂ * (ringChar Fq : ℤ) + (j₂ : ℤ)) % (ringChar Fq : ℤ) =
          (j₂ : ℤ) % (ringChar Fq : ℤ) := by rw [Int.mul_add_emod_self_right]
      rw [← h1', hinj, h2']
    have hmod : (j₁ : ℕ) % ringChar Fq = (j₂ : ℕ) % ringChar Fq := by exact_mod_cast hmod_z
    rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
    exact hne (Fin.ext hmod)
  -- Helper: ultrametric sum of terms with pairwise distinct nonzero norms has norm equal to max
  have hmax_eq : ∀ s : Finset (Fin (ringChar Fq)), s.Nonempty →
      (∃ j ∈ s, ∀ j' ∈ s, ‖term j'‖ ≤ ‖term j‖) ∧
      (∀ j ∈ s, ‖term j‖ ≤ ‖∑ j' ∈ s, term j'‖) := by
    intro s hs
    obtain ⟨j₀, hj₀, hmax⟩ := s.exists_max_image (fun j => ‖term j‖) hs
    refine ⟨⟨j₀, hj₀, hmax⟩, fun j hj => ?_⟩
    by_cases h0 : term j = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    · have hj₀0 : term j₀ ≠ 0 := by
        intro h; rw [h, norm_zero] at hmax
        have := hmax j hj; rw [norm_le_zero_iff] at this; exact h0 this
      have hlt : ∀ j' ∈ s.erase j₀, ‖term j'‖ < ‖term j₀‖ := by
        intro j' hj'
        have hj's := Finset.mem_of_mem_erase hj'
        have hne := Finset.ne_of_mem_erase hj'
        by_cases hj'0 : term j' = 0
        · rw [hj'0, norm_zero]; exact norm_pos_iff.mpr hj₀0
        · exact lt_of_le_of_ne (hmax j' hj's) (hdist j' j₀ hne hj'0 hj₀0)
      have hsum_eq : ‖∑ j' ∈ s, term j'‖ = ‖term j₀‖ := by
        rw [← Finset.add_sum_erase s term hj₀]
        have hrest : ‖∑ j' ∈ s.erase j₀, term j'‖ < ‖term j₀‖ := by
          rcases (s.erase j₀).eq_empty_or_nonempty with hemp | hne'
          · rw [hemp, Finset.sum_empty, norm_zero]; exact norm_pos_iff.mpr hj₀0
          · obtain ⟨j₁, hj₁, hmax'⟩ := (s.erase j₀).exists_max_image (fun j => ‖term j‖) hne'
            have hle := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax'
            exact hle.trans_lt (hlt j₁ hj₁)
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne', max_eq_left hrest.le]
      rw [hsum_eq]
      exact hmax j hj
  intro i
  rw [← hnorm_term i]
  exact (hmax_eq Finset.univ ⟨i, Finset.mem_univ i⟩).2 i (Finset.mem_univ i)

/-- Every polynomial over `Fq` splits as `∑_{i < p} g_i(θ)^p * θ^i` with `g_i ∈ Fq[X]`. -/
theorem polynomial_split_pth (f : Polynomial Fq) :
    let p := ringChar Fq
    ∃ g : Fin p → Polynomial Fq,
      algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) f) =
        ∑ i : Fin p,
          (algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) (g i))) ^ p *
            (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ) := by
  classical
  set p := ringChar Fq
  obtain ⟨hp, hcp, hck⟩ := charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)
  haveI : CharP Fq p := hcp
  haveI : CharP Ki p := hck
  haveI : ExpChar Fq p := ExpChar.prime hp
  haveI : ExpChar Ki p := ExpChar.prime hp
  have hsurj : Function.Surjective (frobenius Fq p) :=
    Finite.injective_iff_surjective.mp (frobenius Fq p).injective
  let croot : Fq → Fq := fun c => (hsurj c).choose
  have hcroot : ∀ c, croot c ^ p = c := fun c => (hsurj c).choose_spec
  let g : Fin p → Polynomial Fq := fun i =>
    ∑ k ∈ f.support.filter (fun k => k % p = (i : ℕ)),
      Polynomial.C (croot (f.coeff k)) * Polynomial.X ^ (k / p)
  refine ⟨g, ?_⟩
  have hterm : ∀ i : Fin p,
      (algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) (g i))) ^ p *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ) =
      ∑ k ∈ f.support.filter (fun k => k % p = (i : ℕ)),
        algebraMap (RatFunc Fq) Ki (algebraMap Fq (RatFunc Fq) (f.coeff k)) *
          (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ k := by
    intro i
    change (algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq)
        (∑ k ∈ f.support.filter (fun k => k % p = (i : ℕ)),
          Polynomial.C (croot (f.coeff k)) * Polynomial.X ^ (k / p)))) ^ p *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ) = _
    rw [map_sum, map_sum, ← frobenius_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hmod : k % p = (i : ℕ) := (Finset.mem_filter.mp hk).2
    rw [frobenius_def, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_assoc]
    have hX : algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X = RatFunc.X := rfl
    rw [hX, ← pow_add]
    have hdiv : k / p * p + (i : ℕ) = k := by
      rw [mul_comm, ← hmod]
      exact Nat.div_add_mod k p
    rw [hdiv, ← map_pow, ← map_pow, ← map_pow, hcroot]
    rfl
  simp_rw [hterm]
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [map_sum, map_sum]
  symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun k _ => by rw [map_mul, map_mul, map_pow, map_pow]; rfl)
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, hk, -⟩; exact hk
    · intro hk
      exact ⟨⟨k % p, Nat.mod_lt k hp.pos⟩, hk, rfl⟩
  · intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hki hkj
    have h1 := (Finset.mem_filter.mp hki).2
    have h2 := (Finset.mem_filter.mp hkj).2
    exact hne (Fin.ext (h1.symm.trans h2))

/-- **Every element of `k_∞` is in `k_∞^p[θ]`:** `k_∞ = ∑_{i < p} k_∞^p · θ^i`. -/
theorem kinf_eq_sum_pth_theta (x : Ki) (hx : x ∈ kinf Fq Ki) :
    let p := ringChar Fq
    ∃ a : Fin p → Ki, (∀ i, a i ∈ kinf Fq Ki) ∧
      x = ∑ i : Fin p, a i ^ p * (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ) := by
  classical
  set p := ringChar Fq
  obtain ⟨hp, -, hck⟩ := charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)
  haveI : CharP Ki p := hck
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : CharP Ki p := hck
  haveI : Fact p.Prime := ⟨hp⟩
  have hclK : IsClosed (kinf Fq Ki : Set Ki) := Subfield.isClosed_topologicalClosure _
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  -- First prove the splitting for every rational function `r ∈ RatFunc Fq`
  have hrat : ∀ r : RatFunc Fq, ∃ a : Fin p → RatFunc Fq,
      algebraMap (RatFunc Fq) Ki r =
        ∑ i : Fin p, (algebraMap (RatFunc Fq) Ki (a i)) ^ p *
          (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ) := by
    intro r
    have hden0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hd_ne : algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) r.denom) ≠ 0 := by
      refine (map_ne_zero _).mpr fun h0 => hden0 ?_
      exact RatFunc.algebraMap_injective Fq (by simpa using h0)
    obtain ⟨g, hg⟩ := polynomial_split_pth (Fq := Fq) (Ki := Ki) (r.num * r.denom ^ (p - 1))
    refine ⟨fun i => algebraMap (Polynomial Fq) (RatFunc Fq) (g i) /
        algebraMap (Polynomial Fq) (RatFunc Fq) r.denom, ?_⟩
    have hmul : algebraMap (RatFunc Fq) Ki r =
        algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq)
          (r.num * r.denom ^ (p - 1))) /
        (algebraMap (RatFunc Fq) Ki (algebraMap (Polynomial Fq) (RatFunc Fq) r.denom)) ^ p := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [map_div₀, map_mul, map_pow, map_mul, map_pow]
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      field_simp [hd_ne]
      rw [mul_assoc, ← pow_succ', hp1]
    rw [hmul, hg, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_div₀, div_pow, div_mul_eq_mul_div]
  -- Pick a sequence `r_n ∈ RatFunc Fq` converging to `x`
  have hmem_cl : x ∈ closure ((algebraMap (RatFunc Fq) Ki).fieldRange : Set Ki) := hx
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose r hr using fun n => hu_mem n
  choose a ha using fun n => hrat (r n)
  let aK : ℕ → Fin p → Ki := fun n i => algebraMap (RatFunc Fq) Ki (a n i)
  have haK_mem : ∀ n i, aK n i ∈ kinf Fq Ki := fun n i =>
    Subfield.le_topologicalClosure _ ⟨a n i, rfl⟩
  -- For each `i`, `(aK n i)_n` is Cauchy by norm orthogonality
  have hcauchy : ∀ i : Fin p, CauchySeq (fun n => aK n i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < ε ^ p * (Fintype.card Fq : ℝ) ^ (i : ℕ) := by positivity
    have hcu := hu_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hcu
    obtain ⟨N, hN⟩ := hcu _ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff : u m - u n = ∑ j : Fin p, (aK m j - aK n j) ^ p *
        (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (j : ℕ) := by
      rw [← hr m, ← hr n, ha m, ha n, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, sub_pow_char]
    have horth := norm_sum_pow_mul_theta_pow (Fq := Fq) (Ki := Ki)
      (fun j => aK m j - aK n j) (fun j => (kinf Fq Ki).sub_mem (haK_mem m j) (haK_mem n j)) i
    rw [← hdiff] at horth
    have hlt := hN m hm n hn
    rw [dist_eq_norm] at hlt
    have hpow_lt : ‖aK m i - aK n i‖ ^ p < ε ^ p := by
      have hi_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (i : ℕ) := by positivity
      nlinarith
    by_contra hge
    push Not at hge
    have : ε ^ p ≤ ‖aK m i - aK n i‖ ^ p := pow_le_pow_left₀ hε.le hge p
    linarith
  choose lim hlim using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  refine ⟨lim, fun i => hclK.mem_of_tendsto (hlim i) (Filter.Eventually.of_forall fun n => haK_mem n i), ?_⟩
  have htend_rhs : Filter.Tendsto (fun n => ∑ i : Fin p, aK n i ^ p *
      (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ)) Filter.atTop
      (nhds (∑ i : Fin p, lim i ^ p * (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ))) := by
    have hsum_t : ∀ s : Finset (Fin p),
        Filter.Tendsto (fun n => ∑ i ∈ s, aK n i ^ p *
          (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ)) Filter.atTop
          (nhds (∑ i ∈ s, lim i ^ p * (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        exact (((hlim i).pow p).mul_const _).add ih
    exact hsum_t Finset.univ
  have heq_seq : (fun n => ∑ i : Fin p, aK n i ^ p *
      (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (i : ℕ)) = u :=
    funext fun n => (ha n).symm.trans (hr n)
  rw [heq_seq] at htend_rhs
  exact tendsto_nhds_unique hu_tend htend_rhs

/-- `θ` is not a `p`-th power in `kinf Fq Ki`. -/
theorem theta_not_pth_pow_kinf :
    ∀ a ∈ kinf Fq Ki, a ^ (ringChar Fq) ≠ algebraMap (RatFunc Fq) Ki RatFunc.X := by
  intro a ha heq
  set p := ringChar Fq
  obtain ⟨hp, -, -⟩ := charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, zero_pow hp.ne_zero] at heq
    have := congrArg norm heq; rw [norm_zero, hθ] at this; linarith
  obtain ⟨k, hk⟩ := exists_zpow_norm_of_mem_kinf ha ha0
  have hn : (Fintype.card Fq : ℝ) ^ (k * (p : ℤ)) = (Fintype.card Fq : ℝ) ^ (1 : ℤ) := by
    rw [zpow_mul, zpow_natCast, ← hk, ← norm_pow, heq, hθ, zpow_one]
  have hinj := zpow_right_injective₀ (by positivity) hq.ne' hn
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : k * (p : ℤ) = 1 := hinj
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by linarith⟩
  have := Int.le_of_dvd one_pos hdvd
  omega


/-- The `p^n`-th root subfield `L_n = {x ∈ Ki | x^{p^n} ∈ L}`. -/
def pthRootSubfield (L : Subfield Ki) (p n : ℕ) [Fact p.Prime] [CharP Ki p] : Subfield Ki :=
  L.comap (iterateFrobenius Ki p n)

theorem mem_pthRootSubfield_iff (L : Subfield Ki) (p n : ℕ) [Fact p.Prime] [CharP Ki p] (x : Ki) :
    x ∈ pthRootSubfield L p n ↔ x ^ p ^ n ∈ L := Iff.rfl

theorem le_pthRootSubfield (L : Subfield Ki) (p n : ℕ) [Fact p.Prime] [CharP Ki p] :
    L ≤ pthRootSubfield L p n := fun x hx => L.pow_mem hx _

theorem pthRootSubfield_zero (L : Subfield Ki) (p : ℕ) [Fact p.Prime] [CharP Ki p] :
    pthRootSubfield L p 0 = L := by
  ext x; simp [mem_pthRootSubfield_iff]

theorem pthRootSubfield_succ (L : Subfield Ki) (p n : ℕ) [Fact p.Prime] [CharP Ki p] :
    pthRootSubfield L p (n + 1) = pthRootSubfield (pthRootSubfield L p n) p 1 := by
  ext x
  simp only [mem_pthRootSubfield_iff, pow_one, ← pow_mul, ← pow_succ']

set_option maxHeartbeats 400000 in
/-- For any subfield `L ⊆ Ki` and any `a ∈ L`, `‖x‖ ≤ 1` iff `‖x^p‖ ≤ 1`; in particular
`pthRootSubfield` preserves finiteness over `k_∞`. -/
theorem exists_pBasis_of_isFiniteKinfSubfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) :
    let p := ringChar Fq
    ∃ t ∈ L, (∀ a ∈ L, a ^ p ≠ t) ∧
      ∀ x ∈ L, ∃ a : Fin p → L, x = ∑ i : Fin p, (a i : Ki) ^ p * t ^ (i : ℕ) := by
  classical
  set p := ringChar Fq
  obtain ⟨hp, -, hck⟩ := charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)
  haveI : CharP Ki p := hck
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : ExpChar Ki p := ExpChar.prime hp
  obtain ⟨hk, sf, hsf, hLeq⟩ := hL
  set K0 := kinf Fq Ki with hK0
  have hK0L : K0 ≤ L := by
    rw [hLeq]
    exact fun x hx => Subfield.subset_closure (Or.inl hx)
  -- `K0_p := K0^p` and `L_p := L^p` as subfields of `L`
  let F : Ki →+* Ki := frobenius Ki p
  let K0p : Subfield Ki := K0.map F
  let Lp : Subfield Ki := L.map F
  have hK0p_K0 : K0p ≤ K0 := by rintro _ ⟨a, ha, rfl⟩; exact K0.pow_mem ha p
  have hLp_L : Lp ≤ L := by rintro _ ⟨a, ha, rfl⟩; exact L.pow_mem ha p
  have hK0p_Lp : K0p ≤ Lp := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hK0L ha, rfl⟩
  -- View `K0p`, `K0`, `Lp` as intermediate fields / subfields to compute `[L : Lp]`
  letI : Algebra K0 L := (Subfield.inclusion hK0L).toAlgebra
  have hL'eq_helper : ∀ (K0 : Subfield Ki) (sf : Finset Ki),
      letI : Algebra K0 Ki := K0.subtype.toAlgebra
      (IntermediateField.adjoin K0 (sf : Set Ki)).toSubfield =
        Subfield.closure ((K0 : Set Ki) ∪ (sf : Set Ki)) := by
    intro K0 sf
    rw [IntermediateField.adjoin_toSubfield]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_range, Subtype.exists]
    constructor
    · rintro (⟨y, hy, rfl⟩ | hx); exact Or.inl hy; exact Or.inr hx
    · rintro (hx | hx); exact Or.inl ⟨x, hx, rfl⟩; exact Or.inr hx
  have hfin_K0_L : FiniteDimensional K0 L := by
    let L' : IntermediateField K0 Ki := IntermediateField.adjoin K0 (sf : Set Ki)
    have : FiniteDimensional K0 L' :=
      IntermediateField.finiteDimensional_adjoin fun x hx => (hsf x hx).isIntegral
    have hL'eq : L'.toSubfield = L := (hL'eq_helper K0 sf).trans hLeq.symm
    let e : L' ≃ₗ[K0] L :=
      { toFun := fun x => ⟨x.1, hL'eq ▸ x.2⟩
        invFun := fun x => ⟨x.1, hL'eq.symm ▸ x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv e
  -- Basis `{1, θ, ..., θ^{p-1}}` of `K0` over `K0p`
  letI : Algebra K0p K0 := (Subfield.inclusion hK0p_K0).toAlgebra
  have hθK0 : algebraMap (RatFunc Fq) Ki RatFunc.X ∈ K0 :=
    Subfield.le_topologicalClosure _ ⟨RatFunc.X, rfl⟩
  let bK0_fn : Fin p → K0 := fun i => ⟨algebraMap (RatFunc Fq) Ki RatFunc.X ^ (i : ℕ), K0.pow_mem hθK0 _⟩
  have hK0_li : LinearIndependent K0p bK0_fn := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpick : ∀ j : Fin p, ∃ a : Ki, a ∈ K0 ∧ a ^ p = (c j : Ki) := fun j => (c j).2
    choose a ha haeq using hpick
    have hsum0 : ∑ j : Fin p, a j ^ p * (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ (j : ℕ) = 0 := by
      have hval := congrArg (fun x : K0 => (x : Ki)) hc
      simp only [ZeroMemClass.coe_zero] at hval
      rw [show (∑ j : Fin p, (c j) • bK0_fn j : K0).val =
          ∑ j : Fin p, (c j : Ki) * (bK0_fn j : Ki) from by
        change K0.subtype (∑ j : Fin p, c j • bK0_fn j) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => rfl] at hval
      simpa only [haeq, bK0_fn] using hval
    have hle := norm_sum_pow_mul_theta_pow (Fq := Fq) (Ki := Ki) a ha i
    rw [hsum0, norm_zero] at hle
    have hi_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (i : ℕ) := by positivity
    have hnorm0 : ‖a i‖ ^ p = 0 := le_antisymm (by nlinarith) (by positivity)
    have hai0 : a i = 0 := norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm0)
    exact Subtype.ext (by rw [← haeq i, hai0, zero_pow hp.ne_zero]; rfl)
  have hK0_span : ⊤ ≤ Submodule.span K0p (Set.range bK0_fn) := by
    intro x _
    obtain ⟨a, ha, hxeq⟩ := kinf_eq_sum_pth_theta x.1 x.2
    have hmem : ∀ i : Fin p, a i ^ p ∈ K0p := fun i => ⟨a i, ha i, rfl⟩
    have hx_eq : x = ∑ i : Fin p, (⟨a i ^ p, hmem i⟩ : K0p) • bK0_fn i := by
      apply Subtype.ext
      change x.1 = K0.subtype (∑ i : Fin p, (⟨a i ^ p, hmem i⟩ : K0p) • bK0_fn i)
      rw [map_sum]
      exact hxeq.trans (Finset.sum_congr rfl fun i _ => rfl)
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK0 : Module.Basis (Fin p) K0p K0 := Module.Basis.mk hK0_li hK0_span
  have hdim_K0 : Module.finrank K0p K0 = p := by
    rw [Module.finrank_eq_card_basis bK0, Fintype.card_fin]
  -- `[Lp : K0p] = [L : K0]` via Frobenius isomorphism
  letI : Algebra K0p Lp := (Subfield.inclusion hK0p_Lp).toAlgebra
  letI : Algebra Lp L := (Subfield.inclusion hLp_L).toAlgebra
  letI : Algebra K0p L := (Subfield.inclusion (hK0p_Lp.trans hLp_L)).toAlgebra
  letI : IsScalarTower K0p Lp L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower K0p K0 L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra K0 L := (Subfield.inclusion hK0L).toAlgebra
  have hdim_Lp : Module.finrank K0p Lp = Module.finrank K0 L := by
    let bL := Module.finBasis K0 L
    let bLp_fn : Fin (Module.finrank K0 L) → Lp := fun i => ⟨(bL i : Ki) ^ p, ⟨(bL i : Ki), (bL i).2, rfl⟩⟩
    have hli : LinearIndependent K0p bLp_fn := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hpick : ∀ j, ∃ a : K0, (a : Ki) ^ p = (c j : Ki) := fun j => by
        obtain ⟨a, ha, haeq⟩ := (c j).2
        exact ⟨⟨a, ha⟩, haeq⟩
      choose a ha using hpick
      have hsum_pow : (∑ j, a j • bL j : L).val ^ p = 0 := by
        have hval := congrArg Lp.subtype hc
        rw [map_zero, map_sum] at hval
        rw [← hval]
        change (L.subtype (∑ j, a j • bL j)) ^ p = _
        rw [map_sum, ← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frobenius_def]
        change ((a j : Ki) * (bL j : Ki)) ^ p = (c j : Ki) * (bL j : Ki) ^ p
        rw [mul_pow, ha j]
      have hsum0 : ∑ j, a j • bL j = 0 := Subtype.ext (eq_zero_of_pow_eq_zero hsum_pow)
      have hai0 : a i = 0 := Fintype.linearIndependent_iff.mp bL.linearIndependent a hsum0 i
      exact Subtype.ext (by
        change (c i : Ki) = 0
        rw [← ha i, hai0]
        change (0 : Ki) ^ p = 0
        exact zero_pow hp.ne_zero)
    have hsp : ⊤ ≤ Submodule.span K0p (Set.range bLp_fn) := by
      rintro ⟨z, hz⟩ _
      obtain ⟨y, hy, rfl⟩ := hz
      have hy_eq := bL.sum_repr ⟨y, hy⟩
      have hval : (⟨F y, ⟨y, hy, rfl⟩⟩ : Lp) =
          ∑ i, (⟨((bL.repr ⟨y, hy⟩ i : K0) : Ki) ^ p,
            ⟨_, (bL.repr ⟨y, hy⟩ i).2, rfl⟩⟩ : K0p) • bLp_fn i := by
        apply Subtype.ext
        change y ^ p = Lp.subtype (∑ i, _ • bLp_fn i)
        rw [map_sum]
        have := congrArg L.subtype hy_eq
        rw [map_sum] at this
        have hy_sum : y = ∑ i, L.subtype ((bL.repr ⟨y, hy⟩ i) • bL i) := this.symm
        conv_lhs => rw [hy_sum]
        rw [← frobenius_def, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobenius_def]
        change (((bL.repr ⟨y, hy⟩ i : K0) : Ki) * (bL i : Ki)) ^ p =
          ((bL.repr ⟨y, hy⟩ i : K0) : Ki) ^ p * (bL i : Ki) ^ p
        rw [mul_pow]
      rw [hval]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let bLp : Module.Basis (Fin (Module.finrank K0 L)) K0p Lp := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis bLp, Fintype.card_fin]
  have hmul1 : Module.finrank K0p Lp * Module.finrank Lp L = Module.finrank K0p L :=
    Module.finrank_mul_finrank K0p Lp L
  have hmul2 : Module.finrank K0p K0 * Module.finrank K0 L = Module.finrank K0p L :=
    Module.finrank_mul_finrank K0p K0 L
  have hdim_L_pos : 0 < Module.finrank K0 L := Module.finrank_pos
  have hdim_L_Lp : Module.finrank Lp L = p := by
    rw [hdim_Lp] at hmul1
    rw [hdim_K0] at hmul2
    nlinarith
  -- Pick any `t ∈ L \ Lp`
  have hex_t : ∃ t ∈ L, t ∉ Lp := by
    by_contra hall
    push Not at hall
    have htop : Lp = L := le_antisymm hLp_L hall
    have h1 : Module.finrank Lp L = 1 := by
      have hli1 : LinearIndependent Lp (fun _ : Unit => (1 : L)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc _
        have h := congrArg (fun x : L => (x : Ki)) hc
        rw [Fintype.sum_unique] at h
        change (c () : Ki) * 1 = 0 at h
        rw [mul_one] at h
        exact Subtype.ext h
      let b1 : Module.Basis Unit Lp L := Module.Basis.mk hli1
        (fun x _ => by
          have hx : x.1 ∈ Lp := hall x.1 x.2
          rw [show x = (⟨x.1, hx⟩ : Lp) • (1 : L) from Subtype.ext (mul_one x.1).symm]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))
      rw [Module.finrank_eq_card_basis b1, Fintype.card_unit]
    have := hp.two_le
    omega
  obtain ⟨t, htL, htLp⟩ := hex_t
  refine ⟨t, htL, fun a ha heq => htLp ⟨a, ha, heq⟩, ?_⟩
  -- `1, t, ..., t^{p-1}` are linearly independent over `Lp`, hence form a basis of `L` over `Lp`
  haveI : FiniteDimensional Lp L := Module.finite_of_finrank_pos (by rw [hdim_L_Lp]; exact hp.pos)
  let bt : Fin p → L := fun i => ⟨t ^ (i : ℕ), L.pow_mem htL _⟩
  have hbt_li : LinearIndependent Lp bt := by
    by_contra hnot
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc0, i₀, hi₀⟩ := hnot
    let f : Polynomial Lp := ∑ i : Fin p, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hf0 : f ≠ 0 := by
      intro h0
      have := congrArg (fun q => q.coeff (i₀ : ℕ)) h0
      change (∑ i : Fin p, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff (i₀ : ℕ) = 0 at this
      have hcs : (∑ i : Fin p, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff (i₀ : ℕ) =
          ∑ i : Fin p, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff (i₀ : ℕ) :=
        map_sum (Polynomial.lcoeff Lp (i₀ : ℕ)) (fun i : Fin p => Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) Finset.univ
      rw [hcs] at this
      rw [Finset.sum_eq_single i₀] at this
      · simp only [Polynomial.coeff_C_mul_X_pow, ite_true] at this
        exact hi₀ this
      · intro j _ hne
        simp only [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hf_deg : f.natDegree < p := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff hp.pos).mpr fun i _ => ?_
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) i.2
    have hft : Polynomial.aeval (⟨t, htL⟩ : L) f = 0 := by
      simp only [f, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
      exact (Finset.sum_congr rfl fun i _ => rfl).trans hc0
    let mpoly : Polynomial Lp := minpoly Lp (⟨t, htL⟩ : L)
    have hm_dvd_f : mpoly ∣ f := minpoly.dvd Lp _ hft
    have hm_deg_lt : mpoly.natDegree < p :=
      lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hm_dvd_f hf0) hf_deg
    have hm_deg_pos : 0 < mpoly.natDegree :=
      minpoly.natDegree_pos (IsIntegral.of_finite Lp (⟨t, htL⟩ : L))
    let tp : Lp := ⟨t ^ p, ⟨t, htL, rfl⟩⟩
    have hm_dvd_P : mpoly ∣ Polynomial.X ^ p - Polynomial.C tp :=
      minpoly.dvd Lp _ (by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self _)
    -- Over `L`, `X^p - tp = (X - t)^p`, so `mpoly = (X - t)^k` with `0 < k < p`
    let k := mpoly.natDegree
    have hmap_dvd : mpoly.map (algebraMap Lp L) ∣ (Polynomial.X - Polynomial.C (⟨t, htL⟩ : L)) ^ p := by
      haveI : CharP L p := (L.subtype.charP_iff_charP p).mpr hck
      haveI : CharP (Polynomial L) p := Polynomial.charP
      have h1 := Polynomial.map_dvd (algebraMap Lp L) hm_dvd_P
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        show (algebraMap Lp L tp) = (⟨t, htL⟩ : L) ^ p from rfl,
        Polynomial.C_pow, ← sub_pow_char] at h1
      exact h1
    have hirr : Prime (Polynomial.X - Polynomial.C (⟨t, htL⟩ : L)) :=
      Polynomial.prime_X_sub_C _
    obtain ⟨j, -, hassoc⟩ := (dvd_prime_pow hirr p).mp hmap_dvd
    have hm_monic : mpoly.Monic := minpoly.monic (IsIntegral.of_finite Lp (⟨t, htL⟩ : L))
    have heq_map : mpoly.map (algebraMap Lp L) =
        (Polynomial.X - Polynomial.C (⟨t, htL⟩ : L)) ^ j := by
      refine Polynomial.eq_of_monic_of_associated (hm_monic.map _)
        ((Polynomial.monic_X_sub_C _).pow j) hassoc
    have hjk : j = k := by
      have := congrArg Polynomial.natDegree heq_map
      rw [Polynomial.natDegree_map, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
        mul_one] at this
      exact this.symm
    -- Constant term of `mpoly` gives `(-t)^k ∈ Lp`, hence `t^k ∈ Lp`
    have hcoeff0 : (-t) ^ k ∈ Lp := by
      have h0 := congrArg (fun q => q.coeff 0) heq_map
      rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub, hjk] at h0
      rw [← show ((mpoly.eval 0 : Lp) : Ki) = (-t) ^ k from congrArg L.subtype h0]
      exact (mpoly.eval 0).2
    have htk : t ^ k ∈ Lp := by
      have : (-t) ^ k ∈ Lp := hcoeff0
      have hneg : (-1 : Ki) ∈ Lp := Lp.neg_mem Lp.one_mem
      have : t ^ k = (-1 : Ki) ^ k * (-t) ^ k := by rw [← mul_pow]; ring
      rw [this]
      exact Lp.mul_mem (Lp.pow_mem hneg k) hcoeff0
    -- `gcd(k, p) = 1`, so `t ∈ Lp`, contradiction!
    have hcop : Nat.Coprime k p :=
      ((hp.coprime_iff_not_dvd).mpr fun hdvd =>
        not_le_of_gt hm_deg_lt (Nat.le_of_dvd hm_deg_pos hdvd)).symm
    have hbez : (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p = 1 := by
      have := Nat.gcd_eq_gcd_ab k p
      rw [hcop.gcd_eq_one] at this
      exact_mod_cast this.symm
    have ht0 : t ≠ 0 := fun h => htLp (h ▸ Lp.zero_mem)
    have ht_eq : t = (t ^ k) ^ Nat.gcdA k p * (t ^ p) ^ Nat.gcdB k p := by
      rw [← zpow_natCast t k, ← zpow_natCast t p, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ ht0, hbez, zpow_one]
    exact htLp (ht_eq ▸ Lp.mul_mem (Lp.zpow_mem htk _) (Lp.zpow_mem tp.2 _))
  have hbt_span : ⊤ ≤ Submodule.span Lp (Set.range bt) := by
    have hfin := hbt_li.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim_L_Lp])
    exact hfin.ge
  intro x hx
  have hmem : (⟨x, hx⟩ : L) ∈ Submodule.span Lp (Set.range bt) := hbt_span Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hpick : ∀ i : Fin p, ∃ a : L, (a : Ki) ^ p = (c i : Ki) := fun i => by
    obtain ⟨a, ha, haeq⟩ := (c i).2
    exact ⟨⟨a, ha⟩, haeq⟩
  choose a ha using hpick
  refine ⟨a, ?_⟩
  have hval := congrArg L.subtype hc
  rw [map_sum] at hval
  exact hval.symm.trans (Finset.sum_congr rfl fun i _ => by
    change (c i : Ki) * t ^ (i : ℕ) = (a i : Ki) ^ p * t ^ (i : ℕ)
    rw [ha i])

/-- Every `pthRootSubfield L p n` is again a finite extension of `k_∞`. -/
theorem isFiniteKinfSubfield_pthRootSubfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) (n : ℕ) :
    let p := ringChar Fq
    haveI : Fact p.Prime := ⟨(charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)).1⟩
    haveI : CharP Ki p := (charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)).2.2
    IsFiniteKinfSubfield Fq Ki (pthRootSubfield L p n) := by
  set p := ringChar Fq
  obtain ⟨hp, -, hck⟩ := charP_Ki_of_Cinf (Fq := Fq) (Ki := Ki)
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ki p := hck
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  induction n with
  | zero =>
    dsimp only
    rw [pthRootSubfield_zero]
    exact hL
  | succ n ih =>
    dsimp only at ih ⊢
    rw [pthRootSubfield_succ]
    set Ln := pthRootSubfield L p n
    obtain ⟨t, htLn, -, hspan⟩ := exists_pBasis_of_isFiniteKinfSubfield ih
    -- Pick a `p`-th root `u` of `t` in the algebraically closed field `Ki`
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t hp.pos
    obtain ⟨hk, sf, hsf, hLn_eq⟩ := ih
    have ht_alg : IsAlgebraic (kinf Fq Ki) t := by
      letI : Algebra (kinf Fq Ki) Ki := (kinf Fq Ki).subtype.toAlgebra
      let L' : IntermediateField (kinf Fq Ki) Ki := IntermediateField.adjoin (kinf Fq Ki) (sf : Set Ki)
      haveI : FiniteDimensional (kinf Fq Ki) L' :=
        IntermediateField.finiteDimensional_adjoin fun x hx => (hsf x hx).isIntegral
      have hL'eq : L'.toSubfield = Ln := by
        rw [hLn_eq, IntermediateField.adjoin_toSubfield]
        congr 1; ext x
        simp only [Set.mem_union, Set.mem_range, Subtype.exists]
        constructor
        · rintro (⟨y, hy, rfl⟩ | hx); exact Or.inl hy; exact Or.inr hx
        · rintro (hx | hx); exact Or.inl ⟨x, hx, rfl⟩; exact Or.inr hx
      have ht' : t ∈ L' := by
        change t ∈ L'.toSubfield
        rwa [hL'eq]
      obtain ⟨g, hg0, hg⟩ := (IsIntegral.of_finite (kinf Fq Ki) (⟨t, ht'⟩ : L')).isAlgebraic
      refine ⟨g, hg0, ?_⟩
      have hval := congrArg L'.val hg
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at hval
      exact hval
    have hu_alg : IsAlgebraic (kinf Fq Ki) u := by
      obtain ⟨f, hf0, hf⟩ := ht_alg
      refine ⟨f.comp (Polynomial.X ^ p), ?_, ?_⟩
      · intro h0
        have := congrArg (fun q => q.natDegree) h0
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at this
        have hfdeg : f.natDegree = 0 := by
          rcases Nat.mul_eq_zero.mp this with h1 | h2
          · exact h1
          · exact absurd h2 hp.ne_zero
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hfdeg
        rw [← hc] at h0 hf0
        exact hf0 (by simpa using h0)
      · rw [Polynomial.aeval_comp, Polynomial.aeval_X_pow, hu, hf]
    classical
    refine ⟨fun f => le_pthRootSubfield Ln p 1 (hk f), insert u sf, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_alg
      · exact hsf x hx'
    · apply le_antisymm
      · intro x hx
        rw [mem_pthRootSubfield_iff, pow_one] at hx
        obtain ⟨a, ha⟩ := hspan (x ^ p) hx
        have hsum_pow : (∑ i : Fin p, (a i : Ki) * u ^ (i : ℕ)) ^ p = x ^ p := by
          rw [ha, ← frobenius_def, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [frobenius_def, mul_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul, hu]
        have hx_eq : x = ∑ i : Fin p, (a i : Ki) * u ^ (i : ℕ) :=
          (frobenius Ki p).injective hsum_pow.symm
        rw [hx_eq]
        refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ ?_
        · have ha' : (a i : Ki) ∈ Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (sf : Set Ki)) :=
            hLn_eq ▸ (a i).2
          exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp)) ha'
        · exact Subfield.pow_mem _ (Subfield.subset_closure (Or.inr (Finset.mem_insert_self u sf))) _
      · rw [Subfield.closure_le]
        rintro x (hx | hx)
        · exact le_pthRootSubfield Ln p 1 (hLn_eq.symm ▸ Subfield.subset_closure (Or.inl hx))
        · rw [Finset.coe_insert, Set.mem_insert_iff] at hx
          rcases hx with rfl | hx'
          · exact (mem_pthRootSubfield_iff Ln p 1 _).mpr (by rw [pow_one, hu]; exact htLn)
          · exact le_pthRootSubfield Ln p 1 (hLn_eq.symm ▸ Subfield.subset_closure (Or.inr hx'))


end CharPAndKinf

section Conrad331

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki]

/-- **Norm of a polynomial in `KInfN Fq`.** -/
private theorem norm_algebraMap_poly_KInfN (p : Polynomial Fq) (hp : p ≠ 0) :
    ‖algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) p)‖ =
      (Fintype.card Fq : ℝ) ^ p.natDegree := by
  have hq : (1 : ℝ) < Fintype.card Fq := KinfLocal.one_lt_q (Fq := Fq)
  have hθ : ‖algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X‖ = Fintype.card Fq :=
    DenisAxSchanuel.kinf_norm_theta Fq
  have hconst : ∀ c : Fq, c ≠ 0 →
      ‖algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) c)‖ = 1 :=
    fun c hc => DenisAxSchanuel.kinf_norm_const Fq c hc
  have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsum : algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) p) =
      ∑ i ∈ p.support,
        algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) (p.coeff i)) *
          (algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X) ^ i := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_mul, map_pow]
    rfl
  rw [hsum]
  have hd_mem : p.natDegree ∈ p.support := Polynomial.mem_support_iff.mpr hlead
  rw [← Finset.add_sum_erase _ _ hd_mem]
  have hnd : ‖algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) (p.coeff p.natDegree)) *
      (algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X) ^ p.natDegree‖ =
      (Fintype.card Fq : ℝ) ^ p.natDegree := by
    rw [norm_mul, norm_pow, hconst _ hlead, one_mul, hθ]
  have hrest : ‖∑ i ∈ p.support.erase p.natDegree,
      algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) (p.coeff i)) *
        (algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X) ^ i‖ <
      ‖algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) (p.coeff p.natDegree)) *
        (algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X) ^ p.natDegree‖ := by
    rcases (p.support.erase p.natDegree).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty, norm_zero, hnd]; positivity
    · obtain ⟨i₀, hi₀, hmax⟩ := (p.support.erase p.natDegree).exists_max_image
        (fun i => ‖algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap Fq (RatFunc Fq) (p.coeff i)) *
          (algebraMap (RatFunc Fq) (KInfN Fq) RatFunc.X) ^ i‖) hne
      refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hmax).trans_lt ?_
      rw [hnd, norm_mul, norm_pow, hconst _ (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi₀)),
        one_mul, hθ]
      exact pow_lt_pow_right₀ hq (lt_of_le_of_ne
        (Polynomial.le_natDegree_of_mem_supp i₀ (Finset.mem_of_mem_erase hi₀))
        (Finset.ne_of_mem_erase hi₀))
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne', max_eq_left hrest.le, hnd]

/-- **Every finite extension `L` of `k_∞` inside `Ki` is a `ProperSpace`** (its closed balls are
compact, being finite-dimensional over the locally compact field `k_∞`). -/
theorem properSpace_of_isFiniteKinfSubfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) : ProperSpace L := by
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hkK0 : ∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ kinf Fq Ki := fun f =>
    Subfield.le_topologicalClosure _ ⟨f, rfl⟩
  let K0 := kinf Fq Ki
  letI : NontriviallyNormedField K0 := NontriviallyNormedField.ofNormNeOne
    ⟨⟨_, hkK0 RatFunc.X⟩, fun h => by
      have := congrArg (fun x : K0 => ‖(x : Ki)‖) h
      simp only [ZeroMemClass.coe_zero, norm_zero] at this
      rw [hθ] at this; linarith,
    by change ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ ≠ 1; rw [hθ]; exact hq.ne'⟩
  let ι : RatFunc Fq →+* KInfN Fq := algebraMap (RatFunc Fq) (KInfN Fq)
  have hι_norm : ∀ f : RatFunc Fq, ‖algebraMap (RatFunc Fq) Ki f‖ = ‖ι f‖ := by
    intro f
    by_cases hf : f = 0
    · simp [hf]
    · rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, norm_div, norm_div,
        norm_algebraMap_polynomial_eq _ (RatFunc.num_ne_zero hf),
        norm_algebraMap_polynomial_eq _ (RatFunc.denom_ne_zero f),
        norm_algebraMap_poly_KInfN _ (RatFunc.num_ne_zero hf),
        norm_algebraMap_poly_KInfN _ (RatFunc.denom_ne_zero f)]
  haveI : ProperSpace (KInfN Fq) := KinfLocal.kinf_properSpace (Fq := Fq)
  haveI : ProperSpace K0 := by
    refine ⟨fun x r => ?_⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have hcl : IsClosed {a : Ki | a ∈ K0 ∧ ‖a - (x : Ki)‖ ≤ r} :=
      (Subfield.isClosed_topologicalClosure _).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    have hset : Subtype.val '' Metric.closedBall x r = {a : Ki | a ∈ K0 ∧ ‖a - (x : Ki)‖ ≤ r} := by
      ext y; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, by simpa [dist_eq_norm] using hy⟩
      · rintro ⟨hyK, hy⟩; exact ⟨⟨y, hyK⟩, by simpa [dist_eq_norm] using hy, rfl⟩
    rw [hset]
    refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hcl.isComplete⟩
    set R := max r ‖(x : Ki)‖ + 1
    let Y : Set (KInfN Fq) := {y | ∃ f : RatFunc Fq, ι f = y ∧ ‖y‖ ≤ R}
    have hYtb : TotallyBounded Y := (isCompact_closedBall (0 : KInfN Fq) R).totallyBounded.subset
      fun y ⟨_, _, hf⟩ => by simpa using hf
    refine (Metric.totallyBounded_iff.mpr fun ε hε => ?_).subset (fun a ha => ha)
    obtain ⟨t, htY, htfin, hcov⟩ := (totallyBounded_iff_subset.mp hYtb) _
      (Metric.dist_mem_uniformity (half_pos hε))
    have hpick : ∀ y ∈ t, ∃ f : RatFunc Fq, ι f = y := fun y hy => by
      obtain ⟨f, hf, -⟩ := htY hy; exact ⟨f, hf⟩
    choose! g hg using hpick
    refine ⟨(fun y => algebraMap (RatFunc Fq) Ki (g y)) '' t, htfin.image _, ?_⟩
    rintro a ⟨haK, har⟩
    have han : ‖a‖ ≤ max r ‖(x : Ki)‖ := by
      have := IsUltrametricDist.norm_add_le_max (a - (x : Ki)) (x : Ki)
      rw [sub_add_cancel] at this; exact this.trans (max_le_max har le_rfl)
    obtain ⟨b, ⟨f, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp haK (min (ε / 2) 1)
      (lt_min (half_pos hε) one_pos)
    rw [dist_eq_norm] at hb
    have hfY : ι f ∈ Y := ⟨f, rfl, by
      rw [← hι_norm]
      calc ‖algebraMap (RatFunc Fq) Ki f‖ = ‖a - (a - algebraMap (RatFunc Fq) Ki f)‖ := by ring_nf
        _ ≤ max ‖a‖ ‖a - algebraMap (RatFunc Fq) Ki f‖ := by
            rw [sub_eq_add_neg]
            exact (IsUltrametricDist.norm_add_le_max a _).trans_eq (by rw [norm_neg])
        _ ≤ max r ‖(x : Ki)‖ + 1 :=
            max_le (han.trans (by linarith)) ((hb.le.trans (min_le_right _ _)).trans
              (by linarith [norm_nonneg (x : Ki), le_max_right r ‖(x : Ki)‖]))⟩
    obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hcov hfY)
    refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_image_of_mem _ hy, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖a - algebraMap (RatFunc Fq) Ki (g y)‖
        = ‖(a - algebraMap (RatFunc Fq) Ki f) + (algebraMap (RatFunc Fq) Ki f - algebraMap (RatFunc Fq) Ki (g y))‖ := by ring_nf
      _ ≤ max ‖a - algebraMap (RatFunc Fq) Ki f‖ ‖algebraMap (RatFunc Fq) Ki (f - g y)‖ := by
          rw [map_sub]; exact IsUltrametricDist.norm_add_le_max _ _
      _ < ε := by
          refine max_lt ((hb.trans_le (min_le_left _ _)).trans (half_lt_self hε)) ?_
          rw [hι_norm, map_sub, hg y hy, ← dist_eq_norm]
          exact hdist.trans (half_lt_self hε)
  obtain ⟨-, sf, hsf, hLeq⟩ := hL
  have hK0L : K0 ≤ L := by rw [hLeq]; exact fun x hx => Subfield.subset_closure (Or.inl hx)
  letI : Algebra K0 Ki := K0.subtype.toAlgebra
  let L' : IntermediateField K0 Ki := IntermediateField.adjoin K0 (sf : Set Ki)
  haveI : FiniteDimensional K0 L' :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hsf x hx).isIntegral
  have hL'eq : L'.toSubfield = L := by
    rw [hLeq, IntermediateField.adjoin_toSubfield]
    congr 1; ext x
    simp only [Set.mem_union, Set.mem_range, Subtype.exists]
    constructor
    · rintro (⟨y, hy, rfl⟩ | hx); exact Or.inl hy; exact Or.inr hx
    · rintro (hx | hx); exact Or.inl ⟨x, hx, rfl⟩; exact Or.inr hx
  letI : NormedSpace K0 L' :=
    { norm_smul_le := fun a x => by
        change ‖(a : Ki) * (x : Ki)‖ ≤ ‖(a : Ki)‖ * ‖(x : Ki)‖; rw [norm_mul] }
  haveI : ProperSpace L' := FiniteDimensional.proper K0 L'
  have hmemL' : ∀ y : Ki, y ∈ L → y ∈ L' := fun y hy => by
    have : y ∈ L'.toSubfield := hL'eq.symm ▸ hy; exact this
  refine ⟨fun z r => ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h := (isCompact_closedBall (⟨z.1, hmemL' z.1 z.2⟩ : L') r).image continuous_subtype_val
  convert h using 1
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w.1, hmemL' w.1 w.2⟩, by simpa [dist_eq_norm] using hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w.1, hL'eq ▸ w.2⟩, by simpa [dist_eq_norm] using hw, rfl⟩

/-- **Every finite extension `L` of `k_∞` is spherically complete** (its closed balls are compact,
being finite-dimensional over the locally compact field `k_∞`). -/
theorem sphComplete_of_isFiniteKinfSubfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) : MixedImage.SphComplete L := by
  classical
  haveI : ProperSpace L := properSpace_of_isFiniteKinfSubfield hL
  intro B hB hBL hBp
  obtain ⟨p0, hp0⟩ := hB
  have hcomp : IsCompact {a : Ki | a ∈ L ∧ ‖a - p0.1‖ ≤ p0.2} := by
    have h := (isCompact_closedBall (⟨p0.1, hBL p0 hp0⟩ : L) p0.2).image continuous_subtype_val
    convert h using 1
    ext y; constructor
    · rintro ⟨hyL, hy⟩; exact ⟨⟨y, hyL⟩, by simpa [dist_eq_norm] using hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, by simpa [dist_eq_norm] using hy⟩
  have hne := hcomp.inter_iInter_nonempty (fun q : B => Metric.closedBall q.1.1 q.1.2)
    (fun q => Metric.isClosed_closedBall) (fun u => ?_)
  · obtain ⟨a, ⟨haL, -⟩, ha⟩ := hne
    refine ⟨a, haL, fun q hq => ?_⟩
    have := Set.mem_iInter.mp ha ⟨q, hq⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  · obtain ⟨q, hqmem, hqmin⟩ := (insert (⟨p0, hp0⟩ : B) u).exists_min_image
      (fun q : B => q.1.2) ⟨_, Finset.mem_insert_self _ _⟩
    refine ⟨q.1.1, ⟨hBL q.1 q.2, ?_⟩, Set.mem_iInter.mpr fun w => Set.mem_iInter.mpr fun hw => ?_⟩
    · have h1 := hBp q.1 q.2 p0 hp0
      have h2 : q.1.2 ≤ p0.2 := hqmin ⟨p0, hp0⟩ (Finset.mem_insert_self _ _)
      rwa [max_eq_right h2] at h1
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 := hBp q.1 q.2 w.1 w.2
      have h2 : q.1.2 ≤ w.1.2 := hqmin w (Finset.mem_insert_of_mem hw)
      rwa [max_eq_right h2] at h1

/-- **Contractive Ingleton Hahn-Banach extension** from any `L`-subspace `W ⊆ Ki` to `Ki`,
for a spherically complete subfield `L` of `Ki`. -/
theorem exists_contractive_ext (L : Subfield Ki) (hL : MixedImage.SphComplete L)
    (W : Submodule L Ki) (g₀ : W →ₗ[L] L)
    (hg₀ : ∀ x : W, ‖((g₀ x : L) : Ki)‖ ≤ ‖(x : Ki)‖) :
    ∃ μ : Ki →+ Ki, (∀ x, μ x ∈ L) ∧ (∀ a ∈ L, ∀ x, μ (a * x) = a * μ x) ∧
      (∀ x, ‖μ x‖ ≤ ‖x‖) ∧ (∀ x : W, μ (x : Ki) = (g₀ x : Ki)) := by
  classical
  have hsmul : ∀ (c : L) (x : Ki), c • x = (c : Ki) * x := fun c x => rfl
  let S : Set (Ki →ₗ.[L] L) := {g | ∀ x : g.domain, ‖((g x : L) : Ki)‖ ≤ ‖(x : Ki)‖}
  let p0 : Ki →ₗ.[L] L := ⟨W, g₀⟩
  have hp0 : p0 ∈ S := hg₀
  obtain ⟨g, hp0g, hgmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
    refine ⟨LinearPMap.sSup c hdir, ?_, fun z hz => LinearPMap.le_sSup hdir hz⟩
    rintro ⟨x, hx⟩
    obtain ⟨l, hl, hxl⟩ := (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hdir).mp hx
    have := LinearPMap.sSup_apply hdir hl ⟨x, hxl⟩
    change ‖((LinearPMap.sSup c hdir ⟨x, _⟩ : L) : Ki)‖ ≤ ‖x‖
    rw [this]
    exact hcS hl ⟨x, hxl⟩) p0 hp0
  have hgS : g ∈ S := hgmax.prop
  have htop : ∀ x : Ki, x ∈ g.domain := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    set B : Set (Ki × ℝ) := Set.range fun v : g.domain => (((g v : L) : Ki), ‖x - (v : Ki)‖)
    obtain ⟨a, haL, ha⟩ := hL B ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact (g v).2)
      (by
        rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
        simp only
        have h1 : ((g v : L) : Ki) - ((g w : L) : Ki) = ((g (v - w) : L) : Ki) := by
          rw [show g (v - w) = g v - g w from g.toFun.map_sub v w]; push_cast; rfl
        rw [h1]
        refine (hgS (v - w)).trans ?_
        have h2 : ((v - w : g.domain) : Ki) = (x - (w : Ki)) - (x - (v : Ki)) := by simp
        rw [h2, max_comm]
        have := IsUltrametricDist.norm_add_le_max (x - (w : Ki)) (-(x - (v : Ki)))
        rwa [norm_neg, ← sub_eq_add_neg] at this)
    have hg'S : g.supSpanSingleton x ⟨a, haL⟩ hx ∈ S := by
      intro w
      have hw : (w : Ki) ∈ g.domain ⊔ Submodule.span L {x} := w.2
      obtain ⟨v, hv, u, hu, hvu⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      have hw' : w = ⟨v + c • x, Submodule.mem_sup.2 ⟨v, hv, _,
          Submodule.mem_span_singleton.2 ⟨c, rfl⟩, rfl⟩⟩ := Subtype.ext hvu.symm
      rw [hw', LinearPMap.supSpanSingleton_apply_mk]
      change ‖((g ⟨v, hv⟩ : L) : Ki) + (c : Ki) * a‖ ≤ ‖v + (c : Ki) * x‖
      by_cases hc : (c : Ki) = 0
      · rw [hc, zero_mul, add_zero, zero_mul, add_zero]; exact hgS ⟨v, hv⟩
      · set v' : g.domain := (-(c⁻¹ : L)) • ⟨v, hv⟩
        have hgv' : ((g v' : L) : Ki) = -(c : Ki)⁻¹ * ((g ⟨v, hv⟩ : L) : Ki) := by
          change ((g.toFun ((-(c⁻¹ : L)) • ⟨v, hv⟩) : L) : Ki) = _
          rw [g.toFun.map_smul]; simp
        have hv'c : ((v' : g.domain) : Ki) = -(c : Ki)⁻¹ * v := by simp [v', hsmul]
        have hball := ha _ ⟨v', rfl⟩
        simp only at hball
        rw [hgv', hv'c] at hball
        have e1 : ((g ⟨v, hv⟩ : L) : Ki) + (c : Ki) * a =
            (c : Ki) * (a - -(c : Ki)⁻¹ * ((g ⟨v, hv⟩ : L) : Ki)) := by field_simp; ring
        have e2 : v + (c : Ki) * x = (c : Ki) * (x - -(c : Ki)⁻¹ * v) := by field_simp; ring
        rw [e1, e2, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left hball (norm_nonneg _)
    have hle : g ≤ g.supSpanSingleton x ⟨a, haL⟩ hx := LinearPMap.left_le_sup _ _ _
    have hge := hgmax.2 hg'S hle
    exact hx (hge.1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  let μ : Ki →+ Ki :=
    { toFun := fun x => ((g ⟨x, htop x⟩ : L) : Ki)
      map_zero' := by
        change ((g.toFun 0 : L) : Ki) = 0
        rw [g.toFun.map_zero]; rfl
      map_add' := fun x y => by
        change ((g.toFun (⟨x, htop x⟩ + ⟨y, htop y⟩) : L) : Ki) = _
        rw [g.toFun.map_add]; rfl }
  refine ⟨μ, fun x => (g ⟨x, htop x⟩).2, ?_, fun x => hgS ⟨x, htop x⟩, ?_⟩
  · intro a ha x
    change ((g.toFun ((⟨a, ha⟩ : L) • ⟨x, htop x⟩) : L) : Ki) = a * ((g ⟨x, htop x⟩ : L) : Ki)
    rw [g.toFun.map_smul]; rfl
  · intro x
    change ((g ⟨x.1, htop x.1⟩ : L) : Ki) = ((g₀ x : L) : Ki)
    have hval := hp0g.2 (x := x) (y := ⟨x.1, htop x.1⟩) rfl
    exact congrArg Subtype.val hval.symm

/-! ### Piece 4: Conrad Lemma 3.3.1(1) via orthogonal bases and Frobenius-twisted retractions -/

/-- Every nonzero `x ∈ Ki` can be scaled by `θ^k` (`k : ℤ`) into `[1, q]`. -/
theorem exists_zpow_theta_mul_norm_Icc {x : Ki} (hx : x ≠ 0) :
    ∃ k : ℤ, 1 ≤ ‖(algebraMap (RatFunc Fq) Ki RatFunc.X) ^ k * x‖ ∧
      ‖(algebraMap (RatFunc Fq) Ki RatFunc.X) ^ k * x‖ ≤ Fintype.card Fq := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let k : ℤ := -⌊Real.log ‖x‖ / Real.log (Fintype.card Fq)⌋
  refine ⟨k, ?_, ?_⟩
  · rw [norm_mul, norm_zpow, hθ]
    have hlogq : 0 < Real.log (Fintype.card Fq) := Real.log_pos hq
    have hle : (⌊Real.log ‖x‖ / Real.log (Fintype.card Fq)⌋ : ℝ) * Real.log (Fintype.card Fq) ≤
        Real.log ‖x‖ := by
      have := Int.floor_le (Real.log ‖x‖ / Real.log (Fintype.card Fq))
      exact (le_div_iff₀ hlogq).mp this
    have hexp : Real.exp ((k : ℝ) * Real.log (Fintype.card Fq) + Real.log ‖x‖) =
        (Fintype.card Fq : ℝ) ^ k * ‖x‖ := by
      rw [Real.exp_add, Real.exp_log hnx, mul_comm (k : ℝ),
        ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < Fintype.card Fq), Real.rpow_intCast]
    rw [← hexp]
    exact Real.one_le_exp (by simp only [k, Int.cast_neg]; linarith)
  · rw [norm_mul, norm_zpow, hθ]
    have hlogq : 0 < Real.log (Fintype.card Fq) := Real.log_pos hq
    have hlt : Real.log ‖x‖ < ((⌊Real.log ‖x‖ / Real.log (Fintype.card Fq)⌋ : ℝ) + 1) *
        Real.log (Fintype.card Fq) := by
      have := Int.lt_floor_add_one (Real.log ‖x‖ / Real.log (Fintype.card Fq))
      exact (div_lt_iff₀ hlogq).mp this
    have hexp : Real.exp ((k : ℝ) * Real.log (Fintype.card Fq) + Real.log ‖x‖) =
        (Fintype.card Fq : ℝ) ^ k * ‖x‖ := by
      rw [Real.exp_add, Real.exp_log hnx, mul_comm (k : ℝ),
        ← Real.rpow_def_of_pos (by linarith : (0 : ℝ) < Fintype.card Fq), Real.rpow_intCast]
    rw [← hexp, ← Real.exp_log (by linarith : (0 : ℝ) < Fintype.card Fq)]
    have hk_eq : (k : ℝ) = -(⌊Real.log ‖x‖ / Real.log (Fintype.card Fq)⌋ : ℝ) := by
      simp [k]
    have hlog_le : (k : ℝ) * Real.log (Fintype.card Fq) + Real.log ‖x‖ ≤ Real.log (Fintype.card Fq) := by
      rw [hk_eq]
      rw [add_mul, one_mul] at hlt
      linarith
    rw [Real.log_exp]
    exact Real.exp_le_exp.mpr hlog_le

/-- Given a finite `L`-subspace `W ⊆ Ki` over a spherically complete finite extension `L` of `k_∞`,
there is a finite family `c : Fin d → Ki` with `1 ≤ ‖c j‖ ≤ q` and contractive `L`-linear
coordinate functionals `μ₀ : Fin d → (W →ₗ[L] L)` that reconstruct every element of `W`. -/
theorem exists_orthogonal_coord_of_isFiniteKinfSubfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) (W : Submodule L Ki)
    [FiniteDimensional L W] :
    ∃ (d : ℕ) (c : Fin d → Ki) (μ₀ : Fin d → (W →ₗ[L] L)),
      (∀ j, 1 ≤ ‖c j‖ ∧ ‖c j‖ ≤ Fintype.card Fq) ∧
      (∀ j (w : W), ‖((μ₀ j w : L) : Ki)‖ ≤ ‖(w : Ki)‖) ∧
      (∀ w : W, (w : Ki) = ∑ j, ((μ₀ j w : L) : Ki) * c j) := by
  classical
  have hLsph : MixedImage.SphComplete L := sphComplete_of_isFiniteKinfSubfield hL
  -- Best approximation of any `x ∈ Ki` by an element of a finite-dimensional `L`-subspace `U`
  have hbest : ∀ (n : ℕ) (c : Fin n → Ki)
      (hc : ∀ j, 1 ≤ ‖c j‖ ∧ ‖c j‖ ≤ Fintype.card Fq)
      (horth : ∀ a : Fin n → L, ∀ j, ‖(a j : Ki) * c j‖ ≤ ‖∑ i, (a i : Ki) * c i‖)
      (x : Ki), ∃ a : Fin n → L,
        ∀ b : Fin n → L, ‖x - ∑ i, (a i : Ki) * c i‖ ≤ ‖x - ∑ i, (b i : Ki) * c i‖ := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ x
      exact ⟨Fin.elim0, fun _ => by simp⟩
    | succ n ih =>
      intro c hc horth x
      -- Use spherical completeness of `L` for the last coordinate, after applying `ih` to `U`
      -- Or directly use `ProperSpace` on the image of `Fin n → L`!
      have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
      let K0 := kinf Fq Ki
      have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
        CinfField.norm_theta (Fq := Fq) (K := Ki)
      have hkK0 : ∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ K0 := fun f =>
        Subfield.le_topologicalClosure _ ⟨f, rfl⟩
      letI : NontriviallyNormedField K0 := NontriviallyNormedField.ofNormNeOne
        ⟨⟨_, hkK0 RatFunc.X⟩, fun h => by
          have := congrArg (fun z : K0 => ‖(z : Ki)‖) h
          simp only [ZeroMemClass.coe_zero, norm_zero] at this
          rw [hθ] at this; linarith,
        by change ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ ≠ 1; rw [hθ]; exact hq.ne'⟩
      letI : CompleteSpace L := completeSpace_of_isFiniteKinfSubfield hL
      have hlin : ∀ (a : Fin (n + 1) → L), ∑ i, (a i : Ki) * c i = 0 → a = 0 := by
        intro a ha
        ext j
        have h := horth a j
        rw [ha, norm_zero] at h
        have h0 : (a j : Ki) * c j = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
        have hcj : c j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hc j).1)
        exact (mul_eq_zero.mp h0).resolve_right hcj
      -- Simply prove `∀ w : U, ...` by spherical completeness: define the nested balls directly!
      -- Even simpler: take the infimum `d` of `‖x - ∑ a_i c_i‖` over `a : Fin (n+1) → L` and use
      -- spherical completeness on the closed balls of radius `r_m → d`!
      set U : Set Ki := Set.range fun a : Fin (n + 1) → L => ∑ i, (a i : Ki) * c i
      haveI : ProperSpace L := properSpace_of_isFiniteKinfSubfield hL
      have hclosed : IsClosed U := by
        rw [← isSeqClosed_iff_isClosed]
        intro u y hu hy
        choose a ha using hu
        have hcauchy : ∀ i, CauchySeq (fun k => a k i) := by
          intro i
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq ε hε
          refine ⟨N, fun m hm k hk => ?_⟩
          rw [dist_eq_norm]
          change ‖(a m i : Ki) - (a k i : Ki)‖ < ε
          calc ‖(a m i : Ki) - (a k i : Ki)‖
              ≤ ‖((a m i - a k i : L) : Ki) * c i‖ := by
                  rw [norm_mul]; push_cast
                  exact le_mul_of_one_le_right (norm_nonneg _) (hc i).1
            _ ≤ ‖∑ j, ((a m j - a k j : L) : Ki) * c j‖ := horth (a m - a k) i
            _ = dist (u m) (u k) := by
                  rw [dist_eq_norm, ← ha m, ← ha k, ← Finset.sum_sub_distrib]
                  congr 1; refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
            _ < ε := hN m hm k hk
        choose b hb using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
        refine ⟨b, ?_⟩
        have hlim : Filter.Tendsto u Filter.atTop (nhds (∑ i, (b i : Ki) * c i)) := by
          have htend : ∀ (T : Finset (Fin (n + 1))),
              Filter.Tendsto (fun k => ∑ i ∈ T, (a k i : Ki) * c i) Filter.atTop
                (nhds (∑ i ∈ T, (b i : Ki) * c i)) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simpa using tendsto_const_nhds
            | insert i s hi ih =>
              simp only [Finset.sum_insert hi]
              exact ((continuous_subtype_val.continuousAt.tendsto.comp (hb i)).mul_const (c i)).add ih
          simpa only [ha] using htend Finset.univ
        exact tendsto_nhds_unique hlim hy
      have hsub_compact : IsCompact (U ∩ Metric.closedBall 0 ‖x‖) := by
        have hbox : IsCompact ((fun a : Fin (n + 1) → L => ∑ i, (a i : Ki) * c i) ''
            Set.pi Set.univ (fun _ => Metric.closedBall (0 : L) ‖x‖)) := by
          refine (isCompact_univ_pi fun _ => isCompact_closedBall (0 : L) ‖x‖).image ?_
          have hcont : ∀ (T : Finset (Fin (n + 1))),
              Continuous (fun a : Fin (n + 1) → L => ∑ i ∈ T, (a i : Ki) * c i) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert i s hi ih =>
              simp only [Finset.sum_insert hi]
              exact ((continuous_subtype_val.comp (continuous_apply i)).mul_const (c i)).add ih
          exact hcont Finset.univ
        refine hbox.of_isClosed_subset (hclosed.inter Metric.isClosed_closedBall) ?_
        rintro _ ⟨⟨a, rfl⟩, ha⟩
        refine ⟨a, fun i _ => ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖(a i : Ki)‖ ≤ ‖x‖
        calc ‖(a i : Ki)‖ ≤ ‖(a i : Ki) * c i‖ := by
                rw [norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) (hc i).1
          _ ≤ ‖∑ j, (a j : Ki) * c j‖ := horth a i
          _ ≤ ‖x‖ := by simpa [dist_zero_right] using ha
      have hne : (U ∩ Metric.closedBall 0 ‖x‖).Nonempty :=
        ⟨0, ⟨0, by simp⟩, by simp [norm_nonneg x]⟩
      obtain ⟨y, hy, hymin⟩ := hsub_compact.exists_isMinOn hne
        (continuous_const.sub continuous_id).norm.continuousOn
      obtain ⟨a, rfl⟩ := hy.1
      refine ⟨a, fun b => ?_⟩
      by_cases hb : ‖∑ i, (b i : Ki) * c i‖ ≤ ‖x‖
      · exact hymin ⟨⟨b, rfl⟩, by rw [Metric.mem_closedBall, dist_zero_right]; exact hb⟩
      · push Not at hb
        calc ‖x - ∑ i, (a i : Ki) * c i‖
            ≤ ‖x - 0‖ := hymin ⟨⟨0, by simp⟩, by simp [norm_nonneg x]⟩
          _ = ‖x‖ := by simp
          _ ≤ ‖∑ i, (b i : Ki) * c i‖ := hb.le
          _ = ‖x - ∑ i, (b i : Ki) * c i‖ := by
              rw [sub_eq_add_neg]
              have hne' : ‖x‖ ≠ ‖-(∑ i, (b i : Ki) * c i)‖ := by rw [norm_neg]; exact hb.ne
              rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne', norm_neg,
                max_eq_right hb.le]
  -- Now construct the orthogonal basis by induction on `dim_L W`
  suffices hbuild : ∀ (n : ℕ) (U : Submodule L Ki) (c : Fin n → Ki),
      (∀ j, c j ∈ U) →
      (∀ j, 1 ≤ ‖c j‖ ∧ ‖c j‖ ≤ Fintype.card Fq) →
      (∀ a : Fin n → L, ∀ j, ‖(a j : Ki) * c j‖ ≤ ‖∑ i, (a i : Ki) * c i‖) →
      U = Submodule.span L (Set.range c) →
      U ≤ W →
      ∃ (d : ℕ) (c' : Fin d → Ki),
        (∀ j, c' j ∈ W) ∧
        (∀ j, 1 ≤ ‖c' j‖ ∧ ‖c' j‖ ≤ Fintype.card Fq) ∧
        (∀ a : Fin d → L, ∀ j, ‖(a j : Ki) * c' j‖ ≤ ‖∑ i, (a i : Ki) * c' i‖) ∧
        W = Submodule.span L (Set.range c') by
    obtain ⟨d, c, -, hc, horth, hspan⟩ := hbuild 0 ⊥ Fin.elim0
      (fun j => j.elim0) (fun j => j.elim0) (fun _ j => j.elim0) (by simp) bot_le
    have hmem_span : ∀ w : W, ∃ a : Fin d → L, (w : Ki) = ∑ i, (a i : Ki) * c i := by
      intro w
      have hw : (w : Ki) ∈ Submodule.span L (Set.range c) := hspan ▸ w.2
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      · exact ⟨0, by simp⟩
      · rintro x y _ _ ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        rw [ha, hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Subfield.coe_add, add_mul]
      · rintro r x _ ⟨a, ha⟩
        refine ⟨r • a, ?_⟩
        change (r : Ki) * x = _
        rw [ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (r : Ki) * ((a i : Ki) * c i) = ((r * a i : L) : Ki) * c i
        push_cast; ring
    let μ₀ : Fin d → (W →ₗ[L] L) := fun j =>
      { toFun := fun w => (Classical.choose (hmem_span w)) j
        map_add' := fun w₁ w₂ => by
          have h1 : (w₁ : Ki) = ∑ i, (Classical.choose (hmem_span w₁) i : Ki) * c i :=
            Classical.choose_spec (hmem_span w₁)
          have h2 : (w₂ : Ki) = ∑ i, (Classical.choose (hmem_span w₂) i : Ki) * c i :=
            Classical.choose_spec (hmem_span w₂)
          have h12 : ((w₁ + w₂ : W) : Ki) = ∑ i, (Classical.choose (hmem_span (w₁ + w₂)) i : Ki) * c i :=
            Classical.choose_spec (hmem_span (w₁ + w₂))
          set a₁ := Classical.choose (hmem_span w₁)
          set a₂ := Classical.choose (hmem_span w₂)
          set a₁₂ := Classical.choose (hmem_span (w₁ + w₂))
          have hdiff : ∑ i, ((a₁₂ i - (a₁ i + a₂ i) : L) : Ki) * c i = 0 := by
            have : (∑ i, (a₁₂ i : Ki) * c i) - (∑ i, (a₁ i : Ki) * c i + ∑ i, (a₂ i : Ki) * c i) = 0 := by
              rw [← h12, ← h1, ← h2]; simp
            simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, sub_mul, add_mul] using this
          have hle := horth (fun i => a₁₂ i - (a₁ i + a₂ i)) j
          rw [hdiff, norm_zero] at hle
          have hcj : c j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hc j).1)
          have h0 : ((a₁₂ j - (a₁ j + a₂ j) : L) : Ki) = 0 :=
            (mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).resolve_right hcj
          exact Subtype.ext (sub_eq_zero.mp (by simpa using h0))
        map_smul' := fun r w => by
          have h1 : (w : Ki) = ∑ i, (Classical.choose (hmem_span w) i : Ki) * c i :=
            Classical.choose_spec (hmem_span w)
          have hr : ((r • w : W) : Ki) = ∑ i, (Classical.choose (hmem_span (r • w)) i : Ki) * c i :=
            Classical.choose_spec (hmem_span (r • w))
          set a := Classical.choose (hmem_span w)
          set ar := Classical.choose (hmem_span (r • w))
          have hdiff : ∑ i, ((ar i - r * a i : L) : Ki) * c i = 0 := by
            have : (∑ i, (ar i : Ki) * c i) - (r : Ki) * ∑ i, (a i : Ki) * c i = 0 := by
              rw [← hr, ← h1]; change (r : Ki) * (w : Ki) - (r : Ki) * (w : Ki) = 0; ring
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at this
            rw [← this]
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast; ring
          have hle := horth (fun i => ar i - r * a i) j
          rw [hdiff, norm_zero] at hle
          have hcj : c j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hc j).1)
          have h0 : ((ar j - r * a j : L) : Ki) = 0 :=
            (mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).resolve_right hcj
          exact Subtype.ext (sub_eq_zero.mp (by simpa using h0)) }
    refine ⟨d, c, μ₀, hc, ?_, fun w => Classical.choose_spec (hmem_span w)⟩
    intro j w
    have hspec : (w : Ki) = ∑ i, (Classical.choose (hmem_span w) i : Ki) * c i :=
      Classical.choose_spec (hmem_span w)
    set a := Classical.choose (hmem_span w)
    change ‖(a j : Ki)‖ ≤ ‖(w : Ki)‖
    calc ‖(a j : Ki)‖ ≤ ‖(a j : Ki) * c j‖ := by
            rw [norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) (hc j).1
      _ ≤ ‖∑ i, (a i : Ki) * c i‖ := horth a j
      _ = ‖(w : Ki)‖ := by rw [← hspec]
  -- Induction on `Module.finrank L W - n`
  intro n U c hcU hc horth hspan hUW
  suffices hrec : ∀ k : ℕ, ∀ (n : ℕ) (U : Submodule L Ki) (c : Fin n → Ki),
      (∀ j, c j ∈ U) →
      (∀ j, 1 ≤ ‖c j‖ ∧ ‖c j‖ ≤ Fintype.card Fq) →
      (∀ a : Fin n → L, ∀ j, ‖(a j : Ki) * c j‖ ≤ ‖∑ i, (a i : Ki) * c i‖) →
      U = Submodule.span L (Set.range c) →
      U ≤ W →
      Module.finrank L W - n ≤ k →
      ∃ (d : ℕ) (c' : Fin d → Ki),
        (∀ j, c' j ∈ W) ∧
        (∀ j, 1 ≤ ‖c' j‖ ∧ ‖c' j‖ ≤ Fintype.card Fq) ∧
        (∀ a : Fin d → L, ∀ j, ‖(a j : Ki) * c' j‖ ≤ ‖∑ i, (a i : Ki) * c' i‖) ∧
        W = Submodule.span L (Set.range c') from
    hrec (Module.finrank L W - n) n U c hcU hc horth hspan hUW le_rfl
  intro k
  induction k with
  | zero =>
    intro n U c hcU hc horth hspan hUW hle
    have hli : LinearIndependent L c := by
      rw [Fintype.linearIndependent_iff]
      intro a ha j
      have h := horth a j
      have hsum : ∑ i, (a i : Ki) * c i = 0 := by
        convert ha using 1
      rw [hsum, norm_zero] at h
      have hcj : c j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hc j).1)
      exact Subtype.ext ((mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).resolve_right hcj)
    have hfrU : Module.finrank L U = n := by
      rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
    have hge : Module.finrank L W ≤ Module.finrank L U := by omega
    have hEq : U = W := Submodule.eq_of_le_of_finrank_le hUW hge
    exact ⟨n, c, fun j => hUW (hcU j), hc, horth, hEq.symm.trans hspan⟩
  | succ k ih =>
    intro n U c hcU hc horth hspan hUW hle
    by_cases hEq : U = W
    · exact ⟨n, c, fun j => hUW (hcU j), hc, horth, hEq.symm.trans hspan⟩
    · have hlt : U < W := lt_of_le_of_ne hUW hEq
      obtain ⟨w, hwW, hwU⟩ := SetLike.exists_of_lt hlt
      obtain ⟨a₀, ha₀⟩ := hbest n c hc horth w
      set v : Ki := w - ∑ i, (a₀ i : Ki) * c i
      have hv_ne : v ≠ 0 := fun h => hwU (by
        have hw' : w = ∑ i, (a₀ i : Ki) * c i := sub_eq_zero.mp h
        rw [hspan, hw']
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ (a₀ i) (Submodule.subset_span ⟨i, rfl⟩))
      have hv_min : ∀ b : Fin n → L, ‖v‖ ≤ ‖v + ∑ i, (b i : Ki) * c i‖ := by
        intro b
        have := ha₀ (a₀ - b)
        have heq : w - ∑ i, ((a₀ - b) i : Ki) * c i = v + ∑ i, (b i : Ki) * c i := by
          simp only [v, Pi.sub_apply, Subfield.coe_sub, sub_mul, Finset.sum_sub_distrib]; abel
        rwa [heq] at this
      obtain ⟨m, hm1, hm2⟩ := exists_zpow_theta_mul_norm_Icc (Fq := Fq) hv_ne
      set θm : Ki := (algebraMap (RatFunc Fq) Ki RatFunc.X) ^ m
      have hθmL : θm ∈ L := L.zpow_mem (hL.1 RatFunc.X) m
      set cnew : Fin (n + 1) → Ki := Fin.snoc c (θm * v)
      have hvW : v ∈ W := W.sub_mem hwW (W.sum_mem fun i _ => W.smul_mem (a₀ i) (hUW (hcU i)))
      have hcnewW : ∀ j, cnew j ∈ W := Fin.lastCases
        (by simp only [cnew, Fin.snoc_last]; exact W.smul_mem ⟨θm, hθmL⟩ hvW)
        (fun i => by simp only [cnew, Fin.snoc_castSucc]; exact hUW (hcU i))
      have hcnew_norm : ∀ j, 1 ≤ ‖cnew j‖ ∧ ‖cnew j‖ ≤ Fintype.card Fq :=
        Fin.lastCases (by simp only [cnew, Fin.snoc_last]; exact ⟨hm1, hm2⟩)
          (fun i => by simp only [cnew, Fin.snoc_castSucc]; exact hc i)
      have hcnew_orth : ∀ a : Fin (n + 1) → L, ∀ j,
          ‖(a j : Ki) * cnew j‖ ≤ ‖∑ i, (a i : Ki) * cnew i‖ := by
        intro a j
        have hsplit : ∑ i, (a i : Ki) * cnew i =
            (∑ i : Fin n, (a i.castSucc : Ki) * c i) + (a (Fin.last n) : Ki) * (θm * v) := by
          rw [Fin.sum_univ_castSucc]; simp [cnew]
        rw [hsplit]
        set u := ∑ i : Fin n, (a i.castSucc : Ki) * c i
        set s := (a (Fin.last n) : Ki) * (θm * v)
        have hmax_us : max ‖u‖ ‖s‖ = ‖u + s‖ := by
          apply le_antisymm _ (IsUltrametricDist.norm_add_le_max u s)
          by_cases hs0 : (a (Fin.last n) : Ki) = 0
          · simp [s, hs0]
          · have hθm0 : θm ≠ 0 := zpow_ne_zero m (by
              intro h; have hnt := CinfField.norm_theta (Fq := Fq) (K := Ki)
              change ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq at hnt
              rw [h, norm_zero] at hnt
              have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
              linarith)
            have hcoef0 : (a (Fin.last n) : Ki) * θm ≠ 0 := mul_ne_zero hs0 hθm0
            have hcoefL : (a (Fin.last n) : Ki) * θm ∈ L := L.mul_mem (a (Fin.last n)).2 hθmL
            have hs_le : ‖s‖ ≤ ‖u + s‖ := by
              let b : Fin n → L := fun i => ⟨((a (Fin.last n) : Ki) * θm)⁻¹, L.inv_mem hcoefL⟩ * a i.castSucc
              have hb := hv_min b
              have hmul : ((a (Fin.last n) : Ki) * θm) * (v + ∑ i : Fin n, (b i : Ki) * c i) = u + s := by
                rw [mul_add, Finset.mul_sum]
                have hsum : ∑ i : Fin n, ((a (Fin.last n) : Ki) * θm) * ((b i : Ki) * c i) = u := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  change ((a (Fin.last n) : Ki) * θm) * ((((a (Fin.last n) : Ki) * θm)⁻¹ * (a i.castSucc : Ki)) * c i) =
                    (a i.castSucc : Ki) * c i
                  field_simp [hcoef0]
                rw [hsum]; ring
              calc ‖s‖ = ‖(a (Fin.last n) : Ki) * θm‖ * ‖v‖ := by rw [← norm_mul]; simp only [s]; ring_nf
                _ ≤ ‖(a (Fin.last n) : Ki) * θm‖ * ‖v + ∑ i, (b i : Ki) * c i‖ :=
                    mul_le_mul_of_nonneg_left hb (norm_nonneg _)
                _ = ‖u + s‖ := by rw [← norm_mul, hmul]
            refine max_le ?_ hs_le
            calc ‖u‖ = ‖(u + s) - s‖ := by ring_nf
              _ ≤ max ‖u + s‖ ‖s‖ := by
                  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])
              _ = ‖u + s‖ := max_eq_left hs_le
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [cnew, Fin.snoc_last]; rw [← hmax_us]; exact le_max_right _ _
        · simp only [cnew, Fin.snoc_castSucc]; rw [← hmax_us]
          exact (horth (fun k => a k.castSucc) i).trans (le_max_left _ _)
      have hli : LinearIndependent L cnew := by
        rw [Fintype.linearIndependent_iff]
        intro a ha j
        have h := hcnew_orth a j
        have hsum : ∑ i, (a i : Ki) * cnew i = 0 := by
          convert ha using 1
        rw [hsum, norm_zero] at h
        have hcj : cnew j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos (hcnew_norm j).1)
        exact Subtype.ext ((mul_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))).resolve_right hcj)
      set U' : Submodule L Ki := Submodule.span L (Set.range cnew)
      have hU'W : U' ≤ W := Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hcnewW j
      have hfrU' : Module.finrank L U' = n + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hfr_le : n + 1 ≤ Module.finrank L W := by
        rw [← hfrU']; exact Submodule.finrank_mono hU'W
      have hU_lt : n < Module.finrank L W := by omega
      exact ih (n + 1) U' cnew (fun j => Submodule.subset_span ⟨j, rfl⟩)
        hcnew_norm hcnew_orth rfl hU'W (by omega)

/-- Inclusion `L₁⟨X⟩ →+* L₂⟨X⟩` for subfields `L₁ ≤ L₂` of `Ki`. -/
def subfieldTateInclBetween {L₁ L₂ : Subfield Ki} (h : L₁ ≤ L₂) {m : ℕ} :
    IsRestricted.subring (R := L₁) (fun _ : Fin m => (1 : ℝ)) →+*
      IsRestricted.subring (R := L₂) (fun _ : Fin m => (1 : ℝ)) :=
  { toFun := fun f => ⟨MvPowerSeries.map (Subfield.inclusion h) f.1, by
      refine (f.2).congr fun e => ?_
      change ‖(MvPowerSeries.coeff e f.1 : L₁)‖ * _ =
        ‖(MvPowerSeries.coeff e (MvPowerSeries.map (Subfield.inclusion h) f.1) : L₂)‖ * _
      rw [MvPowerSeries.coeff_map]; rfl⟩
    map_one' := Subtype.ext (map_one _)
    map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun x y => Subtype.ext (map_add _ _ _) }

theorem coeff_subfieldTateInclBetween {L₁ L₂ : Subfield Ki} (h : L₁ ≤ L₂) {m : ℕ}
    (f : IsRestricted.subring (R := L₁) (fun _ : Fin m => (1 : ℝ))) (e : Fin m →₀ ℕ) :
    MvPowerSeries.coeff e ((subfieldTateInclBetween h f :
      IsRestricted.subring (R := L₂) (fun _ : Fin m => (1 : ℝ))) : MvPowerSeries (Fin m) L₂) =
      Subfield.inclusion h (MvPowerSeries.coeff e f.1) :=
  MvPowerSeries.coeff_map _ _ _

/-- In characteristic `p`, `coeff (p • d) (f ^ p) = (coeff d f) ^ p`. -/
theorem coeff_pow_char_mul {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {m : ℕ} (f : MvPowerSeries (Fin m) R) (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff (p • d) (f ^ p) = (MvPowerSeries.coeff d f) ^ p := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let S : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin m => Finset.range (p * d i + 1)).image
      fun g => Finsupp.equivFunOnFinite.symm g
  have hmemS : ∀ e : Fin m →₀ ℕ, e ≤ p • d → e ∈ S := fun e he => by
    refine Finset.mem_image.mpr ⟨fun i => e i, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
      have := he i
      simp only [Finsupp.smul_apply, smul_eq_mul] at this
      omega
    · ext i; simp
  have htrunc : ∀ e : Fin m →₀ ℕ, e ≤ p • d →
      MvPowerSeries.coeff e (f ^ p) =
        MvPowerSeries.coeff e ((∑ i ∈ S, MvPowerSeries.monomial i (MvPowerSeries.coeff i f)) ^ p) := by
    intro e he
    have hcoeff_pow : ∀ (k : ℕ) (g₁ g₂ : MvPowerSeries (Fin m) R),
        (∀ i ≤ p • d, MvPowerSeries.coeff i g₁ = MvPowerSeries.coeff i g₂) →
        ∀ i ≤ p • d, MvPowerSeries.coeff i (g₁ ^ k) = MvPowerSeries.coeff i (g₂ ^ k) := by
      intro k g₁ g₂ hfg
      induction k with
      | zero => intro i _; simp
      | succ k ih =>
        intro i hi
        rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsum : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h1 : x.1 ≤ p • d := fun s => by have := hsum ▸ hi s; simp only [Finsupp.add_apply] at this; omega
        have h2 : x.2 ≤ p • d := fun s => by have := hsum ▸ hi s; simp only [Finsupp.add_apply] at this; omega
        rw [ih x.1 h1, hfg x.2 h2]
    exact hcoeff_pow p f _ (fun i hi => by
      rw [map_sum, Finset.sum_eq_single i]
      · simp [MvPowerSeries.coeff_monomial]
      · intro j _ hji; simp [MvPowerSeries.coeff_monomial, hji.symm]
      · intro h; exact absurd (hmemS i hi) h) e he
  rw [htrunc (p • d) le_rfl]
  haveI : CharP (MvPowerSeries (Fin m) R) p :=
    (charP_iff _ _).mpr fun n => by
      change (MvPowerSeries.C (n : R) : MvPowerSeries (Fin m) R) = 0 ↔ p ∣ n
      rw [map_eq_zero_iff _ (MvPowerSeries.C_injective (σ := Fin m) (R := R)),
        CharP.cast_eq_zero_iff R p]
  have hfrob : ∀ (T : Finset (Fin m →₀ ℕ)),
      (∑ i ∈ T, MvPowerSeries.monomial i (MvPowerSeries.coeff i f)) ^ p =
        ∑ i ∈ T, (MvPowerSeries.monomial i (MvPowerSeries.coeff i f)) ^ p := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [zero_pow hp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  rw [hfrob S, map_sum, Finset.sum_eq_single d]
  · rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_pos rfl]
  · intro j _ hjd
    rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg]
    intro heq
    apply hjd
    ext s
    have hs := congrArg (fun g : Fin m →₀ ℕ => g s) heq
    simp only [Finsupp.smul_apply, smul_eq_mul] at hs
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hs.symm
  · intro hd
    have : d ≤ p • d := fun s => by
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
    exact absurd (hmemS d this) hd

/-- In characteristic `p`, `coeff e (f ^ p) = 0` whenever `e` is not divisible by `p`. -/
theorem coeff_pow_char_eq_zero {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {m : ℕ} (f : MvPowerSeries (Fin m) R) {e : Fin m →₀ ℕ}
    (he : ¬ ∃ d, e = p • d) :
    MvPowerSeries.coeff e (f ^ p) = 0 := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let S : Finset (Fin m →₀ ℕ) :=
    (Fintype.piFinset fun i : Fin m => Finset.range (e i + 1)).image
      fun g => Finsupp.equivFunOnFinite.symm g
  have hmemS : ∀ i : Fin m →₀ ℕ, i ≤ e → i ∈ S := fun i hi => by
    refine Finset.mem_image.mpr ⟨fun s => i s, ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun s => Finset.mem_range.mpr ?_
      have := hi s; omega
    · ext s; simp
  have htrunc : MvPowerSeries.coeff e (f ^ p) =
      MvPowerSeries.coeff e ((∑ i ∈ S, MvPowerSeries.monomial i (MvPowerSeries.coeff i f)) ^ p) := by
    have hcoeff_pow : ∀ (k : ℕ) (g₁ g₂ : MvPowerSeries (Fin m) R),
        (∀ i ≤ e, MvPowerSeries.coeff i g₁ = MvPowerSeries.coeff i g₂) →
        ∀ i ≤ e, MvPowerSeries.coeff i (g₁ ^ k) = MvPowerSeries.coeff i (g₂ ^ k) := by
      intro k g₁ g₂ hfg
      induction k with
      | zero => intro i _; simp
      | succ k ih =>
        intro i hi
        rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsum : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have h1 : x.1 ≤ e := fun s => by have := hsum ▸ hi s; simp only [Finsupp.add_apply] at this; omega
        have h2 : x.2 ≤ e := fun s => by have := hsum ▸ hi s; simp only [Finsupp.add_apply] at this; omega
        rw [ih x.1 h1, hfg x.2 h2]
    exact hcoeff_pow p f _ (fun i hi => by
      rw [map_sum, Finset.sum_eq_single i]
      · simp [MvPowerSeries.coeff_monomial]
      · intro j _ hji; simp [MvPowerSeries.coeff_monomial, hji.symm]
      · intro h; exact absurd (hmemS i hi) h) e le_rfl
  rw [htrunc]
  haveI : CharP (MvPowerSeries (Fin m) R) p :=
    (charP_iff _ _).mpr fun n => by
      change (MvPowerSeries.C (n : R) : MvPowerSeries (Fin m) R) = 0 ↔ p ∣ n
      rw [map_eq_zero_iff _ (MvPowerSeries.C_injective (σ := Fin m) (R := R)),
        CharP.cast_eq_zero_iff R p]
  have hfrob : ∀ (T : Finset (Fin m →₀ ℕ)),
      (∑ i ∈ T, MvPowerSeries.monomial i (MvPowerSeries.coeff i f)) ^ p =
        ∑ i ∈ T, (MvPowerSeries.monomial i (MvPowerSeries.coeff i f)) ^ p := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [zero_pow hp]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  rw [hfrob S, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial, if_neg (fun h => he ⟨j, h⟩)]

end Conrad331

end

end ZilberPinkLowDim.Rigid
