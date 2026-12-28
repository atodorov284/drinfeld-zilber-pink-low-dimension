module

public import DrinfeldZilberPinkLowDim.Infra.RigidRename
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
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
# The analytic implicit function theorem for convergent power series

Over a complete ultrametric normed field `K`, let `g_1, …, g_k ∈ K{x_1, …, x_n}` be convergent
series without constant term whose linear parts are linearly independent, `n = k + s'`. Then
`K{x}/(g_1, …, g_k) ≅ K{y_1, …, y_{s'}}` (`nonempty_quotient_span_equiv`).

Proof.
1. Complete the linear parts to a basis: `φ = (g, ℓ)` with `ℓ_j` linear forms, so that the linear
   part `A` of `φ` is invertible.
2. **Inverse function theorem** (`exists_right_inverse`): a convergent `ψ` without constant term,
   with linear part `A⁻¹`, and `φ ∘ ψ = id`. Writing `φ = A X + h`, `h` of order `≥ 2`, `ψ` is the
   fixed point of `T ψ = A⁻¹ (Y - h(ψ))` on a small closed ball of `K⟨Y/r⟩^n`: by the ultrametric
   estimate `norm_restrictedAnalyticSubst_sub_le`, `T` is a contraction there (Banach). Applying
   this to `ψ` too gives `ψ ∘ φ = id` (`exists_inverse`).
3. Formal substitution `f ↦ f(φ)` preserves convergence (`subst_mem_convPS`, from Tau Ceti's
   `restrictedAnalyticSubst`), so `φ` gives a ring automorphism of `K{x}` sending `x_{castAdd i}`
   to `g_i` (`substConvEquiv`).
4. `K{x}/(x_1, …, x_k) ≅ K{y}` by setting `x_1, …, x_k` to `0` (`quotient_span_X_equiv`).
-/

universe u

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim MvPowerSeries TauCeti.MvPowerSeries

noncomputable section

theorem X_mem_convPS {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*} (i : σ) :
    (X i : MvPowerSeries σ K) ∈ convPS K σ := by
  simpa using coe_mem_convPS (K := K) (MvPolynomial.X i)

theorem subst_X_self {R : Type*} [CommRing R] {σ : Type*} (f : MvPowerSeries σ R) :
    subst (fun i => (X i : MvPowerSeries σ R)) f = f :=
  congrFun subst_self f

/-! ## 1. Ultrametric estimates -/

section Estimates

variable {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

theorem norm_pow_sub_pow_mul_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) {a b : A} (ha : ‖a‖ ≤ ρ)
    (hb : ‖b‖ ≤ ρ) (hab : ‖a - b‖ ≤ δ) (m : ℕ) :
    ‖a ^ m - b ^ m‖ * ρ ≤ δ * ρ ^ m := by
  induction m with
  | zero => simp [hδ]
  | succ m ih =>
    have heq : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m := by ring
    have hbm : ‖b ^ m‖ ≤ ρ ^ m := (norm_pow_le b m).trans (pow_le_pow_left₀ (norm_nonneg _) hb m)
    rw [heq]
    calc ‖a * (a ^ m - b ^ m) + (a - b) * b ^ m‖ * ρ
        ≤ max ‖a * (a ^ m - b ^ m)‖ ‖(a - b) * b ^ m‖ * ρ :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hρ
      _ ≤ δ * ρ ^ (m + 1) := by
          rw [max_mul_of_nonneg _ _ hρ]
          refine max_le ?_ ?_
          · calc ‖a * (a ^ m - b ^ m)‖ * ρ ≤ ‖a‖ * (‖a ^ m - b ^ m‖ * ρ) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) hρ
              _ ≤ ρ * (δ * ρ ^ m) := mul_le_mul ha ih (by positivity) hρ
              _ = δ * ρ ^ (m + 1) := by ring
          · calc ‖(a - b) * b ^ m‖ * ρ ≤ ‖a - b‖ * ‖b ^ m‖ * ρ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) hρ
              _ ≤ δ * ρ ^ m * ρ := by gcongr
              _ = δ * ρ ^ (m + 1) := by ring

theorem norm_prod_pow_sub_prod_pow_mul_le {ι : Type*} [Fintype ι] {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : 0 ≤ δ) {a b : ι → A} (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ ρ)
    (hab : ∀ i, ‖a i - b i‖ ≤ δ) (t : ι →₀ ℕ) :
    ‖∏ i, a i ^ t i - ∏ i, b i ^ t i‖ * ρ ≤ δ * ρ ^ t.degree := by
  classical
  rw [Finsupp.degree_eq_sum]
  suffices h : ∀ s : Finset ι,
      ‖∏ i ∈ s, a i ^ t i - ∏ i ∈ s, b i ^ t i‖ * ρ ≤ δ * ρ ^ (∑ i ∈ s, t i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [hδ]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have heq : a j ^ t j * ∏ i ∈ s, a i ^ t i - b j ^ t j * ∏ i ∈ s, b i ^ t i =
        a j ^ t j * (∏ i ∈ s, a i ^ t i - ∏ i ∈ s, b i ^ t i) +
          (a j ^ t j - b j ^ t j) * ∏ i ∈ s, b i ^ t i := by ring
    have haj : ‖a j ^ t j‖ ≤ ρ ^ t j :=
      (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (ha j) _)
    have hbs : ‖∏ i ∈ s, b i ^ t i‖ ≤ ρ ^ (∑ i ∈ s, t i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        fun i _ => (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hb i) _))
    have hj' := norm_pow_sub_pow_mul_le hρ hδ (ha j) (hb j) (hab j) (t j)
    rw [heq]
    calc _ ≤ max ‖a j ^ t j * (∏ i ∈ s, a i ^ t i - ∏ i ∈ s, b i ^ t i)‖
          ‖(a j ^ t j - b j ^ t j) * ∏ i ∈ s, b i ^ t i‖ * ρ :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hρ
      _ ≤ δ * ρ ^ (t j + ∑ i ∈ s, t i) := by
          rw [max_mul_of_nonneg _ _ hρ]
          refine max_le ?_ ?_
          · calc _ ≤ ‖a j ^ t j‖ * (‖∏ i ∈ s, a i ^ t i - ∏ i ∈ s, b i ^ t i‖ * ρ) := by
                  rw [← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) hρ
              _ ≤ ρ ^ t j * (δ * ρ ^ (∑ i ∈ s, t i)) := mul_le_mul haj ih (by positivity)
                  (by positivity)
              _ = δ * ρ ^ (t j + ∑ i ∈ s, t i) := by ring
          · calc _ ≤ ‖a j ^ t j - b j ^ t j‖ * ‖∏ i ∈ s, b i ^ t i‖ * ρ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) hρ
              _ = ‖a j ^ t j - b j ^ t j‖ * ρ * ‖∏ i ∈ s, b i ^ t i‖ := by ring
              _ ≤ δ * ρ ^ t j * ρ ^ (∑ i ∈ s, t i) := mul_le_mul hj' hbs (norm_nonneg _)
                  (by positivity)
              _ = δ * ρ ^ (t j + ∑ i ∈ s, t i) := by ring

end Estimates

/-! ## 2. Analytic substitution of series of order `≥ 2` -/

section Analytic

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- **Lipschitz estimate**: for `f ∈ K⟨X/R⟩` without terms of degree `≤ 1` and `a, b` in the
ball of radius `ρ ≤ R`, `‖f(a) - f(b)‖ ≤ ‖f‖ ρ / R² · max ‖aᵢ - bᵢ‖`. -/
theorem norm_restrictedAnalyticSubst_sub_le {n : ℕ} {τ : Type*} {R : ℝ} {s : τ → ℝ}
    [Fact (0 < R)] [∀ j, Fact (0 < s j)] {ρ δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hδ : 0 ≤ δ)
    (f : IsRestricted.subring (R := K) (fun _ : Fin n => R))
    (hf : ∀ t : Fin n →₀ ℕ, t.degree ≤ 1 → coeff t (f : MvPowerSeries (Fin n) K) = 0)
    (a b : Fin n → IsRestricted.subring (R := K) s) (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ ρ)
    (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖restrictedAnalyticSubst a (fun i => (ha i).trans hρR) f -
        restrictedAnalyticSubst b (fun i => (hb i).trans hρR) f‖ ≤ ‖f‖ * ρ / R ^ 2 * δ := by
  have hR : 0 < R := Fact.out
  have hA := hasSum_restrictedAnalyticSubst a (fun i => (ha i).trans hρR) f
  have hB := hasSum_restrictedAnalyticSubst b (fun i => (hb i).trans hρR) f
  rw [← (hA.sub hB).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun t => ?_
  rw [← mul_sub]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_algebraMap_isRestrictedSubring]
  by_cases ht : t.degree ≤ 1
  · rw [hf t ht, norm_zero, zero_mul]; positivity
  obtain ⟨M, hM⟩ : ∃ M, t.degree = M + 2 := ⟨t.degree - 2, by omega⟩
  have hY := norm_prod_pow_sub_prod_pow_mul_le hρ.le hδ ha hb hab t
  have hX := norm_coeff_mul_prod_le f t
  have hprod : t.prod (fun i e => (fun _ : Fin n => R) i ^ e) = R ^ t.degree := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_eq_sum]
  rw [hprod, hM] at hX
  rw [hM] at hY
  set X := ‖coeff t (f : MvPowerSeries (Fin n) K)‖
  set Y := ‖∏ i, a i ^ t i - ∏ i, b i ^ t i‖
  have hpos : 0 < ρ * R ^ (M + 2) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  have hρM : ρ ^ M ≤ R ^ M := pow_le_pow_left₀ hρ.le hρR M
  calc X * Y * (ρ * R ^ (M + 2)) = (X * R ^ (M + 2)) * (Y * ρ) := by ring
    _ ≤ ‖f‖ * (δ * ρ ^ (M + 2)) := mul_le_mul hX hY (by positivity) (norm_nonneg _)
    _ = ‖f‖ * δ * ρ ^ 2 * ρ ^ M := by ring
    _ ≤ ‖f‖ * δ * ρ ^ 2 * R ^ M := by gcongr
    _ = ‖f‖ * ρ / R ^ 2 * δ * (ρ * R ^ (M + 2)) := by field_simp; ring

theorem finsupp_prod_const_pow {τ : Type*} (t : τ →₀ ℕ) (R : ℝ) :
    t.prod (fun i e => (fun _ : τ => R) i ^ e) = R ^ t.degree := by
  simp [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree]
  rfl

/-- Shrinking the radius of a series without constant term: `‖g‖_{s'} ≤ ‖g‖_r · s'/r`. -/
theorem norm_shrink_le {τ : Type*} {r s' : ℝ} [Fact (0 < r)] [Fact (0 < s')] (hs' : s' ≤ r)
    (g : IsRestricted.subring (R := K) (fun _ : τ => r))
    (hg0 : constantCoeff (g : MvPowerSeries τ K) = 0) :
    ‖(⟨g, isRestricted_of_le g.2 (fun _ => (Fact.out : 0 < s').le) (fun _ => hs')⟩ :
        IsRestricted.subring (R := K) (fun _ : τ => s'))‖ ≤ ‖g‖ * (s' / r) := by
  have hr : 0 < r := Fact.out
  have hs : 0 < s' := Fact.out
  rw [norm_le_iff]
  intro t
  simp only [finsupp_prod_const_pow]
  by_cases ht : t = 0
  · subst ht
    simp only [coeff_zero_eq_constantCoeff_apply, hg0, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (by positivity)
  have hd : t.degree ≠ 0 := by
    rwa [Ne, Finsupp.degree_eq_zero_iff]
  have h1 := norm_coeff_mul_prod_le g t
  rw [finsupp_prod_const_pow] at h1
  have hq : (s' / r) ^ t.degree ≤ s' / r :=
    pow_le_of_le_one (by positivity) ((div_le_one hr).mpr hs') hd
  calc ‖coeff t (g : MvPowerSeries τ K)‖ * s' ^ t.degree
      = ‖coeff t (g : MvPowerSeries τ K)‖ * r ^ t.degree * (s' / r) ^ t.degree := by
        rw [div_pow]; field_simp
    _ ≤ ‖g‖ * (s' / r) := mul_le_mul h1 hq (by positivity) (norm_nonneg _)

/-- Finitely many convergent series have a common radius of convergence. -/
theorem exists_common_radius {ι τ : Type*} [Finite ι] (a : ι → convPS K τ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, IsRestricted (fun _ => r) (a i : MvPowerSeries τ K) := by
  choose ρ hρ ha using fun i => (a i).2
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min ρ
  exact ⟨ρ i₀, hρ i₀, fun i => isRestricted_of_le (ha i) (fun _ => (hρ i₀).le)
    (fun _ => hi₀ i)⟩

theorem eq_zero_or_single_of_degree_le_one {ι : Type*} [Fintype ι] (t : ι →₀ ℕ)
    (h : t.degree ≤ 1) : t = 0 ∨ ∃ m, t = Finsupp.single m 1 := by
  classical
  by_cases ht : t = 0
  · exact Or.inl ht
  right
  obtain ⟨m, hm⟩ : ∃ m, t m ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht (Finsupp.ext hc)
  have hle : ∀ i, t i ≤ t.degree := fun i => by
    rw [Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (f := fun i => t i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨m, Finsupp.ext fun i => ?_⟩
  by_cases him : i = m
  · subst him
    have := hle i
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm him)]
    by_contra hi
    have h2 : t i + t m ≤ t.degree := by
      rw [Finsupp.degree_eq_sum]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => t i)
        (Finset.subset_univ {i, m}) (fun _ _ _ => Nat.zero_le _)
      rwa [Finset.sum_pair him] at this
    omega

/-- Substituting series without constant term into a series without terms of degree `≤ 1` gives
a series without terms of degree `≤ 1`. -/
theorem coeff_subst_eq_zero_of_degree_le_one {σ τ : Type*} [Finite σ] {R : Type*} [CommRing R]
    (a : σ → MvPowerSeries τ R) (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R)
    (hf : ∀ t : σ →₀ ℕ, t.degree ≤ 1 → coeff t f = 0) (e : τ →₀ ℕ) (he : e.degree ≤ 1) :
    coeff e (subst a f) = 0 := by
  have h2 : ((2 : ℕ) : ℕ∞) ≤ f.order := nat_le_order fun d hd => hf d (by
    have : d.degree < 2 := by exact_mod_cast hd
    omega)
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (a i).order :=
    le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.mpr (ha i)
  have hs := le_order_subst (hasSubst_of_constantCoeff_zero ha) f
  apply coeff_of_lt_order
  calc (e.degree : ℕ∞) < ((2 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : e.degree < 2)
    _ = 1 * ((2 : ℕ) : ℕ∞) := (one_mul _).symm
    _ ≤ (⨅ i, (a i).order) * f.order := mul_le_mul' h1 h2
    _ ≤ _ := hs

set_option maxHeartbeats 1600000 in
/-- **Inverse function theorem, right inverse.** -/
theorem exists_right_inverse {n : ℕ} (φ : Fin n → convPS K (Fin n))
    (h0 : ∀ i, constantCoeff (φ i : MvPowerSeries (Fin n) K) = 0)
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (hlin : ∀ i j, coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin n) K) = A i j) :
    ∃ ψ : Fin n → convPS K (Fin n),
      (∀ i, constantCoeff (ψ i : MvPowerSeries (Fin n) K) = 0) ∧
      (∀ i j, coeff (Finsupp.single j 1) (ψ i : MvPowerSeries (Fin n) K) = A⁻¹ i j) ∧
      ∀ i, subst (fun j => (ψ j : MvPowerSeries (Fin n) K)) (φ i : MvPowerSeries (Fin n) K) =
        X i := by
  classical
  obtain ⟨R, hR, hφR⟩ := exists_common_radius φ
  have : Fact (0 < R) := ⟨hR⟩
  -- the part `h = φ - A X` of order `≥ 2`
  let hser : Fin n → MvPowerSeries (Fin n) K := fun i =>
    (φ i : MvPowerSeries (Fin n) K) - ∑ j, C (A i j) * X j
  have hmem : ∀ i, hser i ∈ IsRestricted.subring (R := K) (fun _ : Fin n => R) := fun i =>
    Subring.sub_mem _ (hφR i) (Subring.sum_mem _ fun j _ => Subring.mul_mem _
      (isRestricted_C _ _) (isRestricted_monomial _ (Finsupp.single j 1) 1))
  let h : Fin n → IsRestricted.subring (R := K) (fun _ : Fin n => R) := fun i => ⟨hser i, hmem i⟩
  have hh : ∀ i (t : Fin n →₀ ℕ), t.degree ≤ 1 → coeff t (hser i) = 0 := by
    intro i t ht
    simp only [hser, map_sub, map_sum, coeff_C_mul, coeff_X]
    rcases eq_zero_or_single_of_degree_le_one t ht with rfl | ⟨m, rfl⟩
    · simp [coeff_zero_eq_constantCoeff_apply, h0, eq_comm (a := (0 : Fin n →₀ ℕ))]
    · rw [hlin]
      simp [Finsupp.single_left_inj]
  -- constants
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ i, ‖h i‖ := ⟨_, rfl⟩
  have hhM : ∀ i, ‖h i‖ ≤ M := fun i => hMdef ▸
    Finset.single_le_sum (f := fun i => ‖h i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hM : 0 ≤ M := hMdef ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = 1 + ∑ i, ∑ j, ‖A⁻¹ i j‖ := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := by
    rw [hCbdef]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (A⁻¹ i j)]
  have hCb0 : 0 < Cb := by linarith
  have hCbB : ∀ i j, ‖A⁻¹ i j‖ ≤ Cb := by
    intro i j
    rw [hCbdef]
    have h1 : ‖A⁻¹ i j‖ ≤ ∑ j, ‖A⁻¹ i j‖ :=
      Finset.single_le_sum (f := fun j => ‖A⁻¹ i j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j, ‖A⁻¹ i j‖ ≤ ∑ i, ∑ j, ‖A⁻¹ i j‖ :=
      Finset.single_le_sum (f := fun i => ∑ j, ‖A⁻¹ i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = R ^ 2 / (2 * Cb * (M + R)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρR : ρ ≤ R := by
    rw [hρdef, div_le_iff₀ (by positivity)]
    have h1 : R * (2 * Cb * (M + R)) = 2 * Cb * R * M + 2 * Cb * R ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hCb0.le hR.le) hM,
      mul_le_mul_of_nonneg_right hCb1 (sq_nonneg R)]
  have hcontr : Cb * (M * ρ / R ^ 2) ≤ 1 / 2 := by
    rw [hρdef]
    have : Cb * (M * (R ^ 2 / (2 * Cb * (M + R))) / R ^ 2) = M / (2 * (M + R)) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = ρ / Cb := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; positivity
  have : Fact (0 < r) := ⟨hr⟩
  have hCbr : Cb * r = ρ := by rw [hrdef]; field_simp
  -- the contraction
  let Y : Fin n → IsRestricted.subring (R := K) (fun _ : Fin n => r) := fun j =>
    ⟨X j, isRestricted_monomial _ (Finsupp.single j 1) 1⟩
  have hYn : ∀ j, ‖Y j‖ = r := fun j => norm_X j
  let S : Set (Fin n → IsRestricted.subring (R := K) (fun _ : Fin n => r)) :=
    {ψ | ∀ i, ‖ψ i‖ ≤ ρ} ∩ {ψ | ∀ i, coeff 0 ((ψ i : IsRestricted.subring (R := K)
      (fun _ : Fin n => r)) : MvPowerSeries (Fin n) K) = 0}
  have hSc : IsClosed S := by
    refine IsClosed.inter ?_ ?_
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq
        ((continuous_coeff_isRestrictedSubring 0).comp (continuous_apply i)) continuous_const
  have hbd : ∀ ψ ∈ S, ∀ m, ‖ψ m‖ ≤ (fun _ : Fin n => R) m := fun ψ hψ m => (hψ.1 m).trans hρR
  have hsubS : ∀ ψ ∈ S, HasSubst fun m => ((ψ m : IsRestricted.subring (R := K)
      (fun _ : Fin n => r)) : MvPowerSeries (Fin n) K) := fun ψ hψ =>
    hasSubst_of_constantCoeff_zero fun m => by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hψ.2 m
  let F : S → (Fin n → IsRestricted.subring (R := K) (fun _ : Fin n => r)) := fun ψ i =>
    ∑ j, algebraMap K _ (A⁻¹ i j) *
      (Y j - restrictedAnalyticSubst (r := fun _ : Fin n => R) ψ.1 (hbd ψ ψ.2) (h j))
  have hFcoe : ∀ (ψ : S) i, ((F ψ i : IsRestricted.subring (R := K) (fun _ : Fin n => r)) :
      MvPowerSeries (Fin n) K) = ∑ j, C (A⁻¹ i j) * (X j - subst (fun m => ((ψ.1 m :
        IsRestricted.subring (R := K) (fun _ : Fin n => r)) : MvPowerSeries (Fin n) K))
          (hser j)) := by
    intro ψ i
    simp only [F, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring,
      coe_restrictedAnalyticSubst_eq_subst _ _ (hsubS ψ ψ.2)]
    rfl
  have hsn : ∀ (ψ : S) j, ‖restrictedAnalyticSubst (r := fun _ : Fin n => R) ψ.1 (hbd ψ ψ.2) (h j)‖ ≤
      M * ρ / R ^ 2 * ρ := by
    intro ψ j
    have hL := norm_restrictedAnalyticSubst_sub_le hρ hρR hρ.le (h j) (hh j) ψ.1 0
      ψ.2.1 (fun _ => by simp [hρ.le]) (fun i => by simpa using ψ.2.1 i)
    have h0' : ∀ i, ‖(0 : Fin n → IsRestricted.subring (R := K) (fun _ : Fin n => r)) i‖ ≤
        (fun _ : Fin n => R) i := fun i => by simp [hR.le]
    have hz : restrictedAnalyticSubst (r := fun _ : Fin n => R) 0 h0' (h j) = 0 := by
      rw [restrictedAnalyticSubst_zero_apply]
      have : constantCoeff ((h j : IsRestricted.subring (R := K) (fun _ : Fin n => R)) :
          MvPowerSeries (Fin n) K) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply]; exact hh j 0 (by simp)
      rw [this, map_zero]
    erw [hz, sub_zero] at hL
    refine hL.trans ?_
    gcongr
    exact hhM j
  have hFS : ∀ ψ : S, F ψ ∈ S := by
    intro ψ
    refine ⟨fun i => ?_, fun i => ?_⟩
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ.le fun j _ => ?_
      refine (norm_mul_le _ _).trans ?_
      rw [norm_algebraMap_isRestrictedSubring]
      have hv : ‖Y j - restrictedAnalyticSubst (r := fun _ : Fin n => R) ψ.1 (hbd ψ ψ.2) (h j)‖ ≤ r := by
        refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le (hYn j).le ?_)
        refine (hsn ψ j).trans ?_
        have : Cb * (M * ρ / R ^ 2 * ρ) ≤ Cb * r := by
          rw [hCbr]
          calc Cb * (M * ρ / R ^ 2 * ρ) = Cb * (M * ρ / R ^ 2) * ρ := by ring
            _ ≤ 1 / 2 * ρ := by gcongr
            _ ≤ ρ := by linarith
        exact le_of_mul_le_mul_left this hCb0
      calc ‖A⁻¹ i j‖ * _ ≤ Cb * r := mul_le_mul (hCbB i j) hv (norm_nonneg _) hCb0.le
        _ = ρ := hCbr
    · rw [hFcoe, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul, map_sub, coeff_X, coeff_subst_eq_zero_of_degree_le_one _
        (fun m => by rw [← coeff_zero_eq_constantCoeff_apply]; exact ψ.2.2 m) _ (hh j) 0
        (by simp)]
      simp [eq_comm (a := (0 : Fin n →₀ ℕ))]
  let F' : S → S := fun ψ => ⟨F ψ, hFS ψ⟩
  have hcw : ContractingWith (1 / 2 : NNReal) F' := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have hδ : 0 ≤ ‖x.1 - y.1‖ := norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have heq : F x i - F y i = ∑ j, algebraMap K _ (A⁻¹ i j) *
        (restrictedAnalyticSubst (r := fun _ : Fin n => R) y.1 (hbd y y.2) (h j) -
          restrictedAnalyticSubst (r := fun _ : Fin n => R) x.1 (hbd x x.2) (h j)) := by
      simp only [F, ← Finset.sum_sub_distrib, ← mul_sub]
      congr 1; ext j; congr 1; abel
    change ‖F x i - F y i‖ ≤ _
    rw [heq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    refine (norm_mul_le _ _).trans ?_
    rw [norm_algebraMap_isRestrictedSubring]
    have hL := norm_restrictedAnalyticSubst_sub_le hρ hρR hδ (h j) (hh j) y.1
      x.1 y.2.1 x.2.1 (fun m => by
        rw [norm_sub_rev]; exact (norm_le_pi_norm (x.1 - y.1) m))
    calc ‖A⁻¹ i j‖ * _ ≤ Cb * (M * ρ / R ^ 2 * ‖x.1 - y.1‖) := by
          refine mul_le_mul (hCbB i j) (hL.trans ?_) (norm_nonneg _) hCb0.le
          gcongr; exact hhM j
      _ = Cb * (M * ρ / R ^ 2) * ‖x.1 - y.1‖ := by ring
      _ ≤ 1 / 2 * ‖x.1 - y.1‖ := by gcongr
      _ = ((1 / 2 : NNReal) : ℝ) * ‖x.1 - y.1‖ := by norm_num
  have hne : Nonempty S := ⟨⟨0, fun i => by simp [hρ.le], fun i => by simp⟩⟩
  have hcs : CompleteSpace S := hSc.isComplete.completeSpace_coe
  set ψS := ContractingWith.fixedPoint F' hcw
  have hfix : F ψS = ψS.1 := congrArg Subtype.val (hcw.fixedPoint_isFixedPt (f := F'))
  set ψ : Fin n → IsRestricted.subring (R := K) (fun _ : Fin n => r) := ψS.1
  have hψi : ∀ i, ((ψ i : IsRestricted.subring (R := K) (fun _ : Fin n => r)) :
      MvPowerSeries (Fin n) K) = ∑ j, C (A⁻¹ i j) * (X j - subst (fun m => ((ψ m :
        IsRestricted.subring (R := K) (fun _ : Fin n => r)) : MvPowerSeries (Fin n) K))
          (hser j)) := fun i => by
    rw [← hFcoe ψS i, hfix]
  have hψ0 : ∀ i, constantCoeff ((ψ i : IsRestricted.subring (R := K) (fun _ : Fin n => r)) :
      MvPowerSeries (Fin n) K) = 0 := fun i => by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact ψS.2.2 i
  have hsψ := hasSubst_of_constantCoeff_zero hψ0
  refine ⟨fun j => ⟨(ψ j : MvPowerSeries (Fin n) K), r, hr, (ψ j).2⟩, hψ0, fun i m => ?_,
    fun i => ?_⟩
  · change coeff _ ((ψ i : IsRestricted.subring (R := K) (fun _ : Fin n => r)) :
      MvPowerSeries (Fin n) K) = _
    rw [hψi, map_sum]
    simp only [coeff_C_mul, map_sub, coeff_X,
      coeff_subst_eq_zero_of_degree_le_one _ hψ0 _ (hh _) (Finsupp.single m 1) (by simp)]
    simp [Finsupp.single_left_inj]
  · change subst (fun j => ((ψ j : IsRestricted.subring (R := K) (fun _ : Fin n => r)) :
      MvPowerSeries (Fin n) K)) _ = _
    have hφi : (φ i : MvPowerSeries (Fin n) K) = hser i + ∑ j, C (A i j) * X j := by
      simp only [hser, sub_add_cancel]
    rw [hφi, subst_add hsψ, ← coe_substAlgHom hsψ, map_sum]
    simp only [map_mul, substAlgHom_X]
    have hC : ∀ a : K, substAlgHom hsψ (C a) = C a := fun a => by
      rw [coe_substAlgHom, subst_C]
    simp only [hC, coe_substAlgHom]
    set v : Fin n → MvPowerSeries (Fin n) K := fun l => X l - subst (fun m => ((ψ m :
        IsRestricted.subring (R := K) (fun _ : Fin n => r)) : MvPowerSeries (Fin n) K))
          (hser l) with hv
    have hsum' : ∑ j, C (A i j) * ((ψ j : IsRestricted.subring (R := K)
        (fun _ : Fin n => r)) : MvPowerSeries (Fin n) K) =
        ∑ j, C (A i j) * ∑ l, C (A⁻¹ j l) * v l :=
      Finset.sum_congr rfl fun j _ => by rw [hψi j]
    have hsum : ∑ j, C (A i j) * ∑ l, C (A⁻¹ j l) * v l = ∑ l, C ((A * A⁻¹) i l) * v l := by
      simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc,
        ← map_mul]
      exact Finset.sum_comm
    rw [hsum', hsum, Matrix.mul_nonsing_inv A hA]
    simp only [Matrix.one_apply, apply_ite C, map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hv]
    abel_nf

/-- **Inverse function theorem**: `φ` has a two-sided convergent inverse. -/
theorem exists_inverse {n : ℕ} (φ : Fin n → convPS K (Fin n))
    (h0 : ∀ i, constantCoeff (φ i : MvPowerSeries (Fin n) K) = 0)
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (hlin : ∀ i j, coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin n) K) = A i j) :
    ∃ ψ : Fin n → convPS K (Fin n),
      (∀ i, constantCoeff (ψ i : MvPowerSeries (Fin n) K) = 0) ∧
      (∀ i, subst (fun j => (ψ j : MvPowerSeries (Fin n) K)) (φ i : MvPowerSeries (Fin n) K) =
        X i) ∧
      ∀ i, subst (fun j => (φ j : MvPowerSeries (Fin n) K)) (ψ i : MvPowerSeries (Fin n) K) =
        X i := by
  obtain ⟨ψ, hψ0, hψlin, hψ⟩ := exists_right_inverse φ h0 A hA hlin
  have hB : IsUnit A⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hA.ringInverse
  obtain ⟨χ, hχ0, -, hχ⟩ := exists_right_inverse ψ hψ0 A⁻¹ hB hψlin
  have hsψ : HasSubst (fun j => (ψ j : MvPowerSeries (Fin n) K)) :=
    hasSubst_of_constantCoeff_zero hψ0
  have hsχ : HasSubst (fun j => (χ j : MvPowerSeries (Fin n) K)) :=
    hasSubst_of_constantCoeff_zero hχ0
  -- `χ = φ`
  have hχφ : ∀ i, (χ i : MvPowerSeries (Fin n) K) = φ i := by
    intro i
    have h1 := congrArg (subst (R := K) (fun j => (χ j : MvPowerSeries (Fin n) K))) (hψ i)
    rw [subst_comp_subst_apply hsψ hsχ, subst_X hsχ] at h1
    simp only [hχ] at h1
    rw [← h1]
    exact subst_X_self (φ i : MvPowerSeries (Fin n) K)
  refine ⟨ψ, hψ0, hψ, fun i => ?_⟩
  have : (fun j => (φ j : MvPowerSeries (Fin n) K)) = fun j => (χ j : MvPowerSeries (Fin n) K) :=
    funext fun j => (hχφ j).symm
  rw [this, hχ]

/-- Formal substitution of convergent series without constant term preserves convergence. -/
theorem subst_mem_convPS {k : ℕ} {τ : Type*} (f : convPS K (Fin k)) (a : Fin k → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) :
    subst (fun i => (a i : MvPowerSeries τ K)) (f : MvPowerSeries (Fin k) K) ∈ convPS K τ := by
  obtain ⟨R, hR, hfR⟩ := f.2
  obtain ⟨r, hr, har⟩ := exists_common_radius a
  have : Fact (0 < r) := ⟨hr⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = ∑ i, ‖(⟨a i, har i⟩ : IsRestricted.subring (R := K) (fun _ : τ => r))‖ := ⟨_, rfl⟩
  have hM : 0 ≤ M := hMdef ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨s', hs'def⟩ : ∃ s' : ℝ, s' = r * R / (M + R) := ⟨_, rfl⟩
  have hs' : 0 < s' := by rw [hs'def]; positivity
  have hs'r : s' ≤ r := by
    rw [hs'def, div_le_iff₀ (by positivity)]; nlinarith
  have : Fact (0 < s') := ⟨hs'⟩
  let g : Fin k → IsRestricted.subring (R := K) (fun _ : τ => s') := fun i =>
    ⟨a i, isRestricted_of_le (har i) (fun _ => hs'.le) (fun _ => hs'r)⟩
  have hg : ∀ i, ‖g i‖ ≤ (fun _ : Fin k => R) i := by
    intro i
    have h1 := norm_shrink_le (K := K) (τ := τ) (r := r) (s' := s') hs'r ⟨a i, har i⟩ (ha i)
    have h2 : ‖g i‖ ≤ ‖(⟨a i, har i⟩ : IsRestricted.subring (R := K) (fun _ : τ => r))‖ *
        (s' / r) := h1
    refine h2.trans ?_
    have hle : ‖(⟨a i, har i⟩ : IsRestricted.subring (R := K) (fun _ : τ => r))‖ ≤ M :=
      Finset.single_le_sum (f := fun i =>
        ‖(⟨a i, har i⟩ : IsRestricted.subring (R := K) (fun _ : τ => r))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i) |>.trans_eq hMdef.symm
    calc _ ≤ M * (s' / r) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M * R / (M + R) := by rw [hs'def]; field_simp
      _ ≤ R := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsub : HasSubst fun i => ((g i : IsRestricted.subring (R := K) (fun _ : τ => s')) :
      MvPowerSeries τ K) := hasSubst_of_constantCoeff_zero ha
  have h := coe_restrictedAnalyticSubst_eq_subst g hg hsub ⟨f, hfR⟩
  refine ⟨s', hs', ?_⟩
  have h' : subst (fun i => (a i : MvPowerSeries τ K)) (f : MvPowerSeries (Fin k) K) =
      ((restrictedAnalyticSubst g hg ⟨f, hfR⟩ : IsRestricted.subring (R := K) (fun _ : τ => s')) :
        MvPowerSeries τ K) := h.symm
  rw [h']
  exact (restrictedAnalyticSubst g hg ⟨f, hfR⟩).2

/-- Substitution `f ↦ f(a)` as a ring homomorphism of convergent series rings. -/
def substConv {k : ℕ} {τ : Type*} (a : Fin k → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) : convPS K (Fin k) →+* convPS K τ :=
  ((substAlgHom (R := K) (hasSubst_of_constantCoeff_zero ha)).toRingHom.comp
      (convPS K (Fin k)).subtype).codRestrict (convPS K τ)
    (fun f => by
      simpa [coe_substAlgHom] using subst_mem_convPS f a ha)

theorem coe_substConv {k : ℕ} {τ : Type*} (a : Fin k → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) (f : convPS K (Fin k)) :
    (substConv a ha f : MvPowerSeries τ K) =
      subst (fun i => (a i : MvPowerSeries τ K)) (f : MvPowerSeries (Fin k) K) := by
  simp [substConv, coe_substAlgHom]

theorem substConv_X {k : ℕ} {τ : Type*} (a : Fin k → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) (i : Fin k) :
    substConv a ha ⟨X i, X_mem_convPS i⟩ = a i := by
  apply Subtype.ext
  rw [coe_substConv]
  exact subst_X (hasSubst_of_constantCoeff_zero ha) i

/-- The ring automorphism `f ↦ f(φ)` of `K{x}` for an invertible `φ`. -/
theorem exists_substConv_equiv {n : ℕ} (φ : Fin n → convPS K (Fin n))
    (h0 : ∀ i, constantCoeff (φ i : MvPowerSeries (Fin n) K) = 0)
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A.det)
    (hlin : ∀ i j, coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin n) K) = A i j) :
    ∃ Φ : convPS K (Fin n) ≃+* convPS K (Fin n), ∀ i, Φ ⟨X i, X_mem_convPS i⟩ = φ i := by
  obtain ⟨ψ, hψ0, hψφ, hφψ⟩ := exists_inverse φ h0 A hA hlin
  have hsφ := hasSubst_of_constantCoeff_zero h0
  have hsψ := hasSubst_of_constantCoeff_zero hψ0
  refine ⟨RingEquiv.ofRingHom (substConv φ h0) (substConv ψ hψ0) ?_ ?_, substConv_X φ h0⟩
  · ext f : 1
    apply Subtype.ext
    simp only [RingHom.comp_apply, RingHom.id_apply, coe_substConv]
    rw [subst_comp_subst_apply hsψ hsφ]
    simp only [hφψ]
    exact subst_X_self _
  · ext f : 1
    apply Subtype.ext
    simp only [RingHom.comp_apply, RingHom.id_apply, coe_substConv]
    rw [subst_comp_subst_apply hsφ hsψ]
    simp only [hψφ]
    exact subst_X_self _

end Analytic

/-! ## 3. Quotient by coordinate functions -/

section Quotient

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

/-- `K{x_1, …, x_{k+s'}}/(x_1, …, x_k) ≅ K{y_1, …, y_{s'}}`. -/
theorem nonempty_quotient_span_X_equiv (k s' : ℕ) :
    Nonempty (convPS K (Fin (k + s')) ⧸
        Ideal.span (Set.range fun i : Fin k =>
          (⟨X (Fin.castAdd s' i), X_mem_convPS _⟩ : convPS K (Fin (k + s')))) ≃+*
      convPS K (Fin s')) := by
  classical
  let ι : Fin s' ↪ Fin (k + s') := Fin.natAddEmb k
  let c : Fin k → Fin (k + s') := Fin.castAdd s'
  let π : convPS K (Fin (k + s')) →+* convPS K (Fin s') := killConv ι
  have hsurj : Function.Surjective π := fun f =>
    ⟨renameConv ι f, Subtype.ext (killCompl_rename_app (e := ι) (f : MvPowerSeries (Fin s') K))⟩
  have hc : ∀ i, c i ∉ Set.range ι := by
    rintro i ⟨j, hj⟩
    have h1 : ((ι j : Fin (k + s')) : ℕ) = k + j := rfl
    have h2 : ((c i : Fin (k + s')) : ℕ) = i := rfl
    have h3 := congrArg Fin.val hj
    have := i.isLt
    omega
  have hker : RingHom.ker π = Ideal.span (Set.range fun i : Fin k =>
      (⟨X (c i), X_mem_convPS _⟩ : convPS K (Fin (k + s')))) := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have hf' : ∀ e : Fin s' →₀ ℕ,
          coeff (Finsupp.embDomain ι e) (f : MvPowerSeries (Fin (k + s')) K) = 0 := by
        intro e
        rw [← coeff_killCompl]
        exact congrArg (fun g : convPS K (Fin s') => coeff e (g : MvPowerSeries (Fin s') K)) hf
      obtain ⟨r, hr, hfr⟩ := f.2
      let hco : Fin k → MvPowerSeries (Fin (k + s')) K := fun i e =>
        if ∀ i' : Fin k, i' < i → e (c i') = 0 then
          coeff (e + Finsupp.single (c i) 1) (f : MvPowerSeries (Fin (k + s')) K) else 0
      have hcoeff : ∀ i e, coeff e (hco i) = if ∀ i' : Fin k, i' < i → e (c i') = 0 then
          coeff (e + Finsupp.single (c i) 1) (f : MvPowerSeries (Fin (k + s')) K) else 0 :=
        fun _ _ => rfl
      have hmem : ∀ i, hco i ∈ convPS K (Fin (k + s')) := by
        intro i
        refine ⟨r, hr, ?_⟩
        have hinj : Function.Injective fun e : Fin (k + s') →₀ ℕ => e + Finsupp.single (c i) 1 :=
          add_left_injective _
        have h2 := (hfr.comp hinj.tendsto_cofinite).const_mul r⁻¹
        rw [mul_zero] at h2
        refine squeeze_zero (fun e => mul_nonneg (norm_nonneg _)
          (by rw [finsupp_prod_const_pow]; positivity)) (fun e => ?_) h2
        simp only [Function.comp_apply, finsupp_prod_const_pow, hcoeff]
        rw [map_add, Finsupp.degree_single, pow_add, pow_one]
        split_ifs
        · rw [show r⁻¹ * (‖coeff (e + Finsupp.single (c i) 1)
              (f : MvPowerSeries (Fin (k + s')) K)‖ * (r ^ e.degree * r)) =
              ‖coeff (e + Finsupp.single (c i) 1) (f : MvPowerSeries (Fin (k + s')) K)‖ *
                r ^ e.degree by field_simp]
        · simp only [norm_zero, zero_mul]; positivity
      have hdecomp : (f : MvPowerSeries (Fin (k + s')) K) = ∑ i, X (c i) * hco i := by
        ext e
        rw [map_sum]
        simp only [X_def, coeff_monomial_mul, one_mul]
        by_cases hex : ∃ i, e (c i) ≠ 0
        · let T := Finset.univ.filter fun i => e (c i) ≠ 0
          have hT : T.Nonempty := by
            obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [T, hi]⟩
          set i₀ := T.min' hT
          have hi₀ : e (c i₀) ≠ 0 := by
            have := T.min'_mem hT; simpa [T] using this
          have hmin : ∀ i, e (c i) ≠ 0 → i₀ ≤ i := fun i hi => T.min'_le i (by simp [T, hi])
          rw [Finset.sum_eq_single i₀]
          · have hle : Finsupp.single (c i₀) 1 ≤ e := by
              rw [Finsupp.single_le_iff]; omega
            rw [if_pos hle, hcoeff, if_pos, tsub_add_cancel_of_le hle]
            intro i' hi'
            rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg]
            · by_contra h
              exact absurd (hmin i' (by omega)) (not_le.mpr hi')
            · intro h; exact absurd (Fin.castAdd_injective _ _ h) (ne_of_gt hi')
          · intro i _ hne
            split_ifs with hle
            · rw [hcoeff, if_neg]
              push Not
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exfalso
                have : e (c i) ≠ 0 := by
                  rw [Finsupp.single_le_iff] at hle; omega
                exact absurd (hmin i this) (not_le.mpr hlt)
              · refine ⟨i₀, hgt, ?_⟩
                rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg]
                · simpa using hi₀
                · intro h; exact absurd (Fin.castAdd_injective _ _ h) (ne_of_gt hgt)
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        · push Not at hex
          rw [Finset.sum_eq_zero]
          · -- `e` is supported on the last `s'` coordinates
            obtain ⟨e', rfl⟩ : ∃ e' : Fin s' →₀ ℕ, Finsupp.embDomain ι e' = e := by
              refine ⟨Finsupp.comapDomain ι e ι.injective.injOn, ?_⟩
              ext m
              refine Fin.addCases (fun i => ?_) (fun j => ?_) m
              · rw [Finsupp.embDomain_of_notMem_range _ _ _ (hc i)]
                exact (hex i).symm
              · have : Fin.natAdd k j = ι j := rfl
                rw [this, Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
            exact hf' e'
          · intro i _
            rw [if_neg]
            rw [Finsupp.single_le_iff]
            simp [hex i]
      have hf_eq : f = ∑ i, (⟨X (c i), X_mem_convPS _⟩ : convPS K (Fin (k + s'))) *
          ⟨hco i, hmem i⟩ := by
        apply Subtype.ext
        rw [hdecomp, AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [hf_eq]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      apply Subtype.ext
      exact killCompl_X_eq_zero (hc i)
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

end Quotient

/-! ## 4. Assembly -/

section Assembly

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Completion of independent linear parts to an invertible matrix. -/
theorem exists_matrix_completion (k s' : ℕ) (V : Fin k → Fin (k + s') → K)
    (hV : LinearIndependent K V) :
    ∃ W : Fin s' → Fin (k + s') → K,
      IsUnit (Matrix.of (Fin.append V W : Fin (k + s') → Fin (k + s') → K)).det := by
  classical
  have key : ∀ m, m ≤ s' → ∃ W : Fin m → Fin (k + s') → K,
      LinearIndependent K (Fin.append V W) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      rw [Fin.append_elim0]
      exact hV.comp _ (Fin.cast_injective _)
    | succ m ih =>
      intro hm
      obtain ⟨W, hW⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hW
        (by rw [Module.finrank_fin_fun]; omega)
      exact ⟨Fin.snoc W x, by rw [Fin.append_snoc]; exact hx⟩
  obtain ⟨W, hW⟩ := key s' le_rfl
  refine ⟨W, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit]
  exact hW

/-- **Analytic implicit function theorem**, `Fin` form. -/
theorem nonempty_quotient_span_equiv_fin (k s' : ℕ) (g : Fin k → convPS K (Fin (k + s')))
    (h0 : ∀ i, constantCoeff (g i : MvPowerSeries (Fin (k + s')) K) = 0)
    (hlin : LinearIndependent K (fun i => fun j : Fin (k + s') =>
      coeff (Finsupp.single j 1) (g i : MvPowerSeries (Fin (k + s')) K))) :
    Nonempty (convPS K (Fin (k + s')) ⧸ Ideal.span (Set.range g) ≃+* convPS K (Fin s')) := by
  classical
  set V : Fin k → Fin (k + s') → K := fun i j =>
    coeff (Finsupp.single j 1) (g i : MvPowerSeries (Fin (k + s')) K)
  obtain ⟨W, hW⟩ := exists_matrix_completion k s' V hlin
  have hCmem : ∀ a : K, (C a : MvPowerSeries (Fin (k + s')) K) ∈ convPS K (Fin (k + s')) :=
    fun a => by simpa using coe_mem_convPS (K := K) (MvPolynomial.C (σ := Fin (k + s')) a)
  let ℓ : Fin s' → convPS K (Fin (k + s')) := fun j =>
    ⟨∑ m, C (W j m) * X m, Subring.sum_mem _ fun m _ => Subring.mul_mem _ (hCmem _)
      (X_mem_convPS m)⟩
  let φ : Fin (k + s') → convPS K (Fin (k + s')) := Fin.append g ℓ
  have hφ0 : ∀ i, constantCoeff (φ i : MvPowerSeries (Fin (k + s')) K) = 0 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [φ, Fin.append_left]; exact h0 i
    · simp only [φ, Fin.append_right, ℓ, map_sum, map_mul, constantCoeff_C, constantCoeff_X,
        mul_zero, Finset.sum_const_zero]
  have hφlin : ∀ i j, coeff (Finsupp.single j 1) (φ i : MvPowerSeries (Fin (k + s')) K) =
      Matrix.of (Fin.append V W) i j := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [φ, Fin.append_left, Matrix.of_apply, V]
    · simp only [φ, Fin.append_right, ℓ, Matrix.of_apply, map_sum, coeff_C_mul, coeff_X]
      simp [Finsupp.single_left_inj]
  obtain ⟨Φ, hΦ⟩ := exists_substConv_equiv φ hφ0 _ hW hφlin
  have hmap : Ideal.span (Set.range g) = (Ideal.span (Set.range fun i : Fin k =>
      (⟨X (Fin.castAdd s' i), X_mem_convPS _⟩ : convPS K (Fin (k + s'))))).map
        (Φ : convPS K (Fin (k + s')) →+* convPS K (Fin (k + s'))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply, RingEquiv.coe_toRingHom]
    refine exists_congr fun i => ?_
    rw [hΦ, show φ (Fin.castAdd s' i) = g i from Fin.append_left _ _ _]
  obtain ⟨e⟩ := nonempty_quotient_span_X_equiv (K := K) k s'
  exact ⟨(Ideal.quotientEquiv _ _ Φ hmap).symm.trans e⟩

/-- **Analytic implicit function theorem.** -/
theorem nonempty_quotient_span_equiv {σ : Type} [Fintype σ] (k s' : ℕ)
    (hks : k + s' = Fintype.card σ) (g : Fin k → convPS K σ)
    (h0 : ∀ i, constantCoeff (g i : MvPowerSeries σ K) = 0)
    (hlin : LinearIndependent K (fun i => fun j : σ =>
      coeff (Finsupp.single j 1) (g i : MvPowerSeries σ K))) :
    Nonempty (convPS K σ ⧸ Ideal.span (Set.range g) ≃+* convPS K (Fin s')) := by
  classical
  let e : σ ≃ Fin (k + s') := (Fintype.equivFin σ).trans (finCongr hks.symm)
  let g' : Fin k → convPS K (Fin (k + s')) := fun i => convRename e (g i)
  have hcoe : ∀ i, (g' i : MvPowerSeries (Fin (k + s')) K) =
      rename e.toEmbedding (g i : MvPowerSeries σ K) := fun i => rfl
  have h0' : ∀ i, constantCoeff (g' i : MvPowerSeries (Fin (k + s')) K) = 0 := fun i => by
    rw [hcoe, constantCoeff_rename]; exact h0 i
  have hlin' : LinearIndependent K (fun i => fun j : Fin (k + s') =>
      coeff (Finsupp.single j 1) (g' i : MvPowerSeries (Fin (k + s')) K)) := by
    have hfun : (fun i => fun j : Fin (k + s') =>
        coeff (Finsupp.single j 1) (g' i : MvPowerSeries (Fin (k + s')) K)) =
        fun i => (LinearEquiv.funCongrLeft K K e.symm) (fun j : σ =>
          coeff (Finsupp.single j 1) (g i : MvPowerSeries σ K)) := by
      funext i j
      rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, hcoe]
      have : Finsupp.single j 1 = Finsupp.embDomain e.toEmbedding (Finsupp.single (e.symm j) 1) := by
        rw [Finsupp.embDomain_single]; simp
      rw [this, coeff_embDomain_rename]
    rw [hfun]
    exact hlin.map' _ (LinearEquiv.ker _)
  obtain ⟨E⟩ := nonempty_quotient_span_equiv_fin k s' g' h0' hlin'
  have hmap : Ideal.span (Set.range g') = (Ideal.span (Set.range g)).map
      ((convRename e : convPS K σ ≃+* convPS K (Fin (k + s'))) :
        convPS K σ →+* convPS K (Fin (k + s'))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  exact ⟨(Ideal.quotientEquiv _ _ (convRename e) hmap).trans E⟩

end Assembly

end

end ZilberPinkLowDim.Rigid
