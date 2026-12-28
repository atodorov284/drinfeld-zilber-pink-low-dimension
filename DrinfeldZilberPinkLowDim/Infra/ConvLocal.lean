module

public import DrinfeldZilberPinkLowDim.Infra.RigidGerm
public import DrinfeldZilberPinkLowDim.Infra.ConvNoether
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Quotient
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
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
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.Order.OrderClosed
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Local dimension theory of the analytic local rings `convPS K σ`

`convPS K σ = K{X_σ}` is the ring of convergent power series (the analytic local ring of `K^σ` at a
point, in centred coordinates). This file collects the local algebra used by `lem:branch`:

* `convPS_isUnit_of_constantCoeff_ne_zero` (proved): a convergent series with nonzero constant
  term is a unit (Tau Ceti's unit criterion for Tate algebras on a small polydisc).
* `convPS_isLocalRing` (proved): `convPS K σ` is local, with maximal ideal the series without
  constant term.
* `convPS_mem_span_X` (proved): a convergent series without constant term lies in the ideal
  `(X_i)_{i ∈ σ}`.
* `convPS_isNoetherianRing` (proved): `K{X_1, …, X_m}` is Noetherian, by Weierstrass division for
  convergent germs and induction on the number of variables (`Infra/ConvNoether.lean`,
  `convPS_isNoetherianRing_of_finite`; the argument of BGR §5.2.6 for Tate algebras).
* `exists_prime_slice` (proved from Noetherianity): Krull's slicing inequality for germs, an
  irreducible germ of dimension `b` cut by `k` series through the origin has a component of
  dimension `≥ b - k`.
* `germDim_le_germDim_comap_inr` (proved from Noetherianity): the fibre inequality for the
  projection `K^{σ ⊕ τ} → K^τ`, a germ on which the `σ`-coordinates are nilpotent modulo the
  `τ`-coordinates (a germ quasi-finite over its projection) has dimension at most that of its
  projection.
-/

universe u

namespace ZilberPinkLowDim.Rigid

open _root_.MvPowerSeries

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-! ## Units and locality -/

section Local

variable {σ : Type*}

/-- The variable `X_i` as a convergent series. -/
def convX (i : σ) : convPS K σ :=
  ⟨((MvPolynomial.X i : MvPolynomial σ K) : MvPowerSeries σ K), coe_mem_convPS _⟩

theorem coe_convX (i : σ) : ((convX (K := K) i : convPS K σ) : MvPowerSeries σ K) = X i := by
  simp [convX]

/-- Shrinking the radius by a factor `δ ≤ 1` multiplies the weight of a non-constant monomial by
at most `δ`. -/
theorem prod_const_mul_pow_le {r δ : ℝ} (hr : 0 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : σ →₀ ℕ) (ht : t ≠ 0) :
    t.prod (fun _ n => (r * δ) ^ n) ≤ t.prod (fun _ n => r ^ n) * δ := by
  classical
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => pow_nonneg hr _)
  rw [Finset.prod_pow_eq_pow_sum]
  have hpos : 1 ≤ ∑ i ∈ t.support, t i := by
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (Finsupp.ext h)
    have := Finset.single_le_sum (f := fun i => t i) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)
    omega
  calc δ ^ (∑ i ∈ t.support, t i) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0 hδ1 hpos
    _ = δ := pow_one δ

/-- **Units of `K{X}`.** A convergent series with nonzero constant term is a unit. -/
theorem convPS_isUnit_of_constantCoeff_ne_zero [CompleteSpace K] (f : convPS K σ)
    (hf : constantCoeff (f : MvPowerSeries σ K) ≠ 0) : IsUnit f := by
  classical
  obtain ⟨r, hr, hres⟩ := f.2
  obtain ⟨B, hB⟩ := hres.bddAbove_range_of_cofinite
  set a := ‖constantCoeff (f : MvPowerSeries σ K)‖ with ha
  have ha0 : 0 < a := norm_pos_iff.mpr hf
  set B' := max B 1 with hB'
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ := min (a / (2 * B')) 1 with hδ
  have hδ0 : 0 < δ := lt_min (div_pos ha0 (by positivity)) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set r' := r * δ with hr'
  have hr'0 : 0 < r' := mul_pos hr hδ0
  haveI hfact : ∀ i : σ, Fact (0 < (fun _ : σ => r') i) := fun _ => ⟨hr'0⟩
  have hres' : IsRestricted (fun _ : σ => r') (f : MvPowerSeries σ K) :=
    TauCeti.MvPowerSeries.isRestricted_of_le hres (fun _ => hr'0.le)
      (fun _ => by
        show r * δ ≤ r
        exact mul_le_of_le_one_right hr.le hδ1)
  let g : IsRestricted.subring (R := K) (fun _ : σ => r') := ⟨f, hres'⟩
  have hg : IsUnit g := by
    rw [@MvPowerSeries.isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt σ K _ _ _
      (fun _ : σ => r') hfact g]
    refine ⟨hf, fun t ht => ?_⟩
    show ‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (fun _ n => (r * δ) ^ n) < a
    have h1 : ‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (fun _ n => r ^ n) ≤ B' :=
      (hB ⟨t, rfl⟩).trans (le_max_left _ _)
    calc ‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (fun _ n => (r * δ) ^ n)
        ≤ ‖coeff t (f : MvPowerSeries σ K)‖ * (t.prod (fun _ n => r ^ n) * δ) :=
          mul_le_mul_of_nonneg_left (prod_const_mul_pow_le hr.le hδ0.le hδ1 t ht)
            (norm_nonneg _)
      _ = (‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (fun _ n => r ^ n)) * δ := by ring
      _ ≤ B' * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
      _ ≤ B' * (a / (2 * B')) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB'0.le
      _ = a / 2 := by field_simp
      _ < a := half_lt_self ha0
  let φ : IsRestricted.subring (R := K) (fun _ : σ => r') →+* convPS K σ :=
    (IsRestricted.subring (R := K) (fun _ : σ => r')).subtype.codRestrict (convPS K σ)
      (fun h => ⟨r', hr'0, h.2⟩)
  have := hg.map φ
  exact this

/-- `K{X}` is a local ring. -/
theorem convPS_isLocalRing [CompleteSpace K] : IsLocalRing (convPS K σ) := by
  haveI : Nontrivial (convPS K σ) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : convPS K σ => constantCoeff (f : MvPowerSeries σ K)) h
    simp at this⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  by_cases hf : constantCoeff (f : MvPowerSeries σ K) = 0
  · right
    refine convPS_isUnit_of_constantCoeff_ne_zero _ ?_
    simp [hf]
  · exact Or.inl (convPS_isUnit_of_constantCoeff_ne_zero _ hf)

/-- Non-units of `K{X}` have no constant term. -/
theorem constantCoeff_eq_zero_of_not_isUnit [CompleteSpace K] {f : convPS K σ} (hf : ¬ IsUnit f) :
    constantCoeff (f : MvPowerSeries σ K) = 0 := by
  by_contra h
  exact hf (convPS_isUnit_of_constantCoeff_ne_zero f h)

/-- Units of `K{X}` have a nonzero constant term. -/
theorem constantCoeff_ne_zero_of_isUnit {f : convPS K σ} (hf : IsUnit f) :
    constantCoeff (f : MvPowerSeries σ K) ≠ 0 := by
  obtain ⟨g, hg⟩ := hf.exists_right_inv
  intro h
  have := congrArg (fun f : convPS K σ => constantCoeff (f : MvPowerSeries σ K)) hg
  simp [h] at this

end Local

/-! ## The maximal ideal is generated by the variables -/

section SplitCoeff

variable {σ : Type*} [Fintype σ] [LinearOrder σ]

/-- The part of `f` assigned to the variable `X i` (coefficients `f_{μ + e_i}` for the `μ` with
`μ_j = 0` for `j < i`), so that `f = f_0 + ∑ X_i · splitCoeffO f i`. -/
def splitCoeffO (f : MvPowerSeries σ K) (i : σ) : MvPowerSeries σ K :=
  fun μ => if ∀ j < i, μ j = 0 then coeff (μ + Finsupp.single i 1) f else 0

theorem coeff_splitCoeffO (f : MvPowerSeries σ K) (i : σ) (μ : σ →₀ ℕ) :
    coeff μ (splitCoeffO f i) =
      if ∀ j < i, μ j = 0 then coeff (μ + Finsupp.single i 1) f else 0 := rfl

theorem eq_sum_X_mul_splitCoeffO (f : MvPowerSeries σ K) (hf : constantCoeff f = 0) :
    f = ∑ i, X i * splitCoeffO f i := by
  classical
  ext ν
  rw [map_sum]
  simp_rw [X, coeff_monomial_mul, one_mul, coeff_splitCoeffO]
  by_cases hν : ν = 0
  · subst hν
    rw [← coeff_zero_eq_constantCoeff_apply] at hf
    rw [hf]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [if_neg]
    intro h
    have := h i
    simp at this
  · have hex : ∃ i, ν i ≠ 0 := by
      by_contra h
      push Not at h
      exact hν (Finsupp.ext h)
    let i₀ := Finset.min' (Finset.univ.filter fun i => ν i ≠ 0)
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
    have hi₀ : ν i₀ ≠ 0 := by
      have := Finset.min'_mem (Finset.univ.filter fun i => ν i ≠ 0)
        (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
      simpa using this
    have hlt : ∀ j < i₀, ν j = 0 := by
      intro j hj
      by_contra h
      exact absurd (Finset.min'_le _ j (by simp [h])) (not_le.mpr hj)
    have hsub : ∀ i, Finsupp.single i 1 ≤ ν → ∀ j < i,
        (ν - Finsupp.single i 1 : σ →₀ ℕ) j = ν j := by
      intro i _ j hj
      simp [Finsupp.tsub_apply, Finsupp.single_apply, (ne_of_lt hj).symm]
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ ν := by
        intro j
        by_cases h : j = i₀
        · subst h; simp; omega
        · simp [Finsupp.single_apply, Ne.symm h]
      rw [if_pos hle, if_pos (fun j hj => (hsub i₀ hle j hj).trans (hlt j hj)),
        tsub_add_cancel_of_le hle]
    · intro i _ hi
      by_cases hle : Finsupp.single i 1 ≤ ν
      · rw [if_pos hle, if_neg]
        intro h
        have hνi : ν i ≠ 0 := by
          have := hle i
          simp at this
          omega
        rcases lt_or_gt_of_ne hi with h' | h'
        · exact hνi (hlt i h')
        · exact hi₀ ((hsub i hle i₀ h').symm.trans (h i₀ h'))
      · rw [if_neg hle]
    · simp

theorem isRestricted_splitCoeffO {r : ℝ} (hr : 0 < r) {f : MvPowerSeries σ K}
    (hf : IsRestricted (fun _ : σ => r) f) (i : σ) :
    IsRestricted (fun _ : σ => r) (splitCoeffO f i) := by
  have hcomp := (hf.comp (add_left_injective (Finsupp.single i 1)).tendsto_cofinite).div_const r
  rw [zero_div] at hcomp
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun j _ => pow_nonneg hr.le _)) (fun μ => ?_) hcomp
  have hprod : (μ + Finsupp.single i 1).prod (fun _ n => r ^ n) = μ.prod (fun _ n => r ^ n) * r := by
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun _ n => r ^ n) (pow_zero _), pow_one]
  simp only [Function.comp_apply, coeff_splitCoeffO]
  rw [hprod, ← mul_assoc, mul_div_cancel_right₀ _ hr.ne']
  split_ifs
  · exact le_rfl
  · simp only [map_zero, norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun j _ => pow_nonneg hr.le _)

end SplitCoeff

/-- **The maximal ideal of `K{X}` is generated by the variables.** -/
theorem convPS_mem_span_X {σ : Type*} [Finite σ] (f : convPS K σ)
    (hf : constantCoeff (f : MvPowerSeries σ K) = 0) :
    f ∈ Ideal.span (Set.range (convX (K := K) (σ := σ))) := by
  classical
  haveI := Fintype.ofFinite σ
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨r, hr, hres⟩ := f.2
  let h : σ → convPS K σ := fun i =>
    ⟨splitCoeffO (f : MvPowerSeries σ K) i, ⟨r, hr, isRestricted_splitCoeffO hr hres i⟩⟩
  have hdec : f = ∑ i, convX i * h i := by
    apply Subtype.ext
    rw [eq_sum_X_mul_splitCoeffO _ hf]
    simp [convX, h]
  rw [hdec]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-! ## Noetherianity -/

/-- **`K{X_1, …, X_m}` is Noetherian.** By Weierstrass division for convergent germs, by induction
on the number of variables (`convPS_isNoetherianRing_of_finite`, `Infra/ConvNoether.lean`; the
argument of BGR §5.2.6 for Tate algebras, and of Tau Ceti
`TauCeti.Dagger.washnitzerAlgebra.isNoetherianRing` for overconvergent series). -/
theorem convPS_isNoetherianRing [CompleteSpace K] (σ : Type*) [Finite σ] :
    IsNoetherianRing (convPS K σ) :=
  convPS_isNoetherianRing_of_finite

/-! ## Slicing and the fibre inequality -/

section Dimension

variable [CompleteSpace K]

/-- A prime of `K{X}` lies in the maximal ideal: its elements have no constant term. -/
theorem constantCoeff_eq_zero_of_mem_prime {σ : Type*} {𝔭 : Ideal (convPS K σ)} [𝔭.IsPrime]
    {f : convPS K σ} (hf : f ∈ 𝔭) : constantCoeff (f : MvPowerSeries σ K) = 0 :=
  constantCoeff_eq_zero_of_not_isUnit fun hu => (inferInstance : 𝔭.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hf hu)

/-- In a quotient `K{X}/𝔭` by a prime, the class of `x` is a unit iff `x` has a constant term. -/
theorem isUnit_mk_iff {σ : Type*} (𝔭 : Ideal (convPS K σ)) [𝔭.IsPrime] (x : convPS K σ) :
    IsUnit (Ideal.Quotient.mk 𝔭 x) ↔ constantCoeff (x : MvPowerSeries σ K) ≠ 0 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq] at hv
    have h0 := constantCoeff_eq_zero_of_mem_prime hv
    intro hx
    simp [hx] at h0
  · intro hx
    exact (convPS_isUnit_of_constantCoeff_ne_zero x hx).map _

/-- A chain of primes starting at `Q` gives a lower bound for `dim R/Q`. -/
theorem length_le_ringKrullDim_quotient_head {R : Type*} [CommRing R]
    (L : LTSeries (PrimeSpectrum R)) :
    (L.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ L.head.asIdeal) := by
  rw [ringKrullDim_quotient]
  let L' : LTSeries (PrimeSpectrum.zeroLocus (R := R) L.head.asIdeal) :=
    ⟨L.length, fun i => ⟨L i, (L.monotone (Fin.zero_le i) : L.head ≤ L i)⟩, fun i => L.step i⟩
  exact Order.LTSeries.length_le_krullDim L'

/-- **Slicing.** An irreducible germ `Γ'` of dimension `b`, cut by `k` series through the origin,
has an irreducible component of dimension at least `b - k`. -/
theorem exists_prime_slice {σ : Type*} [Finite σ] (Γ' : Ideal (convPS K σ)) [Γ'.IsPrime] (b : ℕ)
    (hb : germDim Γ' = b) (k : ℕ) (g : Fin k → convPS K σ)
    (hg : ∀ i, constantCoeff (g i : MvPowerSeries σ K) = 0) :
    ∃ 𝔮 : Ideal (convPS K σ), 𝔮.IsPrime ∧ Γ' ≤ 𝔮 ∧ (∀ i, g i ∈ 𝔮) ∧
      (((b - k : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ germDim 𝔮 := by
  classical
  haveI := convPS_isNoetherianRing (K := K) σ
  haveI := convPS_isLocalRing (K := K) (σ := σ)
  set R := convPS K σ ⧸ Γ' with hRdef
  haveI : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr (inferInstance : Γ'.IsPrime).ne_top
  haveI : IsLocalRing R := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let s : Finset R := Finset.univ.image (fun i => Ideal.Quotient.mk Γ' (g i))
  have hs : (s : Set R) ⊆ Ring.jacobson R := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact fun hu => (isUnit_mk_iff Γ' (g i)).mp hu (hg i)
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card s hs
  have hcard : s.card ≤ k := Finset.card_image_le.trans (by simp)
  have hR : ringKrullDim R = b := hb
  rw [hR] at h1
  have hT : (((b - k : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ Ideal.span (s : Set R)) := by
    by_cases hbot : ringKrullDim (R ⧸ Ideal.span (s : Set R)) = ⊥
    · rw [hbot, WithBot.bot_add] at h1
      exact absurd h1 (by simp)
    · obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hbot
      rw [← hd] at h1 ⊢
      have h1' : (b : ℕ∞) ≤ d + s.card := by exact_mod_cast h1
      have : ((b - k : ℕ) : ℕ∞) ≤ d := by
        induction d using ENat.recTopCoe with
        | top => exact le_top
        | coe d =>
          have : b ≤ d + s.card := by exact_mod_cast h1'
          exact_mod_cast (by omega : b - k ≤ d)
      exact_mod_cast this
  rw [show (((b - k : ℕ) : ℕ∞) : WithBot ℕ∞) = ((b - k : ℕ) : WithBot ℕ∞) from rfl,
    ringKrullDim, Order.le_krullDim_iff] at hT
  · obtain ⟨l, hl⟩ := hT
    let π := (Ideal.Quotient.mk (Ideal.span (s : Set R))).comp (Ideal.Quotient.mk Γ')
    have hπ : Function.Surjective π :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hmono : StrictMono (PrimeSpectrum.comap (R := convPS K σ)
        (S := R ⧸ Ideal.span (s : Set R)) π) := by
      intro x y h
      refine lt_of_le_of_ne (fun a ha => (Ideal.comap_mono (f := π) h.le) ha) fun he => h.ne ?_
      exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective π hπ
        (congrArg PrimeSpectrum.asIdeal he))
    let l' := l.map (PrimeSpectrum.comap (R := convPS K σ) (S := R ⧸ Ideal.span (s : Set R)) π)
      hmono
    refine ⟨l'.head.asIdeal, inferInstance, ?_, ?_, ?_⟩
    · intro x hx
      show π x ∈ l.head.asIdeal
      have : π x = 0 := by
        show Ideal.Quotient.mk _ (Ideal.Quotient.mk Γ' x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      rw [this]
      exact zero_mem _
    · intro i
      show π (g i) ∈ l.head.asIdeal
      have : π (g i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      rw [this]
      exact zero_mem _
    · have := length_le_ringKrullDim_quotient_head l'
      have hlen : l'.length = b - k := by simp [l', hl]
      rw [hlen] at this
      exact this

/-- **The fibre inequality** for the projection `K^{σ ⊕ τ} → K^τ`: if the `σ`-coordinates are
nilpotent on the germ `𝔮` modulo the `τ`-coordinates (the germ is quasi-finite over its
projection), then `dim 𝔮 ≤ dim pr_τ(𝔮)`. -/
theorem germDim_le_germDim_comap_inr {σ τ : Type*} [Finite σ] [Finite τ]
    (𝔮 : Ideal (convPS K (σ ⊕ τ))) [𝔮.IsPrime] (N : ℕ)
    (hN : ∀ i : σ, convX (K := K) (Sum.inl i) ^ N ∈
      𝔮 ⊔ Ideal.span (Set.range fun j : τ => convX (K := K) (Sum.inr j))) :
    germDim 𝔮 ≤ germDim (𝔮.comap (renameConv (K := K) (Function.Embedding.inr (α := σ)))) := by
  classical
  haveI := convPS_isNoetherianRing (K := K) (σ ⊕ τ)
  haveI := convPS_isNoetherianRing (K := K) τ
  set e := (Function.Embedding.inr (α := σ) (β := τ)) with he
  set 𝔮z := 𝔮.comap (renameConv (K := K) e) with h𝔮z
  haveI : 𝔮z.IsPrime := Ideal.comap_isPrime _ _
  set R := convPS K τ ⧸ 𝔮z with hRdef
  set S := convPS K (σ ⊕ τ) ⧸ 𝔮 with hSdef
  haveI : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr (inferInstance : 𝔮z.IsPrime).ne_top
  haveI : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (inferInstance : 𝔮.IsPrime).ne_top
  haveI := convPS_isLocalRing (K := K) (σ := τ)
  haveI := convPS_isLocalRing (K := K) (σ := σ ⊕ τ)
  haveI : IsLocalRing R := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsLocalRing S := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let φ : R →+* S := Ideal.quotientMap 𝔮 (renameConv (K := K) e) le_rfl
  letI : Algebra R S := φ.toAlgebra
  have hcc : ∀ f : convPS K τ, constantCoeff ((renameConv (K := K) e f : convPS K (σ ⊕ τ)) :
      MvPowerSeries (σ ⊕ τ) K) = constantCoeff (f : MvPowerSeries τ K) := fun f =>
    MvPowerSeries.constantCoeff_rename _ _
  haveI : IsLocalHom (algebraMap R S) := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h1 : IsUnit (Ideal.Quotient.mk 𝔮 (renameConv (K := K) e f)) := ha
    rw [isUnit_mk_iff, hcc] at h1
    exact (isUnit_mk_iff 𝔮z f).mpr h1
  have hdim := TauCeti.ringKrullDim_le_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
    (R := R) (S := S)
  -- the closed fibre is zero-dimensional
  set J := (IsLocalRing.maximalIdeal R).map (algebraMap R S) with hJ
  have hfib : ringKrullDim (S ⧸ J) ≤ 0 := by
    suffices h : Ring.KrullDimLE 0 (S ⧸ J) by simpa using Ring.krullDimLE_iff.mp h
    rw [Ring.krullDimLE_zero_iff]
    intro P hP
    let π := (Ideal.Quotient.mk J).comp (Ideal.Quotient.mk 𝔮)
    have hπ : Function.Surjective π :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    set P' := P.comap π with hP'
    haveI : P'.IsPrime := Ideal.comap_isPrime _ _
    have hq : 𝔮 ≤ P' := fun x hx => by
      show π x ∈ P
      have : π x = 0 := by
        show Ideal.Quotient.mk J (Ideal.Quotient.mk 𝔮 x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      rw [this]; exact zero_mem _
    have hz : ∀ j : τ, convX (K := K) (Sum.inr j) ∈ P' := by
      intro j
      show π (convX (Sum.inr j)) ∈ P
      have : π (convX (Sum.inr j)) = 0 := by
        show Ideal.Quotient.mk J (Ideal.Quotient.mk 𝔮 (convX (Sum.inr j))) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hX : convX (K := K) (Sum.inr j : σ ⊕ τ) = renameConv (K := K) e (convX j) := by
          apply Subtype.ext
          change _ = MvPowerSeries.rename e ((MvPolynomial.X j : MvPolynomial τ K) :
            MvPowerSeries τ K)
          rw [MvPowerSeries.rename_coe, MvPolynomial.rename_X]
          rfl
        rw [hX]
        refine Ideal.mem_map_of_mem (algebraMap R S) (x := Ideal.Quotient.mk 𝔮z (convX j)) ?_
        exact fun hu => (isUnit_mk_iff 𝔮z _).mp hu (by simp [coe_convX])
      rw [this]; exact zero_mem _
    have hy : ∀ i : σ, convX (K := K) (Sum.inl i) ∈ P' := by
      intro i
      refine (inferInstance : P'.IsPrime).mem_of_pow_mem N ?_
      refine (sup_le hq ?_) (hN i)
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hz j
    haveI : Nontrivial (S ⧸ J) :=
      ⟨⟨0, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr (h ▸ P.zero_mem))⟩⟩
    haveI : IsLocalRing (S ⧸ J) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    have hmax : IsLocalRing.maximalIdeal (S ⧸ J) ≤ P := by
      intro x hx
      obtain ⟨f, rfl⟩ := hπ x
      have hf : constantCoeff (f : MvPowerSeries (σ ⊕ τ) K) = 0 := by
        by_contra h
        exact hx ((convPS_isUnit_of_constantCoeff_ne_zero f h).map π)
      have := convPS_mem_span_X f hf
      have hle : Ideal.span (Set.range (convX (K := K) (σ := σ ⊕ τ))) ≤ P' := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        rcases k with i | j
        · exact hy i
        · exact hz j
      exact hle this
    have hPeq : P = IsLocalRing.maximalIdeal (S ⧸ J) :=
      le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) hmax
    rw [hPeq]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have : ringKrullDim S ≤ ringKrullDim R := by
    refine hdim.trans ?_
    calc ringKrullDim R + ringKrullDim (S ⧸ J) ≤ ringKrullDim R + 0 := by gcongr
      _ = ringKrullDim R := add_zero _
  exact this

end Dimension

end

end ZilberPinkLowDim.Rigid
