module

public import DrinfeldZilberPinkLowDim.Infra.RigidGerm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Jacobson
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Nullstellensatz
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale
public import Mathlib.RingTheory.Nullstellensatz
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
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.NullFamily
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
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
public import TauCeti.RingTheory.Jacobson.Ring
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
public import TauCeti.RingTheory.MvPowerSeries.Rescale
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished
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
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 7 infrastructure: the affinoid Nullstellensatz for analytic sets `V(𝔔)`

Proof of `ZilberPinkLowDim.Rigid.isIrred_zarClosure_anZeroAt` (stated in
`ZilberPinkLowDim.Infra.RigidFacts`).

Over a complete algebraically closed ultrametric field `K` and radii `ρ ∈ |K^×|^m`:

* every `K`-algebra map `χ : K⟨X/ρ⟩ → K` is norm-nonincreasing (if `|χ f| > ‖f‖` then
  `1 - f/χ(f)` is a unit killed by `χ`), hence continuous, hence the evaluation at the point
  `a = χ(X)` of the closed polydisc (`MvPowerSeries.eq_restrictedEval₂`);
* every maximal ideal `m` of `K⟨X/ρ⟩` has residue field `K` (Tau Ceti's Nullstellensatz, through
  the rescaling `K⟨X/ρ⟩ ≅ K⟨X⟩`), so `m` is the kernel of the evaluation at a point;
* `K⟨X/ρ⟩` is a Jacobson ring, so a prime `𝔔` is the intersection of the maximal ideals above it,
  and a restricted series vanishing on `V(𝔔)` lies in `𝔔` (`mem_of_forall_anZeroAt`).

Consequently the polynomial vanishing ideal of a nonempty `V(𝔔)` is prime, and its zero locus
is irreducible (Hilbert's Nullstellensatz).
-/

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim MvPowerSeries

noncomputable section

section Affinoid

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {m : ℕ}

theorem fact_pos_of_isRadius {ρ : Fin m → ℝ} (hρ : IsRadius K ρ) (i : Fin m) : Fact (0 < ρ i) := by
  obtain ⟨a, ha, h⟩ := hρ i
  exact ⟨h ▸ norm_pos_iff.mpr ha⟩

/-- A `K`-algebra map from a Tate algebra to `K` is norm-nonincreasing. -/
theorem norm_algHom_le {ρ : Fin m → ℝ} [∀ i, Fact (0 < ρ i)]
    (χ : IsRestricted.subring (R := K) ρ →ₐ[K] K) (f : IsRestricted.subring (R := K) ρ) :
    ‖χ f‖ ≤ ‖f‖ := by
  by_contra hlt
  push Not at hlt
  have hne : χ f ≠ 0 := by
    intro h; rw [h, norm_zero] at hlt; exact absurd hlt (not_lt.mpr (norm_nonneg _))
  set g := (χ f)⁻¹ • f with hg
  have hgn : ‖g‖ < 1 := by
    calc ‖g‖ ≤ ‖(χ f)⁻¹‖ * ‖f‖ := norm_smul_le _ _
      _ < ‖(χ f)⁻¹‖ * ‖χ f‖ := mul_lt_mul_of_pos_left hlt (norm_pos_iff.mpr (inv_ne_zero hne))
      _ = 1 := by rw [← norm_mul, inv_mul_cancel₀ hne, norm_one]
  have hχg : χ g = 1 := by rw [hg, map_smul, smul_eq_mul, inv_mul_cancel₀ hne]
  have hunit : IsUnit (1 - g) := (Units.oneSub g hgn).isUnit
  have := hunit.map χ
  rw [map_sub, map_one, hχg, sub_self] at this
  exact not_isUnit_zero this

/-- A `K`-algebra map from a Tate algebra to `K` is the evaluation at the point `χ(X)` of the
closed polydisc. -/
theorem algHom_eq_restrictedEval₂ {ρ : Fin m → ℝ} [∀ i, Fact (0 < ρ i)] [NormOneClass K]
    (χ : IsRestricted.subring (R := K) ρ →ₐ[K] K) :
    ∃ a : Fin m → K, ∃ ha : ∀ i, ‖a i‖ ≤ ρ i,
      (χ : IsRestricted.subring (R := K) ρ →+* K) =
        restrictedEval₂ (RingHom.id K) a (fun _ => le_refl _) ha := by
  set a : Fin m → K := fun i => χ ⟨X i, isRestricted_monomial ρ (Finsupp.single i 1) 1⟩ with hadef
  have ha : ∀ i, ‖a i‖ ≤ ρ i := fun i => by
    have := norm_algHom_le χ ⟨X i, isRestricted_monomial ρ (Finsupp.single i 1) 1⟩
    rwa [MvPowerSeries.norm_X] at this
  refine ⟨a, ha, MvPowerSeries.eq_restrictedEval₂ (RingHom.id K) a _ ha _ ?_ ?_ ?_⟩
  · exact AddMonoidHomClass.continuous_of_bound (χ : IsRestricted.subring (R := K) ρ →+* K) 1
      fun f => by simpa using norm_algHom_le χ f
  · intro r; exact χ.commutes r
  · intro i; rfl

/-- The residue field of a maximal ideal of `K⟨X/ρ⟩` is `K` (`K` algebraically closed,
`ρ ∈ |K^×|^m`). -/
theorem bijective_residue {ρ : Fin m → ℝ} (hρ : IsRadius K ρ) [IsAlgClosed K]
    (𝔪 : Ideal (IsRestricted.subring (R := K) ρ)) [𝔪.IsMaximal] :
    Function.Bijective (algebraMap K (IsRestricted.subring (R := K) ρ ⧸ 𝔪)) := by
  choose u hu0 hu using hρ
  let U : Fin m → Kˣ := fun i => Units.mk0 (u i) (hu0 i)
  let e := TauCeti.MvPowerSeries.restrictedRescaleEquiv (R := K) (r := ρ)
    (s := fun _ => (1 : ℝ)) U (fun i => (TauCeti.isNormMulUnit_iff_isUnit _).mpr (U i).isUnit)
    (fun i => by simp [U, hu i])
  exact TauCeti.MvPowerSeries.bijective_algebraMap_quotient_of_surjective
    (φ := e.symm.toAlgHom) e.symm.surjective 𝔪

theorem isJacobsonRing_polydiscRing {ρ : Fin m → ℝ} (hρ : IsRadius K ρ) :
    IsJacobsonRing (IsRestricted.subring (R := K) ρ) := by
  choose u hu0 hu using hρ
  let U : Fin m → Kˣ := fun i => Units.mk0 (u i) (hu0 i)
  let e := TauCeti.MvPowerSeries.restrictedRescaleEquiv (R := K) (r := ρ)
    (s := fun _ => (1 : ℝ)) U (fun i => (TauCeti.isNormMulUnit_iff_isUnit _).mpr (U i).isUnit)
    (fun i => by simp [U, hu i])
  exact isJacobsonRing_of_surjective ⟨e.symm.toRingEquiv.toRingHom, e.symm.surjective⟩

/-- **Affinoid Nullstellensatz for `V(𝔔)`.** A restricted series vanishing on `V(𝔔)` lies in the
prime `𝔔`. -/
theorem mem_of_forall_anZeroAt [IsAlgClosed K] (c : Fin m → K) {ρ : Fin m → ℝ}
    (hρ : IsRadius K ρ) (𝔔 : Ideal (polydiscRing K ρ)) (h𝔔 : 𝔔.IsPrime) (f : polydiscRing K ρ)
    (hf : ∀ x ∈ anZeroAt c ρ 𝔔, evalPS (f : MvPowerSeries (Fin m) K) (x - c) = 0) : f ∈ 𝔔 := by
  classical
  haveI := fact_pos_of_isRadius hρ
  haveI := isJacobsonRing_polydiscRing hρ
  by_contra hf𝔔
  have hj : 𝔔.jacobson = 𝔔 := IsJacobsonRing.out' 𝔔 h𝔔.isRadical
  rw [← hj, Ideal.jacobson, Submodule.mem_sInf] at hf𝔔
  push Not at hf𝔔
  obtain ⟨𝔪, ⟨h𝔔𝔪, h𝔪⟩, hf𝔪⟩ := hf𝔔
  haveI := h𝔪
  let E := AlgEquiv.ofBijective (Algebra.ofId K (IsRestricted.subring (R := K) ρ ⧸ 𝔪))
    (bijective_residue hρ 𝔪)
  let χ : IsRestricted.subring (R := K) ρ →ₐ[K] K :=
    E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K 𝔪)
  have hker : ∀ g, χ g = 0 ↔ g ∈ 𝔪 := fun g => by
    change E.symm (Ideal.Quotient.mk 𝔪 g) = 0 ↔ g ∈ 𝔪
    rw [map_eq_zero_iff _ E.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨a, ha, hχ⟩ := algHom_eq_restrictedEval₂ χ
  have heval : ∀ g : IsRestricted.subring (R := K) ρ,
      evalPS (g : MvPowerSeries (Fin m) K) a = χ g := fun g => by
    rw [evalPS_eq_restrictedEval₂ g a ha, ← hχ]; rfl
  have hx : c + a ∈ anZeroAt c ρ 𝔔 := by
    refine ⟨fun i => by simpa using ha i, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [add_sub_cancel_left, heval, hker]
    exact h𝔔𝔪 hg
  have := hf _ hx
  rw [add_sub_cancel_left, heval, hker] at this
  exact hf𝔪 this

/-- `P ↦ P(c + X)`, polynomials into the Tate algebra of the polydisc `B(c, ρ)`. -/
def polyAt (c : Fin m → K) (ρ : Fin m → ℝ) : MvPolynomial (Fin m) K →+* polydiscRing K ρ :=
  ((MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := K)).comp
      (MvPolynomial.aeval (fun i => MvPolynomial.C (c i) + MvPolynomial.X i)).toRingHom).codRestrict
    (IsRestricted.subring (R := K) ρ) (fun _ => MvPolynomial.isRestricted _ _)

/-- On a polynomial, `evalPS` is polynomial evaluation. -/
theorem evalPS_coe_polynomial_eq {k : ℕ} (P : MvPolynomial (Fin k) K) (a : Fin k → K) :
    evalPS (P : MvPowerSeries (Fin k) K) a = MvPolynomial.eval a P := by
  have h := evalPS_eq_restrictedEval₂ (c := fun i => ‖a i‖)
    ⟨(P : MvPowerSeries (Fin k) K), P.isRestricted _⟩ a (fun i => le_refl _)
  rw [h, restrictedEval₂_polynomial]
  rfl

theorem evalPS_polyAt (c : Fin m → K) (ρ : Fin m → ℝ) (P : MvPolynomial (Fin m) K)
    (x : Fin m → K) : evalPS ((polyAt c ρ P : polydiscRing K ρ) : MvPowerSeries (Fin m) K) (x - c) =
      MvPolynomial.eval x P := by
  change evalPS ((MvPolynomial.aeval (fun i => MvPolynomial.C (c i) + MvPolynomial.X i) P :
    MvPolynomial (Fin m) K) : MvPowerSeries (Fin m) K) (x - c) = _
  rw [evalPS_coe_polynomial_eq, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  rw [← MvPolynomial.eval₂_id]
  congr 1
  · ext a
    simp
  · funext i
    simp

/-- The polynomial vanishing ideal of a nonempty `V(𝔔)` (`𝔔` prime) is prime. -/
theorem vanishingIdeal_anZeroAt_isPrime [IsAlgClosed K] (c : Fin m → K) {ρ : Fin m → ℝ}
    (hρ : IsRadius K ρ) (𝔔 : Ideal (polydiscRing K ρ)) (h𝔔 : 𝔔.IsPrime)
    (hne : (anZeroAt c ρ 𝔔).Nonempty) :
    (MvPolynomial.vanishingIdeal K (anZeroAt c ρ 𝔔)).IsPrime := by
  have hvan : ∀ P : MvPolynomial (Fin m) K,
      P ∈ MvPolynomial.vanishingIdeal K (anZeroAt c ρ 𝔔) ↔ polyAt c ρ P ∈ 𝔔 := by
    intro P
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h
      refine mem_of_forall_anZeroAt c hρ 𝔔 h𝔔 _ fun x hx => ?_
      rw [evalPS_polyAt, ← MvPolynomial.coe_aeval_eq_eval]; exact h x hx
    · intro h x hx
      show MvPolynomial.eval x P = 0
      rw [← evalPS_polyAt c ρ P x]
      exact hx.2 _ ⟨_, h, rfl⟩
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    obtain ⟨x, hx⟩ := hne
    have := (MvPolynomial.mem_vanishingIdeal_iff.mp h1) x hx
    simp at this
  · rw [hvan, map_mul] at hPQ
    rcases h𝔔.mem_or_mem hPQ with h | h
    · exact Or.inl ((hvan P).mpr h)
    · exact Or.inr ((hvan Q).mpr h)

/-- The Zariski closure of a nonempty irreducible analytic set `V(𝔔)` is irreducible. -/
theorem isIrred_zarClosure_anZeroAt_proof [IsAlgClosed K] (c : Fin m → K) (ρ : Fin m → ℝ)
    (hρ : IsRadius K ρ) (𝔔 : Ideal (polydiscRing K ρ)) (h𝔔 : 𝔔.IsPrime)
    (hne : (anZeroAt c ρ 𝔔).Nonempty) :
    IsIrred (MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K (anZeroAt c ρ 𝔔))) := by
  have hP := vanishingIdeal_anZeroAt_isPrime c hρ 𝔔 h𝔔 hne
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hP.radical]
  exact hP

end Affinoid

end

end ZilberPinkLowDim.Rigid
