module

public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.Infra.RigidPeriods
public import DrinfeldZilberPinkLowDim.Infra.RigidAffinoid
public import DrinfeldZilberPinkLowDim.Infra.RigidNoether
public import DrinfeldZilberPinkLowDim.Infra.RigidEquidim
public import DrinfeldZilberPinkLowDim.Infra.RigidBaseChange
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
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
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 7 infrastructure, part 3: basic facts (proved) and standard facts (sorried, exact)

Task ZL-20 preparation. Facts about the objects of `ZilberPinkLowDim.Infra.RigidGerm` and
`ZilberPinkLowDim.Infra.RigidChart` that the proofs of the Section 7 draft statements
(`ZilberPinkLowDim.StatementSec7Draft`) need.

* Proved: `ncard_conjSet` (there are `[K(x):K]_sep` conjugates `τ x`, `τ ∈ Aut(k̄/K)`),
  `evalPS_coe_polynomial` (on polynomials `evalPS` is polynomial evaluation),
  `germIdeal_antitone`, `polyGerm_mem_germIdeal` (a polynomial vanishing on `S` gives an element of
  the germ ideal of `S`), `vanishingIdeal_le_germZar`.
* Proved in `ZilberPinkLowDim.Infra.RigidPeriods`: `periodBasis_kinf_independent`
  (`k_∞`-independence of the periods; `lem:parameters`(b), `prop:leaf`).
* Proved: `isIrred_zarClosure_anZeroAt` (affinoid Nullstellensatz, `prop:leaf`; needs
  `[CompleteSpace Ki] [IsAlgClosed Ki]`, which the section instance `[CinfField Fq Ki]` does not
  supply because `Fq` does not occur in the statement; proof `isIrred_zarClosure_anZeroAt_proof` in
  `ZilberPinkLowDim.Infra.RigidAffinoid`), `germDim_le_zar` (analytic dimension at most the
  dimension of the Zariski closure; `prop:AL`, `lem:branch`, `prop:leaf`; needs `[CompleteSpace Ki]`
  and a nontrivial absolute value `hKi`; proof `germDim_le_zar_proof` in
  `ZilberPinkLowDim.Infra.RigidNoether`: chains of primes of `K{X}/𝔭` contract to the Tate algebra
  of a small polydisc, where Noether normalisation with polynomial coordinates applies),
  `exists_germ_component` (equidimensionality of an irreducible affinoid at each of its points,
  germ form; `prop:leaf`; proof `exists_germ_component_proof` in
  `ZilberPinkLowDim.Infra.RigidEquidim`), `exists_norm_pos_lt_one_of_cinfField` (discharges `hKi`
  for a `CinfField`), `anLocus_baseExt_subset` (`lem:anclosed` over `C_∞`; deviation E8,
  `lem:truncation`(a)).
* The former sorried helper `germDim_of_mem_minimalPrimes_germIdeal` (every minimal prime of the
  germ ideal has dimension `d`, which needs formal equidimensionality, i.e. excellence) was removed:
  `exists_germ_component` only needs one germ component of dimension `d`.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  MvPowerSeries

noncomputable section

/-! ## 1. Proved basic facts -/

section Basic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- On a polynomial, `evalPS` is polynomial evaluation (at every point). -/
theorem evalPS_coe_polynomial [CompleteSpace K] {k : ℕ} (P : MvPolynomial (Fin k) K)
    (a : Fin k → K) : evalPS (P : MvPowerSeries (Fin k) K) a = MvPolynomial.eval a P := by
  have h := evalPS_eq_restrictedEval₂ (c := fun i => ‖a i‖)
    ⟨(P : MvPowerSeries (Fin k) K), P.isRestricted _⟩ a (fun i => le_refl _)
  rw [h, restrictedEval₂_polynomial]
  rfl

/-- Germ ideals are antitone in the set. -/
theorem germIdeal_antitone {σ : Type*} (p : σ → K) {S T : Set (σ → K)} (h : S ⊆ T) :
    germIdeal p T ≤ germIdeal p S := by
  apply Ideal.span_mono
  rintro g ⟨r, hr, hg, hv⟩
  exact ⟨r, hr, hg, fun x hx => hv x (h hx)⟩

/-- A polynomial vanishing on `S`, recentred at `p`, lies in the germ ideal of `S` at `p`. -/
theorem polyGerm_mem_germIdeal [CompleteSpace K] {k : ℕ} (p : Fin k → K)
    (S : Set (Fin k → K)) (P : MvPolynomial (Fin k) K) (hP : ∀ x ∈ S, MvPolynomial.eval x P = 0) :
    polyGerm p P ∈ germIdeal p S := by
  apply Ideal.subset_span
  refine ⟨1, one_pos, MvPolynomial.isRestricted _ _, fun x hx _ => ?_⟩
  change evalPS ((MvPolynomial.aeval (fun i => MvPolynomial.C (p i) + MvPolynomial.X i) P :
    MvPolynomial (Fin k) K) : MvPowerSeries (Fin k) K) (x - p) = 0
  rw [evalPS_coe_polynomial, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  convert hP x hx using 1
  rw [← MvPolynomial.eval₂_id]
  congr 1
  · ext a
    simp
  · funext i
    simp

/-- The vanishing ideal of `S` is contained in the ideal of the Zariski closure of every germ of
`S`. -/
theorem vanishingIdeal_le_germZar [CompleteSpace K] {k : ℕ} (p : Fin k → K)
    (S : Set (Fin k → K)) (𝔭 : Ideal (convPS K (Fin k))) (h : germIdeal p S ≤ 𝔭) :
    MvPolynomial.vanishingIdeal K S ≤ germZar p 𝔭 := by
  intro P hP
  exact h (polyGerm_mem_germIdeal p S P fun x hx => (MvPolynomial.mem_vanishingIdeal_iff.mp hP) x hx)

end Basic

/-! ## 2. Standard facts (sorried, exact statements) -/

section Standard

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The conjugates `τ x`, `τ ∈ Aut(k̄/K)`, are `[K(x):K]_sep` in number (used in `lem:smalllog`,
`lem:truncation`(b): counting embeddings through `v`, deviation E1). -/
theorem ncard_conjSet (K : IntermediateField (RatFunc Fq) Kb) {n : ℕ} (x : Fin n → Kb) :
    (conjSet K x).ncard = sepDeg K x := by
  classical
  have : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  have : IsAlgClosure K Kb := ⟨inferInstance, inferInstance⟩
  set L := IntermediateField.adjoin K (Set.range x) with hL
  have : Algebra.IsAlgebraic K L := inferInstance
  have hmem : ∀ i, x i ∈ L := fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
  let Φ : (L →ₐ[K] Kb) → (Fin n → Kb) := fun φ i => φ ⟨x i, hmem i⟩
  have hinj : Function.Injective Φ := by
    intro φ₁ φ₂ h
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨i, rfl⟩
    exact congr_fun h i
  have hrange : Set.range Φ = conjSet K x := by
    ext y
    constructor
    · rintro ⟨φ, rfl⟩
      let τ' : Kb →ₐ[K] Kb := φ.liftNormal Kb
      let τ : Kb ≃ₐ[K] Kb := AlgEquiv.ofBijective τ' (Algebra.IsAlgebraic.algHom_bijective τ')
      refine ⟨τ, ?_⟩
      funext i
      have := φ.liftNormal_commutes Kb ⟨x i, hmem i⟩
      simpa [Φ, τ, τ'] using this.symm
    · rintro ⟨τ, rfl⟩
      refine ⟨(τ.toAlgHom).comp L.val, ?_⟩
      funext i
      rfl
  rw [sepDeg, Field.finSepDegree_eq_of_isAlgClosed K L Kb, ← hrange,
    ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- An `A`-basis of a period lattice is linearly independent over `k_∞` (`sec:count`: "an
`A`-lattice is discrete and finitely generated"). -/
theorem periodBasis_kinf_independent (ψ : DrinfeldData Fq Kb) (ω : Fin ψ.r → Ki)
    (hω : IsPeriodBasis ψ ω) (c : Fin ψ.r → Ki) (hc : ∀ i, c i ∈ kinf Fq Ki)
    (h0 : ∑ i, c i * ω i = 0) : c = 0 :=
  periodBasis_kinf_independent_proof ψ ω hω c hc h0

/-- The Zariski closure of a nonempty irreducible analytic set `V(𝔔)` is irreducible (the
polynomial vanishing ideal of `V(𝔔)` is prime by the affinoid Nullstellensatz). -/
theorem isIrred_zarClosure_anZeroAt [CompleteSpace Ki] [IsAlgClosed Ki] {m : ℕ}
    (c : Fin m → Ki) (ρ : Fin m → ℝ)
    (hρ : IsRadius Ki ρ) (𝔔 : Ideal (polydiscRing Ki ρ)) (h𝔔 : 𝔔.IsPrime)
    (hne : (anZeroAt c ρ 𝔔).Nonempty) :
    IsIrred (MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki (anZeroAt c ρ 𝔔))) :=
  isIrred_zarClosure_anZeroAt_proof c ρ hρ 𝔔 h𝔔 hne

/-- At the origin, `evalPS` is the constant coefficient. -/
theorem evalPS_zero {σ : Type*} (f : MvPowerSeries σ Ki) :
    evalPS f 0 = MvPowerSeries.constantCoeff f := by
  rw [evalPS, tsum_eq_single 0]
  · simp
  · intro e he
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      push Not at h
      exact he (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.mpr hi)
      (by simp [hi]), mul_zero]

/-- The germ ideal of a set at one of its points is proper. -/
theorem germIdeal_ne_top {σ : Type*} (p : σ → Ki) (S : Set (σ → Ki)) (hp : p ∈ S) :
    germIdeal p S ≠ ⊤ := by
  have hle : germIdeal p S ≤
      RingHom.ker ((MvPowerSeries.constantCoeff (σ := σ) (R := Ki)).comp (convPS Ki σ).subtype) := by
    rw [germIdeal, Ideal.span_le]
    rintro g ⟨r, hr, -, hv⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Subring.coe_subtype, ← evalPS_zero,
      ← sub_self p]
    exact hv p hp fun i => by simp [hr.le]
  intro htop
  have h1 := hle (htop ▸ Submodule.mem_top : (1 : convPS Ki σ) ∈ germIdeal p S)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- An irreducible affinoid `V(𝔔)` is equidimensional: at each of its points `p` it has an
irreducible germ component of dimension `dim K⟨X/ρ⟩/𝔔` (Conrad, Theorem 1.1.3, excellence; Tau Ceti
`TauCeti.IsAffinoidAlgebra.height_eq_ringKrullDim_of_isDomain`). Proof
`exists_germ_component_proof` in `ZilberPinkLowDim.Infra.RigidEquidim` (recentring, flatness of
`K{X}` over `K⟨X/ρ⟩` plus going down for `≥`, fibre dimension over small polydiscs for `≤`). The
hypotheses `[CompleteSpace Ki] [IsAlgClosed Ki]` and
`hKi` hold for every `CinfField` (`exists_norm_pos_lt_one_of_cinfField`); `hKi` is necessary (for a trivially normed algebraically
closed field, `convPS = K⟦X⟧`, the germ ideal at `p` of `V(0) = K^m` contains `X_1, …, X_m`, since
the polydisc of radius `1/2` around `p` is `{p}`, so every germ of `K^m` at `p` has dimension
`0 ≠ m`). -/
theorem exists_germ_component [CompleteSpace Ki] [IsAlgClosed Ki]
    (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1) {m : ℕ} (c : Fin m → Ki) (ρ : Fin m → ℝ)
    (hρ : IsRadius Ki ρ)
    (𝔔 : Ideal (polydiscRing Ki ρ)) (h𝔔 : 𝔔.IsPrime) (p : Fin m → Ki)
    (hp : p ∈ anZeroAt c ρ 𝔔) :
    ∃ 𝔭 : Ideal (convPS Ki (Fin m)), 𝔭.IsPrime ∧ germIdeal p (anZeroAt c ρ 𝔔) ≤ 𝔭 ∧
      germDim 𝔭 = ringKrullDim (polydiscRing Ki ρ ⧸ 𝔔) :=
  exists_germ_component_proof hKi c ρ hρ 𝔔 h𝔔 p hp

/-- A `C_∞`-like field has elements of absolute value strictly between `0` and `1` (`1/θ`). -/
theorem exists_norm_pos_lt_one_of_cinfField (Fq : Type w) [Field Fq] [Fintype Fq]
    (K : Type u) [NormedField K] [Algebra (RatFunc Fq) K] [CinfField Fq K] :
    ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1 := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖theta Fq K‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta
  refine ⟨(theta Fq K)⁻¹, ?_, ?_⟩
  · rw [norm_inv, hθ]; exact inv_pos.mpr (lt_trans one_pos hq)
  · rw [norm_inv, hθ]; exact inv_lt_one_of_one_lt₀ hq

/-- The dimension of an irreducible germ is at most the dimension of its Zariski closure. The
hypothesis `hKi` (a nontrivial absolute value) holds for every `CinfField`
(`exists_norm_pos_lt_one_of_cinfField`). -/
theorem germDim_le_zar [CompleteSpace Ki] (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1) {m : ℕ}
    (p : Fin m → Ki) (𝔭 : Ideal (convPS Ki (Fin m)))
    (h𝔭 : 𝔭.IsPrime) :
    germDim 𝔭 ≤ ringKrullDim (MvPolynomial (Fin m) Ki ⧸ germZar p 𝔭) :=
  germDim_le_zar_proof hKi p 𝔭 h𝔭

/-- `lem:anclosed` over `C_∞` (deviation E8 of the Section 7 draft): if the closed `𝒜` contains
`V^{an,s}` (over `k̄`), then `V(C_∞)^{an,s} ⊆ 𝒜(C_∞)`. -/
theorem anLocus_baseExt_subset (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (G : ProdModule Fq Kb) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (s : ℕ)
    (A : Set (Fin G.n → Kb)) (hA : IsZarClosed A) (hanA : anLocus G Kb s V ⊆ A) :
    anLocus G Ki s (baseExt V) ⊆ baseExt A :=
  RigidBaseChange.anLocus_baseExt_subset_proof hP hT G V hV s A hA hanA

end Standard

end

end ZilberPinkLowDim.Rigid
