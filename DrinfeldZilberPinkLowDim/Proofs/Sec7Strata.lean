module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7Dominance
public import DrinfeldZilberPinkLowDim.Proofs.Sec7FinitePres
public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.Proofs.Sec7TruncationA
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Infra.RigidStrata
public import DrinfeldZilberPinkLowDim.Proofs.Sec7LaurentModel
public import DrinfeldZilberPinkLowDim.Infra.RigidFibreComp
public import DrinfeldZilberPinkLowDim.Infra.RigidComponents
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.Order.Catenary
public import TauCeti.Order.Filter.Cofinite.Lift
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Huber.Bounded
public import TauCeti.RingTheory.Huber.PowerBounded
public import TauCeti.RingTheory.Huber.Restricted.PowerSeries
public import TauCeti.RingTheory.Huber.WeightedEval.Basic
public import TauCeti.RingTheory.Huber.WeightedEval.Map
public import TauCeti.RingTheory.Huber.WeightedEval.Mul
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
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
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
public import TauCeti.Topology.PureDimension
import all TauCeti.RingTheory.PowerSeries.Restricted
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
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
# The strata before `lem:dominance` (`strata` of `Proofs/Sec7CountIncid.lean`)

Proves `ZilberPinkLowDim.Sec7Proofs.strata` (stated, with the same type, in
`Proofs/Sec7CountIncid.lean`) as `strata_assembled`, from two inputs:

1. `incid_u_bound` (proved, exact statement): on the incidence set `Ŵ`, the `u`-coordinates of a
   `k`-rational parameter point `(M'_0, u)` with `|M'_0| ≤ c_M` are bounded (`Ω_Λ u = [I | M'] z`
   with `|z| ≤ R`, and the periods `ω_{λ,1}, …, ω_{λ,r}` are `k_∞`-linearly independent,
   `Rigid.periodBasis_kinf_independent`; the same bound is used in the proof of `fibre_card`).
2. `strata_local` (proved, exact statement; the manuscript's construction on one ball): every
   `k_∞`-point `y₀` of the parameter space lies in a ball `U` with `k`-rational centre and radius in
   `|k^×|` over which the Laurent piece `X` is finite (`thm:finitepres`, local step, applied to `X`
   made Zariski closed with `w g_j(e(z)) = 1`, using `lem:truncation`(a) for the finiteness of the
   fibre over `y₀`), and the strata `𝒮_0 = p(X_U) ⊇ 𝒮_1 ⊇ ⋯` with the pieces
   `X^{(i)} = X_U ∩ p^{-1}(𝒮_i)` have the properties of `strata` at every `k_∞`-point of `U`.

The assembly (proved): the relevant parameter points lie in the compact set of `k_∞`-points of a
polydisc (by 1), which is covered by finitely many of the open balls of 2; the strata of these
balls, listed together, are the strata of `strata`.

`strata_local` is proved (opus-zpl-s7s) from three helpers with exact statements (`model_germ_transfer`
proved by opus-zpl-f7b; `laurent_model` proved in `Proofs/Sec7LaurentModel.lean`; `strata_of_finAt`
proved by opus-zpl-f7f from `good_locus_core`, which opus-zpl-f7g assembled from the rigid inputs (all proved)
`Rigid.exists_smooth_dense`, `exists_kComponents`, `exists_fibreComponents`):

* `laurent_model` (piece (a), proved in `Proofs/Sec7LaurentModel.lean`): the Laurent piece of radius `|r|`, `r ∈ k^×`, is, after `z = r z̃`
  and with the auxiliary coordinate `w̃ = c_δ / g(e_{G'}(z))`, the zero set `modelZero Fs` of
  finitely many mixed equations with coefficients in a finite extension of `k_∞`;
* `strata_of_finAt` (piece (c)): the strata of a mixed system that is finite over a `k`-rational
  ball (`FinAt`), with smoothness and the germ data `GermFinOver` of `lem:dominance` at every point
  over a `k_∞`-point of the ball;
* `model_germ_transfer` (piece (d), analytic part): the germs of the model and of the Laurent piece
  correspond under a surjection of analytic local rings fixing the base variables.

Proved here: piece (b) (finite fibres of the model from `truncation_a_proof` for a radius
`R' = q^a ≥ R`, then `Sec7FinitePres.local_finite`), `germ_transfer_alg` (the germ data pass along
such a surjection), `germIdeal_inter_eq` (passing from radius `R'` back to `R`: `{|z| ≤ R}` contains
a polydisc about each of its points), `evalMixed_rename`, `laurentPiece_mono`.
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

/-! ## Topological lemmas -/

omit [CinfField Fq Ki] in
/-- Cubes of positive radius are open (ultrametric). -/
theorem isOpen_polydisc' {σ : Type*} [Finite σ] (c : σ → Ki) {η : ℝ} (hη : 0 < η) :
    IsOpen (polydisc c (fun _ => η)) := by
  have : polydisc c (fun _ => η) = ⋂ i, (fun y : σ → Ki => y i) ⁻¹' Metric.closedBall (c i) η := by
    ext y
    simp [polydisc, Metric.mem_closedBall, dist_eq_norm]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (IsUltrametricDist.isOpen_closedBall (c i) hη.ne').preimage (continuous_apply i)

variable (Fq Ki) in
/-- The `k_∞`-points of the polydisc `|y| ≤ ρ` form a compact set. -/
theorem isCompact_kinf_cube {σ : Type*} [Finite σ] (ρ : ℝ) :
    IsCompact {y : σ → Ki | (∀ a, ‖y a‖ ≤ ρ) ∧ ∀ a, y a ∈ kinf Fq Ki} := by
  have : {y : σ → Ki | (∀ a, ‖y a‖ ≤ ρ) ∧ ∀ a, y a ∈ kinf Fq Ki} =
      Set.univ.pi fun _ => {x : Ki | x ∈ kinf Fq Ki ∧ ‖x - 0‖ ≤ ρ} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, sub_zero]
    exact ⟨fun h i => ⟨h.2 i, h.1 i⟩, fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩⟩
  rw [this]
  exact isCompact_univ_pi fun _ => Sec7FinitePres.isCompact_kinf_ball Fq Ki 0 ρ

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
theorem algebraMap_mem_kinf (a : RatFunc Fq) : algebraMap (RatFunc Fq) Ki a ∈ kinf Fq Ki :=
  Subfield.le_topologicalClosure _ ⟨a, rfl⟩

/-! ## `k_∞`-independent vectors are bounded below -/

/-- If `ω_1, …, ω_r ∈ Ki` are linearly independent over `k_∞`, then `c ↦ ∑ c_i ω_i` is bounded
below on `k_∞^r`: `m |c_j| ≤ |∑ c_i ω_i|` for some `m > 0` (compactness of the unit sphere of
`k_∞^r` and scaling by a coordinate of maximal absolute value). -/
theorem kinf_lower_bound {r : ℕ} (ω : Fin r → Ki)
    (hind : ∀ c : Fin r → Ki, (∀ i, c i ∈ kinf Fq Ki) → ∑ i, c i * ω i = 0 → c = 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : Fin r → Ki, (∀ i, c i ∈ kinf Fq Ki) →
      ∀ j, m * ‖c j‖ ≤ ‖∑ i, c i * ω i‖ := by
  classical
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact ⟨1, one_pos, fun c _ j => j.elim0⟩
  set S : Set (Fin r → Ki) := {c | (∀ i, ‖c i‖ ≤ 1) ∧ (∀ i, c i ∈ kinf Fq Ki)} ∩
    ⋃ j, {c | 1 ≤ ‖c j‖} with hS
  have hScpt : IsCompact S := by
    refine (isCompact_kinf_cube Fq Ki (σ := Fin r) 1).inter_right ?_
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_le continuous_const ((continuous_apply j).norm)
  have hcont : Continuous fun c : Fin r → Ki => ‖∑ i, c i * ω i‖ := by fun_prop
  have hSne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hr⟩ 1, ⟨fun i => ?_, fun i => ?_⟩, Set.mem_iUnion.mpr ⟨⟨0, hr⟩, ?_⟩⟩
    · by_cases h : i = ⟨0, hr⟩
      · subst h; simp
      · simp [h]
    · by_cases h : i = ⟨0, hr⟩
      · subst h; simp
      · simp [h]
    · simp
  obtain ⟨c₀, hc₀S, hmin⟩ := hScpt.exists_isMinOn hSne hcont.continuousOn
  refine ⟨‖∑ i, c₀ i * ω i‖, ?_, ?_⟩
  · refine norm_pos_iff.mpr fun h0 => ?_
    have := hind c₀ hc₀S.1.2 h0
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hc₀S.2
    rw [this] at hj
    simp at hj
    linarith
  intro c hc j
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖)
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  by_cases hc0 : c j₀ = 0
  · have : c j = 0 := by
      have := hj₀ j (Finset.mem_univ _)
      rw [hc0, norm_zero] at this
      exact norm_le_zero_iff.mp this
    rw [this, norm_zero, mul_zero]
    exact norm_nonneg _
  set c' : Fin r → Ki := fun i => (c j₀)⁻¹ * c i with hc'
  have hnj₀ : 0 < ‖c j₀‖ := norm_pos_iff.mpr hc0
  have hc'S : c' ∈ S := by
    refine ⟨⟨fun i => ?_, fun i => (kinf Fq Ki).mul_mem ((kinf Fq Ki).inv_mem (hc j₀)) (hc i)⟩,
      Set.mem_iUnion.mpr ⟨j₀, ?_⟩⟩
    · rw [hc', norm_mul, norm_inv, inv_mul_le_iff₀ hnj₀, mul_one]
      exact hj₀ i (Finset.mem_univ _)
    · simp only [Set.mem_ofPred_eq, hc', norm_mul, norm_inv]
      rw [inv_mul_cancel₀ hnj₀.ne']
  have h1 : ‖∑ i, c₀ i * ω i‖ ≤ ‖∑ i, c' i * ω i‖ := hmin hc'S
  have h2 : ∑ i, c i * ω i = c j₀ * ∑ i, c' i * ω i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc']
    field_simp
  rw [h2, norm_mul]
  calc ‖∑ i, c₀ i * ω i‖ * ‖c j‖ ≤ ‖∑ i, c₀ i * ω i‖ * ‖c j₀‖ :=
        mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ _)) (norm_nonneg _)
    _ ≤ ‖∑ i, c' i * ω i‖ * ‖c j₀‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖c j₀‖ * ‖∑ i, c' i * ω i‖ := mul_comm _ _

/-! ## The inputs -/

/-- **Bounded `u`** (proved, exact statement). On the incidence set, a `k`-rational parameter
point `(M'_0, u)` with `|M'_0| ≤ c_M` has `|u| ≤ C`: row `(λ, i)` of `[I | M'(y)] z = Ω_Λ u` gives
`|∑_j ω_{λ,j} u_{λ,i,j}| ≤ max(1, c_M max_j |ε_{λ,j}|) R`, and the `ω_{λ,j}` are linearly
independent over `k_∞ ∋ u_{λ,i,j}` (`Rigid.periodBasis_kinf_independent`), so the `k_∞`-linear map
`u ↦ ∑_j ω_{λ,j} u_j` on the finite-dimensional normed space `k_∞^r` is bounded below. -/
theorem incid_u_bound (V : Set (Fin G.n → Kb)) (P : PeriodData G Ki) (ch : Chart G) (R cM : ℝ) :
    ∃ C : ℝ, ∀ (M₀ : ch.MIdx → RatFunc Fq) (u : ch.UIdx → RatFunc Fq) (z : Fin G.n → Ki),
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ incid ch P V R →
      ∀ a, ‖algebraMap (RatFunc Fq) Ki (u a)‖ ≤ C := by
  classical
  have hlb : ∀ lam, ∃ m : ℝ, 0 < m ∧ ∀ c : Fin (G.cd.ψ lam).r → Ki, (∀ i, c i ∈ kinf Fq Ki) →
      ∀ j, m * ‖c j‖ ≤ ‖∑ i, c i * P.ω lam i‖ := fun lam =>
    kinf_lower_bound (P.ω lam) fun c hc h0 =>
      periodBasis_kinf_independent (G.cd.ψ lam) (P.ω lam) (P.hω lam) c hc h0
  choose m hm hmb using hlb
  set R' : ℝ := max R 0 with hR'
  set cM' : ℝ := max cM 0 with hcM'
  set E : ℝ := ∑ lam, ∑ j, ‖algebraMap Kb Ki (P.ε lam j)‖ with hE
  set N : ℝ := ∑ lam, (Fintype.card (ch.NP lam) : ℝ) with hN
  set B : ℝ := R' + N * (E * cM' * R') with hB
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hcM'0 : 0 ≤ cM' := le_max_right _ _
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hB0 : 0 ≤ B := add_nonneg hR'0 (mul_nonneg hN0 (mul_nonneg (mul_nonneg hE0 hcM'0) hR'0))
  refine ⟨∑ lam, B / m lam, ?_⟩
  intro M₀ u z hM hinc a
  obtain ⟨lam, i, j⟩ := a
  obtain ⟨⟨hzR, -⟩, hrow⟩ := hinc
  have hz : ∀ k, ‖z k‖ ≤ R' := fun k => (hzR k).trans (le_max_left _ _)
  have hrow' := congr_fun hrow ⟨lam, i⟩
  simp only [Chart.rowEq, Chart.omegaMap, Chart.uOf, Chart.Mof, pairPt, Sum.elim_inl,
    Sum.elim_inr, Chart.ptK] at hrow'
  have hlow := hmb lam (fun j => algebraMap (RatFunc Fq) Ki (u ⟨lam, i, j⟩))
    (fun _ => algebraMap_mem_kinf _) j
  have hsum : ∑ i', algebraMap (RatFunc Fq) Ki (u ⟨lam, i, i'⟩) * P.ω lam i' =
      ∑ i', P.ω lam i' * algebraMap (RatFunc Fq) Ki (u ⟨lam, i, i'⟩) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum, ← hrow'] at hlow
  have hEl : ∑ j', ‖algebraMap Kb Ki (P.ε lam j')‖ ≤ E :=
    Finset.single_le_sum (f := fun lam => ∑ j, ‖algebraMap Kb Ki (P.ε lam j)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ lam)
  have hMc : ∀ c : ch.NP lam,
      ‖∑ j', algebraMap Kb Ki (P.ε lam j') *
        algebraMap (RatFunc Fq) Ki (Sum.elim M₀ u (Sum.inl ⟨lam, j', i, c⟩))‖ ≤ E * cM' := by
    intro c
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j', ‖algebraMap Kb Ki (P.ε lam j') *
          algebraMap (RatFunc Fq) Ki (Sum.elim M₀ u (Sum.inl ⟨lam, j', i, c⟩))‖
        ≤ ∑ j', ‖algebraMap Kb Ki (P.ε lam j')‖ * cM' := Finset.sum_le_sum fun j' _ => by
          rw [norm_mul, Sum.elim_inl]
          exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
      _ = (∑ j', ‖algebraMap Kb Ki (P.ε lam j')‖) * cM' := (Finset.sum_mul _ _ _).symm
      _ ≤ E * cM' := mul_le_mul_of_nonneg_right hEl hcM'0
  have hNl : (Fintype.card (ch.NP lam) : ℝ) ≤ N :=
    Finset.single_le_sum (f := fun lam => (Fintype.card (ch.NP lam) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ lam)
  have hup : ‖z (ch.piv lam i).1 + ∑ c : ch.NP lam,
      (∑ j', algebraMap Kb Ki (P.ε lam j') *
        algebraMap (RatFunc Fq) Ki (Sum.elim M₀ u (Sum.inl ⟨lam, j', i, c⟩))) * z c.1.1‖ ≤ B := by
    refine (norm_add_le _ _).trans (add_le_add (hz _) ?_)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ c : ch.NP lam, ‖(∑ j', algebraMap Kb Ki (P.ε lam j') *
          algebraMap (RatFunc Fq) Ki (Sum.elim M₀ u (Sum.inl ⟨lam, j', i, c⟩))) * z c.1.1‖
        ≤ ∑ _c : ch.NP lam, E * cM' * R' := Finset.sum_le_sum fun c _ => by
          rw [norm_mul]
          exact mul_le_mul (hMc c) (hz _) (norm_nonneg _) (mul_nonneg hE0 hcM'0)
      _ = (Fintype.card (ch.NP lam) : ℝ) * (E * cM' * R') := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ N * (E * cM' * R') :=
          mul_le_mul_of_nonneg_right hNl (mul_nonneg (mul_nonneg hE0 hcM'0) hR'0)
  have h1 : ‖algebraMap (RatFunc Fq) Ki (u ⟨lam, i, j⟩)‖ ≤ B / m lam := by
    rw [le_div_iff₀ (hm lam), mul_comm]
    exact hlow.trans hup
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun lam => B / m lam)
    (fun l _ => div_nonneg hB0 (hm l).le) (Finset.mem_univ lam)

/-! ## Germ data over a base, and their transfer -/

/-- The germ hypotheses of `lem:dominance` (`dominance_proof`) at a point `x` of `X` over `S`, with
germ dimension `s'`: the germ of `X` at `x` is nonempty, and every irreducible component `𝔮` of
it has dimension `s'`, lies over the germ of `S` at `x ∘ inl` and is finite over it. -/
def GermFinOver {σ τ : Type*} (S : Set (σ → Ki)) (X : Set (σ ⊕ τ → Ki)) (x : σ ⊕ τ → Ki)
    (s' : ℕ) : Prop :=
  germIdeal x X ≠ ⊤ ∧ ∀ 𝔮 ∈ (germIdeal x X).minimalPrimes, germDim 𝔮 = s' ∧
    ∃ h : germIdeal (fun a => x (Sum.inl a)) S ≤
        𝔮.comap (renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := τ))),
      (Ideal.quotientMap 𝔮 (renameConv (K := Ki)
        (Function.Embedding.inl (α := σ) (β := τ))) h).Finite

/-- **Algebraic transfer of the germ data** (proved). Let `α : A' → A` be surjective and compatible
with maps `ι : B → A`, `ι' : B → A'` (`α ∘ ι' = ι`). If `I' = α⁻¹(I)` is proper and its minimal
primes have coheight `s'`, lie over `J_B` and are finite over `B / J_B`, the same holds for `I`:
the minimal primes of `I'` are the `α⁻¹(𝔮)`, `𝔮` minimal over `I`, and
`A' / α⁻¹(𝔮) ≅ A / 𝔮` compatibly with `ι, ι'`. -/
theorem germ_transfer_alg {A A' B : Type*} [CommRing A] [CommRing A'] [CommRing B]
    (α : A' →+* A) (hα : Function.Surjective α) (ι : B →+* A) (ι' : B →+* A')
    (hc : α.comp ι' = ι) (I : Ideal A) (Jb : Ideal B) (s' : ℕ)
    (h : I.comap α ≠ ⊤ ∧ ∀ 𝔮' ∈ (I.comap α).minimalPrimes, ringKrullDim (A' ⧸ 𝔮') = s' ∧
      ∃ h : Jb ≤ 𝔮'.comap ι', (Ideal.quotientMap 𝔮' ι' h).Finite) :
    I ≠ ⊤ ∧ ∀ 𝔮 ∈ I.minimalPrimes, ringKrullDim (A ⧸ 𝔮) = s' ∧
      ∃ h : Jb ≤ 𝔮.comap ι, (Ideal.quotientMap 𝔮 ι h).Finite := by
  obtain ⟨hne, hmin⟩ := h
  refine ⟨fun hI => hne (by rw [hI, Ideal.comap_top]), fun 𝔮 h𝔮 => ?_⟩
  obtain ⟨hd, hle, hfin⟩ := hmin _ (Ideal.minimalPrimes_comap_of_surjective hα h𝔮)
  set E : A' ⧸ 𝔮.comap α →+* A ⧸ 𝔮 := Ideal.quotientMap 𝔮 α le_rfl with hE
  have hEs : Function.Surjective E := Ideal.quotientMap_surjective hα
  have hEi : Function.Injective E := Ideal.quotientMap_injective' le_rfl
  have hle' : Jb ≤ 𝔮.comap ι := by
    rw [← hc, ← Ideal.comap_comap]
    exact hle
  refine ⟨?_, hle', ?_⟩
  · rw [← hd]
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective E ⟨hEi, hEs⟩)).symm
  · have heq : Ideal.quotientMap 𝔮 ι hle' = E.comp (Ideal.quotientMap (𝔮.comap α) ι' hle) := by
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun b => ?_)
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk, hE]
      rw [← hc, RingHom.comp_apply]
    rw [heq]
    exact (RingHom.Finite.of_surjective E hEs).comp hfin

/-- Germs only see a neighbourhood (proved): if `T` contains a polydisc of positive radius about
`x`, then `S ∩ T` and `S` have the same germ ideal at `x`. -/
theorem germIdeal_inter_eq {σ : Type*} (x : σ → Ki) (S T : Set (σ → Ki)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hT : polydisc x (fun _ => r₀) ⊆ T) : germIdeal x (S ∩ T) = germIdeal x S := by
  refine le_antisymm ?_ (germIdeal_antitone x Set.inter_subset_left)
  refine Ideal.span_le.mpr ?_
  rintro g ⟨r, hr, hg, hv⟩
  refine Ideal.subset_span ⟨min r r₀, lt_min hr hr₀, TauCeti.MvPowerSeries.isRestricted_of_le hg
    (fun _ => (lt_min hr hr₀).le) (fun _ => min_le_left _ _), fun y hyS hy => ?_⟩
  exact hv y ⟨hyS, hT fun i => (hy i).trans (min_le_right _ _)⟩
    fun i => (hy i).trans (min_le_left _ _)

/-- Renaming the base variables of a mixed equation (proved). -/
theorem evalMixed_rename {σ ι : Type*} {M : ℕ} (e : σ ≃ ι)
    (F : MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) (y : ι → Ki)
    (z : Fin M → Ki) :
    evalMixed (MvPolynomial.rename e F) y z = evalMixed F (fun a => y (e a)) z := by
  classical
  unfold evalMixed
  rw [MvPolynomial.support_rename_of_injective e.injective, Finset.sum_image
    (fun _ _ _ _ h => Finsupp.mapDomain_injective e.injective h)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.coeff_rename_mapDomain e e.injective,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
/-- Laurent pieces grow with the radius (proved). -/
theorem laurentPiece_mono (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb))
    {R R' : ℝ} (hRR : R ≤ R') (g : MvPolynomial (Fin G.n) Kb) (δ₀ : ℝ) :
    laurentPiece ch P V R g δ₀ ⊆ laurentPiece ch P V R' g δ₀ := by
  rintro w ⟨⟨⟨hz, he⟩, hrow⟩, hg⟩
  exact ⟨⟨⟨fun i => (hz i).trans hRR, he⟩, hrow⟩, hg⟩

/-! ## The Laurent piece as a mixed system (pieces (a), (b) of the plan) -/

/-- The zero set in `Ki^σ × B(0, 1)^M` of a finite set of mixed equations (polynomial in the base
coordinates `σ`, restricted series in the fibre coordinates `Fin M`). -/
def modelZero {σ : Type*} {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))))) :
    Set (σ ⊕ Fin M → Ki) :=
  {x | (∀ k, ‖x (Sum.inr k)‖ ≤ 1) ∧
    ∀ F ∈ Fs, evalMixed F (fun a => x (Sum.inl a)) (fun k => x (Sum.inr k)) = 0}

/-- The point of the mixed model over a point `x = (y, z)` of a Laurent piece: `(y, z / r, w)`
with the auxiliary coordinate `w = c_δ / g(e_{G'}(z))` of the manuscript (rescaled so that
`|w| ≤ 1`). -/
def modelPt (ch : Chart G) (g : MvPolynomial (Fin G.n) Kb) (r cδ : Ki)
    (x : ch.PIdx ⊕ Fin G.n → Ki) : ch.PIdx ⊕ Fin (G.n + 1) → Ki :=
  Sum.elim (fun a => x (Sum.inl a))
    (Fin.snoc (α := fun _ => Ki) (fun i => r⁻¹ * x (Sum.inr i))
      (cδ / evalKb g (G.expPt Ki (fun i => x (Sum.inr i)))))

/-- **The Laurent piece as a mixed system** (piece (a); proved in `Proofs/Sec7LaurentModel.lean`
as `laurent_model_aux`, with the periods from `Infra/KinfPeriods.lean`). For
`r, c_δ ∈ k^×`, the Laurent piece `Ŵ_{|r|} ∩ {|g(e_{G'}(z))| ≥ |c_δ|}` is, after the rescaling
`z = r z̃` and with the auxiliary coordinate `w̃ = c_δ / g(e_{G'}(z))`, the zero set in
`Ki^{PIdx} × B(0, 1)^{n + 1}` of finitely many mixed equations whose coefficients lie in a finite
extension of `k_∞`.

Proof. Let `f_1, …, f_t` generate the vanishing ideal of `V` (Hilbert basis theorem), so
`baseExt V` is their common zero set. The equations are
* `f_m(e_{G'}(r z̃)) = 0`: each `e_{ψ_i}(r z̃_i) = ∑_j c_{i,j} r^{q^j} z̃_i^{q^j}` is a restricted
  series on the unit disc because `e_{ψ_i}` is entire, and so is its composition with `f_m`;
  the evaluation of the composed series is `f_m(e_{G'}(r z̃))`;
* the rows of `[I | M'(y)] (r z̃) - Ω_Λ u = 0`, linear in `z̃` with polynomial coefficients in
  `y`;
* `w̃ · g(e_{G'}(r z̃)) - c_δ = 0`.
Given `|z̃| ≤ 1` and `|w̃| ≤ 1`, the last equation says `g(e_{G'}(r z̃)) ≠ 0`, `w̃ = c_δ / g(…)`
and `|g(e_{G'}(r z̃))| ≥ |c_δ|`; conversely `w̃ = c_δ / g(…)` has `|w̃| ≤ 1` on the piece; and
`|r z̃_i| ≤ |r|` iff `|z̃_i| ≤ 1`. Coefficients: they lie in the field generated over `k_∞` by
the coefficients of the `f_m`, of `g` and of the `ψ_i` (the `c_{i,j}` are rational expressions in
the latter, by the recursion defining `expCoeff`), the `ε_{λ,j}` (all in `k̄`, finitely many),
`r`, `c_δ ∈ k`, and the periods `ω_{λ,i}`. The periods are algebraic over `k_∞`: they are zeros
of the entire series `e_{ψ_λ}`, whose coefficients lie in a finite extension `L` of `k_∞`, and by
Weierstrass preparation the zeros of `e_{ψ_λ}` in a disc are the roots of a polynomial over a
finite extension of `L` (this is the `F_v ∋ ω_{λ,i}` of the manuscript, start of `sec:count`). -/
theorem laurent_model (V : Set (Fin G.n → Kb)) (P : PeriodData G Ki) (ch : Chart G)
    (g : MvPolynomial (Fin G.n) Kb) (r cδ : RatFunc Fq) (hr : r ≠ 0) (hcδ : cδ ≠ 0) :
    ∃ Fs : Finset (MvPolynomial ch.PIdx (polydiscRing Ki (fun _ : Fin (G.n + 1) => (1 : ℝ)))),
      IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F) ∧
      ∀ x : ch.PIdx ⊕ Fin (G.n + 1) → Ki, x ∈ modelZero Fs ↔
        pairPt ch (fun a => x (Sum.inl a))
            (fun i => algebraMap (RatFunc Fq) Ki r * x (Sum.inr (Fin.castSucc i))) ∈
          laurentPiece ch P V ‖algebraMap (RatFunc Fq) Ki r‖ g
            ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
        x (Sum.inr (Fin.last G.n)) = algebraMap (RatFunc Fq) Ki cδ /
          evalKb g (G.expPt Ki
            (fun i => algebraMap (RatFunc Fq) Ki r * x (Sum.inr (Fin.castSucc i)))) :=
  Sec7LaurentModel.laurent_model_aux G V P ch g r cδ hr hcδ

/-! ## The auxiliary coordinate as a convergent series (for `model_germ_transfer`) -/

section ModelGerm

variable [CompleteSpace Ki]

/-- Evaluation of an additive series `∑ a_m X_k^{Q^m}` (copy of `Sec7FibreCard.evalPS_addX`, which
lives downstream of this file). -/
theorem evalPS_addX_mg {M : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → Ki) (k : Fin M) (z : Fin M → Ki) :
    evalPS (addX Q a k) z = ∑' m, a m * z k ^ (Q ^ m) := by
  classical
  unfold evalPS
  have hinj : Function.Injective fun m : ℕ => Finsupp.single k (Q ^ m) := fun m m' h =>
    Nat.pow_right_injective hQ (Finsupp.single_injective k h)
  rw [← hinj.tsum_eq (f := fun e : Fin M →₀ ℕ =>
    MvPowerSeries.coeff e (addX Q a k) * e.prod fun i j => z i ^ j)]
  · refine tsum_congr fun m => ?_
    rw [coeff_addX_single Q hQ a k m, Finsupp.prod_single_index (by simp)]
  · intro e he
    by_contra h
    apply he
    show MvPowerSeries.coeff e (addX Q a k) * _ = 0
    rw [coeff_addX_of_not Q a k e (fun ⟨m, hm⟩ => h ⟨m, hm.symm⟩), zero_mul]

omit [CompleteSpace Ki] in
/-- `e_{φ_i}(X_i)` as a restricted series on the unit polydisc of `Ki^n`. -/
def expS1 (i : Fin G.n) : polydiscRing Ki (fun _ : Fin G.n => (1 : ℝ)) :=
  ⟨addX (G.φ i).Q0 (G.expCoeffC Ki i) i,
    addX_isRestricted_of_summable _ (two_le_Q0 (G.φ i)) _ i _ 1 (by simp) (by
      have := summable_expCoeff ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki))
        (1 : Ki)
      simp only [DrinfeldData.expCoeff_mapAlgHom, DrinfeldData.mapAlgHom_Q0,
        IsScalarTower.coe_toAlgHom'] at this
      simpa only [one_pow, mul_one, ProdModule.expCoeffC] using this)⟩

theorem evalPS_expS1 (i : Fin G.n) (z : Fin G.n → Ki) :
    evalPS ((expS1 G i : polydiscRing Ki (fun _ : Fin G.n => (1 : ℝ))) :
      MvPowerSeries (Fin G.n) Ki) z = G.expPt Ki z i := by
  rw [expS1, evalPS_addX_mg _ (two_le_Q0 (G.φ i))]
  rfl

omit [CompleteSpace Ki] in
/-- `g(e_{G'}(z₀) + e_{G'}(Z))` as a restricted series on the unit polydisc. -/
def uZ (g : MvPolynomial (Fin G.n) Kb) (z₀ : Fin G.n → Ki) :
    polydiscRing Ki (fun _ : Fin G.n => (1 : ℝ)) :=
  MvPolynomial.eval₂ ((algebraMap Ki _).comp (algebraMap Kb Ki))
    (fun i => algebraMap Ki _ (G.expPt Ki z₀ i) + expS1 G i) g

theorem evalPS_uZ (g : MvPolynomial (Fin G.n) Kb) (z₀ z : Fin G.n → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) :
    evalPS ((uZ G g z₀ : polydiscRing Ki (fun _ : Fin G.n => (1 : ℝ))) :
      MvPowerSeries (Fin G.n) Ki) z = evalKb g (G.expPt Ki (z₀ + z)) := by
  rw [evalPS_eq_restrictedEval₂ _ z hz, uZ, MvPolynomial.eval₂_comp_left, evalKb]
  congr 1
  · ext a
    simp only [RingHom.comp_apply, MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply]
  · funext i
    rw [Function.comp_apply, RingHom.map_add, MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply,
      ← evalPS_eq_restrictedEval₂ _ z hz, evalPS_expS1, ALProof.expPt_add G]
    rfl

omit [CompleteSpace Ki] in
/-- A polynomial as a convergent series. -/
def polyConv {τ : Type*} (P : MvPolynomial τ Ki) : convPS Ki τ :=
  ⟨(P : MvPowerSeries τ Ki), coe_mem_convPS P⟩

theorem evalPS_polyConv {τ : Type*} (P : MvPolynomial τ Ki) (v : τ → Ki) :
    evalPS ((polyConv P : convPS Ki τ) : MvPowerSeries τ Ki) v = MvPolynomial.eval v P :=
  evalPS_coe_poly' P v

omit [CompleteSpace Ki] in
theorem evalPS_neg_mg {τ : Type*} (f : MvPowerSeries τ Ki) (v : τ → Ki) :
    evalPS (-f) v = -evalPS f v := by
  unfold evalPS
  simp only [map_neg, neg_mul, tsum_neg]

end ModelGerm

/-- **Germ transfer from the mixed model** (piece (d), analytic part; proved by opus-zpl-f7b from
`Rigid.germIdeal_eq_comap_substConv'`, `Infra/ConvSubst.lean`).
Let `Z ⊆ Ki^{PIdx} × Ki^{n+1}` be the graph-like set of `laurent_model` (its points are the
`(y, z / r, c_δ / g(e_{G'}(z)))` for `(y, z)` in the Laurent piece `L`). At a point `x = (y₀, z₀)`
of `L` and for any `T ⊆ Ki^{PIdx}`, the germ of `Z ∩ p⁻¹(T)` at the model point `xm` is the
pull-back of the germ of `L ∩ p⁻¹(T)` at `x` along a surjection `α` of analytic local rings that
fixes the base variables.

Proof. `w(z) = c_δ / g(e_{G'}(z))` is analytic near `z₀` (`e_{G'}` is entire and
`g(e_{G'}(z₀)) ≠ 0`); put `ω(Z) = w(z₀ + Z) - w(z₀)` (no constant term). Let
`α(h)(Y, Z) = h(Y, Z / r, ω(Z))` and `β(f)(Y, Z̃, W̃) = f(Y, r Z̃)` (substitutions of convergent
series without constant term, `Rigid.substConv`). Then `α ∘ β = id`, so `α` is surjective, and `α`
fixes the base variables. `germIdeal xm (Z_T) ≤ α⁻¹(germIdeal x L_T)`: a generator `h` vanishing
on `Z_T` near `xm` gives `α(h)`, whose value at `(y, z) ∈ L_T` near `x` is the value of `h` at the
model point of `(y, z)`, which lies in `Z_T` near `xm`. Conversely, if `α(h) ∈ germIdeal x L_T` then
`β(α(h)) ∈ germIdeal xm Z_T` (`β` pulls back along `(y, z̃, w̃) ↦ (y, r z̃)`, which maps `Z_T` into
`L_T`) and `h - β(α(h)) = h(Y, Z̃, W̃) - h(Y, Z̃, ω(r Z̃))` is a multiple of `W̃ - ω(r Z̃)`, which
vanishes on `Z` near `xm` (on `Z`, `w̃ = w(r z̃)`). -/
theorem model_germ_transfer (V : Set (Fin G.n → Kb)) (P : PeriodData G Ki) (ch : Chart G)
    (g : MvPolynomial (Fin G.n) Kb) (r cδ : RatFunc Fq) (hr : r ≠ 0) (hcδ : cδ ≠ 0)
    (Z : Set (ch.PIdx ⊕ Fin (G.n + 1) → Ki))
    (hZ : ∀ x : ch.PIdx ⊕ Fin (G.n + 1) → Ki, x ∈ Z ↔
        pairPt ch (fun a => x (Sum.inl a))
            (fun i => algebraMap (RatFunc Fq) Ki r * x (Sum.inr (Fin.castSucc i))) ∈
          laurentPiece ch P V ‖algebraMap (RatFunc Fq) Ki r‖ g
            ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
        x (Sum.inr (Fin.last G.n)) = algebraMap (RatFunc Fq) Ki cδ /
          evalKb g (G.expPt Ki
            (fun i => algebraMap (RatFunc Fq) Ki r * x (Sum.inr (Fin.castSucc i)))))
    (T : Set (ch.PIdx → Ki)) (x : ch.PIdx ⊕ Fin G.n → Ki)
    (hx : x ∈ laurentPiece ch P V ‖algebraMap (RatFunc Fq) Ki r‖ g
      ‖algebraMap (RatFunc Fq) Ki cδ‖) :
    ∃ α : convPS Ki (ch.PIdx ⊕ Fin (G.n + 1)) →+* convPS Ki (ch.PIdx ⊕ Fin G.n),
      Function.Surjective α ∧
      α.comp (renameConv (K := Ki)
          (Function.Embedding.inl (α := ch.PIdx) (β := Fin (G.n + 1)))) =
        renameConv (K := Ki) (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n)) ∧
      germIdeal (modelPt G ch g (algebraMap (RatFunc Fq) Ki r) (algebraMap (RatFunc Fq) Ki cδ) x)
          (Z ∩ {x' | (fun a => x' (Sum.inl a)) ∈ T}) =
        (germIdeal x (laurentPiece ch P V ‖algebraMap (RatFunc Fq) Ki r‖ g
          ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩ {x' | (fun a => x' (Sum.inl a)) ∈ T})).comap α := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  classical
  set rK := algebraMap (RatFunc Fq) Ki r with hrK
  set cK := algebraMap (RatFunc Fq) Ki cδ with hcK
  have hrK0 : rK ≠ 0 := (map_ne_zero _).mpr hr
  have hcK0 : cK ≠ 0 := (map_ne_zero _).mpr hcδ
  set z₀ : Fin G.n → Ki := fun i => x (Sum.inr i) with hz₀
  have hg0 : evalKb g (G.expPt Ki z₀) ≠ 0 := by
    intro h0
    have h2 := hx.2
    rw [h0, norm_zero] at h2
    exact hcK0 (norm_le_zero_iff.mp h2)
  set w₀ := cK / evalKb g (G.expPt Ki z₀) with hw₀
  -- the series `u = g(e(z₀ + Z))` and its inverse
  set uS : convPS Ki (ch.PIdx ⊕ Fin G.n) :=
    renameConv (K := Ki) (Function.Embedding.inr (α := ch.PIdx) (β := Fin G.n))
      ⟨((uZ G g z₀ : polydiscRing Ki (fun _ : Fin G.n => (1 : ℝ))) :
        MvPowerSeries (Fin G.n) Ki), 1, one_pos, (uZ G g z₀).2⟩ with huSdef
  have huS_eval : ∀ v : ch.PIdx ⊕ Fin G.n → Ki, (∀ j, ‖v j‖ ≤ 1) →
      evalPS (uS : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) v =
        evalKb g (G.expPt Ki (z₀ + fun i => v (Sum.inr i))) := by
    intro v hv
    rw [huSdef]
    show evalPS (MvPowerSeries.rename (Function.Embedding.inr (α := ch.PIdx) (β := Fin G.n))
      ((uZ G g z₀ : polydiscRing Ki (fun _ : Fin G.n => (1 : ℝ))) :
        MvPowerSeries (Fin G.n) Ki)) v = _
    rw [evalPS_rename_emb]
    exact evalPS_uZ G g z₀ _ (fun k => hv _)
  have huS0 : MvPowerSeries.constantCoeff (uS : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) =
      evalKb g (G.expPt Ki z₀) := by
    rw [← evalPS_zero_pt, huS_eval 0 (fun j => by simp)]
    congr 2
    funext i
    simp
  have hu : IsUnit uS := convPS_isUnit_of_constantCoeff_ne_zero uS (by rw [huS0]; exact hg0)
  set uinv : convPS Ki (ch.PIdx ⊕ Fin G.n) := ↑(hu.unit⁻¹) with huinv
  have hmul : uS * uinv = 1 := hu.mul_val_inv
  have hcc_inv : MvPowerSeries.constantCoeff (uinv : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) =
      (evalKb g (G.expPt Ki z₀))⁻¹ := by
    have h1 := congrArg (fun f : convPS Ki (ch.PIdx ⊕ Fin G.n) =>
      MvPowerSeries.constantCoeff (f : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki)) hmul
    simp only [Subring.coe_mul, Subring.coe_one, map_mul, map_one, huS0] at h1
    exact eq_inv_of_mul_eq_one_right h1
  set ω : convPS Ki (ch.PIdx ⊕ Fin G.n) :=
    polyConv (MvPolynomial.C cK) * uinv - polyConv (MvPolynomial.C w₀) with hωdef
  have hω0 : MvPowerSeries.constantCoeff (ω : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = 0 := by
    have : (ω : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = MvPowerSeries.C cK * (uinv : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) -
        MvPowerSeries.C w₀ := by
      rw [hωdef]
      show ((MvPolynomial.C cK : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) * _ -
        ((MvPolynomial.C w₀ : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = _
      rw [MvPolynomial.coe_C, MvPolynomial.coe_C]
    rw [this, map_sub, map_mul, hcc_inv, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_C, hw₀, div_eq_mul_inv, sub_self]
  obtain ⟨ρu, hρu, huinvR⟩ := uinv.2
  set ρ₀ := min ρu 1 with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_min hρu one_pos
  have hω_eval : ∀ v : ch.PIdx ⊕ Fin G.n → Ki, (∀ j, ‖v j‖ ≤ ρ₀) →
      evalPS (ω : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) v =
        cK / evalKb g (G.expPt Ki (z₀ + fun i => v (Sum.inr i))) - w₀ := by
    intro v hv
    have hR1 : MvPowerSeries.IsRestricted (fun _ => ρ₀) (uinv : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) :=
      TauCeti.MvPowerSeries.isRestricted_of_le huinvR (fun _ => hρ₀pos.le)
        (fun _ => min_le_left _ _)
    have hRu : MvPowerSeries.IsRestricted (fun _ => ρ₀) (uS : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) :=
      TauCeti.MvPowerSeries.isRestricted_of_le (isRestricted_rename _ (uZ G g z₀).2)
        (fun _ => hρ₀pos.le) (fun _ => min_le_right _ _)
    have hRp : ∀ P : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki,
        MvPowerSeries.IsRestricted (fun _ => ρ₀) ((polyConv P : convPS Ki (ch.PIdx ⊕ Fin G.n)) :
          MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) := fun P => MvPolynomial.isRestricted _ P
    have hv1 : ∀ j, ‖v j‖ ≤ 1 := fun j => (hv j).trans (min_le_right _ _)
    have hprod : evalPS (uS : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) v * evalPS (uinv : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) v =
        1 := by
      rw [← evalPS_mul_of_isRestricted hRu hR1 v hv, ← Subring.coe_mul, hmul, Subring.coe_one]
      have h1 := evalPS_coe_poly' (1 : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) v
      simpa using h1
    have hinv : evalPS (uinv : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) v =
        (evalKb g (G.expPt Ki (z₀ + fun i => v (Sum.inr i))))⁻¹ := by
      rw [huS_eval v hv1] at hprod
      exact eq_inv_of_mul_eq_one_right hprod
    rw [hωdef]
    show evalPS (((polyConv (MvPolynomial.C cK) : convPS Ki (ch.PIdx ⊕ Fin G.n)) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) *
      (uinv : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) - ((polyConv (MvPolynomial.C w₀) : convPS Ki (ch.PIdx ⊕ Fin G.n)) :
        MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki)) v = _
    rw [sub_eq_add_neg, evalPS_add_of_isRestricted ((hRp _).mul hR1) (hRp _).neg v hv, evalPS_neg_mg,
      evalPS_mul_of_isRestricted (hRp _) hR1 v hv, evalPS_polyConv, evalPS_polyConv, hinv,
      MvPolynomial.eval_C, MvPolynomial.eval_C, div_eq_mul_inv, sub_eq_add_neg]
  -- the substitution `α(h)(Y, Z) = h(Y, Z / r, ω(Z))`
  set a : ch.PIdx ⊕ Fin (G.n + 1) → convPS Ki (ch.PIdx ⊕ Fin G.n) :=
    Sum.elim (fun p => polyConv (MvPolynomial.X (Sum.inl p)))
      (Fin.snoc (α := fun _ => convPS Ki (ch.PIdx ⊕ Fin G.n))
        (fun i => polyConv (MvPolynomial.C rK⁻¹ * MvPolynomial.X (Sum.inr i))) ω) with hadef
  have ha_inl : ∀ p, a (Sum.inl p) = polyConv (MvPolynomial.X (Sum.inl p)) := fun p => rfl
  have ha_cs : ∀ i : Fin G.n, a (Sum.inr (Fin.castSucc i)) =
      polyConv (MvPolynomial.C rK⁻¹ * MvPolynomial.X (Sum.inr i)) := fun i => by
    rw [hadef, Sum.elim_inr, Fin.snoc_castSucc]
  have ha_last : a (Sum.inr (Fin.last G.n)) = ω := by
    rw [hadef, Sum.elim_inr, Fin.snoc_last]
  have ha0 : ∀ j, MvPowerSeries.constantCoeff (a j : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = 0 := by
    rintro (p | k)
    · rw [ha_inl]
      show MvPowerSeries.constantCoeff
        ((MvPolynomial.X (Sum.inl p) : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = 0
      rw [MvPolynomial.coe_X, MvPowerSeries.constantCoeff_X]
    · induction k using Fin.lastCases with
      | last => rw [ha_last]; exact hω0
      | cast i =>
        rw [ha_cs]
        show MvPowerSeries.constantCoeff ((MvPolynomial.C rK⁻¹ * MvPolynomial.X (Sum.inr i) :
          MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = 0
        rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, map_mul,
          MvPowerSeries.constantCoeff_X, mul_zero]
  have hsa : MvPowerSeries.HasSubst (fun j => (a j : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  -- the right inverse `β(f)(Y, Z̃, W̃) = f(Y, r Z̃)`
  set b : ch.PIdx ⊕ Fin G.n → convPS Ki (ch.PIdx ⊕ Fin (G.n + 1)) :=
    Sum.elim (fun p => polyConv (MvPolynomial.X (Sum.inl p)))
      (fun i => polyConv (MvPolynomial.C rK * MvPolynomial.X (Sum.inr (Fin.castSucc i))))
    with hbdef
  have hb0 : ∀ j, MvPowerSeries.constantCoeff (b j : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki) = 0 := by
    rintro (p | i)
    · show MvPowerSeries.constantCoeff
        ((MvPolynomial.X (Sum.inl p) : MvPolynomial (ch.PIdx ⊕ Fin (G.n + 1)) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki) = 0
      rw [MvPolynomial.coe_X, MvPowerSeries.constantCoeff_X]
    · show MvPowerSeries.constantCoeff ((MvPolynomial.C rK *
        MvPolynomial.X (Sum.inr (Fin.castSucc i)) : MvPolynomial (ch.PIdx ⊕ Fin (G.n + 1)) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki) = 0
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, map_mul,
        MvPowerSeries.constantCoeff_X, mul_zero]
  have hsb : MvPowerSeries.HasSubst (fun j => (b j : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero hb0
  have hab : ∀ j, MvPowerSeries.subst (fun j => (a j : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki))
      (b j : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki) = MvPowerSeries.X j := by
    rintro (p | i)
    · show MvPowerSeries.subst _
        ((MvPolynomial.X (Sum.inl p) : MvPolynomial (ch.PIdx ⊕ Fin (G.n + 1)) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki) = _
      rw [MvPolynomial.coe_X, MvPowerSeries.subst_X hsa, ha_inl]
      show ((MvPolynomial.X (Sum.inl p) : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = _
      rw [MvPolynomial.coe_X]
    · show MvPowerSeries.subst _ ((MvPolynomial.C rK *
        MvPolynomial.X (Sum.inr (Fin.castSucc i)) : MvPolynomial (ch.PIdx ⊕ Fin (G.n + 1)) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin (G.n + 1)) Ki) = _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X,
        ← MvPowerSeries.coe_substAlgHom hsa, map_mul, MvPowerSeries.substAlgHom_X,
        MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_C, ha_cs]
      show _ * ((MvPolynomial.C rK⁻¹ * MvPolynomial.X (Sum.inr i) : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) :
        MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ hrK0, map_one, one_mul]
  have hsurj : Function.Surjective (substConv' a ha0) := by
    intro f
    refine ⟨substConv' b hb0 f, Subtype.ext ?_⟩
    rw [coe_substConv', coe_substConv', MvPowerSeries.subst_comp_subst_apply hsb hsa]
    simp_rw [hab]
    exact subst_X_self _
  have hbase : (substConv' a ha0).comp (renameConv (K := Ki)
      (Function.Embedding.inl (α := ch.PIdx) (β := Fin (G.n + 1)))) =
      renameConv (K := Ki) (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n)) := by
    refine RingHom.ext fun f => Subtype.ext ?_
    rw [RingHom.comp_apply, coe_substConv']
    show MvPowerSeries.subst _ (MvPowerSeries.rename
        (Function.Embedding.inl (α := ch.PIdx) (β := Fin (G.n + 1))) (f : MvPowerSeries ch.PIdx Ki)) =
      MvPowerSeries.rename (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))
        (f : MvPowerSeries ch.PIdx Ki)
    conv_lhs => rw [MvPowerSeries.rename_eq_subst]
    conv_rhs => rw [MvPowerSeries.rename_eq_subst]
    rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp _) hsa]
    congr 1
    funext p
    simp only [Function.comp_apply, Function.Embedding.inl_apply]
    rw [MvPowerSeries.subst_X hsa, ha_inl]
    show ((MvPolynomial.X (Sum.inl p) : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = _
    rw [MvPolynomial.coe_X]
  refine ⟨substConv' a ha0, hsurj, hbase, ?_⟩
  -- the maps `φ = modelPt`, `ψ(y, z̃, w̃) = (y, r z̃)` and the germ transfer
  set ψ : (ch.PIdx ⊕ Fin (G.n + 1) → Ki) → (ch.PIdx ⊕ Fin G.n → Ki) := fun m =>
    Sum.elim (fun p => m (Sum.inl p)) (fun i => rK * m (Sum.inr (Fin.castSucc i))) with hψdef
  have hmp_cs : ∀ (x' : ch.PIdx ⊕ Fin G.n → Ki) (i : Fin G.n),
      modelPt G ch g rK cK x' (Sum.inr (Fin.castSucc i)) = rK⁻¹ * x' (Sum.inr i) := by
    intro x' i
    simp only [modelPt, Sum.elim_inr, Fin.snoc_castSucc]
  have hmp_last : ∀ x' : ch.PIdx ⊕ Fin G.n → Ki,
      modelPt G ch g rK cK x' (Sum.inr (Fin.last G.n)) =
        cK / evalKb g (G.expPt Ki (fun i => x' (Sum.inr i))) := by
    intro x'
    simp only [modelPt, Sum.elim_inr, Fin.snoc_last]
  have hmp_inl : ∀ (x' : ch.PIdx ⊕ Fin G.n → Ki) (p : ch.PIdx),
      modelPt G ch g rK cK x' (Sum.inl p) = x' (Sum.inl p) := fun x' p => rfl
  have hrz : ∀ x' : ch.PIdx ⊕ Fin G.n → Ki,
      (fun i => rK * modelPt G ch g rK cK x' (Sum.inr (Fin.castSucc i))) =
        fun i => x' (Sum.inr i) := by
    intro x'
    funext i
    rw [hmp_cs, mul_inv_cancel_left₀ hrK0]
  have hpair : ∀ x' : ch.PIdx ⊕ Fin G.n → Ki,
      pairPt ch (fun a => x' (Sum.inl a)) (fun i => x' (Sum.inr i)) = x' := by
    intro x'
    funext j
    rcases j with p | i <;> rfl
  refine germIdeal_eq_comap_substConv' _ x _ _ a ha0 (modelPt G ch g rK cK) ψ
    ⟨ρ₀, hρ₀pos, fun v hv => ?_⟩ (fun ε hε => ?_) (fun x' hx' => ?_) (fun m hm => ?_)
    (fun m hm => ?_)
  · -- `a(v)` are the centred coordinates of `φ(x + v)`
    rintro (p | k)
    · rw [ha_inl, evalPS_polyConv, MvPolynomial.eval_X, hmp_inl, hmp_inl, Pi.add_apply,
        add_sub_cancel_left]
    · induction k using Fin.lastCases with
      | last =>
        rw [ha_last, hω_eval v hv, hmp_last, hmp_last]
        rfl
      | cast i =>
        rw [ha_cs, evalPS_polyConv, hmp_cs, hmp_cs, Pi.add_apply]
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
  · -- continuity of `ψ` at the model point
    have hne : ‖rK‖ + 1 ≠ 0 := by positivity
    refine ⟨ε / (‖rK‖ + 1), by positivity, fun m hm j => ?_⟩
    have hδε : ε / (‖rK‖ + 1) ≤ ε :=
      div_le_self hε.le (by linarith [norm_nonneg rK])
    rcases j with p | i
    · have h1 := hm (Sum.inl p)
      rw [hmp_inl] at h1
      exact h1.trans hδε
    · have h1 := hm (Sum.inr (Fin.castSucc i))
      rw [hmp_cs] at h1
      have heq : ψ m (Sum.inr i) - x (Sum.inr i) =
          rK * (m (Sum.inr (Fin.castSucc i)) - rK⁻¹ * x (Sum.inr i)) := by
        rw [hψdef]
        simp only [Sum.elim_inr]
        rw [mul_sub, mul_inv_cancel_left₀ hrK0]
      rw [heq, norm_mul]
      calc ‖rK‖ * ‖m (Sum.inr (Fin.castSucc i)) - rK⁻¹ * x (Sum.inr i)‖
          ≤ ‖rK‖ * (ε / (‖rK‖ + 1)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ (‖rK‖ + 1) * (ε / (‖rK‖ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := by field_simp
  · -- `φ` maps the Laurent piece into the model
    refine ⟨(hZ _).mpr ⟨?_, ?_⟩, hx'.2⟩
    · rw [hrz]
      show pairPt ch (fun a => x' (Sum.inl a)) (fun i => x' (Sum.inr i)) ∈ _
      rw [hpair]
      exact hx'.1
    · rw [hrz, hmp_last]
  · -- `ψ` maps the model into the Laurent piece
    exact ⟨((hZ m).mp hm.1).1, hm.2⟩
  · -- `φ ∘ ψ = id` on the model
    have hZm := ((hZ m).mp hm.1).2
    funext j
    rcases j with p | k
    · rfl
    · induction k using Fin.lastCases with
      | last =>
        rw [hmp_last, hZm]
        rfl
      | cast i =>
        rw [hmp_cs, hψdef]
        simp only [Sum.elim_inr]
        rw [inv_mul_cancel_left₀ hrK0]

/-! ## The strata of a finite mixed system over a ball (piece (c)) -/

/-! ### Inputs: the good locus of a stratum and the monic germ equations -/

/-- **Monic germ equations** (proved). If `Z = modelZero Fs` is finite over the
ball `U = B(c, η)` (`FinAt`), then at every point `x ∈ Z` over `U` and for every fibre coordinate
`z_k` the germ ideal of `Z ∩ p⁻¹(U)` at `x` contains a series in `(y, z_k)` alone that is regular in
`z_k`. Proof: `Sec7FinitePres.monicEqs_of_finAt` gives a monic `h_k(T) ∈ Ki⟨(y - c)/η⟩[T]` with
`h_k(y, z_k) = 0` on `Z ∩ p⁻¹(U)`; recentred at `x`, `h_k(y_x + Y, z_{x,k} + Z)` is convergent
(`restrictedTranslate`) and vanishes on `Z ∩ p⁻¹(U)` near `x` (`mem_germIdeal_of_vanish`), and at
`Y = 0` it is the monic polynomial `h_k(y_x, z_{x,k} + Z) ≠ 0`, hence regular in `Z`. -/
theorem monic_germ {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (e : σ ≃ Fin (Fintype.card σ)) (c : σ → RatFunc Fq) (η : ℝ)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η))
    (x : σ ⊕ Fin M → Ki) (hx : x ∈ modelZero Fs)
    (hxU : (fun a => x (Sum.inl a)) ∈
      polydisc (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)) (k : Fin M) :
    ∃ (g : convPS Ki (Option σ)) (s : ℕ), IsRegularY (g : MvPowerSeries (Option σ) Ki) s ∧
      renameConv (K := Ki) (optEmb k) g ∈ germIdeal x (modelZero Fs ∩
        {x' | (fun a => x' (Sum.inl a)) ∈
          polydisc (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)}) := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨hη, -⟩ := id hfin
  obtain ⟨c₁, hmon⟩ := Sec7FinitePres.monicEqs_of_finAt _ _ hfin
  obtain ⟨h, hmonic, -, hvan⟩ := hmon k
  have hfact : Fact (0 < η) := ⟨hη⟩
  set a : Fin (Fintype.card σ) → Ki := fun i =>
    x (Sum.inl (e.symm i)) - algebraMap (RatFunc Fq) Ki (c (e.symm i)) with ha_def
  have ha : ∀ i, ‖a i‖ ≤ (fun _ : Fin (Fintype.card σ) => η) i := fun i => hxU (e.symm i)
  set T : ℕ → polydiscRing Ki (fun _ : Fin (Fintype.card σ) => η) := fun j =>
    TauCeti.MvPowerSeries.restrictedTranslate a ha (h.coeff j) with hT
  set b : ℕ → MvPowerSeries σ Ki := fun j =>
    MvPowerSeries.rename e.symm.toEmbedding (T j : MvPowerSeries (Fin (Fintype.card σ)) Ki)
    with hb
  set xk := x (Sum.inr k) with hxk
  set r : ℝ := min η 1 with hr_def
  have hr : 0 < r := lt_min hη one_pos
  -- the series `∑_j b_j(Y) (x_k + Z)^j` in the Tate algebra of radius `r`
  set Rr := MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : Option σ => r) with hRr
  have hA : ∀ j, MvPowerSeries.rename (Function.Embedding.some (α := σ)) (b j) ∈ Rr := fun j =>
    isRestricted_rename _ (isRestricted_rename _ (TauCeti.MvPowerSeries.isRestricted_of_le (T j).2
      (fun _ => hr.le) (fun _ => min_le_left _ _)))
  have hPeq : (((MvPolynomial.C xk + MvPolynomial.X none : MvPolynomial (Option σ) Ki)) :
      MvPowerSeries (Option σ) Ki) = MvPowerSeries.C xk + MvPowerSeries.X none := by
    simp [MvPolynomial.coe_add, MvPolynomial.coe_C, MvPolynomial.coe_X]
  have hP : (MvPowerSeries.C xk + MvPowerSeries.X none : MvPowerSeries (Option σ) Ki) ∈ Rr := by
    rw [← hPeq]
    exact MvPolynomial.isRestricted _ _
  set Gt : Rr := ∑ j ∈ Finset.range (h.natDegree + 1),
    (⟨_, hA j⟩ : Rr) * (⟨_, hP⟩ : Rr) ^ j with hGt
  have hGcoe : (Gt : MvPowerSeries (Option σ) Ki) = ∑ j ∈ Finset.range (h.natDegree + 1),
      MvPowerSeries.rename (Function.Embedding.some (α := σ)) (b j) *
        (MvPowerSeries.C xk + MvPowerSeries.X none) ^ j := by
    simp only [hGt, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  have hbd : MvPowerSeries.constantCoeff (b h.natDegree) = 1 := by
    simp only [hb, hT, hmonic.coeff_natDegree, map_one, OneMemClass.coe_one,
      MvPowerSeries.constantCoeff_one]
  obtain ⟨s, hs⟩ := Rigid.exists_isRegularY_of_monic b xk h.natDegree hbd
  refine ⟨⟨Gt, r, hr, Gt.2⟩, s, by rw [hGcoe]; exact hs, ?_⟩
  refine Rigid.mem_germIdeal_of_vanish x _ _ r hr (isRestricted_rename _ Gt.2) fun x' hx' hxr => ?_
  show evalPS (MvPowerSeries.rename (optEmb k) (Gt : MvPowerSeries (Option σ) Ki)) (x' - x) = 0
  rw [Rigid.evalPS_rename_emb]
  set w : Option σ → Ki := (x' - x) ∘ optEmb k with hw_def
  have hw : ∀ o, ‖w o‖ ≤ r := fun o => hxr _
  let ev : Rr →+* Ki :=
    { toFun := fun f => evalPS (f : MvPowerSeries (Option σ) Ki) w
      map_one' := by
        have := Rigid.evalPS_coe_poly' (1 : MvPolynomial (Option σ) Ki) w
        simpa using this
      map_mul' := fun f g => by
        rw [Subring.coe_mul]; exact Rigid.evalPS_mul_of_isRestricted f.2 g.2 w hw
      map_zero' := by simpa using Rigid.evalPS_zero_series w
      map_add' := fun f g => by
        rw [Subring.coe_add]; exact Rigid.evalPS_add_of_isRestricted f.2 g.2 w hw }
  have hev : evalPS (Gt : MvPowerSeries (Option σ) Ki) w = ev Gt := rfl
  have hevA : ∀ j, ev ⟨_, hA j⟩ = evalPS ((h.coeff j : polydiscRing Ki
      (fun _ : Fin (Fintype.card σ) => η)) : MvPowerSeries (Fin (Fintype.card σ)) Ki)
      (fun i => x' (Sum.inl (e.symm i)) - algebraMap (RatFunc Fq) Ki (c (e.symm i))) := by
    intro j
    show evalPS (MvPowerSeries.rename _ (MvPowerSeries.rename _ _)) w = _
    rw [Rigid.evalPS_rename_emb, Rigid.evalPS_rename_emb]
    refine (Rigid.evalPS_restrictedTranslate a ha (h.coeff j) (fun i => w (some (e.symm i)))
      (fun i => (hw _).trans (min_le_left _ _))).trans ?_
    congr 1
    funext i
    simp only [ha_def, hw_def, Pi.add_apply, Function.comp_apply, Pi.sub_apply, optEmb,
      Function.Embedding.coeFn_mk, Option.elim, Equiv.coe_toEmbedding,
      Function.Embedding.some_apply]
    ring
  have hevP : ev ⟨_, hP⟩ = x' (Sum.inr k) := by
    show evalPS (MvPowerSeries.C xk + MvPowerSeries.X none) w = _
    rw [← hPeq, Rigid.evalPS_coe_poly']
    simp only [map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, hw_def, Function.comp_apply,
      Pi.sub_apply, optEmb, Function.Embedding.coeFn_mk, Option.elim, hxk]
    ring
  rw [hev, hGt, map_sum]
  simp only [map_mul, map_pow, hevA, hevP]
  refine hvan (fun i => x' (Sum.inl (e.symm i))) (fun m => x' (Sum.inr m)) (fun i => hx'.2 _)
    (fun m => hx'.1.1 m) ?_
  intro F hF
  obtain ⟨F₀, hF₀, rfl⟩ := Finset.mem_map.mp hF
  rw [Function.Embedding.coeFn_mk, evalMixed_rename]
  simpa only [Equiv.symm_apply_apply] using hx'.1.2 F₀ hF₀

/-! ### Proved glue -/

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
theorem isOverFiniteKinf_union {S T : Set Ki} (hS : IsOverFiniteKinf Fq Ki S)
    (hT : IsOverFiniteKinf Fq Ki T) : IsOverFiniteKinf Fq Ki (S ∪ T) := by
  classical
  obtain ⟨s, hs, hS⟩ := hS
  obtain ⟨t, ht, hT⟩ := hT
  refine ⟨s ∪ t, fun x hx => ?_, Set.union_subset (hS.trans ?_) (hT.trans ?_)⟩
  · rcases Finset.mem_union.mp hx with h | h
    · exact hs x h
    · exact ht x h
  · exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))
  · exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
theorem coeffSet_union {σ : Type*} (S T : Set (MvPowerSeries σ Ki)) :
    coeffSet (S ∪ T) = coeffSet S ∪ coeffSet T := by
  ext a
  simp only [coeffSet, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg | hg, e, rfl⟩
    · exact Or.inl ⟨g, hg, e, rfl⟩
    · exact Or.inr ⟨g, hg, e, rfl⟩
  · rintro (⟨g, hg, e, rfl⟩ | ⟨g, hg, e, rfl⟩)
    · exact ⟨g, Or.inl hg, e, rfl⟩
    · exact ⟨g, Or.inr hg, e, rfl⟩

omit [CinfField Fq Ki] in
/-- Elements of the ideal of the Tate algebra generated by `H` vanish on `V(H)`. -/
theorem eval_eq_zero_of_mem_span [CompleteSpace Ki] {σ : Type*} [Fintype σ] (c' : σ → Ki) (η : ℝ)
    (H : Set (MvPowerSeries σ Ki)) (y : σ → Ki) (hy : y ∈ anSetAt c' (fun _ => η) H)
    (t : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η))
    (ht : t ∈ Ideal.span {t : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η) |
      (t : MvPowerSeries σ Ki) ∈ H}) :
    evalPS (t : MvPowerSeries σ Ki) (y - c') = 0 := by
  induction ht using Submodule.span_induction with
  | mem g hg => exact hy.2 _ hg
  | zero => exact Rigid.evalPS_zero_series _
  | add g h _ _ ihg ihh =>
    rw [Subring.coe_add, Rigid.evalPS_add_of_isRestricted g.2 h.2 (y - c') (fun i => hy.1 i), ihg, ihh,
      add_zero]
  | smul a g _ ihg =>
    rw [smul_eq_mul, Subring.coe_mul, Rigid.evalPS_mul_of_isRestricted a.2 g.2 (y - c') (fun i => hy.1 i),
      ihg, mul_zero]

omit [CinfField Fq Ki] in
/-- A strictly smaller zero set gives a strictly larger ideal of the Tate algebra. -/
theorem span_lt_of_anSetAt_ne [CompleteSpace Ki] {σ : Type*} [Fintype σ] (c' : σ → Ki) (η : ℝ)
    (H H' : Set (MvPowerSeries σ Ki)) (hH' : ∀ h ∈ H', MvPowerSeries.IsRestricted (fun _ => η) h)
    (hne : anSetAt c' (fun _ => η) (H ∪ H') ≠ anSetAt c' (fun _ => η) H) :
    Ideal.span {t : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η) |
        (t : MvPowerSeries σ Ki) ∈ H} <
      Ideal.span {t : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η) |
        (t : MvPowerSeries σ Ki) ∈ H ∪ H'} := by
  refine lt_of_le_of_ne (Ideal.span_mono fun t ht => Or.inl ht) fun heq => hne ?_
  refine Set.Subset.antisymm (anSetAt_mono Set.subset_union_left) fun y hy => ⟨hy.1, ?_⟩
  rintro g (hg | hg)
  · exact hy.2 g hg
  · have hmem : (⟨g, hH' g hg⟩ : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)) ∈
        Ideal.span {t : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η) |
          (t : MvPowerSeries σ Ki) ∈ H ∪ H'} := Ideal.subset_span (Or.inr hg)
    rw [← heq] at hmem
    exact eval_eq_zero_of_mem_span c' η H y hy _ hmem

omit [CinfField Fq Ki] in
/-- The germ of `X` lies over the germ of `S` when `p(X) ⊆ S`. -/
theorem germIdeal_le_comap_inl [CompleteSpace Ki] {σ τ : Type*} (S : Set (σ → Ki)) (X : Set (σ ⊕ τ → Ki))
    (hX : ∀ x' ∈ X, (fun a => x' (Sum.inl a)) ∈ S) (x : σ ⊕ τ → Ki) :
    germIdeal (fun a => x (Sum.inl a)) S ≤
      (germIdeal x X).comap (renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := τ))) := by
  refine Ideal.span_le.mpr ?_
  rintro g ⟨r, hr, hg, hv⟩
  show renameConv _ g ∈ germIdeal x X
  refine Rigid.mem_germIdeal_of_vanish x X _ r hr (isRestricted_rename _ hg) fun x' hx' hxr => ?_
  show evalPS (MvPowerSeries.rename _ (g : MvPowerSeries σ Ki)) (x' - x) = 0
  rw [Rigid.evalPS_rename_emb]
  exact hv _ (hX x' hx') fun a => hxr (Sum.inl a)

/-- **The germ data of `lem:dominance` from the good locus** (proved): the dimension statement of
`good_locus_core`, lying over (`germIdeal_le_comap_inl`) and finiteness (`Rigid.finite_of_regular`
with the monic germ equations of `monic_germ`). -/
theorem germFinOver_of_core {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (e : σ ≃ Fin (Fintype.card σ)) (c : σ → RatFunc Fq) (η : ℝ)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η))
    (S : Set (σ → Ki))
    (hS : S ⊆ polydisc (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η))
    (x : σ ⊕ Fin M → Ki) (hx : x ∈ modelZero Fs) (hxS : (fun a => x (Sum.inl a)) ∈ S) (s' : ℕ)
    (hdim : ∀ 𝔮 ∈ (germIdeal x (modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈ S})).minimalPrimes,
      germDim 𝔮 = s') :
    GermFinOver S (modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈ S}) x s' := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  set X := modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈ S} with hXdef
  set I := germIdeal x X with hI
  have hfinI : ((Ideal.Quotient.mk I).comp
      (renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := Fin M)))).Finite := by
    have hmon := fun k => monic_germ Fs e c η hfin x hx (hS hxS) k
    choose g s hreg hmem using hmon
    refine Rigid.finite_of_regular M I g s hreg fun k => ?_
    refine Rigid.germIdeal_antitone x ?_ (hmem k)
    exact fun x' hx' => ⟨hx'.1, hS hx'.2⟩
  refine ⟨Rigid.germIdeal_ne_top x X ⟨hx, hxS⟩, fun 𝔮 h𝔮 => ⟨hdim 𝔮 h𝔮, ?_, ?_⟩⟩
  · exact (germIdeal_le_comap_inl S X (fun x' hx' => hx'.2) x).trans
      (Ideal.comap_mono h𝔮.1.2)
  · have hle : I ≤ 𝔮 := h𝔮.1.2
    have h1 : ((Ideal.Quotient.mk 𝔮).comp
        (renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := Fin M)))).Finite := by
      have := (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)).comp hfinI
      rwa [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk] at this
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk _)
    rw [Ideal.quotientMap_comp_mk]
    exact h1

/-! ### Germs of finite unions and of closed sets (proved) -/

omit [CinfField Fq Ki] in
/-- The product of the germ ideals of `A` and `B` lies in the germ ideal of `A ∪ B`. -/
theorem germIdeal_mul_le_union [CompleteSpace Ki] {σ : Type*} [Fintype σ] (p : σ → Ki)
    (A B : Set (σ → Ki)) : germIdeal p A * germIdeal p B ≤ germIdeal p (A ∪ B) := by
  rw [Rigid.germIdeal, Rigid.germIdeal, Ideal.span_mul_span]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨g, ⟨r, hr, hg, hgv⟩, h, ⟨r', hr', hh, hhv⟩, rfl⟩
  have hr0 : 0 < min r r' := lt_min hr hr'
  have hg' := TauCeti.MvPowerSeries.isRestricted_of_le hg (fun _ => hr0.le)
    (fun _ => min_le_left _ _)
  have hh' := TauCeti.MvPowerSeries.isRestricted_of_le hh (fun _ => hr0.le)
    (fun _ => min_le_right _ _)
  refine Rigid.mem_germIdeal_of_vanish p _ _ (min r r') hr0 (hg'.mul hh') fun x hx hxp => ?_
  show evalPS ((g : MvPowerSeries σ Ki) * (h : MvPowerSeries σ Ki)) (x - p) = 0
  rw [Rigid.evalPS_mul_of_isRestricted hg' hh' (x - p) (fun i => hxp i)]
  rcases hx with hx | hx
  · rw [hgv x hx fun i => (hxp i).trans (min_le_left _ _), zero_mul]
  · rw [hhv x hx fun i => (hxp i).trans (min_le_right _ _), mul_zero]

omit [CinfField Fq Ki] in
/-- A minimal prime of the germ ideal of `A ∪ B` is a minimal prime of the germ ideal of `A` or
of `B`. -/
theorem mem_minimalPrimes_of_union [CompleteSpace Ki] {σ : Type*} [Fintype σ] (p : σ → Ki)
    (A B : Set (σ → Ki)) (𝔮 : Ideal (convPS Ki σ))
    (h : 𝔮 ∈ (germIdeal p (A ∪ B)).minimalPrimes) :
    𝔮 ∈ (germIdeal p A).minimalPrimes ∨ 𝔮 ∈ (germIdeal p B).minimalPrimes := by
  have hprime : 𝔮.IsPrime := h.1.1
  have key : ∀ C : Set (σ → Ki), C ⊆ A ∪ B → germIdeal p C ≤ 𝔮 →
      𝔮 ∈ (germIdeal p C).minimalPrimes := by
    intro C hC hle
    obtain ⟨𝔭, h𝔭, h𝔭q⟩ := Ideal.exists_minimalPrimes_le hle
    have : 𝔮 ≤ 𝔭 := h.2 ⟨h𝔭.1.1, (germIdeal_antitone p hC).trans h𝔭.1.2⟩ h𝔭q
    rwa [le_antisymm this h𝔭q]
  rcases hprime.mul_le.mp ((germIdeal_mul_le_union p A B).trans h.1.2) with hA | hB
  · exact Or.inl (key A Set.subset_union_left hA)
  · exact Or.inr (key B Set.subset_union_right hB)

omit [CinfField Fq Ki] in
/-- The germ ideal of the empty set is `⊤`. -/
theorem germIdeal_empty [CompleteSpace Ki] {σ : Type*} (p : σ → Ki) : germIdeal p (∅ : Set (σ → Ki)) = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Rigid.mem_germIdeal_of_vanish p ∅ 1 1 one_pos
    (MvPowerSeries.isRestricted_one _) fun _ hx => hx.elim)

omit [CinfField Fq Ki] in
/-- A minimal prime of the germ ideal of a finite union is a minimal prime of the germ ideal of
one of the sets. -/
theorem mem_minimalPrimes_of_iUnion [CompleteSpace Ki] {σ : Type*} [Fintype σ] (p : σ → Ki)
    {m : ℕ} (C : Fin m → Set (σ → Ki)) (𝔮 : Ideal (convPS Ki σ))
    (h : 𝔮 ∈ (germIdeal p (⋃ i, C i)).minimalPrimes) :
    ∃ i, 𝔮 ∈ (germIdeal p (C i)).minimalPrimes := by
  induction m with
  | zero =>
    have h0 : (⋃ i, C i) = ∅ := Set.iUnion_of_empty C
    rw [h0, germIdeal_empty] at h
    exact absurd (top_le_iff.mp h.1.2) h.1.1.ne_top
  | succ m ih =>
    have hU : (⋃ i, C i) = C 0 ∪ ⋃ i : Fin m, C i.succ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    rw [hU] at h
    rcases mem_minimalPrimes_of_union p _ _ 𝔮 h with h0 | h1
    · exact ⟨0, h0⟩
    · obtain ⟨i, hi⟩ := ih (fun i => C i.succ) h1
      exact ⟨i.succ, hi⟩

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
/-- An open set contains a polydisc of positive radius about each of its points. -/
theorem exists_polydisc_subset {σ : Type*} [Fintype σ] {O : Set (σ → Ki)} (hO : IsOpen O)
    {p : σ → Ki} (hp : p ∈ O) : ∃ r : ℝ, 0 < r ∧ polydisc p (fun _ => r) ⊆ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO p hp
  refine ⟨ε / 2, half_pos hε, fun x hx => hball ?_⟩
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun i => ?_) (half_lt_self hε)
  rw [dist_eq_norm]
  exact hx i

omit [CinfField Fq Ki] in
/-- If the germ ideal of a closed set at `p` is proper, then `p` lies in the set. -/
theorem mem_of_germIdeal_ne_top [CompleteSpace Ki] {σ : Type*} [Fintype σ] (p : σ → Ki) {C : Set (σ → Ki)}
    (hC : IsClosed C) (h : germIdeal p C ≠ ⊤) : p ∈ C := by
  by_contra hp
  obtain ⟨r, hr, hsub⟩ := exists_polydisc_subset hC.isOpen_compl hp
  exact h ((Ideal.eq_top_iff_one _).mpr (Rigid.mem_germIdeal_of_vanish p C 1 r hr
    (MvPowerSeries.isRestricted_one _) fun x hx hxp => absurd hx (hsub hxp)))

/-! ### Analytic sets over a finite extension of `k_∞` -/

omit [CinfField Fq Ki] in
/-- A restricted series is continuous on its polydisc (uniform limit of polynomials). -/
theorem continuousOn_evalPS_fin [CompleteSpace Ki] {k : ℕ} {η : ℝ} (hη : 0 < η)
    (g : MvPowerSeries (Fin k) Ki) (hg : MvPowerSeries.IsRestricted (fun _ => η) g) :
    ContinuousOn (fun y => evalPS g y) {y : Fin k → Ki | ∀ i, ‖y i‖ ≤ η} := by
  have : Fact (0 < η) := ⟨hη⟩
  set G : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : Fin k => η) := ⟨g, hg⟩
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨P, hP⟩ := Metric.denseRange_iff.mp
    (TauCeti.MvPowerSeries.denseRange_polynomialToRestricted (R := Ki)
      (c := fun _ : Fin k => η)) G ε hε
  refine ⟨fun y => MvPolynomial.eval y P, (MvPolynomial.continuous_eval P).continuousOn,
    fun y hy => hεu ?_⟩
  rw [dist_eq_norm]
  have h1 : evalPS g y = MvPowerSeries.restrictedEval₂ (RingHom.id Ki) y (fun _ => le_refl _) hy G :=
    evalPS_eq_restrictedEval₂ G y hy
  have h2 : MvPolynomial.eval y P = MvPowerSeries.restrictedEval₂ (RingHom.id Ki) y
      (fun _ => le_refl _) hy (TauCeti.MvPowerSeries.polynomialToRestricted _ P) := by
    rw [TauCeti.MvPowerSeries.polynomialToRestricted_apply, MvPowerSeries.restrictedEval₂_polynomial]
    rfl
  show ‖evalPS g y - MvPolynomial.eval y P‖ < ε
  rw [h1, h2, ← map_sub]
  refine (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans_lt ?_
  rw [← dist_eq_norm]
  exact hP

omit [CinfField Fq Ki] in
theorem continuousOn_evalPS [CompleteSpace Ki] {σ : Type*} [Fintype σ] {η : ℝ} (hη : 0 < η)
    (g : MvPowerSeries σ Ki) (hg : MvPowerSeries.IsRestricted (fun _ => η) g) :
    ContinuousOn (fun y => evalPS g y) {y : σ → Ki | ∀ i, ‖y i‖ ≤ η} := by
  have h := continuousOn_evalPS_fin hη _ (isRestricted_rename (Fintype.equivFin σ).toEmbedding hg)
  have hc : Continuous fun v : σ → Ki => v ∘ (Fintype.equivFin σ).symm :=
    continuous_pi fun i => continuous_apply _
  have := h.comp (s := {y : σ → Ki | ∀ i, ‖y i‖ ≤ η}) hc.continuousOn
    (fun v (hv : ∀ i, ‖v i‖ ≤ η) i => hv _)
  refine this.congr fun v _ => ?_
  exact evalPS_eq_rename_fin g v

omit [CinfField Fq Ki] in
/-- **Closedness of analytic sets** (proved): `y ↦ g(y - c)` is continuous on the closed polydisc. -/
theorem isClosed_anSetAt [CompleteSpace Ki] {σ : Type*} [Fintype σ] (c : σ → Ki) (η : ℝ)
    (G : Set (MvPowerSeries σ Ki)) (hG : ∀ g ∈ G, MvPowerSeries.IsRestricted (fun _ => η) g) :
    IsClosed (anSetAt c (fun _ => η) G) := by
  rcases le_or_gt η 0 with hη | hη
  · refine Set.Subsingleton.isClosed fun y hy y' hy' => funext fun i => ?_
    have h1 : ‖y i - c i‖ = 0 := le_antisymm ((hy.1 i).trans hη) (norm_nonneg _)
    have h2 : ‖y' i - c i‖ = 0 := le_antisymm ((hy'.1 i).trans hη) (norm_nonneg _)
    rw [norm_eq_zero, sub_eq_zero] at h1 h2
    rw [h1, h2]
  · have hP : IsClosed (polydisc c (fun _ : σ => η)) := by
      have : polydisc c (fun _ : σ => η) = ⋂ i, {y : σ → Ki | ‖y i - c i‖ ≤ η} := by
        ext y; simp [polydisc]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    have hg : ∀ g ∈ G, IsClosed (polydisc c (fun _ : σ => η) ∩
        (fun y => evalPS g (y - c)) ⁻¹' {0}) := fun g hgG => by
      have hcont : ContinuousOn (fun y => evalPS g (y - c)) (polydisc c (fun _ : σ => η)) :=
        (continuousOn_evalPS hη g (hG g hgG)).comp (continuous_sub_right c).continuousOn
          (fun y hy i => hy i)
      exact hcont.preimage_isClosed_of_isClosed hP isClosed_singleton
    have : anSetAt c (fun _ => η) G = polydisc c (fun _ : σ => η) ∩
        ⋂ g ∈ G, (polydisc c (fun _ : σ => η) ∩ (fun y => evalPS g (y - c)) ⁻¹' {0}) := by
      ext y
      simp only [anSetAt, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun g hg => ⟨h1, h2 g hg⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun g hg => (h2 g hg).2⟩
    rw [this]
    exact hP.inter (isClosed_biInter hg)

variable (Fq) in
/-- `A ⊆ B(c, η)` is an analytic set defined over a finite extension of `k_∞`: the zero set of
finitely many restricted series whose coefficients lie in a finite extension of `k_∞`. -/
def IsKAn {σ : Type*} (c : σ → Ki) (η : ℝ) (A : Set (σ → Ki)) : Prop :=
  ∃ G : Finset (MvPowerSeries σ Ki), (∀ g ∈ G, MvPowerSeries.IsRestricted (fun _ => η) g) ∧
    IsOverFiniteKinf Fq Ki (coeffSet (G : Set (MvPowerSeries σ Ki))) ∧
    A = anSetAt c (fun _ => η) (G : Set (MvPowerSeries σ Ki))

variable (Fq) in
/-- `A` is irreducible for the analytic sets of `IsKAn`: whenever `A` is covered by finitely
many of them, it lies in one of them (in particular `A ≠ ∅`). For `A = V(𝔓)`, `𝔓` a prime of the
Tate algebra over the algebraically closed `Ki`, this is the affinoid Nullstellensatz
`I(V(𝔓)) = 𝔓` (BGR 7.1.2/3): if `A ⊄ V(G_l)` for all `l`, pick `g_l ∈ G_l ∖ 𝔓`; then
`∏ g_l ∉ 𝔓` vanishes on `A`. -/
def IsKIrred {σ : Type*} (c : σ → Ki) (η : ℝ) (A : Set (σ → Ki)) : Prop :=
  ∀ (n : ℕ) (B : Fin n → Set (σ → Ki)), (∀ l, IsKAn Fq c η (B l)) → A ⊆ ⋃ l, B l →
    ∃ l, A ⊆ B l

omit [CinfField Fq Ki] in
theorem anSetAt_union_eq {σ : Type*} (c : σ → Ki) (ρ : σ → ℝ) (A B : Set (MvPowerSeries σ Ki)) :
    anSetAt c ρ (A ∪ B) = anSetAt c ρ A ∩ anSetAt c ρ B := by
  ext y
  constructor
  · intro hy
    exact ⟨anSetAt_mono Set.subset_union_left hy, anSetAt_mono Set.subset_union_right hy⟩
  · rintro ⟨hA, hB⟩
    exact ⟨hA.1, fun g hg => hg.elim (hA.2 g) (hB.2 g)⟩

omit [CinfField Fq Ki] in
theorem isKAn_inter {σ : Type*} {c : σ → Ki} {η : ℝ} {A B : Set (σ → Ki)}
    (hA : IsKAn Fq c η A) (hB : IsKAn Fq c η B) : IsKAn Fq c η (A ∩ B) := by
  classical
  obtain ⟨G, hGr, hGL, rfl⟩ := hA
  obtain ⟨G', hG'r, hG'L, rfl⟩ := hB
  refine ⟨G ∪ G', fun g hg => (Finset.mem_union.mp hg).elim (hGr g) (hG'r g), ?_, ?_⟩
  · rw [Finset.coe_union, coeffSet_union]
    exact isOverFiniteKinf_union hGL hG'L
  · rw [Finset.coe_union, anSetAt_union_eq]

omit [CinfField Fq Ki] in
theorem isKAn_empty [CompleteSpace Ki] {σ : Type*} {c : σ → Ki} {η : ℝ} :
    IsKAn Fq c η (∅ : Set (σ → Ki)) := by
  classical
  refine ⟨{1}, ?_, ⟨∅, by simp, ?_⟩, ?_⟩
  · intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact MvPowerSeries.isRestricted_one _
  · rintro a ⟨g, hg, e, rfl⟩
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hg
    subst hg
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · ext y
    simp only [Set.mem_empty_iff_false, false_iff]
    intro hy
    have h1 := hy.2 1 (by simp)
    have h2 := Rigid.evalPS_coe_poly' (1 : MvPolynomial σ Ki) (y - c)
    simp only [MvPolynomial.coe_one, map_one] at h2
    rw [h2] at h1
    exact one_ne_zero h1

omit [CinfField Fq Ki] in
theorem isKAn_union [CompleteSpace Ki] {σ : Type*} [Fintype σ] {c : σ → Ki} {η : ℝ}
    {A B : Set (σ → Ki)} (hA : IsKAn Fq c η A) (hB : IsKAn Fq c η B) :
    IsKAn Fq c η (A ∪ B) := by
  classical
  obtain ⟨G, hGr, ⟨s, hs, hGs⟩, rfl⟩ := hA
  obtain ⟨G', hG'r, ⟨s', hs', hG's⟩, rfl⟩ := hB
  refine ⟨Finset.image₂ (· * ·) G G', ?_, ⟨s ∪ s', ?_, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := Finset.mem_image₂.mp hf
    exact (hGr g hg).mul (hG'r h hh)
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    exacts [hs x h, hs' x h]
  · rintro a ⟨f, hf, e, rfl⟩
    obtain ⟨g, hg, h, hh, rfl⟩ := Finset.mem_image₂.mp (Finset.mem_coe.mp hf)
    rw [MvPowerSeries.coeff_mul]
    refine Subfield.sum_mem _ fun q _ => Subfield.mul_mem _ ?_ ?_
    · exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))
        (hGs ⟨g, hg, q.1, rfl⟩)
    · exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))
        (hG's ⟨h, hh, q.2, rfl⟩)
  · ext y
    constructor
    · rintro (hy | hy)
      · refine ⟨hy.1, fun f hf => ?_⟩
        obtain ⟨g, hg, h, hh, rfl⟩ := Finset.mem_image₂.mp (Finset.mem_coe.mp hf)
        rw [Rigid.evalPS_mul_of_isRestricted (hGr g hg) (hG'r h hh) (y - c) (fun i => hy.1 i),
          hy.2 g hg, zero_mul]
      · refine ⟨hy.1, fun f hf => ?_⟩
        obtain ⟨g, hg, h, hh, rfl⟩ := Finset.mem_image₂.mp (Finset.mem_coe.mp hf)
        rw [Rigid.evalPS_mul_of_isRestricted (hGr g hg) (hG'r h hh) (y - c) (fun i => hy.1 i),
          hy.2 h hh, mul_zero]
    · intro hy
      by_contra hn
      simp only [Set.mem_union, not_or] at hn
      obtain ⟨h1, h2⟩ := hn
      have hg : ∃ g ∈ G, evalPS g (y - c) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h1 ⟨hy.1, fun g hg => hc g hg⟩
      have hh : ∃ h ∈ G', evalPS h (y - c) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h2 ⟨hy.1, fun g hg => hc g hg⟩
      obtain ⟨g, hgG, hg0⟩ := hg
      obtain ⟨h, hhG, hh0⟩ := hh
      have := hy.2 (g * h) (Finset.mem_coe.mpr (Finset.mem_image₂_of_mem hgG hhG))
      rw [Rigid.evalPS_mul_of_isRestricted (hGr g hgG) (hG'r h hhG) (y - c) (fun i => hy.1 i)]
        at this
      exact mul_ne_zero hg0 hh0 this

omit [CinfField Fq Ki] in
theorem isKAn_iUnion [CompleteSpace Ki] {σ : Type*} [Fintype σ] {c : σ → Ki} {η : ℝ}
    {ι : Type*} [Fintype ι] (B : ι → Set (σ → Ki)) (hB : ∀ i, IsKAn Fq c η (B i)) :
    IsKAn Fq c η (⋃ i, B i) := by
  classical
  have key : ∀ s : Finset ι, IsKAn Fq c η (⋃ i ∈ s, B i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (isKAn_empty : IsKAn Fq c η (∅ : Set (σ → Ki)))
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact isKAn_union (hB a) ih
  simpa using key Finset.univ

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
theorem IsKIrred.exists_subset {σ : Type*} {c : σ → Ki} {η : ℝ} {A : Set (σ → Ki)}
    (hA : IsKIrred Fq c η A) {ι : Type*} [Fintype ι] (B : ι → Set (σ → Ki))
    (hB : ∀ i, IsKAn Fq c η (B i)) (h : A ⊆ ⋃ i, B i) : ∃ i, A ⊆ B i := by
  obtain ⟨l, hl⟩ := hA (Fintype.card ι) (fun l => B ((Fintype.equivFin ι).symm l))
    (fun l => hB _) (by
      intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hy)
      exact Set.mem_iUnion.mpr ⟨Fintype.equivFin ι i, by simpa using hi⟩)
  exact ⟨_, hl⟩

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
theorem IsKIrred.subset_or {σ : Type*} {c : σ → Ki} {η : ℝ} {A B₁ B₂ : Set (σ → Ki)}
    (hA : IsKIrred Fq c η A) (h₁ : IsKAn Fq c η B₁) (h₂ : IsKAn Fq c η B₂) (h : A ⊆ B₁ ∪ B₂) :
    A ⊆ B₁ ∨ A ⊆ B₂ := by
  obtain ⟨b, hb⟩ := hA.exists_subset (fun b : Bool => if b then B₁ else B₂)
    (fun b => by cases b <;> simpa) (by
      intro y hy
      rcases h hy with h1 | h2
      · exact Set.mem_iUnion.mpr ⟨true, by simpa using h1⟩
      · exact Set.mem_iUnion.mpr ⟨false, by simpa using h2⟩)
  cases b
  · exact Or.inr (by simpa using hb)
  · exact Or.inl (by simpa using hb)

/-! ### The rigid-geometric inputs of the good locus -/

/-! #### Components of a stratum: Noetherian induction on `IsKAn` sets (opus-zpl-f7j) -/

/-- The vanishing ideal, in the Tate algebra `Ki⟨(y - c)/η⟩`, of the points of `A` in the
polydisc `B(c, η)`. -/
def kVanIdeal [CompleteSpace Ki] {σ : Type*} [Fintype σ] (c : σ → Ki) (η : ℝ)
    (A : Set (σ → Ki)) : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)) where
  carrier := {f | ∀ y ∈ A, y ∈ polydisc c (fun _ => η) →
    evalPS (f : MvPowerSeries σ Ki) (y - c) = 0}
  add_mem' := by
    intro f g hf hg y hy hyp
    have := evalPS_add_of_isRestricted f.2 g.2 (y - c) (fun i => by simpa using hyp i)
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at hf hg ⊢
    rw [this, hf y hy hyp, hg y hy hyp, add_zero]
  zero_mem' := by
    intro y _ _
    exact evalPS_zero_series _
  smul_mem' := by
    intro a f hf y hy hyp
    have := evalPS_mul_of_isRestricted a.2 f.2 (y - c) (fun i => by simpa using hyp i)
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at hf ⊢
    rw [this, hf y hy hyp, mul_zero]

theorem kVanIdeal_antitone [CompleteSpace Ki] {σ : Type*} [Fintype σ] (c : σ → Ki) (η : ℝ)
    {A B : Set (σ → Ki)} (h : A ⊆ B) : kVanIdeal c η B ≤ kVanIdeal c η A :=
  fun _ hf y hy hyp => hf y (h hy) hyp

variable (Fq) in
theorem subset_of_kVanIdeal_le [CompleteSpace Ki] {σ : Type*} [Fintype σ] {c : σ → Ki} {η : ℝ}
    {A B : Set (σ → Ki)} (hA : IsKAn Fq c η A) (hB : IsKAn Fq c η B)
    (h : kVanIdeal c η B ≤ kVanIdeal c η A) : A ⊆ B := by
  obtain ⟨G, hGr, -, rfl⟩ := hB
  obtain ⟨G', -, -, rfl⟩ := hA
  intro y hy
  refine ⟨hy.1, fun g hg => ?_⟩
  have hmem : (⟨g, hGr g hg⟩ : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)) ∈
      kVanIdeal c η (anSetAt c (fun _ => η) (G : Set (MvPowerSeries σ Ki))) :=
    fun y' hy' _ => hy'.2 g hg
  exact h hmem y hy hy.1

variable (Fq) in
/-- Strict inclusion of analytic sets over finite extensions of `k_∞` is well founded (the Tate
algebra over `Ki` is Noetherian). -/
theorem isKAn_wf {σ : Type*} [Fintype σ] (c : σ → Ki) {η : ℝ} (hη : 0 < η) :
    WellFounded (fun A B : {A : Set (σ → Ki) // IsKAn Fq c η A} => A.1 ⊂ B.1) := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  letI : Fact (0 < η) := ⟨hη⟩
  have : IsNoetherianRing (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)) :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := Ki) (c := fun _ : σ => η)
  refine Subrelation.wf (r := InvImage (· > ·) fun A : {A : Set (σ → Ki) // IsKAn Fq c η A} =>
    kVanIdeal c η A.1) ?_ (InvImage.wf _ wellFounded_gt)
  intro A B hAB
  refine lt_of_le_of_ne (kVanIdeal_antitone c η hAB.1) fun heq => hAB.2 ?_
  exact subset_of_kVanIdeal_le Fq B.2 A.2 heq.ge

variable (Fq) in
theorem exists_kIrred_finset {σ : Type*} [Fintype σ] (c : σ → Ki) {η : ℝ} (hη : 0 < η) (A : Set (σ → Ki))
    (hA : IsKAn Fq c η A) :
    ∃ S : Finset (Set (σ → Ki)), A = ⋃ T ∈ S, T ∧ ∀ T ∈ S, IsKAn Fq c η T ∧ IsKIrred Fq c η T := by
  classical
  suffices h : ∀ A' : {A : Set (σ → Ki) // IsKAn Fq c η A}, ∃ S : Finset (Set (σ → Ki)),
      A'.1 = ⋃ T ∈ S, T ∧ ∀ T ∈ S, IsKAn Fq c η T ∧ IsKIrred Fq c η T from h ⟨A, hA⟩
  intro A'
  induction A' using (isKAn_wf Fq c hη).induction with
  | _ A ih =>
    by_cases hirr : IsKIrred Fq c η A.1
    · exact ⟨{A.1}, by simp, fun T hT => by rw [Finset.mem_singleton.mp hT]; exact ⟨A.2, hirr⟩⟩
    simp only [IsKIrred, not_forall, not_exists] at hirr
    obtain ⟨n, B, hB, hcov, hnot⟩ := hirr
    have hlt : ∀ l, IsKAn Fq c η (A.1 ∩ B l) ∧ A.1 ∩ B l ⊂ A.1 := fun l =>
      ⟨isKAn_inter A.2 (hB l), Set.inter_subset_left, fun h => hnot l (h.trans Set.inter_subset_right)⟩
    choose S hS' hSirr using fun l => ih ⟨A.1 ∩ B l, (hlt l).1⟩ (hlt l).2
    have hS : ∀ l, A.1 ∩ B l = ⋃ T ∈ S l, T := hS'
    refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
    · ext y
      simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, exists_prop]
      constructor
      · intro hy
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hcov hy)
        have hy' : y ∈ A.1 ∩ B l := ⟨hy, hl⟩
        rw [hS l] at hy'
        simp only [Set.mem_iUnion, exists_prop] at hy'
        obtain ⟨T, hT, hyT⟩ := hy'
        exact ⟨T, ⟨l, hT⟩, hyT⟩
      · rintro ⟨T, ⟨l, hT⟩, hyT⟩
        have : y ∈ A.1 ∩ B l := by
          rw [hS l]
          exact Set.mem_biUnion hT hyT
        exact this.1
    · intro T hT
      obtain ⟨l, -, hT⟩ := Finset.mem_biUnion.mp hT
      exact hSirr l T hT

/-- **Irreducible components of a stratum over a finite extension of `k_∞`** (proved,
opus-zpl-f7j). Let `S = V(H) ⊆ B(c, η)`, `c ∈ k^σ`, `η ∈ |k^×|`, be cut out by finitely many
restricted series with coefficients in a finite extension `L` of `k_∞`. Then `S` is the union of
finitely many sets `T_1, …, T_n`, each analytic over a finite extension of `k_∞` (`IsKAn`) and
irreducible (`IsKIrred`), none contained in another: the irreducible components of `S`.

Proof (no Conrad needed, since `IsKIrred` is irreducibility for the `IsKAn` sets). The `IsKAn`
sets satisfy the descending chain condition (`isKAn_wf`: `A ↦ kVanIdeal A` is strictly antitone
into the ideals of the Noetherian Tate algebra `Ki⟨(y - c)/η⟩`), so Noetherian induction gives a
finite decomposition into `IsKAn`, `IsKIrred` pieces (`exists_kIrred_finset`: a non-irreducible
`A` is the union of the smaller `A ∩ B_l`). A decomposition of minimal cardinality is irredundant.
(Classically, by Conrad, *Irreducible components of rigid spaces*, Theorem 3.4.2, these are the
geometric irreducible components.) -/
theorem exists_kComponents {σ : Type} [Fintype σ] (c : σ → RatFunc Fq) (η : ℝ)
    (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ (n : ℕ) (T : Fin n → Set (σ → Ki)),
      anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          (H : Set (MvPowerSeries σ Ki)) = ⋃ j, T j ∧
      ∀ j, IsKAn Fq (fun a => algebraMap (RatFunc Fq) Ki (c a)) η (T j) ∧
        IsKIrred Fq (fun a => algebraMap (RatFunc Fq) Ki (c a)) η (T j) ∧
        ∀ k, k ≠ j → ¬ T j ⊆ T k := by
  classical
  set c' : σ → Ki := fun a => algebraMap (RatFunc Fq) Ki (c a)
  set A := anSetAt c' (fun _ => η) (H : Set (MvPowerSeries σ Ki))
  have hA : IsKAn Fq c' η A := ⟨H, hHr, hHL, rfl⟩
  have hex : ∃ N, ∃ S : Finset (Set (σ → Ki)), S.card = N ∧ A = ⋃ T ∈ S, T ∧
      ∀ T ∈ S, IsKAn Fq c' η T ∧ IsKIrred Fq c' η T := by
    obtain ⟨a, ha0, ha⟩ := hη
    have hη0 : 0 < η := ha ▸ norm_pos_iff.mpr ((map_ne_zero _).mpr ha0)
    obtain ⟨S, hS⟩ := exists_kIrred_finset Fq c' hη0 A hA
    exact ⟨_, S, rfl, hS⟩
  obtain ⟨S, hScard, hSA, hSirr⟩ := Nat.find_spec hex
  have hmin : ∀ T ∈ S, ∀ T' ∈ S, T ≠ T' → ¬ T ⊆ T' := by
    intro T hT T' hT' hne hsub
    refine Nat.find_min hex (m := (S.erase T).card) ?_ ⟨S.erase T, rfl, ?_, ?_⟩
    · rw [← hScard]
      exact Finset.card_erase_lt_of_mem hT
    · rw [hSA]
      ext y
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_erase]
      constructor
      · rintro ⟨U, hU, hyU⟩
        by_cases hUT : U = T
        · subst hUT
          exact ⟨T', ⟨hne.symm, hT'⟩, hsub hyU⟩
        · exact ⟨U, ⟨hUT, hU⟩, hyU⟩
      · rintro ⟨U, ⟨-, hU⟩, hyU⟩
        exact ⟨U, hU, hyU⟩
    · intro U hU
      exact hSirr U (Finset.mem_of_mem_erase hU)
  refine ⟨S.card, fun j => (S.equivFin.symm j : Set (σ → Ki)), ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · rw [hSA]
    ext y
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨T, hT, hyT⟩
      exact ⟨S.equivFin ⟨T, hT⟩, by simpa using hyT⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, (S.equivFin.symm j).2, hj⟩
  · exact (hSirr _ (S.equivFin.symm j).2).1
  · exact (hSirr _ (S.equivFin.symm j).2).2
  · intro k hk
    refine hmin _ (S.equivFin.symm j).2 _ (S.equivFin.symm k).2 fun h => hk ?_
    exact (S.equivFin.symm.injective (Subtype.ext h)).symm

/-! #### Components of the fibre system (opus-zpl-f7j) -/

/-- The germ ideal at a point off a closed set is `⊤`. -/
theorem germIdeal_eq_top_of_not_mem [CompleteSpace Ki] {σ : Type*} [Fintype σ] {Y : Set (σ → Ki)}
    (hY : IsClosed Y) {x : σ → Ki} (hx : x ∉ Y) : germIdeal x Y = ⊤ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hY.isOpen_compl x hx
  refine (Ideal.eq_top_iff_one _).mpr (Rigid.mem_germIdeal_of_vanish x Y 1 (ε / 2) (by positivity)
    (MvPowerSeries.isRestricted_one _) fun y hy hyd => ?_)
  exfalso
  refine hball ?_ hy
  rw [Metric.mem_ball]
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun i => ?_) (half_lt_self hε)
  rw [dist_eq_norm]
  exact hyd i

omit [CinfField Fq Ki] in
/-- A restricted series is continuous on its polydisc (any positive radii). -/
theorem continuousOn_evalPS_fin_radii [CompleteSpace Ki] {k : ℕ} {ρ : Fin k → ℝ}
    (hρ : ∀ i, 0 < ρ i)
    (g : MvPowerSeries (Fin k) Ki) (hg : MvPowerSeries.IsRestricted ρ g) :
    ContinuousOn (fun y => evalPS g y) {y : Fin k → Ki | ∀ i, ‖y i‖ ≤ ρ i} := by
  have : ∀ i, Fact (0 < ρ i) := fun i => ⟨hρ i⟩
  set G : MvPowerSeries.IsRestricted.subring (R := Ki) ρ := ⟨g, hg⟩
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨P, hP⟩ := Metric.denseRange_iff.mp
    (TauCeti.MvPowerSeries.denseRange_polynomialToRestricted (R := Ki) (c := ρ)) G ε hε
  refine ⟨fun y => MvPolynomial.eval y P, (MvPolynomial.continuous_eval P).continuousOn,
    fun y hy => hεu ?_⟩
  rw [dist_eq_norm]
  have h1 : evalPS g y = MvPowerSeries.restrictedEval₂ (RingHom.id Ki) y (fun _ => le_refl _) hy G :=
    evalPS_eq_restrictedEval₂ G y hy
  have h2 : MvPolynomial.eval y P = MvPowerSeries.restrictedEval₂ (RingHom.id Ki) y
      (fun _ => le_refl _) hy (TauCeti.MvPowerSeries.polynomialToRestricted _ P) := by
    rw [TauCeti.MvPowerSeries.polynomialToRestricted_apply, MvPowerSeries.restrictedEval₂_polynomial]
    rfl
  show ‖evalPS g y - MvPolynomial.eval y P‖ < ε
  rw [h1, h2, ← map_sub]
  refine (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _).trans_lt ?_
  rw [← dist_eq_norm]
  exact hP

omit [CinfField Fq Ki] in
/-- Analytic sets `V(𝔔)` of ideals of Tate algebras are closed. -/
theorem isClosed_anSetAt_ideal [CompleteSpace Ki] {σ : Type*} [Fintype σ] (c : σ → Ki)
    (ρ : σ → ℝ) (hρ : ∀ i, 0 < ρ i) (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)) :
    IsClosed (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)))) := by
  classical
  · set e := Fintype.equivFin σ
    have hP : IsClosed (polydisc c ρ) := by
      have : polydisc c ρ = ⋂ i, {y : σ → Ki | ‖y i - c i‖ ≤ ρ i} := by
        ext y; simp [polydisc]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    have hcont : ∀ g : MvPowerSeries.IsRestricted.subring (R := Ki) ρ,
        ContinuousOn (fun y => evalPS (g : MvPowerSeries σ Ki) (y - c)) (polydisc c ρ) := by
      intro g
      have hg' : MvPowerSeries.IsRestricted (ρ ∘ e.symm)
          (MvPowerSeries.renameEquiv Ki e (g : MvPowerSeries σ Ki)) := by
        rw [MvPowerSeries.isRestricted_renameEquiv_iff]
        have : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
        rw [this]
        exact g.2
      have h := continuousOn_evalPS_fin_radii (fun j => hρ (e.symm j)) _ hg'
      have hc : Continuous fun y : σ → Ki => (y - c) ∘ e.symm :=
        continuous_pi fun i => (continuous_apply _).sub continuous_const
      refine (h.comp hc.continuousOn fun y hy j => ?_).congr fun y _ => ?_
      · simpa using hy (e.symm j)
      · simp only [Function.comp_apply]
        rw [evalPS_renameEquiv]
        congr 1
        funext i; simp
    have : anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) =
        polydisc c ρ ∩ ⋂ g ∈ 𝔔, (polydisc c ρ ∩
          (fun y => evalPS (g : MvPowerSeries σ Ki) (y - c)) ⁻¹' {0}) := by
      ext y
      simp only [anSetAt, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun g hg => ⟨h1, h2 _ g hg rfl⟩⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun _ g hg hgf => hgf ▸ (h2 g hg).2⟩
    rw [this]
    exact hP.inter (isClosed_biInter fun g _ =>
      (hcont g).preimage_isClosed_of_isClosed hP isClosed_singleton)

/-- **Equidimensionality of the germs of `V(𝔔)` for any finite index type** (from
`Rigid.germDim_eq_of_minimal_prime`, transported along `σ ≃ Fin (card σ)`; at points off the closed
set `V(𝔔)` the germ ideal is `⊤`). -/
theorem germDim_eq_of_minimal_prime_fintype [CompleteSpace Ki] [IsAlgClosed Ki]
    (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type*} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    (hρ : IsRadius Ki ρ) (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)) (h𝔔 : 𝔔.IsPrime)
    (p : σ → Ki) :
    ∀ 𝔭 ∈ (germIdeal p (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))).minimalPrimes,
      germDim 𝔭 = ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) := by
  classical
  intro 𝔭 h𝔭
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  have hce : (c ∘ e.symm) ∘ e = c := by funext i; simp
  set Y := anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)))
  have hρpos : ∀ i, 0 < ρ i := fun i => by
    obtain ⟨a, ha0, ha⟩ := hρ i
    exact ha ▸ norm_pos_iff.mpr ha0
  by_cases hp : p ∈ Y
  swap
  · rw [germIdeal_eq_top_of_not_mem (isClosed_anSetAt_ideal c ρ hρpos 𝔔) hp] at h𝔭
    exact absurd (top_le_iff.mp h𝔭.1.2) h𝔭.1.1.ne_top
  set ψ := MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe
  set 𝔔' : Ideal (polydiscRing Ki (ρ ∘ e.symm)) := 𝔔.comap ψ.symm
  have hY' : ∀ x, x ∈ anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' ↔ x ∘ e ∈ Y := fun x =>
    mem_anSetAt_rename e hce hρe 𝔔 x
  have hρ' : IsRadius Ki (ρ ∘ e.symm) := fun j => hρ (e.symm j)
  have hp' : p ∘ e.symm ∈ anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' :=
    (hY' _).mpr (by simpa [Function.comp_def] using hp)
  have hset : anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' = (fun y : Fin _ → Ki => y ∘ e) ⁻¹' Y := by
    ext x; exact hY' x
  set φ := convRename (K := Ki) e
  have hgerm : germIdeal p Y =
      (germIdeal (p ∘ e.symm) (anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔')).comap φ.toRingHom := by
    rw [hset, ← map_germIdeal_convRename]
    exact (Ideal.comap_map_of_bijective φ.toRingHom φ.bijective).symm
  rw [hgerm, Ideal.comap_minimalPrimes_eq_of_surjective (f := φ.toRingHom) φ.surjective] at h𝔭
  obtain ⟨𝔭', h𝔭', rfl⟩ := h𝔭
  have hd := germDim_eq_of_minimal_prime hKi (c ∘ e.symm) (ρ ∘ e.symm) hρ' 𝔔'
    (Ideal.comap_isPrime _ _) _ hp' 𝔭' h𝔭'
  change ringKrullDim (convPS Ki σ ⧸ _) = _
  rw [ringKrullDim_quotient_comap_of_surjective φ.toRingHom φ.surjective]
  change germDim 𝔭' = _
  rw [hd]
  have h := ringKrullDim_quotient_comap_of_surjective
    (ψ.symm : MvPowerSeries.IsRestricted.subring (R := Ki) (ρ ∘ e.symm) →+*
      MvPowerSeries.IsRestricted.subring (R := Ki) ρ) ψ.symm.surjective 𝔔
  rw [Ideal.comap_coe] at h
  exact h

/-- **Affinoid Nullstellensatz for a prime, any finite index type** (from
`Rigid.mem_radical_of_forall_anZeroAt`): a restricted series vanishing on `V(𝔓)` lies in `𝔓`. -/
theorem mem_of_forall_anSetAt_prime [CompleteSpace Ki] [IsAlgClosed Ki] {σ : Type*} [Fintype σ]
    (c : σ → Ki) (ρ : σ → ℝ) (hρ : IsRadius Ki ρ) (𝔓 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))
    (h𝔓 : 𝔓.IsPrime) (f : MvPowerSeries.IsRestricted.subring (R := Ki) ρ)
    (hf : ∀ x ∈ anSetAt c ρ ((↑) '' (𝔓 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))),
      evalPS (f : MvPowerSeries σ Ki) (x - c) = 0) : f ∈ 𝔓 := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  have hce : (c ∘ e.symm) ∘ e = c := by funext i; simp
  set Y := anSetAt c ρ ((↑) '' (𝔓 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)))
  set ψ := MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe
  set 𝔓' : Ideal (polydiscRing Ki (ρ ∘ e.symm)) := 𝔓.comap ψ.symm
  have hY' : ∀ x, x ∈ anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔓' ↔ x ∘ e ∈ Y := fun x =>
    mem_anSetAt_rename e hce hρe 𝔓 x
  have hρ' : IsRadius Ki (ρ ∘ e.symm) := fun j => hρ (e.symm j)
  have h𝔓' : 𝔓'.IsPrime := Ideal.comap_isPrime _ _
  have hmem := mem_radical_of_forall_anZeroAt (c ∘ e.symm) hρ' 𝔓' (ψ f) (fun x hx => by
    rw [MvPowerSeries.IsRestricted.coe_renameAlgEquivOfEq, evalPS_renameEquiv]
    have heq : (x - c ∘ e.symm) ∘ e = x ∘ e - c := by funext i; simp
    rw [heq]
    exact hf _ ((hY' x).mp hx))
  rw [h𝔓'.radical] at hmem
  have : ψ.symm (ψ f) ∈ 𝔓 := hmem
  simpa using this

variable (Fq) in
/-- **`V(𝔓)` is irreducible for the `IsKAn` sets** (`𝔓` a prime of the Tate algebra over `Ki`;
the affinoid Nullstellensatz, BGR 7.1.2/3, as in the docstring of `IsKIrred`). -/
theorem isKIrred_anSetAt_prime {σ : Type*} [Fintype σ] (c : σ → Ki) {η : ℝ}
    (hρ : IsRadius Ki (fun _ : σ => η))
    (𝔓 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η))) (h𝔓 : 𝔓.IsPrime) :
    IsKIrred Fq c η (anSetAt c (fun _ => η)
      ((↑) '' (𝔓 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η))))) := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  set Y := anSetAt c (fun _ => η)
      ((↑) '' (𝔓 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η))))
  intro n B hB hcov
  by_contra hno
  push Not at hno
  have hg : ∀ l, ∃ g : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η), g ∉ 𝔓 ∧
      ∀ y ∈ B l, evalPS (g : MvPowerSeries σ Ki) (y - c) = 0 := by
    intro l
    obtain ⟨G, hGr, -, hBl⟩ := hB l
    obtain ⟨y, hyY, hyB⟩ := Set.not_subset.mp (hno l)
    rw [hBl] at hyB
    have : ∃ g ∈ G, evalPS g (y - c) ≠ 0 := by
      by_contra h
      push Not at h
      exact hyB ⟨hyY.1, fun g hg => h g hg⟩
    obtain ⟨g, hgG, hg0⟩ := this
    refine ⟨⟨g, hGr g hgG⟩, fun hg𝔓 => hg0 (hyY.2 g ⟨_, hg𝔓, rfl⟩), fun y' hy' => ?_⟩
    rw [hBl] at hy'
    exact hy'.2 g hgG
  choose g hg𝔓 hgB using hg
  have hprod : ∏ l, g l ∈ 𝔓 := by
    refine mem_of_forall_anSetAt_prime c _ hρ 𝔓 h𝔓 _ fun y hy => ?_
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp (hcov hy)
    have hmem : g l ∈ kVanIdeal c η {y} := fun y' hy' _ => by
      rw [Set.mem_singleton_iff.mp hy']
      exact hgB l y hl
    have : ∏ l, g l ∈ kVanIdeal c η {y} := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
      exact Ideal.mul_mem_right _ _ hmem
    exact this y rfl hy.1
  obtain ⟨l, -, hl⟩ := (Ideal.IsPrime.prod_mem_iff (hp := h𝔓)).mp hprod
  exact hg𝔓 l hl

/-- Quotients of Tate algebras by primes have finite dimension. -/
theorem exists_ringKrullDim_quotient_eq [CompleteSpace Ki] {σ : Type*} [Fintype σ] (ρ : σ → ℝ)
    (hρ : IsRadius Ki ρ) (𝔓 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)) (h𝔓 : 𝔓.IsPrime) :
    ∃ d : ℕ, ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔓) = d := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  set ψ := MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe
  set 𝔓' : Ideal (polydiscRing Ki (ρ ∘ e.symm)) := 𝔓.comap ψ.symm
  have h := ringKrullDim_quotient_comap_of_surjective
    (ψ.symm : MvPowerSeries.IsRestricted.subring (R := Ki) (ρ ∘ e.symm) →+*
      MvPowerSeries.IsRestricted.subring (R := Ki) ρ) ψ.symm.surjective 𝔓
  rw [Ideal.comap_coe] at h
  rw [← h]
  have hρ' : IsRadius Ki (ρ ∘ e.symm) := fun j => hρ (e.symm j)
  have : 𝔓'.IsPrime := Ideal.comap_isPrime _ _
  have hA : TauCeti.IsAffinoidAlgebra Ki (polydiscRing Ki (ρ ∘ e.symm) ⧸ 𝔓') :=
    (isAffinoidAlgebra_polydiscRing hρ').of_surjective (Ideal.Quotient.mkₐ Ki 𝔓')
      (Ideal.Quotient.mkₐ_surjective _ _)
  obtain ⟨d, hd, -⟩ := hA.exists_ringKrullDim_eq_finite_injective
  exact ⟨d, hd⟩

set_option maxHeartbeats 800000 in
/-- **The irreducible components of the fibre system and their images** (proved, exact
statement; the literature input of `exists_fibreComponents`). Its Conrad part is the shared leaf
`Rigid.exists_geomComponents_radii` (`Infra/RigidComponents.lean`) for the index `σ ⊕ Fin M` with
radii `η` and `1`; the planned derivation adds the mixed model as a Tate zero set and lying over
for the finite projection. Notation of `exists_fibreComponents`;
`T = Ki⟨(y - c)/η, z⟩` is the Tate algebra in the coordinates `σ ⊕ Fin M` (radii `η` and `1`,
centre `(c, 0)`) and `R = Ki⟨(y - c)/η⟩`. There are primes `𝔔_1, …, 𝔔_m` of `T` (the minimal primes
of the ideal of `X`) and primes `𝔓_1, …, 𝔓_m` of `R` with
* `X = V(𝔔_1) ∪ ⋯ ∪ V(𝔔_m)`;
* `p(V(𝔔_i)) = V(𝔓_i)` (`𝔓_i = 𝔔_i ∩ R`), and `dim R/𝔓_i = dim T/𝔔_i`;
* `V(𝔓_i)` is analytic over a finite extension of `k_∞` (`IsKAn`).

Proof (literature). `X = V(J)` for the ideal `J ⊆ T` generated by the mixed equations recentred at
`c` and the `h ∈ H`, all restricted series over a finite extension `L` of `k_∞`; the `𝔔_i` are the
minimal primes of `J` (`T` Noetherian; a point of `V(J)` has a prime evaluation kernel containing
`J`, hence some `𝔔_i`). `T/J` is finite over `R` (`FinAt`, `T ≅ R⟨z⟩`), hence so is `T/𝔔_i`, and
`R/𝔓_i ↪ T/𝔔_i` is finite injective: equal dimensions, and `p(V(𝔔_i)) = V(𝔓_i)` by lying over (the
points of an affinoid over the algebraically closed `Ki` are its maximal ideals, BGR 7.1.1,
`MixedImage.exists_ringHom_ext`). By Conrad, *Irreducible components of rigid spaces*, Ann. Inst.
Fourier 49 (1999), Theorem 3.4.2 (and Lemma 3.4.1), after a finite extension `L'/L` the irreducible
components of `Sp(T_L/J_L) ⊗ L'` are geometrically irreducible, so each `𝔔_i` is the radical of an
ideal generated over `L'`; replacing `L'` by a finite (purely inseparable) extension over which the
components are geometrically reduced (Conrad, Lemma 3.3.1), `𝔔_i` is generated over `L'`. Then
`𝔓_i = ker(R → T/𝔔_i)` is generated over `L'` (the kernel of `R_{L'} → T_{L'}/𝔔_i^{L'}` commutes with
the base change to `Ki`, as in `MixedImage.image_eq_anSetAt`), so `V(𝔓_i)` is `IsKAn`. -/
theorem fibre_components_data {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F)) (e : σ ≃ Fin (Fintype.card σ))
    (c : σ → RatFunc Fq) (η : ℝ) (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η))
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ (m : ℕ)
      (𝔔 : Fin m → Ideal (MvPowerSeries.IsRestricted.subring (R := Ki)
        (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ)))))
      (𝔓 : Fin m → Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η))),
      modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
            (H : Set (MvPowerSeries σ Ki))} =
        ⋃ i, anSetAt (Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (c a)) 0)
          (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ))) (Subtype.val '' ((𝔔 i : Set (MvPowerSeries.IsRestricted.subring (R := Ki) (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ))))))) ∧
      ∀ i, (𝔔 i).IsPrime ∧ (𝔓 i).IsPrime ∧
        (fun x a => x (Sum.inl a)) '' anSetAt (Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (c a)) 0)
          (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ))) (Subtype.val '' ((𝔔 i : Set (MvPowerSeries.IsRestricted.subring (R := Ki) (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ))))))) =
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (Subtype.val '' ((𝔓 i : Set (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η))))) ∧
        ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki)
          (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ))) ⧸ 𝔔 i) =
          ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η) ⧸ 𝔓 i) ∧
        IsKAn Fq (fun a => algebraMap (RatFunc Fq) Ki (c a)) η
          (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (Subtype.val '' ((𝔓 i : Set (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)))))) := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
      CinfField.norm_theta (Fq := Fq) (K := Ki)
    refine ⟨algebraMap (RatFunc Fq) Ki RatFunc.X, fun h => ?_, by rw [hθ]; exact hq.ne'⟩
    rw [h, norm_zero] at hθ; linarith
  obtain ⟨aη, haη0, haη⟩ := hη
  obtain ⟨hη0, hfinMod⟩ := hfin
  letI : Fact (0 < η) := ⟨hη0⟩
  let N₁ := Fintype.card σ
  set c' : σ → Ki := fun a => algebraMap (RatFunc Fq) Ki (c a) with hc'
  set cFin : Fin N₁ → RatFunc Fq := fun i => c (e.symm i) with hcFin
  set cFin' : Fin N₁ → Ki := fun i => algebraMap (RatFunc Fq) Ki (cFin i) with hcFin'
  set ρσ : σ → ℝ := fun _ => η with hρσ
  set ρ : σ ⊕ Fin M → ℝ := Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ)) with hρ
  set cT : σ ⊕ Fin M → RatFunc Fq := Sum.elim c 0 with hcT
  set cT' : σ ⊕ Fin M → Ki := Sum.elim c' 0 with hcT'
  have hcT'_eq : (fun i => algebraMap (RatFunc Fq) Ki (cT i)) = cT' := by
    funext i; cases i <;> simp [cT, cT', c']
  have hρ_rad : ∀ i, ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = ρ i := by
    rintro (a | k)
    · exact ⟨aη, haη0, haη⟩
    · exact ⟨1, one_ne_zero, by simp [ρ]⟩
  haveI : ∀ i, Fact (0 < ρ i) := by
    rintro (a | k)
    · exact ⟨hη0⟩
    · exact ⟨one_pos⟩
  haveI : ∀ i, Fact (0 < ρσ i) := fun _ => ⟨hη0⟩
  -- Equivalences between the `σ`-coordinates and the `Fin N₁`-coordinates
  set R := MvPowerSeries.IsRestricted.subring (R := Ki) ρσ with hR
  set T := MvPowerSeries.IsRestricted.subring (R := Ki) ρ with hT
  set eSum : σ ⊕ Fin M ≃ Fin N₁ ⊕ Fin M := Equiv.sumCongr e (Equiv.refl (Fin M)) with heSum
  have hρe : (fun _ : Fin N₁ => η) ∘ e = ρσ := rfl
  have hρsume : RigidFibreComp.sumRadii N₁ M η ∘ eSum = ρ := by
    funext i; cases i <;> rfl
  let eR_alg := MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := Ki) e (fun _ => η) hρe
  let eSum_alg := MvPowerSeries.IsRestricted.renameAlgEquivOfEq (R := Ki) eSum
    (RigidFibreComp.sumRadii N₁ M η) hρsume
  let eR : R ≃+* MixedTate.BaseRing Ki N₁ η := eR_alg.toRingEquiv
  let eT : T ≃+* MixedTate.FibRing Ki N₁ M η :=
    eSum_alg.toRingEquiv.trans RigidFibreComp.unNestRingEquiv.symm
  let inclR : R →+* T :=
    eT.symm.toRingHom.comp
      ((algebraMap (MixedTate.BaseRing Ki N₁ η) (MixedTate.FibRing Ki N₁ M η)).comp eR.toRingHom)
  -- Coe formulas for `eR`, `eR.symm`, `eT.symm`
  have heR_coe : ∀ r : R, ((eR r : MixedTate.BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) =
      MvPowerSeries.renameEquiv Ki e (r : MvPowerSeries σ Ki) := fun r =>
    MvPowerSeries.IsRestricted.coe_renameAlgEquivOfEq e (fun _ => η) hρe r
  have heR_symm_coe : ∀ r : MixedTate.BaseRing Ki N₁ η, ((eR.symm r : R) : MvPowerSeries σ Ki) =
      MvPowerSeries.renameEquiv Ki e.symm (r : MvPowerSeries (Fin N₁) Ki) := fun r => by
    have h1 := heR_coe (eR.symm r)
    rw [eR.apply_symm_apply] at h1
    rw [h1]
    simp [MvPowerSeries.renameEquiv]
  have heSum_symm_coe : ∀ g : MvPowerSeries.IsRestricted.subring (R := Ki) (RigidFibreComp.sumRadii N₁ M η),
      ((eSum_alg.symm g : T) : MvPowerSeries (σ ⊕ Fin M) Ki) =
        MvPowerSeries.renameEquiv Ki eSum.symm (g : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) := fun g => by
    have h1 : ((eSum_alg (eSum_alg.symm g) : _) : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) =
        MvPowerSeries.renameEquiv Ki eSum ((eSum_alg.symm g : T) : MvPowerSeries (σ ⊕ Fin M) Ki) :=
      MvPowerSeries.IsRestricted.coe_renameAlgEquivOfEq eSum (RigidFibreComp.sumRadii N₁ M η) hρsume _
    rw [eSum_alg.apply_symm_apply] at h1
    rw [h1]
    simp [MvPowerSeries.renameEquiv]
  have heT_symm_coe : ∀ f : MixedTate.FibRing Ki N₁ M η,
      ((eT.symm f : T) : MvPowerSeries (σ ⊕ Fin M) Ki) =
        MvPowerSeries.renameEquiv Ki eSum.symm
          (RigidFibreComp.unNestRingEquiv f : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) := fun f =>
    heSum_symm_coe (RigidFibreComp.unNestRingEquiv f)
  -- Evaluation compatibility
  have heR_eval : ∀ (y : σ → Ki) (hy : ∀ a, ‖(y - c') a‖ ≤ η) (r : R),
      MixedTate.evB ((y - c') ∘ e.symm) (fun j => hy (e.symm j)) (eR r) =
        evalPS (r : MvPowerSeries σ Ki) (y - c') := by
    intro y hy r
    rw [MixedTate.evB_eq_evalPS, heR_coe r, evalPS_renameEquiv]
    congr 1; funext a; simp
  have heT_eval : ∀ (x : σ ⊕ Fin M → Ki) (hx : ∀ i, ‖(x - cT') i‖ ≤ ρ i) (f : MixedTate.FibRing Ki N₁ M η),
      evalPS ((eT.symm f : T) : MvPowerSeries (σ ⊕ Fin M) Ki) (x - cT') =
        MixedTate.evT ((fun a => x (Sum.inl a) - c' a) ∘ e.symm)
          (fun j => hx (Sum.inl (e.symm j))) (fun k => x (Sum.inr k))
          (fun k => by simpa [cT', ρ] using hx (Sum.inr k)) f := by
    intro x hx f
    rw [heT_symm_coe f, evalPS_renameEquiv]
    have harg : (x - cT') ∘ eSum.symm =
        Sum.elim ((fun a => x (Sum.inl a) - c' a) ∘ e.symm) (fun k => x (Sum.inr k)) := by
      funext i; cases i <;> simp [eSum, cT']
    rw [harg]
    exact RigidFibreComp.evalPS_unNestRingEquiv _ _ _ _ f
  have hinclR_eval : ∀ (x : σ ⊕ Fin M → Ki) (hx : ∀ i, ‖(x - cT') i‖ ≤ ρ i) (r : R),
      evalPS ((inclR r : T) : MvPowerSeries (σ ⊕ Fin M) Ki) (x - cT') =
        evalPS (r : MvPowerSeries σ Ki) ((fun a => x (Sum.inl a)) - c') := by
    intro x hx r
    change evalPS ((eT.symm (algebraMap _ _ (eR r)) : T) : MvPowerSeries (σ ⊕ Fin M) Ki) (x - cT') = _
    rw [heT_eval x hx]
    have h := MixedTate.evT_algebraMap ((fun a => x (Sum.inl a) - c' a) ∘ e.symm)
      (fun j => hx (Sum.inl (e.symm j))) (fun k => x (Sum.inr k))
      (fun k => by simpa [cT', ρ] using hx (Sum.inr k)) (eR r)
    rw [h]
    exact heR_eval (fun a => x (Sum.inl a)) (fun a => hx (Sum.inl a)) r
  -- Helper: coefficients of `eT.symm f` are those of `unNestRingEquiv f`
  have hcoeff_eT_symm : ∀ (L : Subfield Ki) (f : MixedTate.FibRing Ki N₁ M η),
      MixedImage.CoeffInT L f →
      ∀ s : σ ⊕ Fin M →₀ ℕ, MvPowerSeries.coeff s ((eT.symm f : T) : MvPowerSeries (σ ⊕ Fin M) Ki) ∈ L := by
    intro L f hf s
    rw [heT_symm_coe f]
    have h1 := MvPowerSeries.coeff_equivMapDomain_rename eSum.symm
      (RigidFibreComp.unNestRingEquiv f : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) (s.equivMapDomain eSum)
    have h2 : (s.equivMapDomain eSum).equivMapDomain eSum.symm = s := by ext i; simp
    rw [h2] at h1
    change MvPowerSeries.coeff s (MvPowerSeries.rename eSum.symm
      (RigidFibreComp.unNestRingEquiv f : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki)) ∈ L
    rw [h1]
    exact (RigidFibreComp.coeffInT_iff_unNest L f).mp hf _
  have hcoeff_eR_symm : ∀ (L : Subfield Ki) (r : MixedTate.BaseRing Ki N₁ η),
      MixedImage.CoeffInB L r →
      ∀ s : σ →₀ ℕ, MvPowerSeries.coeff s ((eR.symm r : R) : MvPowerSeries σ Ki) ∈ L := by
    intro L r hr s
    rw [heR_symm_coe r]
    have h1 := MvPowerSeries.coeff_equivMapDomain_rename e.symm
      (r : MvPowerSeries (Fin N₁) Ki) (s.equivMapDomain e)
    have h2 : (s.equivMapDomain e).equivMapDomain e.symm = s := by ext i; simp
    rw [h2] at h1
    change MvPowerSeries.coeff s (MvPowerSeries.rename e.symm (r : MvPowerSeries (Fin N₁) Ki)) ∈ L
    rw [h1]
    exact hr _
  -- Lift `Fs` and `H` into `T`
  set Fs_e := Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩ with hFs_e
  let liftFs : MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) → T :=
    fun F => eT.symm (MixedTate.liftF M η cFin' (MvPolynomial.rename e F))
  let liftH : MvPowerSeries σ Ki → T :=
    fun h => if hh : h ∈ H then inclR ⟨h, hHr h hh⟩ else 0
  set FsH : Finset (MvPowerSeries (σ ⊕ Fin M) Ki) :=
    (Fs.image (fun F => ((liftFs F : T) : MvPowerSeries (σ ⊕ Fin M) Ki))) ∪
    (H.image (fun h => ((liftH h : T) : MvPowerSeries (σ ⊕ Fin M) Ki))) with hFsH
  have hFsHr : ∀ g ∈ FsH, MvPowerSeries.IsRestricted ρ g := by
    intro g hg
    simp only [hFsH, Finset.mem_union, Finset.mem_image] at hg
    rcases hg with ⟨F, -, rfl⟩ | ⟨h, -, rfl⟩ <;> exact Subtype.property _
  -- Spherically complete subfield containing coefficients of `Fs` and `H`
  obtain ⟨L0, hL0sub, hL0k, hL0over, hL0sph⟩ :=
    Sec7FinitePres.exists_sphComplete_subfield
      ((⋃ F ∈ Fs, mixedCoeffs F) ∪ coeffSet (H : Set (MvPowerSeries σ Ki)))
      (isOverFiniteKinf_union hFs hHL)
  have hFsH_L0 : IsOverFiniteKinf Fq Ki (coeffSet (FsH : Set (MvPowerSeries (σ ⊕ Fin M) Ki))) := by
    refine hL0over _ ?_
    rintro a ⟨g, hg, s, rfl⟩
    simp only [hFsH, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hg
    rcases hg with ⟨F, hF, rfl⟩ | ⟨h, hh, rfl⟩
    · refine hcoeff_eT_symm L0 _ ?_ s
      refine MixedImage.coeffInT_liftF L0 cFin' (fun i => hL0k _) _ ?_
      intro α β
      have hα : α = Finsupp.mapDomain e (α.equivMapDomain e.symm) := by
        rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
        have : (e ∘ e.symm : Fin N₁ → Fin N₁) = id := by funext j; simp
        rw [this, Finsupp.mapDomain_id]
      have hcoeff : (MvPolynomial.rename e F).coeff α = F.coeff (α.equivMapDomain e.symm) := by
        conv_lhs => rw [hα]
        exact MvPolynomial.coeff_rename_mapDomain e e.injective F _
      rw [hcoeff]
      exact hL0sub (Set.mem_union_left _ (Set.mem_biUnion hF ⟨α.equivMapDomain e.symm, β, rfl⟩))
    · have hlh : liftH h = inclR ⟨h, hHr h hh⟩ := dif_pos hh
      rw [hlh]
      refine hcoeff_eT_symm L0 _ ?_ s
      refine MixedImage.coeffInT_algebraMap L0 _ ?_
      intro s'
      have hRcoe : ((eR ⟨h, hHr h hh⟩ : MixedTate.BaseRing Ki N₁ η) :
          MvPowerSeries (Fin N₁) Ki) = MvPowerSeries.renameEquiv Ki e h := heR_coe ⟨h, hHr h hh⟩
      change MvPowerSeries.coeff s' ((eR ⟨h, hHr h hh⟩ : MixedTate.BaseRing Ki N₁ η) :
        MvPowerSeries (Fin N₁) Ki) ∈ L0
      rw [hRcoe]
      have h1 := MvPowerSeries.coeff_equivMapDomain_rename e h (s'.equivMapDomain e.symm)
      have h2 : (s'.equivMapDomain e.symm).equivMapDomain e = s' := by ext i; simp
      rw [h2] at h1
      change MvPowerSeries.coeff s' (MvPowerSeries.rename e h) ∈ L0
      rw [h1]
      exact hL0sub (Set.mem_union_right _ ⟨h, hh, s'.equivMapDomain e.symm, rfl⟩)
  -- `modelZero Fs ∩ p⁻¹(V(H)) = V(FsH)`
  have hXeq : modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
      anSetAt c' ρσ (H : Set (MvPowerSeries σ Ki))} =
      anSetAt cT' ρ (FsH : Set (MvPowerSeries (σ ⊕ Fin M) Ki)) := by
    ext x
    constructor
    · rintro ⟨⟨hz, hFeq⟩, ⟨hy, hHeq⟩⟩
      have hx : ∀ i, ‖(x - cT') i‖ ≤ ρ i := by
        rintro (a | k)
        · exact hy a
        · simpa [cT', ρ] using hz k
      refine ⟨hx, fun g hg => ?_⟩
      simp only [hFsH, Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hg
      rcases hg with ⟨F, hF, rfl⟩ | ⟨h, hh, rfl⟩
      · change evalPS ((eT.symm (MixedTate.liftF M η cFin' (MvPolynomial.rename e F)) : T) :
          MvPowerSeries (σ ⊕ Fin M) Ki) (x - cT') = 0
        rw [heT_eval x hx]
        have hsub : ((fun a => x (Sum.inl a) - c' a) ∘ e.symm) =
            ((fun a => x (Sum.inl a)) ∘ e.symm) - cFin' := by funext i; simp [cFin', cFin, c']
        have hxsub : ∀ j, ‖(((fun a => x (Sum.inl a)) ∘ e.symm) - cFin') j‖ ≤ η := fun j => by
          have := hx (Sum.inl (e.symm j))
          simpa [cT', ρ, cFin', cFin, c'] using this
        have hlev := MixedTate.evT_liftF cFin' ((fun a => x (Sum.inl a)) ∘ e.symm) hxsub
          (fun k => x (Sum.inr k)) (fun k => by simpa [cT', ρ] using hx (Sum.inr k))
          (MvPolynomial.rename e F)
        calc MixedTate.evT ((fun a => x (Sum.inl a) - c' a) ∘ e.symm)
              (fun j => hx (Sum.inl (e.symm j))) (fun k => x (Sum.inr k))
              (fun k => by simpa [cT', ρ] using hx (Sum.inr k))
              (MixedTate.liftF M η cFin' (MvPolynomial.rename e F))
            = MixedTate.evT (((fun a => x (Sum.inl a)) ∘ e.symm) - cFin') hxsub
              (fun k => x (Sum.inr k)) (fun k => by simpa [cT', ρ] using hx (Sum.inr k))
              (MixedTate.liftF M η cFin' (MvPolynomial.rename e F)) := by congr 1
          _ = evalMixed (MvPolynomial.rename e F) ((fun a => x (Sum.inl a)) ∘ e.symm)
              (fun k => x (Sum.inr k)) := hlev
          _ = evalMixed F (fun a => x (Sum.inl a)) (fun k => x (Sum.inr k)) := by
              rw [evalMixed_rename e F]
              congr 1; funext a; simp
          _ = 0 := hFeq F hF
      · have hlh : liftH h = inclR ⟨h, hHr h hh⟩ := dif_pos hh
        rw [hlh, hinclR_eval x hx]
        exact hHeq h hh
    · rintro ⟨hx, hvan⟩
      have hy : (fun a => x (Sum.inl a)) ∈ polydisc c' ρσ := fun a => hx (Sum.inl a)
      have hz : ∀ k, ‖x (Sum.inr k)‖ ≤ 1 := fun k => by simpa [cT', ρ] using hx (Sum.inr k)
      refine ⟨⟨hz, fun F hF => ?_⟩, ⟨hy, fun h hh => ?_⟩⟩
      · have h0 := hvan _ (Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hF)))
        change evalPS ((eT.symm (MixedTate.liftF M η cFin' (MvPolynomial.rename e F)) : T) :
          MvPowerSeries (σ ⊕ Fin M) Ki) (x - cT') = 0 at h0
        rw [heT_eval x hx] at h0
        have hsub : ((fun a => x (Sum.inl a) - c' a) ∘ e.symm) =
            ((fun a => x (Sum.inl a)) ∘ e.symm) - cFin' := by funext i; simp [cFin', cFin, c']
        have hxsub : ∀ j, ‖(((fun a => x (Sum.inl a)) ∘ e.symm) - cFin') j‖ ≤ η := fun j => by
          have := hx (Sum.inl (e.symm j))
          simpa [cT', ρ, cFin', cFin, c'] using this
        have hlev := MixedTate.evT_liftF cFin' ((fun a => x (Sum.inl a)) ∘ e.symm) hxsub
          (fun k => x (Sum.inr k)) (fun k => by simpa [cT', ρ] using hx (Sum.inr k))
          (MvPolynomial.rename e F)
        have h0' : MixedTate.evT (((fun a => x (Sum.inl a)) ∘ e.symm) - cFin') hxsub
            (fun k => x (Sum.inr k)) (fun k => by simpa [cT', ρ] using hx (Sum.inr k))
            (MixedTate.liftF M η cFin' (MvPolynomial.rename e F)) = 0 := by
          have heq_evT : ∀ (u₁ u₂ : Fin N₁ → Ki) (hu₁ : ∀ j, ‖u₁ j‖ ≤ η) (hu₂ : ∀ j, ‖u₂ j‖ ≤ η)
              (h : u₁ = u₂) (v : Fin M → Ki) (hv : ∀ k, ‖v k‖ ≤ 1) (f : MixedTate.FibRing Ki N₁ M η),
              MixedTate.evT u₁ hu₁ v hv f = MixedTate.evT u₂ hu₂ v hv f := by
            rintro _ _ _ _ rfl _ _ _; rfl
          rw [heq_evT _ _ _ (fun j => hx (Sum.inl (e.symm j))) hsub.symm]
          exact h0
        rw [hlev, evalMixed_rename e F] at h0'
        convert h0' using 2
        funext a; simp
      · have h0 := hvan _ (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hh)))
        have hlh : liftH h = inclR ⟨h, hHr h hh⟩ := dif_pos hh
        rw [hlh, hinclR_eval x hx] at h0
        exact h0
  -- Apply Leaf A (`Rigid.exists_geomComponents_radii`)
  obtain ⟨m, G, d, hGeq, hGprop⟩ :=
    Rigid.exists_geomComponents_radii cT ρ hρ_rad FsH hFsHr hFsH_L0
  rw [hcT'_eq] at hGeq hGprop
  let 𝔔 : Fin m → Ideal T := fun i =>
    Ideal.span {t : T | (t : MvPowerSeries (σ ⊕ Fin M) Ki) ∈ (G i : Set (MvPowerSeries (σ ⊕ Fin M) Ki))}
  let 𝔓 : Fin m → Ideal R := fun i => (𝔔 i).comap inclR
  refine ⟨m, 𝔔, 𝔓, ?_, fun i => ?_⟩
  · rw [hXeq, hGeq]
    refine Set.iUnion_congr fun i => ?_
    exact (RigidFibreComp.anSetAt_span_eq cT' ρ (G i : Set _) (hGprop i).1).symm
  · obtain ⟨hGr, hGL, hGne, -, hGvan, hGirr, -, -⟩ := hGprop i
    have h𝔔prime : (𝔔 i).IsPrime :=
      RigidFibreComp.isPrime_span_of_geomComponent cT' ρ (G i) hGr hGne hGvan hGirr
    have h𝔓prime : (𝔓 i).IsPrime := Ideal.comap_isPrime inclR (𝔔 i)
    -- Every `liftFs F` belongs to `𝔔 i`
    have hFs_mem : ∀ F ∈ Fs, liftFs F ∈ 𝔔 i := by
      intro F hF
      have hvanF : ∀ z ∈ anSetAt cT' ρ (G i : Set _),
          evalPS ((liftFs F : T) : MvPowerSeries (σ ⊕ Fin M) Ki) (z - cT') = 0 := by
        intro z hz
        have hzX : z ∈ anSetAt cT' ρ (FsH : Set _) := by
          rw [hGeq]; exact Set.mem_iUnion.mpr ⟨i, hz⟩
        exact hzX.2 _ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hF)))
      obtain ⟨t, ht, hteq⟩ := hGvan _ (liftFs F).2 hvanF
      have : t = liftFs F := Subtype.ext hteq
      exact this ▸ ht
    -- Finiteness of `T / 𝔔 i` over `R` (and of `FibRing / (eT '' 𝔔 i)` over `BaseRing`)
    let gs : (G i) → MixedTate.FibRing Ki N₁ M η := fun g => eT ⟨g.1, hGr g.1 g.2⟩
    have hspan_eq : Ideal.span (Set.range gs) = (𝔔 i).map eT.toRingHom := by
      dsimp only [𝔔]
      rw [Ideal.map_span]
      refine congrArg Ideal.span (Set.ext fun f => ?_)
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩; exact ⟨⟨g, hGr g hg⟩, hg, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t.1, ht⟩, rfl⟩
    have hI_le : Ideal.span ((MixedTate.liftF M η cFin' : _ → MixedTate.FibRing Ki N₁ M η) ''
        (Fs_e : Set _)) ≤ Ideal.span (Set.range gs) := by
      rw [hspan_eq, Ideal.span_le]
      rintro _ ⟨F', hF', rfl⟩
      rw [hFs_e, Finset.coe_map] at hF'
      obtain ⟨F, hF, rfl⟩ := hF'
      have hmem := hFs_mem F hF
      have hmem' : eT (liftFs F) ∈ (𝔔 i).map eT.toRingHom := Ideal.mem_map_of_mem eT.toRingHom hmem
      have heq : eT (liftFs F) = MixedTate.liftF M η cFin' (MvPolynomial.rename e F) :=
        eT.apply_symm_apply _
      rwa [heq] at hmem'
    haveI hfin_gs : Module.Finite (MixedTate.BaseRing Ki N₁ η)
        (MixedTate.FibRing Ki N₁ M η ⧸ Ideal.span (Set.range gs)) := by
      letI : Module.Finite (MixedTate.BaseRing Ki N₁ η)
          (MixedTate.FibRing Ki N₁ M η ⧸ Ideal.span ((MixedTate.liftF M η cFin' :
            _ → MixedTate.FibRing Ki N₁ M η) '' (Fs_e : Set _))) := by
        convert hfinMod using 2 <;> rfl
      exact Module.Finite.of_surjective
        (Ideal.Quotient.factorₐ (MixedTate.BaseRing Ki N₁ η) hI_le).toLinearMap
        (Ideal.Quotient.factor_surjective hI_le)
    -- Equal Krull dimensions: `R / 𝔓 i ↪ T / 𝔔 i` is finite injective
    have hdim : ringKrullDim (T ⧸ 𝔔 i) = ringKrullDim (R ⧸ 𝔓 i) := by
      letI : Algebra R (T ⧸ 𝔔 i) := ((Ideal.Quotient.mk (𝔔 i)).comp inclR).toAlgebra
      haveI hfinRT : Module.Finite R (T ⧸ 𝔔 i) := by
        have hcomap : (Ideal.span (Set.range gs)) = Ideal.map eT.toRingHom (𝔔 i) := hspan_eq
        let qEquiv : (MixedTate.FibRing Ki N₁ M η ⧸ Ideal.span (Set.range gs)) ≃+* (T ⧸ 𝔔 i) :=
          (Ideal.quotientEquiv (𝔔 i) (Ideal.span (Set.range gs)) eT hcomap).symm
        obtain ⟨s, hs⟩ := hfin_gs.fg_top
        refine ⟨⟨s.image qEquiv, ?_⟩⟩
        rw [eq_top_iff]
        intro w _
        obtain ⟨w', rfl⟩ := qEquiv.surjective w
        have hw' : w' ∈ Submodule.span (MixedTate.BaseRing Ki N₁ η) (s : Set _) := by
          rw [hs]; exact Submodule.mem_top
        have hmem_span : ∀ u ∈ Submodule.span (MixedTate.BaseRing Ki N₁ η) (s : Set _),
            qEquiv u ∈ Submodule.span R ((s.image qEquiv : Finset (T ⧸ 𝔔 i)) : Set (T ⧸ 𝔔 i)) := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem x hx =>
            exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
          | zero => rw [qEquiv.map_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [qEquiv.map_add]; exact Submodule.add_mem _ hx hy
          | smul r x _ hx =>
            have hsmul : qEquiv (r • x) = (eR.symm r) • qEquiv x := by
              rw [Algebra.smul_def, Algebra.smul_def, qEquiv.map_mul]
              congr 1
              obtain ⟨r₀, rfl⟩ := eR.surjective r
              change Ideal.Quotient.mk (𝔔 i) (eT.symm (algebraMap _ _ (eR r₀))) =
                Ideal.Quotient.mk (𝔔 i) (inclR (eR.symm (eR r₀)))
              rw [eR.symm_apply_apply]
              rfl
            rw [hsmul]
            exact Submodule.smul_mem _ _ hx
        exact hmem_span w' hw'
      letI : Algebra (R ⧸ 𝔓 i) (T ⧸ 𝔔 i) :=
        (Ideal.quotientMap (𝔔 i) inclR le_rfl).toAlgebra
      haveI : Algebra.IsIntegral (R ⧸ 𝔓 i) (T ⧸ 𝔔 i) := ⟨fun w => by
        obtain ⟨p, hp, hpe⟩ := IsIntegral.of_finite R w
        refine ⟨p.map (Ideal.Quotient.mk (𝔓 i)), hp.map _, ?_⟩
        rw [Polynomial.eval₂_map]
        have : (algebraMap (R ⧸ 𝔓 i) (T ⧸ 𝔔 i)).comp (Ideal.Quotient.mk (𝔓 i)) =
            algebraMap R (T ⧸ 𝔔 i) := by ext r; rfl
        rw [this, hpe]⟩
      haveI : FaithfulSMul (R ⧸ 𝔓 i) (T ⧸ 𝔔 i) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.quotientMap_injective
      exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    -- Projection equality and `IsKAn` simultaneously from `RigidFibreComp.image_ideal_eq_anSetAt`
    obtain ⟨L, hLsub, hLk, hLover, hLsph⟩ :=
      Sec7FinitePres.exists_sphComplete_subfield
        (coeffSet (G i : Set (MvPowerSeries (σ ⊕ Fin M) Ki))) hGL
    have hgsL : ∀ g : G i, MixedImage.CoeffInT L (gs g) := by
      intro g
      rw [RigidFibreComp.coeffInT_iff_unNest]
      intro t
      have h1 : (RigidFibreComp.unNestRingEquiv (gs g) : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) =
          MvPowerSeries.renameEquiv Ki eSum g.1 := by
        change ((RigidFibreComp.unNestRingEquiv
          (RigidFibreComp.unNestRingEquiv.symm (eSum_alg ⟨g.1, hGr g.1 g.2⟩)) :
          MvPowerSeries.IsRestricted.subring (R := Ki) (RigidFibreComp.sumRadii N₁ M η)) :
          MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) = _
        rw [RigidFibreComp.unNestRingEquiv.apply_symm_apply]
        exact MvPowerSeries.IsRestricted.coe_renameAlgEquivOfEq eSum
          (RigidFibreComp.sumRadii N₁ M η) hρsume ⟨g.1, hGr g.1 g.2⟩
      rw [h1]
      have h1' := MvPowerSeries.coeff_equivMapDomain_rename eSum g.1 (t.equivMapDomain eSum.symm)
      have h2 : (t.equivMapDomain eSum.symm).equivMapDomain eSum = t := by ext j; simp
      rw [h2] at h1'
      change MvPowerSeries.coeff t (MvPowerSeries.rename eSum g.1) ∈ L
      rw [h1']
      exact hLsub ⟨g.1, g.2, t.equivMapDomain eSum.symm, rfl⟩
    obtain ⟨Hs, hHsr, hHsL, hHsI, hIm⟩ :=
      RigidFibreComp.image_ideal_eq_anSetAt hnt L hLsph η hη0 gs hgsL hfin_gs cFin'
    set Hs' : Finset (MvPowerSeries σ Ki) :=
      Hs.image (fun h => MvPowerSeries.renameEquiv Ki e.symm h) with hHs'
    have hHs'r : ∀ h ∈ Hs', MvPowerSeries.IsRestricted ρσ h := by
      intro h hh
      obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.mp hh
      rw [MvPowerSeries.isRestricted_renameEquiv_iff]
      have : ρσ ∘ e.symm = fun _ : Fin N₁ => η := rfl
      rw [this]
      exact hHsr h₀ hh₀
    have hHs'L : IsOverFiniteKinf Fq Ki (coeffSet (Hs' : Set (MvPowerSeries σ Ki))) := by
      refine hLover _ ?_
      rintro a ⟨h, hh, s, rfl⟩
      simp only [hHs', Finset.mem_coe, Finset.mem_image] at hh
      obtain ⟨h₀, hh₀, rfl⟩ := hh
      have h1 := MvPowerSeries.coeff_equivMapDomain_rename e.symm h₀ (s.equivMapDomain e)
      have h2 : (s.equivMapDomain e).equivMapDomain e.symm = s := by ext j; simp
      rw [h2] at h1
      change MvPowerSeries.coeff s (MvPowerSeries.rename e.symm h₀) ∈ L
      rw [h1]
      exact hHsL ⟨h₀, hh₀, s.equivMapDomain e, rfl⟩
    have hsub1 : (fun x a => x (Sum.inl a)) '' anSetAt cT' ρ (Subtype.val '' (𝔔 i : Set T)) ⊆
        anSetAt c' ρσ (Subtype.val '' (𝔓 i : Set R)) := by
      rintro y ⟨x, hx, rfl⟩
      refine ⟨fun a => hx.1 (Sum.inl a), ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      rw [← hinclR_eval x hx.1 r]
      exact hx.2 _ ⟨inclR r, hr, rfl⟩
    have hsub2 : anSetAt c' ρσ (Subtype.val '' (𝔓 i : Set R)) ⊆
        anSetAt c' ρσ (Hs' : Set (MvPowerSeries σ Ki)) := by
      rintro y ⟨hy, hvan⟩
      refine ⟨hy, fun h hh => ?_⟩
      obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
      obtain ⟨r, hr, hrI⟩ := hHsI h₀ hh₀
      have hr𝔓 : eR.symm r ∈ 𝔓 i := by
        rw [Ideal.mem_comap]
        have hmem : eT.symm (algebraMap _ _ r) ∈ 𝔔 i := by
          rw [hspan_eq] at hrI
          obtain ⟨t, ht, hteq⟩ := (Ideal.mem_map_iff_of_surjective eT.toRingHom eT.surjective).mp hrI
          have : t = eT.symm (algebraMap _ _ r) := eT.injective (by simpa using hteq)
          exact this ▸ ht
        simpa [inclR] using hmem
      have h0 := hvan _ ⟨eR.symm r, hr𝔓, rfl⟩
      have heq : ((eR.symm r : R) : MvPowerSeries σ Ki) = MvPowerSeries.renameEquiv Ki e.symm h₀ := by
        rw [heR_symm_coe r, hr]
      rwa [heq] at h0
    have hsub3 : anSetAt c' ρσ (Hs' : Set (MvPowerSeries σ Ki)) ⊆
        (fun x a => x (Sum.inl a)) '' anSetAt cT' ρ (Subtype.val '' (𝔔 i : Set T)) := by
      rintro y ⟨hy, hvan⟩
      have hyFin : y ∘ e.symm ∈ anSetAt cFin' (fun _ => η) (Hs : Set _) := by
        refine ⟨fun j => hy (e.symm j), fun h₀ hh₀ => ?_⟩
        have h0 := hvan _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hh₀))
        rw [evalPS_renameEquiv] at h0
        have : (y - c') ∘ e.symm = y ∘ e.symm - cFin' := by funext j; simp [cFin', cFin, c']
        rwa [this] at h0
      rw [← hIm] at hyFin
      obtain ⟨hyF, z, hz, hgz⟩ := hyFin
      let x : σ ⊕ Fin M → Ki := Sum.elim y z
      have hx : x ∈ polydisc cT' ρ := by
        rintro (a | k)
        · exact hy a
        · simpa [x, cT', ρ] using hz k
      have hxG : x ∈ anSetAt cT' ρ (G i : Set _) := by
        refine ⟨hx, fun g hg => ?_⟩
        have h0 := hgz ⟨g, hg⟩
        have heq := heT_eval x hx (gs ⟨g, hg⟩)
        have hts : eT.symm (gs ⟨g, hg⟩) = ⟨g, hGr g hg⟩ := eT.symm_apply_apply _
        rw [hts] at heq
        rw [heq]
        have hsub' : ((fun a => x (Sum.inl a) - c' a) ∘ e.symm) = y ∘ e.symm - cFin' := by
          funext j; simp [x, cFin', cFin, c']
        have heq_evT : ∀ (u₁ u₂ : Fin N₁ → Ki) (hu₁ : ∀ j, ‖u₁ j‖ ≤ η) (hu₂ : ∀ j, ‖u₂ j‖ ≤ η)
            (h : u₁ = u₂) (v : Fin M → Ki) (hv : ∀ k, ‖v k‖ ≤ 1) (f : MixedTate.FibRing Ki N₁ M η),
            MixedTate.evT u₁ hu₁ v hv f = MixedTate.evT u₂ hu₂ v hv f := by
          rintro _ _ _ _ rfl _ _ _; rfl
        have hEq := heq_evT ((fun a => x (Sum.inl a) - c' a) ∘ e.symm) (y ∘ e.symm - cFin')
          (fun j => hx (Sum.inl (e.symm j))) (fun j => hyF j) hsub'
          (fun k => x (Sum.inr k)) (fun k => by simpa [cT', ρ] using hx (Sum.inr k)) (gs ⟨g, hg⟩)
        exact hEq.trans h0
      refine ⟨x, ?_, rfl⟩
      rwa [RigidFibreComp.anSetAt_span_eq cT' ρ (G i : Set _) hGr]
    have hProj : (fun x a => x (Sum.inl a)) '' anSetAt cT' ρ (Subtype.val '' (𝔔 i : Set T)) =
        anSetAt c' ρσ (Subtype.val '' (𝔓 i : Set R)) :=
      Set.Subset.antisymm hsub1 (hsub2.trans hsub3)
    have hKAn : IsKAn Fq c' η (anSetAt c' ρσ (Subtype.val '' (𝔓 i : Set R))) :=
      ⟨Hs', hHs'r, hHs'L, Set.Subset.antisymm hsub2 (hsub3.trans hsub1)⟩
    exact ⟨h𝔔prime, h𝔓prime, hProj, hdim, hKAn⟩

/-- **Irreducible components of the fibre system over a stratum** (proved from
`fibre_components_data` (proved) and the proved helpers above, opus-zpl-f7j).
Let `Z = modelZero Fs` be finite over the `k`-rational ball `U = B(c, η)` (`FinAt`), with
coefficients in a finite extension of `k_∞`, and let `S = V(H) ⊆ U` be as in
`exists_kComponents`. Then `X = Z ∩ p⁻¹(S)` is the union of finitely many closed sets
`C_1, …, C_m` (its irreducible components), each with a dimension `d_i`, such that
* every irreducible germ of `C_i` (minimal prime of its germ ideal) at any point has dimension
  `d_i`;
* the image `p(C_i)` is analytic over a finite extension of `k_∞`, irreducible, and every
  irreducible germ of `p(C_i)` at any point has dimension `d_i`.

Proof (literature). `X` is the affinoid `Sp(B)`, `B = T/(F, H)`, `T = L⟨(y - c)/η, z⟩` (the mixed
equations recentred at `c` are restricted series over `L`); by Conrad, Theorem 3.4.2, after a
finite extension `L'/L` its irreducible components are geometrically irreducible: `C_i = V(𝔔_i)`,
`𝔔_i` a minimal prime of the Tate algebra `T_{Ki}` over `(F, H)`, generated by `L'`-rational
series. `d_i = dim T_{Ki}/𝔔_i`. Equidimensionality of the germs of `C_i` at its points:
`Rigid.germDim_eq_of_minimal_prime` (4), transported to the index type `σ ⊕ Fin M`; at points
outside the closed set `C_i` the germ ideal is `⊤`. `T_{Ki}/𝔔_i` is finite over
`R = Ki⟨(y - c)/η⟩` (`FinAt`), so `p(C_i) = V(𝔔_i ∩ R)` (lying over, and the points of an affinoid
over the algebraically closed `Ki` are its maximal ideals, BGR 7.1.1), `𝔔_i ∩ R` is prime of
dimension `dim R/(𝔔_i ∩ R) = d_i` (finite injective), generated over `L'` (the kernel of
`R_{L'} → T_{L'}/𝔔_i^{L'}` commutes with the flat base change to `Ki`, cf.
`MixedImage.image_eq_anSetAt`); irreducible by the affinoid Nullstellensatz; equidimensional by
(4). -/
theorem exists_fibreComponents {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F)) (e : σ ≃ Fin (Fintype.card σ))
    (c : σ → RatFunc Fq) (η : ℝ) (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η))
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ (m : ℕ) (C : Fin m → Set (σ ⊕ Fin M → Ki)) (d : Fin m → ℕ),
      modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
            (H : Set (MvPowerSeries σ Ki))} = ⋃ i, C i ∧
      ∀ i, IsClosed (C i) ∧
        (∀ x, ∀ 𝔮 ∈ (germIdeal x (C i)).minimalPrimes, germDim 𝔮 = d i) ∧
        IsKAn Fq (fun a => algebraMap (RatFunc Fq) Ki (c a)) η
          ((fun x a => x (Sum.inl a)) '' C i) ∧
        IsKIrred Fq (fun a => algebraMap (RatFunc Fq) Ki (c a)) η
          ((fun x a => x (Sum.inl a)) '' C i) ∧
        ∀ y, ∀ 𝔭 ∈ (germIdeal y ((fun x a => x (Sum.inl a)) '' C i)).minimalPrimes,
          germDim 𝔭 = d i := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1 := by
    have hθ : ‖theta Fq Ki‖ = (Fintype.card Fq : ℝ) := CinfField.norm_theta
    have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    refine ⟨(theta Fq Ki)⁻¹, ?_, ?_⟩
    · rw [norm_inv, hθ]; positivity
    · rw [norm_inv, hθ]; exact inv_lt_one_of_one_lt₀ hq
  obtain ⟨m, 𝔔, 𝔓, hX, hdata⟩ := fibre_components_data Fs hFs e c η hη hfin H hHr hHL
  have hρσ : IsRadius Ki (fun _ : σ => η) := fun _ => by
    obtain ⟨a, ha0, ha⟩ := hη
    exact ⟨_, (map_ne_zero _).mpr ha0, ha⟩
  have hρ : IsRadius Ki (Sum.elim (fun _ : σ => η) (fun _ : Fin M => (1 : ℝ))) := by
    rintro (i | k)
    · exact hρσ i
    · exact ⟨1, one_ne_zero, norm_one⟩
  choose d hd using fun i => exists_ringKrullDim_quotient_eq _ hρσ (𝔓 i) (hdata i).2.1
  refine ⟨m, fun i => _, d, hX, fun i => ⟨isClosed_anSetAt_ideal _ _ (fun i => by
    obtain ⟨a, ha0, ha⟩ := hρ i
    exact ha ▸ norm_pos_iff.mpr ha0) _, fun x 𝔮 h𝔮 => ?_, ?_, ?_,
    fun y 𝔭 h𝔭 => ?_⟩⟩
  · rw [germDim_eq_of_minimal_prime_fintype hKi _ _ hρ (𝔔 i) (hdata i).1 x 𝔮 h𝔮, (hdata i).2.2.2.1,
      hd i]
  · rw [(hdata i).2.2.1]
    exact (hdata i).2.2.2.2
  · rw [(hdata i).2.2.1]
    exact isKIrred_anSetAt_prime Fq _ hρσ (𝔓 i) (hdata i).2.1
  · rw [(hdata i).2.2.1] at h𝔭
    rw [germDim_eq_of_minimal_prime_fintype hKi _ _ hρσ (𝔓 i) (hdata i).2.1 y 𝔭 h𝔭, hd i]

/-- **The good locus of a stratum** (proved from `Rigid.exists_smooth_dense` (1),
`exists_kComponents` and `exists_fibreComponents`; the manuscript's
`𝒮_{j+1} = Sing(𝒮_j) ∪ ⋃ p(C)` and the first half of the proof of `lem:dominance`). Let `Z = modelZero
Fs` be finite over the `k`-rational ball `U = B(c, η)` (`FinAt`), and let `S = V(H) ⊆ U` be
nonempty, cut out by restricted series `H` with coefficients in a finite extension of `k_∞`. There
are finitely many restricted series `H'`, again with coefficients in a finite extension of `k_∞`,
with `V(H ∪ H') ≠ S`, such that at every point `x ∈ Z` over `y ∈ S ∖ V(H ∪ H')` the set `S` is smooth
at `y` of some dimension `s'` and every irreducible germ of `Z ∩ p⁻¹(S)` at `x` has dimension `s'`.

Proof (manuscript; from `Rigid.exists_smooth_dense` (1), `Rigid.germIdeal_zeroSet_eq_radical`
(2), `Rigid.germDim_eq_of_minimal_prime` (4)). Let `B₁ = V(H ∪ H₁)` be the non-smooth locus of (1).
Over `Ki`, `Z ∩ p⁻¹(U ∩ S)` is the zero set of the ideal `(F, H)` of the Tate algebra
`Ki⟨(y - c)/η, z⟩`, finite over `Ki⟨(y - c)/η⟩/(H)` by `FinAt`; let `Q_1, …, Q_m` be its minimal
primes (irreducible components `C_i`, defined over a finite extension of `k_∞`, Conrad, Lemma 3.4.1
and Theorem 3.4.2) and `B₂` the union of the images `p(C_i) = V(Q_i ∩ Ki⟨(y - c)/η⟩)` (lying over)
that are not irreducible components of `S`; `B₂` is analytic over a finite extension of `k_∞`
(`MixedImage.image_eq_anSetAt`) and contains no component of `S`. `H'` are the products of the
equations of `B₁` and `B₂`; `V(H ∪ H') = B₁ ∪ B₂ ≠ S` because both are nowhere dense in the nonempty
`S`. At `y ∈ S ∖ (B₁ ∪ B₂)`: `y` lies on a unique component `𝒯` of `S`, of dimension `s'`, smooth at
`y`; every `C_i` through `x` has `p(C_i) = 𝒯`, so `dim C_i = s'` (finite and onto); an irreducible
germ `𝔮` of `Z ∩ p⁻¹(S)` at `x` contains the germ ideal of some `C_i` through `x` (germ ideals of a
finite union intersect, by (2)) and is minimal over it, so `germDim 𝔮 = dim C_i = s'` by (4).

Lean proof (opus-zpl-f7g). `H₁` from (1); components `T_j` of `S` (`exists_kComponents`) and
`C_i` of `X` with images `D_i = p(C_i)` (`exists_fibreComponents`). The bad set is
`V(H ∪ H₁) ∪ ⋃_{j ≠ k} (T_j ∩ T_k) ∪ ⋃ {D_i : D_i is not a T_k}`, analytic over a finite extension of
`k_∞` (`isKAn_union`, `isKAn_iUnion`), so equal to `V(H')` on `S`. It does not contain `S`: a
component `T_j` lying in it lies in one piece (`IsKIrred`); not in `V(H ∪ H₁)` by density of the
smooth locus at a point of `T_j` off the other (closed) components, not in `T_j' ∩ T_k` or in a
`D_i ≠ T_k` by irredundance. At a good `y = p(x)`: `S` is smooth at `y` of dimension `s'`, a
minimal prime `𝔮` of the germ ideal of `X = ⋃ C_i` at `x` is minimal over that of some `C_i ∋ x`
(`mem_minimalPrimes_of_iUnion`), so `germDim 𝔮 = d_i`; `D_i ∋ y` is a component `T_k`, the only one
through `y`, so the germ of `D_i` at `y` is the (prime, by smoothness) germ of `S`, of dimension `s'`
and `d_i`. -/
theorem good_locus_core {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F)) (e : σ ≃ Fin (Fintype.card σ))
    (c : σ → RatFunc Fq) (η : ℝ) (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η))
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki))))
    (hne : (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
      (H : Set (MvPowerSeries σ Ki))).Nonempty) :
    ∃ H' : Finset (MvPowerSeries σ Ki), (∀ h ∈ H', MvPowerSeries.IsRestricted (fun _ => η) h) ∧
      IsOverFiniteKinf Fq Ki (coeffSet (H' : Set (MvPowerSeries σ Ki))) ∧
      anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
          ((H : Set (MvPowerSeries σ Ki)) ∪ H') ≠
        anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) ∧
      ∀ x ∈ modelZero Fs,
        (fun a => x (Sum.inl a)) ∈
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) →
        (fun a => x (Sum.inl a)) ∉ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a))
          (fun _ => η) ((H : Set (MvPowerSeries σ Ki)) ∪ H') →
        ∃ s' : ℕ, IsSmoothAt (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
            (H : Set (MvPowerSeries σ Ki))) (fun a => x (Sum.inl a)) s' ∧
          ∀ 𝔮 ∈ (germIdeal x (modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
              anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
                (H : Set (MvPowerSeries σ Ki))})).minimalPrimes, germDim 𝔮 = s' := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨H₁, hH₁r, hH₁L, hdense, hsmooth⟩ := Rigid.exists_smooth_dense c η hη H hHr hHL
  obtain ⟨n, T, hST, hT⟩ := exists_kComponents (Ki := Ki) c η hη H hHr hHL
  obtain ⟨m, C, d, hXC, hC⟩ := exists_fibreComponents Fs hFs e c η hη hfin H hHr hHL
  set c' : σ → Ki := fun a => algebraMap (RatFunc Fq) Ki (c a) with hc'
  set S := anSetAt c' (fun _ => η) (H : Set (MvPowerSeries σ Ki)) with hS
  set D : Fin m → Set (σ → Ki) := fun i => (fun x a => x (Sum.inl a)) '' C i with hD
  -- the three parts of the bad set
  set P₁ := anSetAt c' (fun _ => η) ((H : Set (MvPowerSeries σ Ki)) ∪ H₁) with hP₁
  set Q₂ : Fin n × Fin n → Set (σ → Ki) :=
    fun jk => if jk.1 ≠ jk.2 then T jk.1 ∩ T jk.2 else ∅ with hQ₂
  set Q₃ : Fin m → Set (σ → Ki) := fun i => if ∃ k, D i = T k then ∅ else D i with hQ₃
  have hP₁K : IsKAn Fq c' η P₁ := by
    refine ⟨H ∪ H₁, fun h hh => (Finset.mem_union.mp hh).elim (hHr h) (hH₁r h), ?_, ?_⟩
    · rw [Finset.coe_union, coeffSet_union]
      exact isOverFiniteKinf_union hHL hH₁L
    · rw [Finset.coe_union]
  have hQ₂K : ∀ jk, IsKAn Fq c' η (Q₂ jk) := fun jk => by
    simp only [hQ₂]
    split_ifs
    · exact isKAn_inter (hT _).1 (hT _).1
    · exact isKAn_empty
  have hQ₃K : ∀ i, IsKAn Fq c' η (Q₃ i) := fun i => by
    simp only [hQ₃]
    split_ifs
    · exact isKAn_empty
    · exact (hC i).2.2.1
  have hP₁₂K : IsKAn Fq c' η (P₁ ∪ ⋃ jk, Q₂ jk) := isKAn_union hP₁K (isKAn_iUnion _ hQ₂K)
  have hP₃K : IsKAn Fq c' η (⋃ i, Q₃ i) := isKAn_iUnion _ hQ₃K
  obtain ⟨H', hH'r, hH'L, hBad⟩ := isKAn_union hP₁₂K hP₃K
  have hSH' : anSetAt c' (fun _ => η) ((H : Set (MvPowerSeries σ Ki)) ∪ H') =
      S ∩ ((P₁ ∪ ⋃ jk, Q₂ jk) ∪ ⋃ i, Q₃ i) := by
    rw [anSetAt_union_eq, ← hBad]
  -- basic facts on the components
  have hmemT : ∀ y ∈ S, ∃ j, y ∈ T j := fun y hy => by
    rw [hST] at hy
    exact Set.mem_iUnion.mp hy
  have hTS : ∀ j, T j ⊆ S := fun j y hy => by
    rw [hST]
    exact Set.mem_iUnion.mpr ⟨j, hy⟩
  have hDS : ∀ i, D i ⊆ ⋃ j, T j := by
    rintro i _ ⟨x, hx, rfl⟩
    have hx' : x ∈ modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈ S} := by
      rw [hXC]
      exact Set.mem_iUnion.mpr ⟨i, hx⟩
    rw [← hST]
    exact hx'.2
  have hTcl : ∀ j, IsClosed (T j) := fun j => by
    obtain ⟨G, hG, -, hTj⟩ := (hT j).1
    rw [hTj]
    exact isClosed_anSetAt c' η _ hG
  have hnotsub : ∀ j, ¬ T j ⊆ ⋃ k : {k // k ≠ j}, T k := by
    intro j hsub
    obtain ⟨k, hk⟩ := (hT j).2.1.exists_subset (fun k : {k // k ≠ j} => T k)
      (fun k => (hT k).1) hsub
    exact (hT j).2.2 k k.2 hk
  have hOopen : ∀ j, IsOpen (⋃ k : {k // k ≠ j}, T k)ᶜ := fun j =>
    (isClosed_iUnion_of_finite fun k : {k // k ≠ j} => hTcl k.1).isOpen_compl
  refine ⟨H', hH'r, hH'L, ?_, ?_⟩
  · -- the bad set does not contain `S`
    rw [hSH']
    intro heq
    have hSB : S ⊆ (P₁ ∪ ⋃ jk, Q₂ jk) ∪ ⋃ i, Q₃ i := fun y hy => by
      rw [← heq] at hy
      exact hy.2
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨j, hj⟩ := hmemT y₀ hy₀
    have hTj := (hTS j).trans hSB
    rcases (hT j).2.1.subset_or hP₁₂K hP₃K hTj with h12 | h3
    · rcases (hT j).2.1.subset_or hP₁K (isKAn_iUnion _ hQ₂K) h12 with h1 | h2
      · -- `T_j` would lie in the non-smooth locus: density
        obtain ⟨y₁, hy₁T, hy₁O⟩ := Set.not_subset.mp (hnotsub j)
        obtain ⟨y₂, hy₂O, hy₂S, hy₂n⟩ :=
          mem_closure_iff.mp (hdense (hTS j hy₁T)) _ (hOopen j) hy₁O
        obtain ⟨k, hk⟩ := hmemT y₂ hy₂S
        by_cases hkj : k = j
        · subst hkj
          exact hy₂n (h1 hk)
        · exact hy₂O (Set.mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩)
      · obtain ⟨jk, hjk⟩ := (hT j).2.1.exists_subset _ hQ₂K h2
        by_cases h : jk.1 ≠ jk.2
        · simp only [hQ₂, if_pos h] at hjk
          by_cases h1 : jk.1 = j
          · have h2' : jk.2 ≠ j := fun h2' => h (h1.trans h2'.symm)
            exact (hT j).2.2 jk.2 h2' (hjk.trans Set.inter_subset_right)
          · exact (hT j).2.2 jk.1 h1 (hjk.trans Set.inter_subset_left)
        · simp only [hQ₂, if_neg h] at hjk
          exact hjk hj
    · obtain ⟨i, hi⟩ := (hT j).2.1.exists_subset _ hQ₃K h3
      by_cases h : ∃ k, D i = T k
      · simp only [hQ₃, if_pos h] at hi
        exact hi hj
      · simp only [hQ₃, if_neg h] at hi
        obtain ⟨k, hk⟩ := (hC i).2.2.2.1.exists_subset T (fun k => (hT k).1) (hDS i)
        have hkj : k = j := by
          by_contra hkj
          exact (hT j).2.2 k hkj (hi.trans hk)
        subst hkj
        exact h ⟨k, Set.Subset.antisymm hk hi⟩
  · -- the good points
    intro x hx hyS hybad
    set y : σ → Ki := fun a => x (Sum.inl a) with hy
    rw [hSH'] at hybad
    have hyB : y ∉ (P₁ ∪ ⋃ jk, Q₂ jk) ∪ ⋃ i, Q₃ i := fun h => hybad ⟨hyS, h⟩
    simp only [Set.mem_union, not_or] at hyB
    obtain ⟨⟨hy1, hy2⟩, hy3⟩ := hyB
    obtain ⟨s', hsm⟩ := hsmooth y ⟨hyS, hy1⟩
    refine ⟨s', hsm, fun 𝔮 h𝔮 => ?_⟩
    rw [hXC] at h𝔮
    obtain ⟨i, hi⟩ := mem_minimalPrimes_of_iUnion x C 𝔮 h𝔮
    have hxC : x ∈ C i := mem_of_germIdeal_ne_top x (hC i).1 fun htop =>
      hi.1.1.ne_top (top_le_iff.mp (htop ▸ hi.1.2))
    have hyD : y ∈ D i := ⟨x, hxC, rfl⟩
    have hex : ∃ k, D i = T k := by
      by_contra h
      refine hy3 (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      simp only [hQ₃, if_neg h]
      exact hyD
    obtain ⟨k, hk⟩ := hex
    have hyT : y ∈ T k := hk ▸ hyD
    have hyO : y ∈ (⋃ k' : {k' // k' ≠ k}, T k')ᶜ := by
      intro h
      obtain ⟨⟨k', hk'⟩, hy'⟩ := Set.mem_iUnion.mp h
      refine hy2 (Set.mem_iUnion.mpr ⟨(k', k), ?_⟩)
      simp only [hQ₂, if_pos hk']
      exact ⟨hy', hyT⟩
    obtain ⟨r₀, hr₀, hsub⟩ := exists_polydisc_subset (hOopen k) hyO
    have hgerm : germIdeal y (D i) = germIdeal y S := by
      apply le_antisymm
      · rw [← germIdeal_inter_eq y S _ hr₀ hsub, hk]
        refine germIdeal_antitone y fun y' hy' => ?_
        obtain ⟨k', hk'⟩ := hmemT y' hy'.1
        by_cases h : k' = k
        · exact h ▸ hk'
        · exact absurd (Set.mem_iUnion.mpr ⟨⟨k', h⟩, hk'⟩) hy'.2
      · rw [hk]
        exact germIdeal_antitone y (hTS k)
    obtain ⟨hprime, hdimS⟩ := Rigid.isSmoothAt_germ_of_complete
      (Rigid.exists_norm_pos_lt_one_of_cinfField Fq Ki) S y s' hsm
    have hmin : germIdeal y S ∈ (germIdeal y (D i)).minimalPrimes := by
      rw [hgerm]
      exact ⟨⟨hprime, le_rfl⟩, fun _ h _ => h.2⟩
    have h1 := (hC i).2.2.2.2 y _ hmin
    have h2 := (hC i).2.1 x 𝔮 hi
    rw [h2, ← h1]
    exact hdimS


/-- **Noetherian induction over the strata** (proved from `good_locus_core` and
`germFinOver_of_core`): for every stratum `S = V(H)` (restricted equations over a finite extension
of `k_∞`) the points of `Z` over `S` are covered by finitely many strata with the germ data of
`lem:dominance`. Induction on the ideal generated by `H` in the Noetherian Tate algebra
`Ki⟨(y - c)/η⟩`: `good_locus_core` gives `H'` with `V(H ∪ H') ⊊ V(H)`, hence a strictly larger
ideal; the points over `V(H) ∖ V(H ∪ H')` are good for `S`, the others are covered by induction. -/
theorem strata_cover {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F)) (e : σ ≃ Fin (Fintype.card σ))
    (c : σ → RatFunc Fq) (η : ℝ) (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η))
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ (J : ℕ) (Hs : Fin J → Finset (MvPowerSeries σ Ki)),
      (∀ i, (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η) h) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries σ Ki)))) ∧
      ∀ x ∈ modelZero Fs,
        (fun a => x (Sum.inl a)) ∈
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) (H : Set _) →
        ∃ i, (fun a => x (Sum.inl a)) ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a))
            (fun _ => η) (Hs i : Set (MvPowerSeries σ Ki)) ∧
          ∃ s' : ℕ, IsSmoothAt (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a))
              (fun _ => η) (Hs i : Set (MvPowerSeries σ Ki))) (fun a => x (Sum.inl a)) s' ∧
            GermFinOver (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
                (Hs i : Set (MvPowerSeries σ Ki)))
              (modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
                anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
                  (Hs i : Set (MvPowerSeries σ Ki))}) x s' := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hηpos : 0 < η := by
    obtain ⟨a, ha, rfl⟩ := hη
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr ha)
  have hfact : Fact (0 < η) := ⟨hηpos⟩
  have : IsNoetherianRing (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)) :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (c := fun _ : σ => η)
  set c' : σ → Ki := fun a => algebraMap (RatFunc Fq) Ki (c a) with hc'
  set spanT : Finset (MvPowerSeries σ Ki) →
      Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)) :=
    fun H => Ideal.span {t | (t : MvPowerSeries σ Ki) ∈ (H : Set (MvPowerSeries σ Ki))} with hspanT
  suffices key : ∀ I : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : σ => η)),
      ∀ H : Finset (MvPowerSeries σ Ki), (∀ h ∈ H, MvPowerSeries.IsRestricted (fun _ => η) h) →
        IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki))) → spanT H = I →
      ∃ (J : ℕ) (Hs : Fin J → Finset (MvPowerSeries σ Ki)),
        (∀ i, (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η) h) ∧
          IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries σ Ki)))) ∧
        ∀ x ∈ modelZero Fs, (fun a => x (Sum.inl a)) ∈ anSetAt c' (fun _ => η) (H : Set _) →
          ∃ i, (fun a => x (Sum.inl a)) ∈ anSetAt c' (fun _ => η) (Hs i : Set _) ∧
            ∃ s' : ℕ, IsSmoothAt (anSetAt c' (fun _ => η) (Hs i : Set _))
                (fun a => x (Sum.inl a)) s' ∧
              GermFinOver (anSetAt c' (fun _ => η) (Hs i : Set (MvPowerSeries σ Ki)))
                (modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
                  anSetAt c' (fun _ => η) (Hs i : Set (MvPowerSeries σ Ki))}) x s' from
    key _ H hHr hHL rfl
  intro I
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  intro H hHr hHL hHI
  by_cases hne : (anSetAt c' (fun _ => η) (H : Set (MvPowerSeries σ Ki))).Nonempty
  swap
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun x _ hx => absurd ⟨_, hx⟩ hne⟩
  obtain ⟨H', hH'r, hH'L, hH'ne, hgood⟩ := good_locus_core Fs hFs e c η hη hfin H hHr hHL hne
  have hHH'r : ∀ h ∈ H ∪ H', MvPowerSeries.IsRestricted (fun _ => η) h := fun h hh =>
    (Finset.mem_union.mp hh).elim (hHr h) (hH'r h)
  have hHH'L : IsOverFiniteKinf Fq Ki (coeffSet ((H ∪ H' : Finset _) : Set (MvPowerSeries σ Ki))) := by
    rw [Finset.coe_union, coeffSet_union]
    exact isOverFiniteKinf_union hHL hH'L
  have hlt : I < spanT (H ∪ H') := by
    rw [← hHI, hspanT]
    simp only [Finset.coe_union]
    exact span_lt_of_anSetAt_ne c' η _ _ hH'r hH'ne
  obtain ⟨J', Hs', hHs', hcov'⟩ := ih _ hlt (H ∪ H') hHH'r hHH'L rfl
  refine ⟨J' + 1, Fin.cons H Hs', fun i => ?_, fun x hx hxS => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; exact ⟨hHr, hHL⟩
    · simp only [Fin.cons_succ]; exact hHs' i
  by_cases hbad : (fun a => x (Sum.inl a)) ∈
      anSetAt c' (fun _ => η) ((H : Set (MvPowerSeries σ Ki)) ∪ H')
  · have hbad' : (fun a => x (Sum.inl a)) ∈
        anSetAt c' (fun _ => η) ((H ∪ H' : Finset _) : Set (MvPowerSeries σ Ki)) := by
      rw [Finset.coe_union]; exact hbad
    obtain ⟨i, hi⟩ := hcov' x hx hbad'
    exact ⟨i.succ, by simpa only [Fin.cons_succ] using hi⟩
  · obtain ⟨s', hsm, hdim⟩ := hgood x hx hxS hbad
    refine ⟨0, ?_⟩
    simp only [Fin.cons_zero]
    exact ⟨hxS, s', hsm, germFinOver_of_core Fs e c η hfin _ (anSetAt_subset_polydisc _ _ _) x hx
      hxS s' hdim⟩

/-- **The strata of a finite mixed system over a ball** (piece (c); proved by `strata_cover` from
`good_locus_core`, `monic_germ` and `Rigid.finite_of_regular`; the
manuscript's construction before `lem:dominance` and the proof of `lem:dominance`, in the
coordinates of a mixed system). Let `Z = modelZero Fs` be cut out by mixed equations with
coefficients in a finite extension of `k_∞`, and let `Z_U → U` be finite over the ball
`U = B(c, η)` (`FinAt`, after numbering the base coordinates by `e`), `c ∈ k^σ`, `η ∈ |k^×|`.
Then there are finitely many strata `𝒮_i = anSetAt c η (Hs i)` (restricted series over a finite
extension of `k_∞`) such that every point `x ∈ Z` over a `k_∞`-point `y ∈ U` has some `i` with
`y ∈ 𝒮_i`, `𝒮_i` smooth at `y` of some dimension `s'`, and the germ data `GermFinOver` for
`X^{(i)} = Z ∩ p⁻¹(𝒮_i)` at `x`.

Proof (manuscript, `sec:count`, "Strata, branches and leaf fibres"). Work in the affinoid algebra
`R = L⟨(y - c)/η⟩` over a finite extension `L ⊆ Ki` of `k_∞` containing the coefficients, and the
finite `R`-algebra `A = R⟨z⟩/(F_U)` (descent of `FinAt` from `Ki` to `L`, as in
`Sec7FinitePres.imageAn_of_finite`). `𝒮_0 = p(Z_U) = V(ker(R → A))` (lying over), and
`𝒮_{j+1} = Sing(𝒮_j) ∪ ⋃ p(C)` over the components `C` of `X^{(j)} = Z_U ∩ p⁻¹(𝒮_j)` with `p(C)`
not a component of `𝒮_j`; algebraically: radicals, minimal primes, the Jacobian ideal of a
geometrically reduced quotient of `R` (after a finite inseparable extension of `L`), and the
contractions to `R` of the minimal primes of the finite `R`-algebras `A / 𝔞_j A`. Each `𝒮_{j+1}`
is closed and contains no component of `𝒮_j`, so the descending chain of radical ideals of the
Noetherian ring `R` gives a strictly increasing chain of ideals, which terminates; the last
stratum is empty. At `y ∈ 𝒮_j ∖ 𝒮_{j+1}`: `𝒮_j` is smooth at `y` of dimension `s'` (Jacobian
criterion; `IsSmoothAt` by the analytic implicit function theorem, `Infra/RigidIFT.lean`); every
component `C` of `X^{(j)}` through `x` has `p(C)` the component of `𝒮_j` through `y`, so
`dim C = s'` (finite and onto); the germ components of `C` at `x` have dimension `s'`
(equidimensionality of irreducible affinoids at their points, `Rigid.exists_germ_component`,
`Infra/RigidEquidim.lean`, with excellence); and the germ of `X^{(j)} → 𝒮_j` at `x` is finite
because `X^{(j)} → 𝒮_j` is finite (the analytic local ring of a finite `𝒮_j`-space at `x` is a
factor of the stalk of the coherent pushforward at `y`, a finite module over the analytic local
ring at `y`). -/
theorem strata_of_finAt {σ : Type} [Fintype σ] {M : ℕ}
    (Fs : Finset (MvPolynomial σ (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F)) (e : σ ≃ Fin (Fintype.card σ))
    (c : σ → RatFunc Fq) (η : ℝ) (hη : ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = η)
    (hfin : Sec7FinitePres.FinAt Fq Ki
      (Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩)
      (fun i => c (e.symm i), η)) :
    ∃ (J : ℕ) (Hs : Fin J → Finset (MvPowerSeries σ Ki)),
      (∀ i, (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η) h) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries σ Ki)))) ∧
      ∀ x ∈ modelZero Fs,
        (fun a => x (Sum.inl a)) ∈
          polydisc (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η) →
        (∀ a, x (Sum.inl a) ∈ kinf Fq Ki) →
        ∃ i, (fun a => x (Sum.inl a)) ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a))
            (fun _ => η) (Hs i : Set (MvPowerSeries σ Ki)) ∧
          ∃ s' : ℕ, IsSmoothAt (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a))
              (fun _ => η) (Hs i : Set (MvPowerSeries σ Ki))) (fun a => x (Sum.inl a)) s' ∧
            GermFinOver (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
                (Hs i : Set (MvPowerSeries σ Ki)))
              (modelZero Fs ∩ {x' | (fun a => x' (Sum.inl a)) ∈
                anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) (fun _ => η)
                  (Hs i : Set (MvPowerSeries σ Ki))}) x s' := by
  obtain ⟨J, Hs, hHs, hcov⟩ := strata_cover Fs hFs e c η hη hfin ∅ (fun h hh => absurd hh
    (Finset.notMem_empty h)) ⟨∅, fun x hx => absurd hx (Finset.notMem_empty x), by
      rintro a ⟨g, hg, -⟩
      exact absurd hg (Finset.notMem_empty g)⟩
  refine ⟨J, Hs, hHs, fun x hx hxU _ => hcov x hx ⟨hxU, fun g hg => ?_⟩⟩
  exact absurd hg (Finset.notMem_empty g)

/-- **The strata over one ball** (proved from the helpers above; the manuscript's construction before
`lem:dominance`, on one ball of `thm:finitepres`). Every `k_∞`-point `y₀` of the parameter space
lies in a ball `U = B(c, η)`, `c ∈ k^{PIdx}`, `η ∈ |k^×|`, with finitely many strata
`𝒮_i = anSetAt c η (Hs i)` (restricted equations over a finite extension of `k_∞`) and pieces
`X_i ⊆ X` of the Laurent piece `X` lying over `𝒮_i`, such that every point `(y, z) ∈ X` over a
`k_∞`-point `y ∈ U` lies in some `X_i` at which the hypotheses of `lem:dominance` hold.

Proof. `X` is Zariski closed in `B × B_R × {|w| ≤ δ₀⁻¹}` with the auxiliary coordinate `w`,
`w g_j(e(z)) = 1`, and the fibre over `y₀` is finite (`truncation_a_proof`), so the local step of
`thm:finitepres` (`Sec7FinitePres.local_finite`, with `imageAn_of_finite`) gives a ball `U ∋ y₀`
with `X_U → U` finite and `p(X_U)` analytic. Put `𝒮_0 = p(X_U)`, `X^{(i)} = X_U ∩ p⁻¹(𝒮_i)` and
`𝒮_{i+1} = Sing(𝒮_i) ∪ ⋃ p(C)` (`C` a component of `X^{(i)}` with `p(C)` not a component of
`𝒮_i`); the chain terminates by Noetherianity (`Infra/RigidNoether.lean`), and `X_i = X^{(i)}`.
At `y ∈ 𝒮_i ∖ 𝒮_{i+1}`, `𝒮_i` is smooth of some dimension `s'` (`IsSmoothAt`, Jacobian criterion),
every germ component of `X_i` at `(y, z)` lies on a component `C` with `p(C)` the component of
`𝒮_i` through `y`, of dimension `s'` (equidimensionality of excellent local rings,
`Infra/RigidEquidim.lean`), and the germ of `X_U → U` at `(y, z)` is finite.

Lean proof (opus-zpl-s7s): `laurent_model` for `r = θ^a` with `q^a ≥ R` and `c_δ` with
`|c_δ| = δ₀`; finite model fibres over every point from `truncation_a_proof` (radius `q^a`);
`local_finite` on a `k`-rational polydisc about `y₀` gives the ball `U` with `FinAt`;
`strata_of_finAt` gives the strata; at a point `(y, z)`, `model_germ_transfer` and
`germ_transfer_alg` move the germ data to the Laurent piece of radius `q^a`, and
`germIdeal_inter_eq` to radius `R`. -/
theorem strata_local (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀)
    (ch : Chart G) (hch : s ≤ ch.m) (j : Fin l) (y₀ : ch.PIdx → Ki)
    (hy₀ : ∀ a, y₀ a ∈ kinf Fq Ki) :
    ∃ (c : ch.PIdx → RatFunc Fq) (η : ℝ),
      (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η) ∧
      y₀ ∈ polydisc (ch.ptK c) (fun _ => η) ∧
      ∃ (J : ℕ) (Hs : Fin J → Finset (MvPowerSeries ch.PIdx Ki))
        (X : Fin J → Set (ch.PIdx ⊕ Fin G.n → Ki)),
        (∀ i, (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η) h) ∧
          IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries ch.PIdx Ki)))) ∧
        (∀ i, X i ⊆ laurentPiece ch P V R (g j) δ₀ ∧
          ∀ w ∈ X i, (fun a => w (Sum.inl a)) ∈
            anSetAt (ch.ptK c) (fun _ => η) (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ∧
        ∀ (y : ch.PIdx → Ki) (z : Fin G.n → Ki), (∀ a, y a ∈ kinf Fq Ki) →
          y ∈ polydisc (ch.ptK c) (fun _ => η) →
          pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀ →
          ∃ i, pairPt ch y z ∈ X i ∧ ∃ s' : ℕ,
            IsSmoothAt (anSetAt (ch.ptK c) (fun _ => η)
              (Hs i : Set (MvPowerSeries ch.PIdx Ki))) y s' ∧
            germIdeal (pairPt ch y z) (X i) ≠ ⊤ ∧
            ∀ 𝔮 ∈ (germIdeal (pairPt ch y z) (X i)).minimalPrimes,
              germDim 𝔮 = s' ∧
              ∃ h : germIdeal y (anSetAt (ch.ptK c) (fun _ => η)
                  (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ≤
                  𝔮.comap (renameConv (K := Ki)
                    (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))),
                (Ideal.quotientMap 𝔮 (renameConv (K := Ki)
                  (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))) h).Finite := by
  classical
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  -- the radius `R' = q^a ≥ R` (in `|k^×|`) of the mixed model
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt R hq
  set rr : RatFunc Fq := RatFunc.X ^ a with hrr
  have hrr0 : rr ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hrrK : algebraMap (RatFunc Fq) Ki rr ≠ 0 := (map_ne_zero _).mpr hrr0
  set R' : ℝ := ‖algebraMap (RatFunc Fq) Ki rr‖ with hR'
  have hRR' : R ≤ R' := by
    rw [hR', hrr, map_pow, norm_pow, hθ]
    exact ha.le
  obtain ⟨cδ, hcδ, rfl⟩ := hδ₀k
  have hcδK : algebraMap (RatFunc Fq) Ki cδ ≠ 0 := (map_ne_zero _).mpr hcδ
  obtain ⟨Fs, hFs, hiff⟩ := laurent_model G V P ch (g j) rr cδ hrr0 hcδ
  set e : ch.PIdx ≃ Fin (Fintype.card ch.PIdx) := Fintype.equivFin _ with he
  set Fs' := Fs.map ⟨MvPolynomial.rename e, MvPolynomial.rename_injective _ e.injective⟩ with hFs'
  -- (b): the fibres of the model are finite (`lem:truncation`(a) for the radius `R'`)
  have hfib : ∀ y' : Fin (Fintype.card ch.PIdx) → Ki,
      {v : Fin (G.n + 1) → Ki | (∀ i, ‖v i‖ ≤ 1) ∧ ∀ F ∈ Fs', evalMixed F y' v = 0}.Finite := by
    intro y'
    have hfin := truncation_a_proof G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g
      hgK hgA P ch hch R' ⟨_, hrrK, rfl⟩ _ (norm_pos_iff.mpr hcδK) j (fun a => y' (e a))
    refine (hfin.image fun z => Fin.snoc (α := fun _ => Ki)
      (fun i => (algebraMap (RatFunc Fq) Ki rr)⁻¹ * z i)
      (algebraMap (RatFunc Fq) Ki cδ / evalKb (g j) (G.expPt Ki z))).subset ?_
    rintro v ⟨hv1, hv2⟩
    have hmem : (Sum.elim (fun a => y' (e a)) v : ch.PIdx ⊕ Fin (G.n + 1) → Ki) ∈
        modelZero Fs := by
      refine ⟨hv1, fun F hF => ?_⟩
      have := hv2 _ (Finset.mem_map_of_mem _ hF)
      rwa [Function.Embedding.coeFn_mk, evalMixed_rename] at this
    obtain ⟨h1, h2⟩ := (hiff _).mp hmem
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    refine ⟨_, h1, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · dsimp only
      rw [Fin.snoc_last, h2]
    · dsimp only
      rw [Fin.snoc_castSucc, inv_mul_cancel_left₀ hrrK]
  -- a `k`-rational polydisc `D_0` around `y₀`, and the ball of `local_finite`
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (∑ a, ‖y₀ a‖) hq
  set ρ₀ : Fin (Fintype.card ch.PIdx) → ℝ :=
    fun _ => ‖algebraMap (RatFunc Fq) Ki (RatFunc.X ^ b)‖ with hρ₀
  have hρ₀k : IsKRadius Fq Ki ρ₀ := fun _ => ⟨_, pow_ne_zero _ RatFunc.X_ne_zero, rfl⟩
  have hy₀' : (fun i => y₀ (e.symm i)) ∈
      polydisc (fun i => algebraMap (RatFunc Fq) Ki ((0 : Fin _ → RatFunc Fq) i)) ρ₀ := by
    intro i
    simp only [Pi.zero_apply, map_zero, sub_zero, hρ₀, map_pow, norm_pow, hθ]
    exact (Finset.single_le_sum (f := fun a => ‖y₀ a‖) (fun a _ => norm_nonneg (y₀ a))
      (Finset.mem_univ _)).trans hb.le
  obtain ⟨U, hUok, hy₀U, hUfin⟩ := Sec7FinitePres.local_finite 0 ρ₀ hρ₀k Fs'
    (fun y' _ _ => hfib y') _ hy₀' (fun i => hy₀ _)
  set c : ch.PIdx → RatFunc Fq := fun a => U.1 (e a) with hc
  set η : ℝ := U.2 with hη
  have hUfin' : Sec7FinitePres.FinAt Fq Ki Fs' (fun i => c (e.symm i), η) := by
    have : ((fun i => c (e.symm i), η) : (Fin _ → RatFunc Fq) × ℝ) = U := by
      ext i
      · simp [hc]
      · rfl
    rw [this]
    exact hUfin
  -- (c): the strata of the model over the ball
  obtain ⟨J, Hs, hHs, hstrat⟩ := strata_of_finAt Fs hFs e c η hUok.1 hUfin'
  refine ⟨c, η, hUok.1, fun a => by
    have := hy₀U (e a)
    simp only [Equiv.symm_apply_apply] at this
    exact this, J, Hs,
    fun i => {w | w ∈ laurentPiece ch P V R (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
      (fun a => w (Sum.inl a)) ∈ anSetAt (ch.ptK c) (fun _ => η) (Hs i : Set _)},
    hHs, fun i => ⟨fun w hw => hw.1, fun w hw => hw.2⟩, ?_⟩
  intro y z hyk hyU hyz
  have hxR' := laurentPiece_mono G ch P V hRR' (g j) _ hyz
  set x := pairPt ch y z with hx
  set xm := modelPt G ch (g j) (algebraMap (RatFunc Fq) Ki rr) (algebraMap (RatFunc Fq) Ki cδ) x
    with hxm
  have hz' : (fun i => algebraMap (RatFunc Fq) Ki rr * xm (Sum.inr (Fin.castSucc i))) = z := by
    funext i
    simp only [hxm, modelPt, Sum.elim_inr, Fin.snoc_castSucc, hx, pairPt]
    exact mul_inv_cancel_left₀ hrrK _
  have hmz : xm ∈ modelZero Fs := by
    refine (hiff xm).mpr ⟨?_, ?_⟩
    · rw [hz']
      exact hxR'
    · rw [hz']
      simp only [hxm, modelPt, Sum.elim_inr, Fin.snoc_last, hx, pairPt]
  obtain ⟨i, hiS, s', hsm, hgerm⟩ := hstrat xm hmz hyU hyk
  -- (d): transfer the germ data from the model to the Laurent piece of radius `R'`, then `R`
  set S := anSetAt (ch.ptK c) (fun _ => η) (Hs i : Set (MvPowerSeries ch.PIdx Ki)) with hS
  obtain ⟨α, hαs, hαc, hαeq⟩ := model_germ_transfer G V P ch (g j) rr cδ hrr0 hcδ (modelZero Fs)
    hiff S x hxR'
  have h1 : GermFinOver S (laurentPiece ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩
      {x' | (fun a => x' (Sum.inl a)) ∈ S}) x s' := by
    have hgerm' := hgerm
    unfold GermFinOver at hgerm' ⊢
    rw [hαeq] at hgerm'
    exact germ_transfer_alg α hαs _ _ hαc _ _ s' hgerm'
  have h2 : germIdeal x {w | w ∈ laurentPiece ch P V R (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
      (fun a => w (Sum.inl a)) ∈ S} =
      germIdeal x (laurentPiece ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩
        {x' | (fun a => x' (Sum.inl a)) ∈ S}) := by
    have hset : {w | w ∈ laurentPiece ch P V R (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
        (fun a => w (Sum.inl a)) ∈ S} =
        (laurentPiece ch P V R' (g j) ‖algebraMap (RatFunc Fq) Ki cδ‖ ∩
          {x' | (fun a => x' (Sum.inl a)) ∈ S}) ∩ {w | ∀ i, ‖w (Sum.inr i)‖ ≤ R} := by
      ext w
      constructor
      · rintro ⟨hw, hwS⟩
        exact ⟨⟨laurentPiece_mono G ch P V hRR' (g j) _ hw, hwS⟩, hw.1.1.1⟩
      · rintro ⟨⟨⟨⟨⟨-, he⟩, hrow⟩, hg⟩, hwS⟩, hn⟩
        exact ⟨⟨⟨⟨hn, he⟩, hrow⟩, hg⟩, hwS⟩
    rw [hset]
    refine germIdeal_inter_eq x _ _ hR fun w hw k => ?_
    have := IsUltrametricDist.norm_add_le_max (w (Sum.inr k) - x (Sum.inr k)) (x (Sum.inr k))
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hw _) (hyz.1.1.1 k))
  refine ⟨i, ⟨hyz, hiS⟩, s', hsm, ?_⟩
  rw [h2]
  exact h1

/-! ## The assembly -/

/-- **`strata`** (`Proofs/Sec7CountIncid.lean`), from `incid_u_bound` and `strata_local`. -/
theorem strata_assembled (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hδ₀k : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ₀) (cM : ℝ)
    (ch : Chart G) (hch : s ≤ ch.m) (j : Fin l) :
    ∃ (J : ℕ) (cy : Fin J → ch.PIdx → RatFunc Fq) (η : Fin J → ℝ)
      (Hs : Fin J → Finset (MvPowerSeries ch.PIdx Ki))
      (X : Fin J → Set (ch.PIdx ⊕ Fin G.n → Ki)),
      (∀ i, (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η i) ∧
        (∀ h ∈ Hs i, MvPowerSeries.IsRestricted (fun _ => η i) h) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (Hs i : Set (MvPowerSeries ch.PIdx Ki)))) ∧
      (∀ i, X i ⊆ laurentPiece ch P V R (g j) δ₀ ∧
        ∀ w ∈ X i, (fun a => w (Sum.inl a)) ∈
          anSetAt (ch.ptK (cy i)) (fun _ => η i) (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ∧
      ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
        ∀ (u : ch.UIdx → RatFunc Fq) (z : Fin G.n → Ki),
          pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ laurentPiece ch P V R (g j) δ₀ →
          ∃ i, pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ X i ∧ ∃ s' : ℕ,
            IsSmoothAt (anSetAt (ch.ptK (cy i)) (fun _ => η i)
              (Hs i : Set (MvPowerSeries ch.PIdx Ki))) (ch.ptK (Sum.elim M₀ u)) s' ∧
            germIdeal (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) (X i) ≠ ⊤ ∧
            ∀ 𝔮 ∈ (germIdeal (pairPt ch (ch.ptK (Sum.elim M₀ u)) z) (X i)).minimalPrimes,
              germDim 𝔮 = s' ∧
              ∃ h : germIdeal (ch.ptK (Sum.elim M₀ u)) (anSetAt (ch.ptK (cy i)) (fun _ => η i)
                  (Hs i : Set (MvPowerSeries ch.PIdx Ki))) ≤
                  𝔮.comap (renameConv (K := Ki)
                    (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))),
                (Ideal.quotientMap 𝔮 (renameConv (K := Ki)
                  (Function.Embedding.inl (α := ch.PIdx) (β := Fin G.n))) h).Finite := by
  classical
  obtain ⟨C, hC⟩ := incid_u_bound G V P ch R cM
  set ρ : ℝ := max cM C with hρ
  set D : Set (ch.PIdx → Ki) := {y | (∀ a, ‖y a‖ ≤ ρ) ∧ ∀ a, y a ∈ kinf Fq Ki} with hD
  have hloc := fun (y : {y : ch.PIdx → Ki // ∀ a, y a ∈ kinf Fq Ki}) =>
    strata_local G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g hgK hgA P R hR δ₀
      hδ₀ hδ₀k ch hch j y.1 y.2
  choose cf ηf hηf hmemf Jf Hsf Xf h1f h2f h3f using hloc
  have hηpos : ∀ y, 0 < ηf y := fun y => by
    obtain ⟨e, he, hne⟩ := hηf y
    rw [← hne]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr he)
  obtain ⟨t, ht⟩ := (isCompact_kinf_cube Fq Ki (σ := ch.PIdx) ρ).elim_finite_subcover
    (fun y => polydisc (ch.ptK (cf y)) (fun _ => ηf y))
    (fun y => isOpen_polydisc' _ (hηpos y))
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy.2⟩, hmemf ⟨y, hy.2⟩⟩)
  let Idx := Σ y : t, Fin (Jf y.1)
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  refine ⟨Fintype.card Idx, fun i => cf (e.symm i).1.1, fun i => ηf (e.symm i).1.1,
    fun i => Hsf (e.symm i).1.1 (e.symm i).2, fun i => Xf (e.symm i).1.1 (e.symm i).2,
    fun i => ⟨hηf _, h1f _ _⟩, fun i => h2f _ _, ?_⟩
  intro M₀ hM₀ u z hmem
  have hyk : ∀ a, ch.ptK (Sum.elim M₀ u) a ∈ kinf Fq Ki := fun a => algebraMap_mem_kinf _
  have hyD : ch.ptK (Sum.elim M₀ u) ∈ D := by
    refine ⟨fun a => ?_, hyk⟩
    rcases a with b | a
    · exact (hM₀ b).trans (le_max_left _ _)
    · exact (hC M₀ u z hM₀ hmem.1 a).trans (le_max_right _ _)
  obtain ⟨y, hyt, hyU⟩ := Set.mem_iUnion₂.mp (ht hyD)
  obtain ⟨i', hX, s', hsm, hne, hmin⟩ := h3f y _ z hyk hyU hmem
  obtain ⟨k, hk⟩ : ∃ k, e.symm k = ⟨⟨y, hyt⟩, i'⟩ := ⟨_, e.symm_apply_apply _⟩
  refine ⟨k, ?_⟩
  beta_reduce
  rw [hk]
  exact ⟨hX, s', hsm, hne, hmin⟩

end

end ZilberPinkLowDim.Sec7Proofs
