module

public import DrinfeldZilberPinkLowDim.Defs
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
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
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 7 infrastructure, part 1: evaluation, polydiscs, analytic sets and analytic germs

Task ZL-20 preparation (`goals/zilber-pink-low-dim/STATEMENTS.md`, section 3 and wave 3). The
deferred statements of manuscript Section 7 (*The rigid count*) are drafted in
`ZilberPinkLowDim.StatementSec7Draft`; the Drinfeld-module side objects (periods, charts, the
incidence set) are in `ZilberPinkLowDim.Infra.RigidChart`.

## What exists (survey, Mathlib at the lab pin and Tau Ceti v4.36.0)

* Mathlib: `MvPowerSeries.IsRestricted c f` (Tate condition for the polyradius `c`),
  `MvPowerSeries.IsRestricted.subring` (the Tate algebra `K⟨X/c⟩` as a subring of `K⟦X⟧`),
  `MvPolynomial.isRestricted`, `MvPowerSeries.rename` (renaming along maps with finite fibres).
  No evaluation of power series at points of a polydisc, no germs, no affinoid geometry.
* Tau Ceti (built at the pin): `MvPowerSeries.restrictedEval₂` (evaluation `K⟨X/c⟩ →+* S` at a
  point of the polydisc, a ring homomorphism, `TateAlgebra/Eval`), `isRestricted_of_le` and
  `restrictedRadiusHom` (shrinking the radius, `TateAlgebra/Radius`), Noether normalization and
  Krull dimension of Tate and affinoid algebras (`TateAlgebra/KrullDimension`:
  `ringKrullDim_isRestricted_subring`; `Affinoid/KrullDimension`:
  `height_eq_ringKrullDim_of_isDomain`, so an irreducible affinoid is equidimensional),
  `Affinoid/NoetherNormalization`, `Affinoid/MaximalSpectrum` (Jacobson, residue fields finite),
  `Affinoid/FiniteQuotient` (Noetherian), `TateAlgebra/ClosedIdeal` (ideals are closed),
  `TateAlgebra/Nullstellensatz`, `TateAlgebra/Jacobson`. Unbuilt at the pin:
  `Affinoid/Subdomain/*` (Laurent and rational subdomains), `Affinoid/FiniteMap`,
  `Affinoid/UniversallyCatenary`, `AlgebraicGeometry/Rigid/*`, the Weierstrass files.
  Missing everywhere: analytic local rings (convergent power series), excellence, Conrad's
  irreducible components, analytic germs and their dimension, Zariski closures of analytic sets.
* Lab: `DenisAxSchanuel.polydiscRing` (= `IsRestricted.subring ρ`), `WeakZilberPink.OnPrime`,
  `WeakZilberPink.relSysAnalytic`, `WeakZilberPink.analyticAS` (analytic sets `V(𝔓)` for primes
  `𝔓` of `polydiscRing K ρ`, polydisc centred at `0`), `ZilberPinkLowDim.evalPS` (evaluation as a
  `tsum`, used by `H_BinyaminiKato`).

## Choices made here

* **Evaluation.** `evalPS` (Defs) is the `tsum` of the monomial values. On a restricted series and
  a point of the polydisc over a complete ultrametric field it is Tau Ceti's `restrictedEval₂`
  (`evalPS_eq_restrictedEval₂`, proved), hence additive and multiplicative there.
* **Analytic sets.** A closed analytic subset of the polydisc `B(c, ρ)` is the zero set of a set
  of restricted series in the centred variables `x - c` (`anSetAt`); for an ideal `𝔔` of
  `polydiscRing K ρ` this is `anZeroAt`. `anZeroAt 0 1 𝔔` is the `anZero 𝔔` of
  the frozen `H_BinyaminiKato`, `anZeroAt_one`.
* **Analytic germs.** The analytic local ring of `K^σ` at a point is the ring `convPS K σ` of
  convergent power series (restricted for some positive radius), in the variables `x - p`. An
  irreducible analytic germ at `p` is a prime ideal `𝔭` of `convPS K σ`; it lies in a set `S` when
  `germIdeal p S ≤ 𝔭` (`germIdeal p S` is generated by the convergent series vanishing on `S`
  near `p`); its dimension is `ringKrullDim (convPS K σ ⧸ 𝔭)` (`germDim`). Over an algebraically
  closed complete field (`C_∞`) primes of `convPS` correspond to irreducible germs (Rückert
  Nullstellensatz), which is why this algebraic encoding is faithful.
* **Zariski closures.** The ideal of the Zariski closure of a germ is the contraction of `𝔭`
  along `P ↦ P(p + X)` (`germZar`), and of the image of the germ under a polynomial map `F` the
  further contraction along `F^*` (`germZarImage`). Dimensions are Krull dimensions.
* **Projections.** For an injective map of index types `e : σ ↪ τ` (a coordinate projection
  `K^τ → K^σ`), `renameConv e : convPS K σ →+* convPS K τ` (proved to land in `convPS`); the image
  germ of `𝔭'` under the projection, for a finite map, is the contraction `𝔭'.comap (renameConv e)`.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim MvPowerSeries

noncomputable section

/-! ## 1. Evaluation of restricted series -/

section Eval

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {k : ℕ}

/-- On a restricted series and a point of the closed polydisc, `evalPS` is Tau Ceti's evaluation
homomorphism `restrictedEval₂`. -/
theorem evalPS_eq_restrictedEval₂ {c : Fin k → ℝ} (f : IsRestricted.subring (R := K) c)
    (a : Fin k → K) (ha : ∀ i, ‖a i‖ ≤ c i) :
    evalPS (f : MvPowerSeries (Fin k) K) a =
      restrictedEval₂ (RingHom.id K) a (fun _ => le_refl _) ha f := by
  rw [restrictedEval₂_apply, TauCeti.Huber.weightedEval_def, evalPS]
  congr 1
  funext e
  rw [TauCeti.Huber.weightedEvalTerm_def, RingHom.id_apply,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-- `evalPS` is additive on restricted series inside the polydisc. -/
theorem evalPS_add {c : Fin k → ℝ} (f g : IsRestricted.subring (R := K) c)
    (a : Fin k → K) (ha : ∀ i, ‖a i‖ ≤ c i) :
    evalPS ((f : MvPowerSeries (Fin k) K) + (g : MvPowerSeries (Fin k) K)) a =
      evalPS (f : MvPowerSeries (Fin k) K) a + evalPS (g : MvPowerSeries (Fin k) K) a := by
  have := evalPS_eq_restrictedEval₂ (f + g) a ha
  rw [Subring.coe_add] at this
  rw [this, map_add, evalPS_eq_restrictedEval₂ f a ha, evalPS_eq_restrictedEval₂ g a ha]

/-- `evalPS` is multiplicative on restricted series inside the polydisc. -/
theorem evalPS_mul {c : Fin k → ℝ} (f g : IsRestricted.subring (R := K) c)
    (a : Fin k → K) (ha : ∀ i, ‖a i‖ ≤ c i) :
    evalPS ((f : MvPowerSeries (Fin k) K) * (g : MvPowerSeries (Fin k) K)) a =
      evalPS (f : MvPowerSeries (Fin k) K) a * evalPS (g : MvPowerSeries (Fin k) K) a := by
  have := evalPS_eq_restrictedEval₂ (f * g) a ha
  rw [Subring.coe_mul] at this
  rw [this, map_mul, evalPS_eq_restrictedEval₂ f a ha, evalPS_eq_restrictedEval₂ g a ha]

end Eval

/-! ## 2. Polydiscs and analytic sets -/

section AnSets

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*}

/-- The closed polydisc `B(c, ρ) = {x : |x_i - c_i| ≤ ρ_i}`. -/
def polydisc (c : σ → K) (ρ : σ → ℝ) : Set (σ → K) := {x | ∀ i, ‖x i - c i‖ ≤ ρ i}

/-- The radii `ρ_i` lie in the value group `|K^×|`. -/
def IsRadius (K : Type*) [NormedField K] (ρ : σ → ℝ) : Prop := ∀ i, ∃ a : K, a ≠ 0 ∧ ‖a‖ = ρ i

/-- The radii `ρ_i` lie in `|k^×|` (`k = 𝔽_q(θ)` embedded in `K`): the radii allowed in the
manuscript for discs over `k_∞` ("radii in `|k^×|`"). -/
def IsKRadius (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] (ρ : σ → ℝ) : Prop :=
  ∀ i, ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) K a‖ = ρ i

/-- The analytic subset of `B(c, ρ)` cut out by a set `S` of restricted series in the centred
variables `x - c`. -/
def anSetAt (c : σ → K) (ρ : σ → ℝ) (S : Set (MvPowerSeries σ K)) : Set (σ → K) :=
  {x | x ∈ polydisc c ρ ∧ ∀ g ∈ S, evalPS g (x - c) = 0}

/-- The analytic set `V(𝔔) ⊆ B(c, ρ)` of an ideal `𝔔` of the Tate algebra `K⟨(x - c)/ρ⟩`. -/
def anZeroAt {n : ℕ} (c : Fin n → K) (ρ : Fin n → ℝ) (𝔔 : Ideal (polydiscRing K ρ)) :
    Set (Fin n → K) :=
  anSetAt c ρ ((↑) '' (𝔔 : Set (polydiscRing K ρ)))

/-- `X ⊆ B(c, ρ)` is a closed analytic subset: the zero set of finitely many restricted series. -/
def IsAnSubset (c : σ → K) (ρ : σ → ℝ) (X : Set (σ → K)) : Prop :=
  ∃ S : Set (MvPowerSeries σ K), S.Finite ∧ (∀ g ∈ S, IsRestricted ρ g) ∧ X = anSetAt c ρ S

/-- `X ⊆ B(c, ρ)` is an irreducible analytic subset of dimension `b`: `X = V(𝔔)` for a prime `𝔔`
of the Tate algebra with `dim K⟨(x - c)/ρ⟩ / 𝔔 = b`. (This is the form of `WeakZilberPink.analyticAS`
and of `H_BinyaminiKato'`.) -/
def IsIrrAnSubset {n : ℕ} (c : Fin n → K) (ρ : Fin n → ℝ) (X : Set (Fin n → K))
    (b : WithBot ℕ∞) : Prop :=
  ∃ 𝔔 : Ideal (polydiscRing K ρ), 𝔔.IsPrime ∧ ringKrullDim (polydiscRing K ρ ⧸ 𝔔) = b ∧
    X = anZeroAt c ρ 𝔔

theorem anSetAt_mono {c : σ → K} {ρ : σ → ℝ} {S T : Set (MvPowerSeries σ K)} (h : S ⊆ T) :
    anSetAt c ρ T ⊆ anSetAt c ρ S :=
  fun _ hx => ⟨hx.1, fun g hg => hx.2 g (h hg)⟩

theorem anSetAt_subset_polydisc (c : σ → K) (ρ : σ → ℝ) (S : Set (MvPowerSeries σ K)) :
    anSetAt c ρ S ⊆ polydisc c ρ :=
  fun _ hx => hx.1

/-- `anZeroAt 0 1 𝔔` is the set `anZero 𝔔` of the frozen `H_BinyaminiKato` (AUDIT1 §2.4). -/
theorem anZeroAt_one {n : ℕ} (𝔔 : Ideal (polydiscRing K (fun _ : Fin n => (1 : ℝ)))) :
    anZeroAt 0 (fun _ => 1) 𝔔 = anZero 𝔔 := by
  ext f
  simp only [anZeroAt, anSetAt, polydisc, anZero, Pi.zero_apply, sub_zero, Set.mem_ofPred_eq,
    Set.mem_image, SetLike.mem_coe, forall_exists_index, and_imp]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g hg => h2 _ g hg rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun _ g hg hgx => hgx ▸ h2 g hg⟩

end AnSets

/-! ## 3. The analytic local ring and analytic germs -/

section Germs

variable (K : Type*) [NormedField K] [IsUltrametricDist K] (σ : Type*)

/-- The ring `K{x}` of convergent power series: restricted for some positive radius. It is the
analytic local ring of `K^σ` at any point `p`, in the centred variables `x - p`. -/
def convPS : Subring (MvPowerSeries σ K) where
  carrier := {f | ∃ r : ℝ, 0 < r ∧ IsRestricted (fun _ => r) f}
  zero_mem' := ⟨1, one_pos, isRestricted_zero _⟩
  one_mem' := ⟨1, one_pos, isRestricted_one _⟩
  add_mem' := by
    rintro f g ⟨r, hr, hf⟩ ⟨s, hs, hg⟩
    refine ⟨min r s, lt_min hr hs, IsRestricted.add ?_ ?_⟩
    · exact TauCeti.MvPowerSeries.isRestricted_of_le hf (fun _ => (lt_min hr hs).le)
        (fun _ => min_le_left _ _)
    · exact TauCeti.MvPowerSeries.isRestricted_of_le hg (fun _ => (lt_min hr hs).le)
        (fun _ => min_le_right _ _)
  mul_mem' := by
    rintro f g ⟨r, hr, hf⟩ ⟨s, hs, hg⟩
    refine ⟨min r s, lt_min hr hs, IsRestricted.mul ?_ ?_⟩
    · exact TauCeti.MvPowerSeries.isRestricted_of_le hf (fun _ => (lt_min hr hs).le)
        (fun _ => min_le_left _ _)
    · exact TauCeti.MvPowerSeries.isRestricted_of_le hg (fun _ => (lt_min hr hs).le)
        (fun _ => min_le_right _ _)
  neg_mem' := by
    rintro f ⟨r, hr, hf⟩
    exact ⟨r, hr, IsRestricted.neg hf⟩

variable {K σ}

/-- Polynomials are convergent. -/
theorem coe_mem_convPS (P : MvPolynomial σ K) : (P : MvPowerSeries σ K) ∈ convPS K σ :=
  ⟨1, one_pos, MvPolynomial.isRestricted _ P⟩

/-- The ideal of the germ at `p` of a set `S ⊆ K^σ`: generated by the convergent series (in
`x - p`) that converge on some polydisc `B(p, r)` and vanish on `S ∩ B(p, r)`. A germ `𝔭` (a
prime of `convPS`) lies in `S` iff `germIdeal p S ≤ 𝔭`. -/
def germIdeal (p : σ → K) (S : Set (σ → K)) : Ideal (convPS K σ) :=
  Ideal.span {g | ∃ r : ℝ, 0 < r ∧ IsRestricted (fun _ => r) (g : MvPowerSeries σ K) ∧
    ∀ x ∈ S, x ∈ polydisc p (fun _ => r) → evalPS (g : MvPowerSeries σ K) (x - p) = 0}

/-- The dimension of the germ `𝔭`. -/
def germDim (𝔭 : Ideal (convPS K σ)) : WithBot ℕ∞ := ringKrullDim (convPS K σ ⧸ 𝔭)

/-- `P ↦ P(p + X)`, from polynomials to convergent series centred at `p`. -/
def polyGerm (p : σ → K) : MvPolynomial σ K →+* convPS K σ :=
  ((MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := K)).comp
      (MvPolynomial.aeval (fun i => MvPolynomial.C (p i) + MvPolynomial.X i)).toRingHom).codRestrict
    (convPS K σ) (fun _ => coe_mem_convPS _)

/-- The ideal of the Zariski closure of the germ `𝔭` at `p`. -/
def germZar (p : σ → K) (𝔭 : Ideal (convPS K σ)) : Ideal (MvPolynomial σ K) :=
  𝔭.comap (polyGerm p)

/-- The ideal of the Zariski closure of the image of the germ `𝔭` at `p` under the polynomial map
`F : K^σ → K^τ`. -/
def germZarImage {τ : Type*} (p : σ → K) (𝔭 : Ideal (convPS K σ))
    (F : τ → MvPolynomial σ K) : Ideal (MvPolynomial τ K) :=
  (germZar p 𝔭).comap (MvPolynomial.aeval F).toRingHom

/-- Renaming along an injective map preserves restrictedness for a constant radius. -/
theorem isRestricted_rename {τ : Type*} (e : σ ↪ τ) {r : ℝ} {f : MvPowerSeries σ K}
    (hf : IsRestricted (fun _ => r) f) : IsRestricted (fun _ => r) (rename e f) := by
  classical
  rw [IsRestricted, Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  have h := hf ε hε
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.image (Finsupp.embDomain e)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hxr : x ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨s, rfl⟩ := hxr
    refine ⟨s, ?_, (Finsupp.embDomain_eq_mapDomain e s)⟩
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, Finsupp.prod_embDomain] at hx
    exact hx
  · rw [coeff_rename_eq_zero _ _ hxr, norm_zero, zero_mul, dist_self] at hx
    exact absurd hε hx

/-- Renaming along an injective map (pulling back along a coordinate projection
`K^τ → K^σ`) as a ring homomorphism of convergent series rings. -/
def renameConv {τ : Type*} (e : σ ↪ τ) : convPS K σ →+* convPS K τ :=
  ((rename (R := K) e).toRingHom.comp (convPS K σ).subtype).codRestrict (convPS K τ)
    (fun f => by
      obtain ⟨r, hr, hf⟩ := f.2
      exact ⟨r, hr, isRestricted_rename e hf⟩)

/-- Setting the variables outside the range of an injective map to `0` preserves restrictedness
for a constant radius. -/
theorem isRestricted_killCompl {τ : Type*} (e : σ ↪ τ) {r : ℝ} {f : MvPowerSeries τ K}
    (hf : IsRestricted (fun _ => r) f) : IsRestricted (fun _ => r) (killCompl e f) := by
  have h := hf.comp (Finsupp.embDomain_injective e).tendsto_cofinite
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, coeff_killCompl, Finsupp.prod_embDomain]

/-- Restriction of germs at a point `p ∈ K^τ` to the coordinate subspace through `p` in the
coordinates `e(σ)` (the other centred coordinates set to `0`), as a ring homomorphism of
convergent series rings: the germ at `p ∘ e` of `{x : x_j = p_j for j ∉ e(σ)}` is the contraction
along `killConv e`. -/
def killConv {τ : Type*} (e : σ ↪ τ) : convPS K τ →+* convPS K σ :=
  ((killCompl (R := K) e).toRingHom.comp (convPS K τ).subtype).codRestrict (convPS K σ)
    (fun f => by
      obtain ⟨r, hr, hf⟩ := f.2
      exact ⟨r, hr, isRestricted_killCompl e hf⟩)

/-- `S` is smooth of dimension `s'` at `y` (analytic implicit function theorem form): the germ ideal
of `S` at `y` is generated by `card σ - s'` convergent series vanishing at `y` whose linear parts
(differentials at `y`) are linearly independent. -/
def IsSmoothAt [Fintype σ] (S : Set (σ → K)) (y : σ → K) (s' : ℕ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → convPS K σ), k + s' = Fintype.card σ ∧
    germIdeal y S = Ideal.span (Set.range g) ∧
    (∀ i, MvPowerSeries.constantCoeff (g i : MvPowerSeries σ K) = 0) ∧
    LinearIndependent K (fun i => fun j : σ => MvPowerSeries.coeff (Finsupp.single j 1)
      (g i : MvPowerSeries σ K))

/-- **Branches over germs of the base** (the conclusion of `lem:dominance`): for `x ∈ X ⊆ K^{σ ⊕ τ}`
over `y = x ∘ inl` and every irreducible germ `Γ` of `S` at `y`, there is an irreducible germ `Γ'`
of `X` at `x` with `p(Γ') = Γ` (contraction along the projection) and `dim Γ' = dim Γ`. -/
def HasBranches {τ : Type*} (S : Set (σ → K)) (X : Set (σ ⊕ τ → K)) (x : σ ⊕ τ → K) : Prop :=
  ∀ Γ : Ideal (convPS K σ), Γ.IsPrime → germIdeal (fun i => x (Sum.inl i)) S ≤ Γ →
    ∃ Γ' : Ideal (convPS K (σ ⊕ τ)), Γ'.IsPrime ∧ germIdeal x X ≤ Γ' ∧
      Γ'.comap (renameConv Function.Embedding.inl) = Γ ∧ germDim Γ' = germDim Γ

end Germs

end

end ZilberPinkLowDim.Rigid
