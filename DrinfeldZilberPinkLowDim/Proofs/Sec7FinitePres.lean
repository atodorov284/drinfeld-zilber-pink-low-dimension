module

public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.Infra.KinfLocal
public import DrinfeldZilberPinkLowDim.Infra.Sec5AbsE
public import DrinfeldZilberPinkLowDim.Infra.MixedTate
public import DrinfeldZilberPinkLowDim.Infra.MixedTateBall
public import DrinfeldZilberPinkLowDim.Infra.MixedTateImage
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Taylor
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Algebra.Order.AbsoluteValue.Basic
public import TauCeti.Algebra.Ring.Submonoid
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Choose
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.Interval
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
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPowerSeries.HasseDeriv.GaussNorm
public import TauCeti.RingTheory.MvPowerSeries.Order
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.Module.Bounded
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.Nonarchimedean.Absorption
public import TauCeti.Topology.LiftTendstoCofinite
public import TauCeti.Topology.Order.OrderClosed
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
# `thm:finitepres` (finite presentation over `k_∞`-points), task ZL-20 / Section 7

Discharges `ZilberPinkLowDim.Sec7Draft.finitepres` (deviation E3) by `finitepres_proof`.

## Structure of the proof

The manuscript's proof: for each `y₀ ∈ D_0(k_∞)` the fibre `p^{-1}(y₀)` is finite, so by
Weierstrass division on `U × B` the projection is finite over a small ball `U ∋ y₀` centred at a
point of `k^{N_1}` (`k` is dense in `k_∞`); compactness of `D_0(k_∞)` gives finitely many such
balls, and since two closed balls of an ultrametric space are nested or disjoint, the maximal ones
are pairwise disjoint and still cover. The image of a finite map is Zariski closed (lying over),
and the `k_∞`-components of its equations cut out its `k_∞`-points.

Helpers (statements with the exact shape of the items of the theorem, for a ball `(c, η)`):

* `local_monic_core` (proved, analytic core): every `y₀ ∈ D_0(k_∞)` is the centre of a ball of
  positive radius on which every fibre coordinate satisfies a monic equation (`MonicEqsAt`).
  Chain: the fibre algebra `Ki⟨z⟩/(F(y₀, ·))` is finite (`MixedTate.finite_fibreAlg`,
  Nullstellensatz + Jacobson); bounded division (open mapping) and successive approximation make
  `R⟨z⟩/(F_U)` finite over `R = Ki⟨(y - y₀)/η⟩` for small `η`
  (`MixedTate.moduleFinite_of_finite_fibreAlg`); integrality (`MixedTate.integralAt_of_finite`)
  evaluated at the points of `X` (`monicEqsAt_of_integralAt`, `MixedTate.evT_liftF`).
* `local_monic` (proved from the core): the ball can be taken `⊆ D_0`, centred in `k^{N_1}`, with
  radius a power of `1/q` (`monicEqsAt_shrink`, Tau Ceti `restrictedRadiusHom`;
  `monicEqsAt_recentre`, Tau Ceti `restrictedTranslate` and its Taylor expansion).
* `local_finite` (proved): every `y₀ ∈ D_0(k_∞)` lies in a `k`-rational ball `U ⊆ D_0` over which
  `X` is finite at the level of algebras (`FinAt`, `MixedTate.moduleFinite_of_finite_fibreAlg_ball`);
  `monicEqs_of_finAt` (proved) gives item (1) on points.
* `imageAn_of_finite` (proved): item (2), first half, from `FinAt`, via
  `MixedImage.image_eq_anSetAt` (Infra/MixedTateImage) over the spherically complete field of
  definition `L = k_∞(s)` of `exists_sphComplete_subfield`. It replaces `imageAn_of_monic` (from the
  point-level item (1)), which was false (opus-zpl-s7j).
* `imageKinf_of_imageAn` (proved): item (2), second half (`k_∞`-components in a `k_∞`-basis of `F_v`).
* `fibreBd_of_monic` (proved): item (3) with bound `c₁^M`, from item (1).
* `isCompact_D0` (proved): `D_0(k_∞)` is compact (`k` is isometric in `Ki` and in `k_∞`, and
  `k_∞` is proper, `KinfLocal.kinf_properSpace`).
* `exists_disjoint_subcover` (proved): disjoint refinement of a finite family of cubes.
-/

universe u w

namespace ZilberPinkLowDim.Sec7FinitePres

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Rigid MvPowerSeries

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki]

/-! ## The items of the theorem for one ball -/

section Items

variable (Fq Ki)

/-- The centre `c ∈ k^{N}` inside `Ki^{N}`. -/
def ctr {N : ℕ} (c : Fin N → RatFunc Fq) : Fin N → Ki := fun i => algebraMap (RatFunc Fq) Ki (c i)

variable {Fq Ki}

/-- The fibre of `X` over `y`: points `z` of the closed unit polydisc with `F(y, z) = 0`. -/
def fib {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (y : Fin N₁ → Ki) : Set (Fin M → Ki) :=
  {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0}

variable (Fq Ki) in
/-- The ball `(c, η)` is admissible: `η ∈ |k^×|` and the cube lies in `D_0`. -/
def BallOK {N₁ : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (U : (Fin N₁ → RatFunc Fq) × ℝ) : Prop :=
  (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = U.2) ∧
    polydisc (ctr Fq Ki U.1) (fun _ => U.2) ⊆ polydisc (ctr Fq Ki c₀) ρ₀

/-- Item (1) on the ball `(c, η)`: monic equations of degree `≤ c₁` for every fibre coordinate. -/
def MonicEqs {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ) : Prop :=
  ∀ k : Fin M, ∃ h : Polynomial (polydiscRing Ki (fun _ : Fin N₁ => U.2)),
    h.Monic ∧ h.natDegree ≤ c₁ ∧
    ∀ (y : Fin N₁ → Ki) (z : Fin M → Ki),
      y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) →
      (∀ i, ‖z i‖ ≤ 1) → (∀ F ∈ Fs, evalMixed F y z = 0) →
      ∑ e ∈ Finset.range (h.natDegree + 1),
        evalPS ((h.coeff e : polydiscRing Ki (fun _ : Fin N₁ => U.2)) :
            MvPowerSeries (Fin N₁) Ki) (y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) *
          z k ^ e = 0

/-- Item (2), first half, on the ball `U`: the image is analytic, defined over `F_v`. -/
def ImageAn {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) : Prop :=
  ∃ Hs : Finset (MvPowerSeries (Fin N₁) Ki),
    (∀ h ∈ Hs, MvPowerSeries.IsRestricted (fun _ => U.2) h) ∧
    IsOverFiniteKinf Fq Ki (coeffSet (Hs : Set (MvPowerSeries (Fin N₁) Ki))) ∧
    {y | y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) ∧
        ∃ z : Fin M → Ki, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0} =
      anSetAt (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) Hs

/-- Item (2), second half, on the ball `U`: `k_∞`-points cut out by `k_∞`-series. -/
def ImageKinf {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) : Prop :=
  ∃ Hs' : Finset (MvPowerSeries (Fin N₁) Ki),
    (∀ h ∈ Hs', MvPowerSeries.IsRestricted (fun _ => U.2) h) ∧
    coeffSet (Hs' : Set (MvPowerSeries (Fin N₁) Ki)) ⊆ kinf Fq Ki ∧
    {y | (∀ i, y i ∈ kinf Fq Ki) ∧
        y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) ∧
        ∃ z : Fin M → Ki, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0} =
      {y | (∀ i, y i ∈ kinf Fq Ki) ∧ y ∈ anSetAt
        (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) Hs'}

/-- Item (3) on the ball `U`. -/
def FibreBd {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ) : Prop :=
  ∀ y : Fin N₁ → Ki,
    y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) →
    {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0}.Finite ∧
    {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0}.ncard ≤ c₁

end Items

/-- Two cubes of an ultrametric space that meet are nested. -/
theorem polydisc_nested {N : ℕ} (c c' : Fin N → Ki) (η η' : ℝ) (hle : η ≤ η')
    (hmeet : (polydisc c (fun _ => η) ∩ polydisc c' (fun _ => η')).Nonempty) :
    polydisc c (fun _ => η) ⊆ polydisc c' (fun _ => η') := by
  obtain ⟨x, hx, hx'⟩ := hmeet
  intro y hy i
  have h1 : ‖y i - x i‖ ≤ η := by
    have := IsUltrametricDist.norm_sub_le_max (y i - c i) (x i - c i)
    rw [sub_sub_sub_cancel_right] at this
    exact this.trans (max_le (hy i) (hx i))
  have := IsUltrametricDist.norm_add_le_max (y i - x i) (x i - c' i)
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le (h1.trans hle) (hx' i))

/-! ## Re-centring and shrinking the balls of item (1) -/

/-- Item (1) on the ball of centre `c ∈ Ki^{N_1}` and radius `η`. -/
def MonicEqsAt {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (c : Fin N₁ → Ki) (η : ℝ) (c₁ : ℕ) : Prop :=
  ∀ k : Fin M, ∃ h : Polynomial (polydiscRing Ki (fun _ : Fin N₁ => η)),
    h.Monic ∧ h.natDegree ≤ c₁ ∧
    ∀ (y : Fin N₁ → Ki) (z : Fin M → Ki), y ∈ polydisc c (fun _ => η) →
      (∀ i, ‖z i‖ ≤ 1) → (∀ F ∈ Fs, evalMixed F y z = 0) →
      ∑ e ∈ Finset.range (h.natDegree + 1),
        evalPS ((h.coeff e : polydiscRing Ki (fun _ : Fin N₁ => η)) :
            MvPowerSeries (Fin N₁) Ki) (y - c) * z k ^ e = 0

theorem monicEqs_iff_at {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ) :
    MonicEqs Fs U c₁ ↔ MonicEqsAt Fs (ctr Fq Ki U.1) U.2 c₁ := Iff.rfl

/-- Shrinking the radius (restriction of restricted series, Tau Ceti `restrictedRadiusHom`). -/
theorem monicEqsAt_shrink {N₁ M : ℕ}
    {Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))))}
    {c : Fin N₁ → Ki} {η η' : ℝ} {c₁ : ℕ} (hη' : 0 ≤ η') (hle : η' ≤ η)
    (h : MonicEqsAt Fs c η c₁) : MonicEqsAt Fs c η' c₁ := by
  intro k
  obtain ⟨h, hm, hd, heq⟩ := h k
  set φ := TauCeti.MvPowerSeries.restrictedRadiusHom (R := Ki) (r := fun _ : Fin N₁ => η')
    (s := fun _ => η) (fun _ => hη') (fun _ => hle) with hφ
  refine ⟨h.map φ, hm.map φ, (hm.natDegree_map φ).le.trans hd, fun y z hy hz hF => ?_⟩
  rw [hm.natDegree_map φ]
  have := heq y z (fun i => (hy i).trans hle) hz hF
  rw [← this]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_map, hφ, TauCeti.MvPowerSeries.coe_restrictedRadiusHom]

/-- Evaluation of a translate (Tau Ceti `restrictedTranslate`, Taylor expansion). -/
theorem evalPS_translate [CompleteSpace Ki] {N : ℕ} {η : ℝ} [hF : Fact (0 < η)] (c c' : Fin N → Ki)
    (hcc : ∀ i, ‖(c' - c) i‖ ≤ η)
    (g : polydiscRing Ki (fun _ : Fin N => η)) (y : Fin N → Ki) (hy : ∀ i, ‖(y - c') i‖ ≤ η) :
    evalPS ((TauCeti.MvPowerSeries.restrictedTranslate (c' - c) hcc g :
        polydiscRing Ki (fun _ : Fin N => η)) : MvPowerSeries (Fin N) Ki) (y - c') =
      evalPS (g : MvPowerSeries (Fin N) Ki) (y - c) := by
  have hy2 : ∀ i, ‖(y - c) i‖ ≤ η := fun i => by
    have := IsUltrametricDist.norm_add_le_max ((c' - c) i) ((y - c') i)
    simp only [Pi.sub_apply, sub_add_sub_cancel'] at this
    simp only [Pi.sub_apply]
    exact this.trans (max_le (hcc i) (hy i))
  rw [evalPS_eq_restrictedEval₂ _ _ hy, evalPS_eq_restrictedEval₂ _ _ hy2]
  have h1 := MvPowerSeries.hasSum_restrictedEval₂ (RingHom.id Ki) (y - c') (fun _ => le_refl _) hy
    (TauCeti.MvPowerSeries.restrictedTranslate (c' - c) hcc g)
  have h2 := TauCeti.MvPowerSeries.hasSum_restrictedEval₂_add (c' - c) hcc (RingHom.id Ki)
    (fun _ => le_refl _) (y - c') hy g
  have h1' : HasSum (fun ν : Fin N →₀ ℕ => (RingHom.id Ki) (MvPowerSeries.restrictedEval₂
      (RingHom.id Ki) (c' - c) (fun _ => le_rfl) hcc
      (MvPowerSeries.restrictedHasseDeriv ν g)) * ∏ i, (y - c') i ^ ν i)
      (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) (y - c') (fun _ => le_refl _) hy
        (TauCeti.MvPowerSeries.restrictedTranslate (c' - c) hcc g)) := by
    convert h1 using 1
    ext ν
    rw [TauCeti.Huber.weightedEvalTerm_def, TauCeti.MvPowerSeries.coeff_restrictedTranslate]
  rw [h1'.unique h2]
  have hpt : ∀ (b b' : Fin N → Ki) (hb : ∀ i, ‖b i‖ ≤ η) (hb' : ∀ i, ‖b' i‖ ≤ η), b = b' →
      MvPowerSeries.restrictedEval₂ (RingHom.id Ki) b (fun _ => le_refl _) hb g =
        MvPowerSeries.restrictedEval₂ (RingHom.id Ki) b' (fun _ => le_refl _) hb' g := by
    rintro b _ hb hb' rfl
    rfl
  exact hpt _ _ _ _ (funext fun i => by simp)

/-- Re-centring at another point of the same ball. -/
theorem monicEqsAt_recentre [CompleteSpace Ki] {N₁ M : ℕ}
    {Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))))}
    {c c' : Fin N₁ → Ki} {η : ℝ} {c₁ : ℕ} (hη : 0 < η) (hc' : c' ∈ polydisc c (fun _ => η))
    (h : MonicEqsAt Fs c η c₁) : MonicEqsAt Fs c' η c₁ := by
  haveI : Fact (0 < η) := ⟨hη⟩
  have hcc : ∀ i, ‖(c' - c) i‖ ≤ η := fun i => hc' i
  set T := (TauCeti.MvPowerSeries.restrictedTranslate (c' - c) hcc).toRingHom with hT
  intro k
  obtain ⟨h, hm, hd, heq⟩ := h k
  refine ⟨h.map T, hm.map T, (hm.natDegree_map T).le.trans hd, fun y z hy hz hF => ?_⟩
  rw [hm.natDegree_map T]
  have hyc : y ∈ polydisc c (fun _ => η) :=
    polydisc_nested c' c η η le_rfl ⟨c', fun i => by simp [hη.le], hc'⟩ hy
  rw [← heq y z hyc hz hF]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Polynomial.coeff_map]
  congr 1
  exact evalPS_translate c c' hcc _ y hy

/-! ## Sorried analytic core -/

/-- **Integrality gives the monic equations.** If every fibre coordinate is integral over
`R = Ki⟨(y - y₀)/η⟩` modulo the restricted equations in `R⟨z⟩` (`MixedTate.IntegralAt`), then
item (1) holds on `B(y₀, η)`: evaluate the integral equation at the points of `X` over the ball
(`MixedTate.evT_liftF`). -/
theorem monicEqsAt_of_integralAt [CompleteSpace Ki] {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (y₀ : Fin N₁ → Ki) {η : ℝ} (hη : 0 < η) {c₁ : ℕ}
    (hint : MixedTate.IntegralAt M Fs y₀ η hη c₁) : MonicEqsAt Fs y₀ η c₁ := by
  haveI : Fact (0 < η) := ⟨hη⟩
  intro k
  obtain ⟨h, hm, hd, hmem⟩ := hint k
  refine ⟨h, hm, hd, fun y z hy hz hF => ?_⟩
  have hy' : ∀ i, ‖(y - y₀) i‖ ≤ η := fun i => hy i
  set ev := MixedTate.evT (M := M) (y - y₀) hy' z hz with hev
  have hker : Ideal.span ((MixedTate.liftF M η y₀ : _ → MixedTate.FibRing Ki N₁ M η) ''
      (Fs : Set _)) ≤ RingHom.ker ev := by
    rw [Ideal.span_le]
    rintro _ ⟨F, hF', rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hev, MixedTate.evT_liftF]
    exact hF F hF'
  have h0 := hker hmem
  rw [RingHom.mem_ker, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum_range] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [RingHom.comp_apply, hev, MixedTate.evT_algebraMap, MixedTate.evT_zvar,
    MixedTate.evB_eq_evalPS]

/-- **Deformation of a finite fibre** (analytic core of `thm:finitepres`). If the fibre algebra
`Ki⟨z⟩ / (F(y₀, ·))` is finite-dimensional, then for some `η > 0` every fibre coordinate `z_k` is
integral over `R = Ki⟨(y - y₀)/η⟩` modulo the restricted equations in `R⟨z⟩`. Proof
(manuscript): a monomial basis `m₁, …, m_r` of the fibre algebra with a bounded division
`Ki⟨z⟩ = ⊕ Ki m_j + I₀` (open mapping; ideals of Tate algebras are closed) deforms, for `η` small,
to generators of `R⟨z⟩/(F_U)` as an `R`-module (geometric series in `F_U - F(y₀, ·)`, of Gauss
norm `O(η)`), and Cayley-Hamilton gives the monic equations. Equivalently: Weierstrass division
on `U × B` (Tau Ceti `TateAlgebra/Weierstrass`). -/
theorem integral_of_finite_fibreAlg [CompleteSpace Ki] (hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1)
    {N₁ M : ℕ} (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (y₀ : Fin N₁ → Ki)
    (hfd : Module.Finite Ki (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) ⧸
      Ideal.span ((MixedTate.specF M y₀ : _ → polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) ''
        (Fs : Set _)))) :
    ∃ η : ℝ, ∃ hη : 0 < η, ∃ c₁ : ℕ, MixedTate.IntegralAt M Fs y₀ η hη c₁ := by
  obtain ⟨η, hη, hfin⟩ := MixedTate.moduleFinite_of_finite_fibreAlg hnt Fs y₀ hfd
  obtain ⟨c₁, h⟩ := MixedTate.integralAt_of_finite Fs y₀ η hη hfin
  exact ⟨η, hη, c₁, h⟩

/-- **Local integrality.** If the fibre over every point of `D_0(k_∞)` is finite, every
`y₀ ∈ D_0(k_∞)` has a ball `B(y₀, η)` over which every fibre coordinate `z_k` is integral over
`R = Ki⟨(y - y₀)/η⟩` modulo the restricted equations: the fibre algebra at `y₀` is finite
(`MixedTate.finite_fibreAlg`, Nullstellensatz) and `integral_of_finite_fibreAlg`. -/
theorem local_integral_core {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite)
    (y₀ : Fin N₁ → Ki) (hy₀ : y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀)
    (hy₀k : ∀ i, y₀ i ∈ kinf Fq Ki) :
    ∃ η : ℝ, ∃ hη : 0 < η, ∃ c₁ : ℕ, MixedTate.IntegralAt M Fs y₀ η hη c₁ := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    refine ⟨algebraMap (RatFunc Fq) Ki RatFunc.X, fun h => ?_, by rw [hθ]; exact hq.ne'⟩
    rw [h, norm_zero] at hθ
    linarith
  exact integral_of_finite_fibreAlg hnt Fs y₀ (MixedTate.finite_fibreAlg Fs y₀ (hfin y₀ hy₀ hy₀k))

/-- **Local finiteness** (analytic core of `thm:finitepres`). If the fibre over every point of
`D_0(k_∞)` is finite, every `y₀ ∈ D_0(k_∞)` is the centre of a ball of positive radius over
which every fibre coordinate is integral: it satisfies on `X ∩ (U × B)` a monic equation with
coefficients restricted series on `U`. From `local_integral_core` by evaluation
(`monicEqsAt_of_integralAt`). -/
theorem local_monic_core {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite)
    (y₀ : Fin N₁ → Ki) (hy₀ : y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀)
    (hy₀k : ∀ i, y₀ i ∈ kinf Fq Ki) :
    ∃ η : ℝ, 0 < η ∧ ∃ c₁ : ℕ, MonicEqsAt Fs y₀ η c₁ := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨η, hη, c₁, hint⟩ := local_integral_core c₀ ρ₀ hρ₀ Fs hFs hfin y₀ hy₀ hy₀k
  exact ⟨η, hη, c₁, monicEqsAt_of_integralAt Fs y₀ hη hint⟩

/-- Item (1) near a point of `D_0(k_∞)`, on a ball `(c, η) ⊆ D_0` with `c ∈ k^{N_1}` and
`η ∈ |k^×|`: from `local_monic_core` by shrinking the radius to a power of `1/q` and
re-centring at a nearby point of `k^{N_1}` (`k` is dense in `k_∞`). -/
theorem local_monic {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite)
    (y₀ : Fin N₁ → Ki) (hy₀ : y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀)
    (hy₀k : ∀ i, y₀ i ∈ kinf Fq Ki) :
    ∃ (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ), BallOK Fq Ki c₀ ρ₀ U ∧
      y₀ ∈ polydisc (ctr Fq Ki U.1) (fun _ => U.2) ∧ MonicEqs Fs U c₁ := by
  obtain ⟨η, hη, c₁, hmon⟩ := local_monic_core c₀ ρ₀ hρ₀ Fs hFs hfin y₀ hy₀ hy₀k
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hρpos : ∀ i, 0 < ρ₀ i := fun i => by
    obtain ⟨a, ha, hn⟩ := hρ₀ i
    rw [← hn]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr ha)
  have hsmall : ∀ x : ℝ, 0 < x → ∃ n : ℕ, ((Fintype.card Fq : ℝ)⁻¹) ^ n ≤ x := fun x hx =>
    let ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (inv_lt_one_of_one_lt₀ hq)
    ⟨n, hn.le⟩
  choose nρ hnρ using fun i => hsmall _ (hρpos i)
  obtain ⟨n₀, hn₀⟩ := hsmall η hη
  set n := n₀ + ∑ i, nρ i with hn
  have hanti : ∀ m, m ≤ n → ((Fintype.card Fq : ℝ)⁻¹) ^ n ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ m :=
    fun m hm => pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le) hm
  set η' : ℝ := ((Fintype.card Fq : ℝ)⁻¹) ^ n with hη'
  have hη'pos : 0 < η' := by positivity
  have hη'η : η' ≤ η := (hanti n₀ (Nat.le_add_right _ _)).trans hn₀
  have hη'ρ : ∀ i, η' ≤ ρ₀ i := fun i =>
    (hanti (nρ i) ((Finset.single_le_sum (f := nρ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _))).trans (hnρ i)
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have he : ‖algebraMap (RatFunc Fq) Ki ((RatFunc.X)⁻¹ ^ n)‖ = η' := by
    rw [map_pow, map_inv₀, norm_pow, norm_inv, hθ]
  have hcen : ∀ i, ∃ a : RatFunc Fq, ‖y₀ i - algebraMap (RatFunc Fq) Ki a‖ ≤ η' := by
    intro i
    have hcl : y₀ i ∈ closure (Set.range (algebraMap (RatFunc Fq) Ki)) := hy₀k i
    obtain ⟨b, ⟨a, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hcl η' hη'pos
    exact ⟨a, by rw [← dist_eq_norm]; exact hb.le⟩
  choose c' hc' using hcen
  refine ⟨(c', η'), c₁, ⟨⟨_, pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero), he⟩, ?_⟩,
    fun i => hc' i, ?_⟩
  · intro y hy i
    have h1 : ‖y i - y₀ i‖ ≤ η' := by
      have := IsUltrametricDist.norm_sub_le_max (y i - ctr Fq Ki c' i) (y₀ i - ctr Fq Ki c' i)
      rw [sub_sub_sub_cancel_right] at this
      exact this.trans (max_le (hy i) (hc' i))
    have := IsUltrametricDist.norm_add_le_max (y i - y₀ i) (y₀ i - ctr Fq Ki c₀ i)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le (h1.trans (hη'ρ i)) (hy₀ i))
  · have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
    have hshr := monicEqsAt_shrink hη'pos.le hη'η hmon
    refine (monicEqs_iff_at Fs (c', η') c₁).mpr (monicEqsAt_recentre hη'pos (fun i => ?_) hshr)
    rw [norm_sub_rev]
    exact hc' i

/-! ## Algebra-level finiteness on the balls -/

variable (Fq Ki) in
/-- **Finiteness over the ball** `(c, η)`: `R⟨z⟩ / (F_U)` is a finite module over
`R = Ki⟨(y - c)/η⟩` (`X ∩ p⁻¹(U) → U` is finite). This is item (1) of the manuscript at the level of
algebras; the point-level monic equations `MonicEqs` are strictly weaker (see `imageAn_of_finite`). -/
def FinAt {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) : Prop :=
  ∃ hη : 0 < U.2, letI : Fact (0 < U.2) := ⟨hη⟩
    Module.Finite (MixedTate.BaseRing Ki N₁ U.2) (MixedTate.FibRing Ki N₁ M U.2 ⧸
      Ideal.span ((MixedTate.liftF M U.2 (ctr Fq Ki U.1) : _ → MixedTate.FibRing Ki N₁ M U.2) ''
        (Fs : Set _)))

/-- Item (1) on points from finiteness over the ball (Cayley-Hamilton, then evaluation). -/
theorem monicEqs_of_finAt {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (hfin : FinAt Fq Ki Fs U) :
    ∃ c₁ : ℕ, MonicEqs Fs U c₁ := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨hη, hf⟩ := hfin
  obtain ⟨c₁, hint⟩ := MixedTate.integralAt_of_finite Fs (ctr Fq Ki U.1) U.2 hη hf
  exact ⟨c₁, (monicEqs_iff_at Fs U c₁).mpr (monicEqsAt_of_integralAt Fs _ hη hint)⟩

/-- **Local finiteness on a `k`-rational ball.** Every `y₀ ∈ D_0(k_∞)` lies in a ball
`U = (c, η) ⊆ D_0`, `c ∈ k^{N_1}`, `η ∈ |k^×|`, over which `X` is finite (`FinAt`): the fibre
algebra at `y₀` is finite (`MixedTate.finite_fibreAlg`), so finiteness holds on every ball of
radius `≤ ε` centred within `ε` of `y₀` (`MixedTate.moduleFinite_of_finite_fibreAlg_ball`); take
`η = q^{-n} ≤ ε, ρ₀` and `c ∈ k^{N_1}` with `|c - y₀| ≤ η` (`k` is dense in `k_∞`). -/
theorem local_finite {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite)
    (y₀ : Fin N₁ → Ki) (hy₀ : y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀)
    (hy₀k : ∀ i, y₀ i ∈ kinf Fq Ki) :
    ∃ U : (Fin N₁ → RatFunc Fq) × ℝ, BallOK Fq Ki c₀ ρ₀ U ∧
      y₀ ∈ polydisc (ctr Fq Ki U.1) (fun _ => U.2) ∧ FinAt Fq Ki Fs U := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    refine ⟨algebraMap (RatFunc Fq) Ki RatFunc.X, fun h => ?_, by rw [hθ]; exact hq.ne'⟩
    rw [h, norm_zero] at hθ
    linarith
  obtain ⟨ε, hε, -, hball⟩ := MixedTate.moduleFinite_of_finite_fibreAlg_ball hnt Fs y₀
    (MixedTate.finite_fibreAlg Fs y₀ (hfin y₀ hy₀ hy₀k))
  have hρpos : ∀ i, 0 < ρ₀ i := fun i => by
    obtain ⟨a, ha, hn⟩ := hρ₀ i
    rw [← hn]
    exact norm_pos_iff.mpr ((map_ne_zero _).mpr ha)
  have hsmall : ∀ x : ℝ, 0 < x → ∃ n : ℕ, ((Fintype.card Fq : ℝ)⁻¹) ^ n ≤ x := fun x hx =>
    let ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (inv_lt_one_of_one_lt₀ hq)
    ⟨n, hn.le⟩
  choose nρ hnρ using fun i => hsmall _ (hρpos i)
  obtain ⟨n₀, hn₀⟩ := hsmall ε hε
  set n := n₀ + ∑ i, nρ i with hn
  have hanti : ∀ m, m ≤ n → ((Fintype.card Fq : ℝ)⁻¹) ^ n ≤ ((Fintype.card Fq : ℝ)⁻¹) ^ m :=
    fun m hm => pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hq.le) hm
  set η' : ℝ := ((Fintype.card Fq : ℝ)⁻¹) ^ n with hη'
  have hη'pos : 0 < η' := by positivity
  have hη'ε : η' ≤ ε := (hanti n₀ (Nat.le_add_right _ _)).trans hn₀
  have hη'ρ : ∀ i, η' ≤ ρ₀ i := fun i =>
    (hanti (nρ i) ((Finset.single_le_sum (f := nρ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_left _ _))).trans (hnρ i)
  have he : ‖algebraMap (RatFunc Fq) Ki ((RatFunc.X)⁻¹ ^ n)‖ = η' := by
    rw [map_pow, map_inv₀, norm_pow, norm_inv, hθ]
  have hcen : ∀ i, ∃ a : RatFunc Fq, ‖y₀ i - algebraMap (RatFunc Fq) Ki a‖ ≤ η' := by
    intro i
    have hcl : y₀ i ∈ closure (Set.range (algebraMap (RatFunc Fq) Ki)) := hy₀k i
    obtain ⟨b, ⟨a, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hcl η' hη'pos
    exact ⟨a, by rw [← dist_eq_norm]; exact hb.le⟩
  choose c' hc' using hcen
  refine ⟨(c', η'), ⟨⟨_, pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero), he⟩, ?_⟩,
    fun i => hc' i, hη'pos, ?_⟩
  · intro y hy i
    have h1 : ‖y i - y₀ i‖ ≤ η' := by
      have := IsUltrametricDist.norm_sub_le_max (y i - ctr Fq Ki c' i) (y₀ i - ctr Fq Ki c' i)
      rw [sub_sub_sub_cancel_right] at this
      exact this.trans (max_le (hy i) (hc' i))
    have := IsUltrametricDist.norm_add_le_max (y i - y₀ i) (y₀ i - ctr Fq Ki c₀ i)
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le (h1.trans (hη'ρ i)) (hy₀ i))
  · exact hball (ctr Fq Ki c') η' hη'pos hη'ε fun i => by
      rw [norm_sub_rev]; exact (hc' i).trans hη'ε

/-! ## `k_∞`-components -/

section Components

variable (Fq Ki) in
/-- `θ ∈ k_∞` has norm `q ≠ 1`, so `k_∞` is nontrivially normed. -/
theorem kinf_exists_norm_ne_one : ∃ x : kinf Fq Ki, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hn : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  refine ⟨⟨algebraMap (RatFunc Fq) Ki RatFunc.X,
    Subfield.le_topologicalClosure _ ⟨RatFunc.X, rfl⟩⟩, ?_, ?_⟩
  · intro h
    have h0 : algebraMap (RatFunc Fq) Ki RatFunc.X = 0 := congrArg Subtype.val h
    rw [h0, norm_zero] at hn
    linarith
  · change ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ ≠ 1
    rw [hn]
    exact hq.ne'

/-- Coordinates in a basis of a finite extension `L` of a closed nontrivially normed subfield
`K0` of a complete field are bounded linear functionals. -/
theorem exists_coord_bound {ι : Type*} [Fintype ι] [CompleteSpace Ki] (K0 : Subfield Ki)
    (hcl : IsClosed (K0 : Set Ki)) (hθ : ∃ x : K0, x ≠ 0 ∧ ‖x‖ ≠ 1)
    (L : IntermediateField K0 Ki) [FiniteDimensional K0 L] (b : Module.Basis ι K0 L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : L) (j : ι), ‖((b.repr x j : K0) : Ki)‖ ≤ C * ‖(x : Ki)‖ := by
  letI : NontriviallyNormedField K0 := NontriviallyNormedField.ofNormNeOne hθ
  haveI : CompleteSpace K0 := hcl.completeSpace_coe
  letI : NormedSpace K0 L := ⟨fun c x => by
    change ‖(c : Ki) * (x : Ki)‖ ≤ ‖(c : Ki)‖ * ‖(x : Ki)‖
    rw [norm_mul]⟩
  set f : ι → (L →L[K0] K0) := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  refine ⟨∑ j, ‖f j‖, Finset.sum_nonneg fun j _ => norm_nonneg _, fun x j => ?_⟩
  have h1 : ‖f j x‖ ≤ ‖f j‖ * ‖x‖ := (f j).le_opNorm x
  have h2 : ‖f j‖ ≤ ∑ j, ‖f j‖ :=
    Finset.single_le_sum (f := fun j => ‖f j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ j)
  calc ‖((b.repr x j : K0) : Ki)‖ = ‖f j x‖ := rfl
    _ ≤ ‖f j‖ * ‖x‖ := h1
    _ ≤ (∑ j, ‖f j‖) * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- A restricted series converges at every point of its polydisc. -/
theorem summable_of_isRestricted [CompleteSpace Ki] {N : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (g : MvPowerSeries (Fin N) Ki) (hg : MvPowerSeries.IsRestricted (fun _ => η) g)
    (x : Fin N → Ki) (hx : ∀ i, ‖x i‖ ≤ η) :
    Summable fun e : Fin N →₀ ℕ => MvPowerSeries.coeff e g * e.prod fun i k => x i ^ k := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun e => ?_) hg
  rw [norm_mul, Finsupp.prod, Finsupp.prod, norm_prod]
  simp only [norm_pow]
  gcongr with i
  exact hx i

end Components

/-- **`k_∞`-components** (item (2), second half, from the first half). -/
theorem imageKinf_of_imageAn {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (hU : ∃ e : RatFunc Fq, e ≠ 0 ∧
      ‖algebraMap (RatFunc Fq) Ki e‖ = U.2) (hAn : ImageAn Fs U) :
    ImageKinf Fs U := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨e₀, he₀, hη⟩ := hU
  have hη0 : 0 < U.2 := hη ▸ norm_pos_iff.mpr ((map_ne_zero _).mpr he₀)
  obtain ⟨Hs, hres, ⟨s, hsalg, hsub⟩, hEq⟩ := hAn
  set K0 : Subfield Ki := kinf Fq Ki with hK0
  have hK0cl : IsClosed (K0 : Set Ki) :=
    Subfield.isClosed_topologicalClosure (algebraMap (RatFunc Fq) Ki).fieldRange
  have hkK0 : ∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ K0 := fun f =>
    Subfield.le_topologicalClosure _ ⟨f, rfl⟩
  set L : IntermediateField K0 Ki := IntermediateField.adjoin K0 (s : Set Ki) with hL
  haveI : FiniteDimensional K0 L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hsalg x hx).isIntegral
  have hcl : Subfield.closure ((K0 : Set Ki) ∪ (s : Set Ki)) ≤ L.toSubfield :=
    Subfield.closure_le.mpr (Set.union_subset (fun x hx => L.algebraMap_mem ⟨x, hx⟩)
      (IntermediateField.subset_adjoin _ _))
  have hcoefL : ∀ h ∈ Hs, ∀ e, MvPowerSeries.coeff e h ∈ L := fun h hh e =>
    hcl (hsub ⟨h, hh, e, rfl⟩)
  haveI : Module.Free K0 L := Module.Free.of_divisionRing K0 L
  set b := Module.finBasis K0 L with hb
  obtain ⟨C, hC0, hC⟩ := exists_coord_bound K0 hK0cl (kinf_exists_norm_ne_one Fq Ki) L b
  set π : Fin (Module.finrank K0 L) → Ki → Ki :=
    fun j x => if hx : x ∈ L then ((b.repr ⟨x, hx⟩ j : K0) : Ki) else 0 with hπ
  have hπK : ∀ j x, π j x ∈ K0 := by
    intro j x
    by_cases hx : x ∈ L
    · simp only [hπ, dif_pos hx]; exact Subtype.mem _
    · simp only [hπ, dif_neg hx]; exact zero_mem _
  have hπC : ∀ j x, ‖π j x‖ ≤ C * ‖x‖ := by
    intro j x
    by_cases hx : x ∈ L
    · simp only [hπ, dif_pos hx]; exact hC ⟨x, hx⟩ j
    · simp only [hπ, dif_neg hx, norm_zero]; positivity
  have hdecomp : ∀ x ∈ L, x = ∑ j, (b j : Ki) * π j x := by
    intro x hx
    have h1 := congrArg (fun y : L => (y : Ki)) (b.sum_repr ⟨x, hx⟩)
    simp only [IntermediateField.coe_sum] at h1
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hπ, dif_pos hx, mul_comm]
    rfl
  have hlin : ∀ v : Fin (Module.finrank K0 L) → Ki, (∀ j, v j ∈ K0) →
      ∑ j, (b j : Ki) * v j = 0 → ∀ j, v j = 0 := by
    intro v hv hsum j
    set w : Fin (Module.finrank K0 L) → K0 := fun j => ⟨v j, hv j⟩
    have hw : ∑ j, w j • b j = 0 := by
      apply Subtype.val_injective
      simp only [IntermediateField.coe_sum, ZeroMemClass.coe_zero]
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      rfl
    have := Fintype.linearIndependent_iff.mp b.linearIndependent w hw j
    exact congrArg Subtype.val this
  set comp : MvPowerSeries (Fin N₁) Ki → Fin (Module.finrank K0 L) → MvPowerSeries (Fin N₁) Ki :=
    fun h j e => π j (MvPowerSeries.coeff e h) with hcomp
  have hcoeff : ∀ h j e, MvPowerSeries.coeff e (comp h j) = π j (MvPowerSeries.coeff e h) :=
    fun h j e => rfl
  have hcompres : ∀ h ∈ Hs, ∀ j, MvPowerSeries.IsRestricted (fun _ => U.2) (comp h j) := by
    intro h hh j
    have hlim := (hres h hh).const_mul C
    rw [mul_zero] at hlim
    refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) ?_) (fun t => ?_) hlim
    · rw [Finsupp.prod]; exact Finset.prod_nonneg fun i _ => pow_nonneg hη0.le _
    · rw [hcoeff, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right (hπC j _) ?_
      rw [Finsupp.prod]; exact Finset.prod_nonneg fun i _ => pow_nonneg hη0.le _
  set Hs' : Finset (MvPowerSeries (Fin N₁) Ki) :=
    Hs.biUnion fun h => Finset.univ.image (comp h) with hHs'
  have hmemHs' : ∀ g, g ∈ Hs' ↔ ∃ h ∈ Hs, ∃ j, comp h j = g := by
    intro g; simp [hHs']
  -- evaluation at `k_∞`-points
  have hexp : ∀ h ∈ Hs, ∀ x : Fin N₁ → Ki, (∀ i, ‖x i‖ ≤ U.2) →
      evalPS h x = ∑ j, (b j : Ki) * evalPS (comp h j) x := by
    intro h hh x hx
    have hsum : ∀ j, Summable fun e : Fin N₁ →₀ ℕ =>
        (b j : Ki) * (MvPowerSeries.coeff e (comp h j) * e.prod fun i k => x i ^ k) := fun j =>
      (summable_of_isRestricted hη0.le _ (hcompres h hh j) x hx).mul_left _
    rw [evalPS]
    simp only [evalPS, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ => hsum j]
    refine tsum_congr fun e => ?_
    conv_lhs => rw [hdecomp _ (hcoefL h hh e)]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff, mul_assoc]
  have hevK : ∀ h ∈ Hs, ∀ j, ∀ x : Fin N₁ → Ki, (∀ i, x i ∈ K0) → (∀ i, ‖x i‖ ≤ U.2) →
      evalPS (comp h j) x ∈ K0 := by
    intro h hh j x hxK hx
    have hs := (summable_of_isRestricted hη0.le _ (hcompres h hh j) x hx).hasSum
    refine hK0cl.mem_of_tendsto hs (Filter.Eventually.of_forall fun t => ?_)
    refine sum_mem fun e _ => mul_mem (hπK _ _) ?_
    rw [Finsupp.prod]
    exact prod_mem fun i _ => pow_mem (hxK i) _
  have key : ∀ y : Fin N₁ → Ki, (∀ i, y i ∈ K0) →
      y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) →
      ((∀ h ∈ (Hs : Set (MvPowerSeries (Fin N₁) Ki)),
          evalPS h (y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) = 0) ↔
        ∀ g ∈ (Hs' : Set (MvPowerSeries (Fin N₁) Ki)),
          evalPS g (y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) = 0) := by
    intro y hyK hy
    have hxK : ∀ i, (y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) i ∈ K0 := fun i =>
      sub_mem (hyK i) (hkK0 _)
    have hx : ∀ i, ‖(y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) i‖ ≤ U.2 := fun i => hy i
    constructor
    · intro hH g hg
      obtain ⟨h, hh, j, rfl⟩ := (hmemHs' g).mp hg
      have h0 := hH h hh
      rw [hexp h hh _ hx] at h0
      exact hlin _ (fun j => hevK h hh j _ hxK hx) h0 j
    · intro hG h hh
      rw [hexp h hh _ hx]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hG (comp h j) ((hmemHs' _).mpr ⟨h, hh, j, rfl⟩), mul_zero]
  refine ⟨Hs', fun g hg => ?_, ?_, ?_⟩
  · obtain ⟨h, hh, j, rfl⟩ := (hmemHs' g).mp hg
    exact hcompres h hh j
  · rintro c ⟨g, hg, e, rfl⟩
    obtain ⟨h, hh, j, rfl⟩ := (hmemHs' g).mp hg
    exact hπK _ _
  · ext y
    constructor
    · rintro ⟨hk, hp, hz⟩
      have hmem : y ∈ anSetAt (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2)
          (Hs : Set (MvPowerSeries (Fin N₁) Ki)) := hEq ▸ ⟨hp, hz⟩
      exact ⟨hk, hp, (key y hk hp).mp hmem.2⟩
    · rintro ⟨hk, hp, hg⟩
      have hmem : y ∈ anSetAt (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2)
          (Hs : Set (MvPowerSeries (Fin N₁) Ki)) := ⟨hp, (key y hk hp).mpr hg⟩
      rw [← hEq] at hmem
      exact ⟨hk, hmem⟩

/-! ## Item (3) from item (1) -/

theorem fibreBd_of_monic {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ) (hmon : MonicEqs Fs U c₁) :
    FibreBd Fs U (c₁ ^ M) := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  intro y hy
  have hy' : ∀ i, ‖(y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) i‖ ≤ U.2 := fun i => hy i
  set φ := restrictedEval₂ (RingHom.id Ki) (y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i))
    (fun _ => le_refl _) hy' with hφ
  choose h hmonic hdeg heq using hmon
  set p : Fin M → Polynomial Ki := fun k => (h k).map φ with hp
  have hpm : ∀ k, (p k).Monic := fun k => (hmonic k).map φ
  have hpdeg : ∀ k, (p k).natDegree = (h k).natDegree := fun k => (hmonic k).natDegree_map φ
  set R : Finset (Fin M → Ki) := Fintype.piFinset fun k => (p k).roots.toFinset with hR
  have hsub : {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0} ⊆ R := by
    rintro z ⟨hz1, hzF⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro k
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpm k).ne_zero, Polynomial.IsRoot.def,
      Polynomial.eval_eq_sum_range, hpdeg k]
    rw [← heq k y z hy hz1 hzF]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hp, Polynomial.coeff_map, hφ, evalPS_eq_restrictedEval₂ _ _ hy']
  refine ⟨R.finite_toSet.subset hsub, ?_⟩
  calc _ ≤ (R : Set (Fin M → Ki)).ncard := Set.ncard_le_ncard hsub R.finite_toSet
    _ = R.card := Set.ncard_coe_finset _
    _ = ∏ k, ((p k).roots.toFinset).card := Fintype.card_piFinset _
    _ ≤ c₁ ^ (Finset.univ : Finset (Fin M)).card := Finset.prod_le_pow_card _ _ _ fun k _ =>
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans
          ((hpdeg k).le.trans (hdeg k))
    _ = c₁ ^ M := by rw [Finset.card_univ, Fintype.card_fin]

theorem monicEqs_mono {N₁ M : ℕ}
    {Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))))}
    {U : (Fin N₁ → RatFunc Fq) × ℝ} {c₁ c₂ : ℕ} (h : MonicEqs Fs U c₁) (hc : c₁ ≤ c₂) :
    MonicEqs Fs U c₂ := fun k => by
  obtain ⟨h, h1, h2, h3⟩ := h k
  exact ⟨h, h1, h2.trans hc, h3⟩

theorem fibreBd_mono {N₁ M : ℕ}
    {Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))))}
    {U : (Fin N₁ → RatFunc Fq) × ℝ} {c₁ c₂ : ℕ} (h : FibreBd Fs U c₁) (hc : c₁ ≤ c₂) :
    FibreBd Fs U c₂ := fun y hy => ⟨(h y hy).1, (h y hy).2.trans hc⟩

/-! ## Compactness of `D_0(k_∞)` -/

/-- `k` sits isometrically in `Ki` and in `k_∞`. -/
theorem norm_algebraMap_eq_kinfN (f : RatFunc Fq) :
    ‖algebraMap (RatFunc Fq) Ki f‖ = ‖algebraMap (RatFunc Fq) (KInfN Fq) f‖ := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [CinfField.norm_algebraMap_ratFunc (K := Ki) f hf, Sec5.kinf_norm_algebraMap f hf]

variable (Fq Ki) in
/-- The points of `k` of norm `≤ R` form a totally bounded subset of `Ki`. -/
theorem totallyBounded_k_ball (R : ℝ) :
    TotallyBounded {x : Ki | ∃ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f = x ∧ ‖x‖ ≤ R} := by
  classical
  set ι := algebraMap (RatFunc Fq) (KInfN Fq)
  set Y : Set (KInfN Fq) := {y | ∃ f : RatFunc Fq, ι f = y ∧ ‖y‖ ≤ R} with hY
  have hYtb : TotallyBounded Y := by
    refine (isCompact_closedBall (0 : KInfN Fq) R).totallyBounded.subset ?_
    rintro y ⟨f, rfl, hf⟩
    simpa using hf
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, htY, htfin, hcov⟩ := (totallyBounded_iff_subset.mp hYtb) _
    (Metric.dist_mem_uniformity hε)
  have hpick : ∀ y ∈ t, ∃ f : RatFunc Fq, ι f = y := fun y hy => by
    obtain ⟨f, hf, -⟩ := htY hy
    exact ⟨f, hf⟩
  choose! g hg using hpick
  refine ⟨(fun y => algebraMap (RatFunc Fq) Ki (g y)) '' t, htfin.image _, ?_⟩
  rintro x ⟨f, rfl, hfR⟩
  have hfY : ι f ∈ Y := ⟨f, rfl, by rw [← norm_algebraMap_eq_kinfN (Ki := Ki)]; exact hfR⟩
  obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hcov hfY)
  refine Set.mem_iUnion₂.mpr ⟨_, Set.mem_image_of_mem _ hy, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub, norm_algebraMap_eq_kinfN, map_sub, hg y hy,
    ← dist_eq_norm]
  exact hdist

variable (Fq Ki) in
/-- `{x ∈ k_∞ : ‖x - a‖ ≤ r}` is compact. -/
theorem isCompact_kinf_ball (a : Ki) (r : ℝ) :
    IsCompact {x : Ki | x ∈ kinf Fq Ki ∧ ‖x - a‖ ≤ r} := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hclosed : IsClosed {x : Ki | x ∈ kinf Fq Ki ∧ ‖x - a‖ ≤ r} := by
    refine IsClosed.inter (s₁ := (kinf Fq Ki : Set Ki)) (s₂ := {x : Ki | ‖x - a‖ ≤ r})
      (Subfield.isClosed_topologicalClosure (algebraMap (RatFunc Fq) Ki).fieldRange) ?_
    exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hclosed.isComplete⟩
  refine ((totallyBounded_k_ball Fq Ki (max r ‖a‖ + 1)).closure).subset ?_
  rintro x ⟨hxk, hxr⟩
  have hxn : ‖x‖ ≤ max r ‖a‖ := by
    have := IsUltrametricDist.norm_add_le_max (x - a) a
    rw [sub_add_cancel] at this
    exact this.trans (max_le_max hxr le_rfl)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hxk' : x ∈ closure (Set.range (algebraMap (RatFunc Fq) Ki)) := hxk
  obtain ⟨b, ⟨f, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hxk' (min ε 1) (lt_min hε one_pos)
  refine ⟨_, ⟨f, rfl, ?_⟩, hb.trans_le (min_le_left _ _)⟩
  have h1 : ‖x - algebraMap (RatFunc Fq) Ki f‖ < 1 := by
    rw [← dist_eq_norm]; exact hb.trans_le (min_le_right _ _)
  calc ‖algebraMap (RatFunc Fq) Ki f‖ = ‖x - (x - algebraMap (RatFunc Fq) Ki f)‖ := by
        rw [sub_sub_cancel]
    _ ≤ ‖x‖ + ‖x - algebraMap (RatFunc Fq) Ki f‖ := norm_sub_le _ _
    _ ≤ max r ‖a‖ + 1 := add_le_add hxn h1.le

variable (Fq Ki) in
theorem isCompact_D0 {N₁ : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ) :
    IsCompact {y : Fin N₁ → Ki | y ∈ polydisc (ctr Fq Ki c₀) ρ₀ ∧ ∀ i, y i ∈ kinf Fq Ki} := by
  have : {y : Fin N₁ → Ki | y ∈ polydisc (ctr Fq Ki c₀) ρ₀ ∧ ∀ i, y i ∈ kinf Fq Ki} =
      Set.univ.pi fun i => {x : Ki | x ∈ kinf Fq Ki ∧ ‖x - ctr Fq Ki c₀ i‖ ≤ ρ₀ i} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, polydisc]
    exact ⟨fun h i => ⟨h.2 i, h.1 i⟩, fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩⟩
  rw [this]
  exact isCompact_univ_pi fun i => isCompact_kinf_ball Fq Ki _ _

/-- **A spherically complete field of definition.** A subset of `Ki` lying in a finite extension
of `k_∞` lies in a spherically complete subfield `L ⊇ k` all of whose subsets lie in a finite
extension of `k_∞`: `L = k_∞(s)` is finite-dimensional over the locally compact `k_∞`, hence
locally compact, and its closed balls are compact. -/
theorem exists_sphComplete_subfield (S : Set Ki) (hS : IsOverFiniteKinf Fq Ki S) :
    ∃ L : Subfield Ki, S ⊆ L ∧ (∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ L) ∧
      (∀ S' : Set Ki, S' ⊆ L → IsOverFiniteKinf Fq Ki S') ∧ MixedImage.SphComplete L := by
  classical
  obtain ⟨sf, hsalg, hSsub⟩ := hS
  set K0 := kinf Fq Ki with hK0
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hkK0 : ∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ K0 := fun f =>
    Subfield.le_topologicalClosure _ ⟨f, rfl⟩
  letI : NontriviallyNormedField K0 := NontriviallyNormedField.ofNormNeOne
    ⟨⟨_, hkK0 RatFunc.X⟩, fun h => by
      have := congrArg (fun x : K0 => ‖(x : Ki)‖) h
      simp only [ZeroMemClass.coe_zero, norm_zero] at this
      rw [hθ] at this; linarith,
    by change ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ ≠ 1; rw [hθ]; exact hq.ne'⟩
  haveI : ProperSpace K0 := by
    refine ⟨fun x r => ?_⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert isCompact_kinf_ball Fq Ki (x : Ki) r using 1
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [dist_eq_norm] using hy⟩
    · rintro ⟨hyK, hy⟩
      exact ⟨⟨y, hyK⟩, by simpa [dist_eq_norm] using hy, rfl⟩
  set L' : IntermediateField K0 Ki := IntermediateField.adjoin K0 (sf : Set Ki) with hL'
  haveI : FiniteDimensional K0 L' := IntermediateField.finiteDimensional_adjoin
    fun x hx => (hsalg x hx).isIntegral
  letI : NormedSpace K0 L' :=
    { norm_smul_le := fun a x => by
        change ‖(a : Ki) * (x : Ki)‖ ≤ ‖(a : Ki)‖ * ‖(x : Ki)‖
        rw [norm_mul] }
  haveI : ProperSpace L' := FiniteDimensional.proper K0 L'
  have hLeq : L'.toSubfield = Subfield.closure ((K0 : Set Ki) ∪ (sf : Set Ki)) := by
    rw [hL', IntermediateField.adjoin_toSubfield]
    congr 2
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  refine ⟨L'.toSubfield, ?_, fun f => ?_, fun S' hS' => ⟨sf, hsalg, hLeq ▸ hS'⟩, ?_⟩
  · rw [hLeq]; exact hSsub
  · rw [hLeq]; exact Subfield.subset_closure (Or.inl (hkK0 f))
  -- spherical completeness: closed balls of `L` are compact
  intro B hB hBL hBp
  obtain ⟨p0, hp0⟩ := hB
  have hcomp : IsCompact {a : Ki | a ∈ L'.toSubfield ∧ ‖a - p0.1‖ ≤ p0.2} := by
    have h := (isCompact_closedBall (⟨p0.1, hBL p0 hp0⟩ : L') p0.2).image
      (continuous_subtype_val)
    convert h using 1
    ext y
    constructor
    · rintro ⟨hyL, hy⟩
      exact ⟨⟨y, hyL⟩, by simpa [dist_eq_norm] using hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [dist_eq_norm] using hy⟩
  have hne := hcomp.inter_iInter_nonempty (fun q : B => Metric.closedBall q.1.1 q.1.2)
    (fun q => Metric.isClosed_closedBall) (fun u => ?_)
  · obtain ⟨a, ⟨haL, -⟩, ha⟩ := hne
    refine ⟨a, haL, fun q hq => ?_⟩
    have := Set.mem_iInter.mp ha ⟨q, hq⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact this
  · -- the centre of a ball of minimal radius among `u ∪ {p0}` is a common point
    obtain ⟨q, hqmem, hqmin⟩ := (insert (⟨p0, hp0⟩ : B) u).exists_min_image
      (fun q : B => q.1.2) ⟨_, Finset.mem_insert_self _ _⟩
    have hq : ∀ q' : B, q' ∈ insert (⟨p0, hp0⟩ : B) u → ‖q.1.1 - q'.1.1‖ ≤ q'.1.2 := by
      intro q' hq'
      exact (hBp _ q.2 _ q'.2).trans (max_le (hqmin q' hq') le_rfl)
    refine ⟨q.1.1, ⟨hBL _ q.2, hq _ (Finset.mem_insert_self _ _)⟩, ?_⟩
    simp only [Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm]
    exact fun q' hq' => hq q' (Finset.mem_insert_of_mem hq')

/-- **The image of a finite map is analytic** (item (2), first half).
If `X ∩ p⁻¹(U) → U` is finite (`FinAt`) on a ball `U = (c, η)` with `c ∈ k^{N_1}`, `η ∈ |k^×|`,
then `p(X_U)` is cut out in `U` by finitely many restricted series with coefficients in a finite
extension of `k_∞`.

This replaces `imageAn_of_monic` (point-level monic equations), which is FALSE: for
`N₁ = M = 1`, `F = y - θ⁻¹ z` and `U = (0, 1)`, `z = θ y` is a monic equation on `X_U`, but
`p(X_U) = {|y| ≤ 1/q}` is neither finite nor the whole disc (counterexample of opus-zpl-s7j).
There `FinAt` fails: `Ki⟨y, z⟩/(y - θ⁻¹ z)` is not finite over `Ki⟨y⟩`.

Proof. `L = k_∞(s)` (`exists_sphComplete_subfield`) is spherically complete, so Ingleton's theorem
gives a contractive `L`-linear retraction `Ki → L` and finiteness descends to `R_L → T_L / I_L` with
bounded monomial generators. `Hs` generates `J = {r ∈ R_L | r ∈ I}` (`R` is noetherian). A point
`y ∈ V(J)` lifts by lying over to `φ : T_L → Ki`; `φ` is bounded, hence the evaluation at a point
`(y, ζ)` of the unit polydisc (`MixedImage.image_eq_anSetAt`).
-/
theorem imageAn_of_finite {N₁ M : ℕ}
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F))
    (U : (Fin N₁ → RatFunc Fq) × ℝ) (hU : ∃ e : RatFunc Fq, e ≠ 0 ∧
      ‖algebraMap (RatFunc Fq) Ki e‖ = U.2) (hfin : FinAt Fq Ki Fs U) :
    ImageAn Fs U := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
    CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1 := by
    refine ⟨algebraMap (RatFunc Fq) Ki RatFunc.X, fun h => ?_, by rw [hθ]; exact hq.ne'⟩
    rw [h, norm_zero] at hθ
    linarith
  obtain ⟨L, hSL, hkL, hover, hsph⟩ := exists_sphComplete_subfield _ hFs
  obtain ⟨hη, hf⟩ := hfin
  obtain ⟨Hs, h1, h2, h3⟩ := MixedImage.image_eq_anSetAt hnt L hsph Fs
    (fun F hF α e => hSL (Set.mem_biUnion hF ⟨α, e, rfl⟩)) (ctr Fq Ki U.1) (fun i => hkL _) U.2 hη
    hf
  exact ⟨Hs, h1, hover _ h2, h3⟩

/-! ## Disjoint refinement -/

theorem exists_disjoint_subcover {N : ℕ} (T : Finset ((Fin N → RatFunc Fq) × ℝ)) :
    ∃ S ⊆ T, (S : Set ((Fin N → RatFunc Fq) × ℝ)).PairwiseDisjoint
        (fun U => polydisc (ctr Fq Ki U.1) (fun _ => U.2)) ∧
      ∀ U ∈ T, ∀ y ∈ polydisc (ctr Fq Ki U.1) (fun _ => U.2),
        ∃ V ∈ S, y ∈ polydisc (ctr Fq Ki V.1) (fun _ => V.2) := by
  classical
  set B : (Fin N → RatFunc Fq) × ℝ → Set (Fin N → Ki) :=
    fun U => polydisc (ctr Fq Ki U.1) (fun _ => U.2) with hB
  have hnest : ∀ U V, ¬ Disjoint (B U) (B V) → B U ⊆ B V ∨ B V ⊆ B U := by
    intro U V h
    rw [Set.not_disjoint_iff_nonempty_inter] at h
    rcases le_total U.2 V.2 with hle | hle
    · exact Or.inl (polydisc_nested _ _ _ _ hle h)
    · exact Or.inr (polydisc_nested _ _ _ _ hle (Set.inter_comm _ _ ▸ h))
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | @insert U T hUT ih =>
    obtain ⟨S, hST, hdisj, hcov⟩ := ih
    by_cases hA : ∃ V ∈ S, B U ⊆ B V
    · obtain ⟨V, hV, hUV⟩ := hA
      refine ⟨S, hST.trans (Finset.subset_insert _ _), hdisj, fun W hW y hy => ?_⟩
      rcases Finset.mem_insert.mp hW with rfl | hW
      · exact ⟨V, hV, hUV hy⟩
      · exact hcov W hW y hy
    · push Not at hA
      refine ⟨insert U (S.filter fun V => Disjoint (B V) (B U)), ?_, ?_, ?_⟩
      · exact Finset.insert_subset_insert _ ((Finset.filter_subset _ _).trans hST)
      · rw [Finset.coe_insert]
        refine Set.PairwiseDisjoint.insert ?_ ?_
        · exact hdisj.subset (by rw [Finset.coe_filter]; exact fun x hx => hx.1)
        · intro V hV _
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hV)).2.symm
      · intro W hW y hy
        rcases Finset.mem_insert.mp hW with rfl | hW
        · exact ⟨W, Finset.mem_insert_self _ _, hy⟩
        · obtain ⟨V, hV, hyV⟩ := hcov W hW y hy
          by_cases hd : Disjoint (B V) (B U)
          · exact ⟨V, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV, hd⟩), hyV⟩
          · rcases hnest V U hd with h | h
            · exact ⟨U, Finset.mem_insert_self _ _, h hyV⟩
            · exact absurd h (hA V hV)

/-! ## Openness of cubes -/

theorem isOpen_polydisc {N : ℕ} (c : Fin N → Ki) {η : ℝ} (hη : 0 < η) :
    IsOpen (polydisc c (fun _ => η)) := by
  have : polydisc c (fun _ => η) = ⋂ i, (fun y : Fin N → Ki => y i) ⁻¹' Metric.closedBall (c i) η := by
    ext y
    simp [polydisc, Metric.mem_closedBall, dist_eq_norm]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    (IsUltrametricDist.isOpen_closedBall (c i) hη.ne').preimage (continuous_apply i)

/-! ## The theorem -/

/-- **`thm:finitepres` with algebra-level finiteness on the balls** (for `strata` and other
downstream uses): the balls of `finitepres_proof`, and over each of them `X` is finite (`FinAt`). -/
theorem finitepres_fin {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite) :
    ∃ (c₁ : ℕ) (balls : Finset ((Fin N₁ → RatFunc Fq) × ℝ)),
      (∀ U ∈ balls, BallOK Fq Ki c₀ ρ₀ U) ∧
      (balls : Set ((Fin N₁ → RatFunc Fq) × ℝ)).PairwiseDisjoint
        (fun U => polydisc (ctr Fq Ki U.1) (fun _ => U.2)) ∧
      (∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (ctr Fq Ki c₀) ρ₀ →
        (∀ i, y₀ i ∈ kinf Fq Ki) → ∃ U ∈ balls, y₀ ∈ polydisc (ctr Fq Ki U.1) (fun _ => U.2)) ∧
      ∀ U ∈ balls, FinAt Fq Ki Fs U ∧ MonicEqs Fs U c₁ ∧ ImageAn Fs U ∧ ImageKinf Fs U ∧
        FibreBd Fs U c₁ := by
  classical
  set D := {y : Fin N₁ → Ki | y ∈ polydisc (ctr Fq Ki c₀) ρ₀ ∧ ∀ i, y i ∈ kinf Fq Ki} with hD
  have hloc : ∀ y ∈ D, ∃ (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ), BallOK Fq Ki c₀ ρ₀ U ∧
      y ∈ polydisc (ctr Fq Ki U.1) (fun _ => U.2) ∧ MonicEqs Fs U c₁ ∧ FinAt Fq Ki Fs U :=
    fun y hy => by
      obtain ⟨U, hok, hmem, hf⟩ := local_finite c₀ ρ₀ hρ₀ Fs hfin y hy.1 hy.2
      obtain ⟨c₁, hm⟩ := monicEqs_of_finAt Fs U hf
      exact ⟨U, c₁, hok, hmem, hm, hf⟩
  choose! Uf cf hUok hUmem hUmon hUfin using hloc
  obtain ⟨t, htD, htfin, hcov⟩ := (isCompact_D0 Fq Ki c₀ ρ₀).elim_finite_subcover_image
    (b := D) (c := fun y => polydisc (ctr Fq Ki (Uf y).1) (fun _ => (Uf y).2))
    (fun y hy => by
      obtain ⟨⟨e, he, hne⟩, -⟩ := hUok y hy
      exact isOpen_polydisc _ (hne ▸ norm_pos_iff.mpr ((map_ne_zero _).mpr he)))
    (fun y hy => Set.mem_biUnion hy (hUmem y hy))
  set T : Finset ((Fin N₁ → RatFunc Fq) × ℝ) := htfin.toFinset.image Uf with hT
  obtain ⟨S, hST, hdisj, hScov⟩ := exists_disjoint_subcover (Ki := Ki) T
  have hSmem : ∀ U ∈ S, ∃ y ∈ t, Uf y = U := fun U hU => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hST hU)
    exact ⟨y, htfin.mem_toFinset.mp hy, rfl⟩
  set C : ℕ := htfin.toFinset.sup (fun y => max (cf y) (cf y ^ M)) with hC
  have hCle : ∀ y ∈ t, cf y ≤ C ∧ cf y ^ M ≤ C := fun y hy => by
    have := Finset.le_sup (f := fun y => max (cf y) (cf y ^ M)) (htfin.mem_toFinset.mpr hy)
    exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
  refine ⟨C, S, fun U hU => ?_, hdisj, fun y₀ hy₀ hy₀k => ?_, fun U hU => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hSmem U hU
    exact hUok y (htD hy)
  · obtain ⟨y, hy, hy₀y⟩ := Set.mem_iUnion₂.mp (hcov ⟨hy₀, hy₀k⟩)
    exact hScov (Uf y) (Finset.mem_image.mpr ⟨y, htfin.mem_toFinset.mpr hy, rfl⟩) y₀ hy₀y
  · obtain ⟨y, hy, rfl⟩ := hSmem U hU
    have hm := hUmon y (htD hy)
    have hok := hUok y (htD hy)
    have hAn := imageAn_of_finite Fs hFs _ hok.1 (hUfin y (htD hy))
    refine ⟨hUfin y (htD hy), monicEqs_mono hm (hCle y hy).1, hAn,
      imageKinf_of_imageAn Fs _ hok.1 hAn,
      fibreBd_mono (fibreBd_of_monic Fs _ _ hm) (hCle y hy).2⟩

theorem finitepres_proof {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFs : IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite) :
    ∃ (c₁ : ℕ) (balls : Finset ((Fin N₁ → RatFunc Fq) × ℝ)),
      (∀ U ∈ balls, (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = U.2) ∧
        polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) ⊆
          polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀) ∧
      (balls : Set ((Fin N₁ → RatFunc Fq) × ℝ)).PairwiseDisjoint
        (fun U => polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2)) ∧
      (∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
        (∀ i, y₀ i ∈ kinf Fq Ki) → ∃ U ∈ balls,
          y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2)) ∧
      ∀ U ∈ balls,
        -- (1), on points: monic equations for every fibre coordinate
        (∀ k : Fin M, ∃ h : Polynomial (polydiscRing Ki (fun _ : Fin N₁ => U.2)),
          h.Monic ∧ h.natDegree ≤ c₁ ∧
          ∀ (y : Fin N₁ → Ki) (z : Fin M → Ki),
            y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) →
            (∀ i, ‖z i‖ ≤ 1) → (∀ F ∈ Fs, evalMixed F y z = 0) →
            ∑ e ∈ Finset.range (h.natDegree + 1),
              evalPS ((h.coeff e : polydiscRing Ki (fun _ : Fin N₁ => U.2)) :
                  MvPowerSeries (Fin N₁) Ki) (y - fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) *
                z k ^ e = 0) ∧
        -- (2)
        (∃ Hs : Finset (MvPowerSeries (Fin N₁) Ki),
          (∀ h ∈ Hs, MvPowerSeries.IsRestricted (fun _ => U.2) h) ∧
          IsOverFiniteKinf Fq Ki (coeffSet (Hs : Set (MvPowerSeries (Fin N₁) Ki))) ∧
          {y | y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) ∧
              ∃ z : Fin M → Ki, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0} =
            anSetAt (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) Hs) ∧
        (∃ Hs' : Finset (MvPowerSeries (Fin N₁) Ki),
          (∀ h ∈ Hs', MvPowerSeries.IsRestricted (fun _ => U.2) h) ∧
          coeffSet (Hs' : Set (MvPowerSeries (Fin N₁) Ki)) ⊆ kinf Fq Ki ∧
          {y | (∀ i, y i ∈ kinf Fq Ki) ∧
              y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) ∧
              ∃ z : Fin M → Ki, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0} =
            {y | (∀ i, y i ∈ kinf Fq Ki) ∧ y ∈ anSetAt
              (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) Hs'}) ∧
        -- (3)
        ∀ y : Fin N₁ → Ki,
          y ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (U.1 i)) (fun _ => U.2) →
          {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0}.Finite ∧
          {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0}.ncard ≤ c₁ := by
  obtain ⟨c₁, balls, hok, hdisj, hcov, hU⟩ := finitepres_fin c₀ ρ₀ hρ₀ Fs hFs hfin
  exact ⟨c₁, balls, hok, hdisj, hcov, fun U hU' =>
    ⟨(hU U hU').2.1, (hU U hU').2.2.1, (hU U hU').2.2.2.1, (hU U hU').2.2.2.2⟩⟩

end

end ZilberPinkLowDim.Sec7FinitePres
