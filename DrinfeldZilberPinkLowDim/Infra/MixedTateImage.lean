module

public import DrinfeldZilberPinkLowDim.Infra.MixedTate
public import DrinfeldZilberPinkLowDim.Infra.MixedTateBall
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.RingTheory.Ideal.GoingUp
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
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The image of a finite mixed map is analytic over a spherically complete field of definition

Infrastructure for `imageAn_of_finite` (task ZL-20, `thm:finitepres`, item (2), first half).

Setting: `R = Ki⟨(y - c)/η⟩` (`MixedTate.BaseRing`), `T = R⟨z⟩` (`MixedTate.FibRing`), the restricted
equations `g_F = liftF c F ∈ T` and `I = (g_F) ⊆ T`, with `T / I` finite over `R`. Let `L ⊆ Ki` be a
spherically complete subfield containing `c` and the coefficients of the `F`.

* `exists_retraction` (Ingleton's Hahn-Banach): a contractive `L`-linear retraction `π : Ki → L`.
* `exists_bounded_monomial_gen` (open mapping and successive approximation): `T` is generated
  modulo `I` by finitely many monomials `z^t` over `R`, with bounded coefficients.
* `descend_decomp` (coefficientwise `π`): a decomposition of an element with coefficients in `L`
  can be taken with coefficients in `L`.
* `exists_ringHom_ext` (lying over): homomorphisms to an algebraically closed field extend along
  integral maps.
* `image_eq_anSetAt`: the image `p(X_U)` is the zero set in `U` of finitely many restricted series
  with coefficients in `L`: generators of `J = {r ∈ R_L | r ∈ I}` (`R` is noetherian). A point
  `y ∈ V(J)` lifts: `ker (ev_y) ⊇ J = ker (R_L → T_L / I_L)`, the extension `φ : T_L → Ki` is
  bounded by the bounded monomial generation over `L`, hence `ζ = φ(z)` lies in the unit polydisc and
  `φ` is the evaluation at `(y, ζ)` (density of polynomials), so `F(y, ζ) = 0`.
-/

namespace ZilberPinkLowDim.MixedImage

open DenisAxSchanuel WeakZilberPink MvPowerSeries ZilberPinkLowDim.Rigid ZilberPinkLowDim
open ZilberPinkLowDim.MixedTate

noncomputable section

/-! ## Spherical completeness and Ingleton's Hahn-Banach theorem -/

section Ingleton

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki]

/-- `L ⊆ Ki` is spherically complete: a nonempty family of closed balls of `L` that pairwise meet
(`‖c - c'‖ ≤ max r r'`; balls are given as pairs `(c, r)`) has a common point in `L`. -/
def SphComplete (L : Subfield Ki) : Prop :=
  ∀ B : Set (Ki × ℝ), B.Nonempty → (∀ p ∈ B, p.1 ∈ L) →
    (∀ p ∈ B, ∀ q ∈ B, ‖p.1 - q.1‖ ≤ max p.2 q.2) → ∃ a ∈ L, ∀ p ∈ B, ‖a - p.1‖ ≤ p.2

/-- **Ingleton's Hahn-Banach theorem** (for the line `L ⊆ Ki`): a spherically complete subfield
`L` of `Ki` is the image of a contractive `L`-linear retraction `π : Ki → L`. -/
theorem exists_retraction (L : Subfield Ki) (hL : SphComplete L) :
    ∃ π : Ki →+ Ki, (∀ x, π x ∈ L) ∧ (∀ a ∈ L, π a = a) ∧ (∀ a ∈ L, ∀ x, π (a * x) = a * π x) ∧
      ∀ x, ‖π x‖ ≤ ‖x‖ := by
  classical
  have hsmul : ∀ (c : L) (x : Ki), c • x = (c : Ki) * x := fun c x => rfl
  set S : Set (Ki →ₗ.[L] L) := {g | ∀ x : g.domain, ‖((g x : L) : Ki)‖ ≤ ‖(x : Ki)‖} with hS
  let g0 : Ki →ₗ.[L] L := LinearPMap.mkSpanSingleton (1 : Ki) (1 : L) one_ne_zero
  have hg0 : g0 ∈ S := by
    rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h := LinearPMap.mkSpanSingleton'_apply (1 : Ki) (1 : L)
      (fun c hc => by
        rw [smul_eq_zero] at hc
        rcases hc with hc | hc
        · rw [hc, RingHom.id_apply, zero_smul]
        · exact absurd hc one_ne_zero) c hx
    change ‖((g0 ⟨c • (1 : Ki), hx⟩ : L) : Ki)‖ ≤ ‖c • (1 : Ki)‖
    rw [show g0 ⟨c • (1 : Ki), hx⟩ = c • (1 : L) from h]
    simp [hsmul]
  obtain ⟨g, hg0g, hgmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy => by
    have hdir : DirectedOn (· ≤ ·) c := hc.directedOn
    refine ⟨LinearPMap.sSup c hdir, ?_, fun z hz => LinearPMap.le_sSup hdir hz⟩
    rintro ⟨x, hx⟩
    obtain ⟨l, hl, hxl⟩ := (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hdir).mp hx
    have := LinearPMap.sSup_apply hdir hl ⟨x, hxl⟩
    change ‖((LinearPMap.sSup c hdir ⟨x, _⟩ : L) : Ki)‖ ≤ ‖x‖
    rw [this]
    exact hcS hl ⟨x, hxl⟩) g0 hg0
  have hgS : g ∈ S := hgmax.prop
  have gadd : ∀ u w : g.domain, g (u + w) = g u + g w := g.toFun.map_add
  have gsmul : ∀ (c : L) (u : g.domain), g (c • u) = c • g u := g.toFun.map_smul
  have htop : ∀ x : Ki, x ∈ g.domain := by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    -- the family of balls `B(g v, ‖x - v‖)`
    set B : Set (Ki × ℝ) := Set.range fun v : g.domain => (((g v : L) : Ki), ‖x - (v : Ki)‖)
      with hB
    obtain ⟨a, haL, ha⟩ := hL B ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨v, rfl⟩; exact (g v).2)
      (by
        rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
        simp only
        have h1 : ((g v : L) : Ki) - ((g w : L) : Ki) = ((g (v - w) : L) : Ki) := by
          rw [show g (v - w) = g v - g w from g.toFun.map_sub v w]
          push_cast; rfl
        rw [h1]
        refine (hgS (v - w)).trans ?_
        have h2 : ((v - w : g.domain) : Ki) = (x - (w : Ki)) - (x - (v : Ki)) := by
          simp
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
      change ‖(((g ⟨v, hv⟩ : L) : Ki) + ((c • (⟨a, haL⟩ : L) : L) : Ki))‖ ≤ ‖v + c • x‖
      simp only [hsmul]
      change ‖((g ⟨v, hv⟩ : L) : Ki) + (c : Ki) * a‖ ≤ ‖v + (c : Ki) * x‖
      by_cases hc : (c : Ki) = 0
      · rw [hc, zero_mul, add_zero, zero_mul, add_zero]
        exact hgS ⟨v, hv⟩
      · -- `g v + c a = c (a - g(-v/c))`, `v + c x = c (x - (-v/c))`
        set v' : g.domain := (-(c⁻¹ : L)) • ⟨v, hv⟩ with hv'
        have hgv' : ((g v' : L) : Ki) = -(c : Ki)⁻¹ * ((g ⟨v, hv⟩ : L) : Ki) := by
          rw [hv', gsmul]; simp
        have hv'c : ((v' : g.domain) : Ki) = -(c : Ki)⁻¹ * v := by
          rw [hv']; simp [hsmul]
        have hball := ha _ ⟨v', rfl⟩
        simp only at hball
        rw [hgv', hv'c] at hball
        have e1 : ((g ⟨v, hv⟩ : L) : Ki) + (c : Ki) * a =
            (c : Ki) * (a - -(c : Ki)⁻¹ * ((g ⟨v, hv⟩ : L) : Ki)) := by
          field_simp; ring
        have e2 : v + (c : Ki) * x = (c : Ki) * (x - -(c : Ki)⁻¹ * v) := by
          field_simp; ring
        rw [e1, e2, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left hball (norm_nonneg _)
    have hle : g ≤ g.supSpanSingleton x ⟨a, haL⟩ hx := LinearPMap.left_le_sup _ _ _
    have hge := hgmax.2 hg'S hle
    exact hx (hge.1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
  let π : Ki →+ Ki :=
    { toFun := fun x => ((g ⟨x, htop x⟩ : L) : Ki)
      map_zero' := by
        have := g.toFun.map_zero
        rw [show (⟨0, htop 0⟩ : g.domain) = 0 from rfl]
        change ((g.toFun 0 : L) : Ki) = 0
        rw [this]; rfl
      map_add' := fun x y => by
        rw [show (⟨x + y, htop _⟩ : g.domain) = ⟨x, htop x⟩ + ⟨y, htop y⟩ from rfl, gadd]
        rfl }
  have hlin : ∀ a ∈ L, ∀ x, π (a * x) = a * π x := fun a ha x => by
    change ((g ⟨a * x, htop _⟩ : L) : Ki) = a * ((g ⟨x, htop x⟩ : L) : Ki)
    rw [show (⟨a * x, htop _⟩ : g.domain) = (⟨a, ha⟩ : L) • ⟨x, htop x⟩ from rfl, gsmul]
    rfl
  have h1 : π 1 = 1 := by
    have h := LinearPMap.mkSpanSingleton_apply L L (one_ne_zero : (1 : Ki) ≠ 0) (1 : L)
      (σ := RingHom.id L)
    have := hg0g.2 (x := ⟨1, Submodule.mem_span_singleton_self _⟩) (y := ⟨1, htop 1⟩) rfl
    change ((g ⟨1, htop 1⟩ : L) : Ki) = 1
    rw [← this]
    rw [h]; rfl
  refine ⟨π, fun x => (g _).2, fun a ha => ?_, hlin, fun x => hgS ⟨x, htop x⟩⟩
  rw [← mul_one a, hlin a ha, h1]

end Ingleton

/-! ## Coefficientwise projections -/

section Proj

variable {σ R : Type*} [NormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ} [∀ i, Fact (0 < c i)]

/-- Apply a contractive additive map `p` to every coefficient of a restricted series. -/
def coeffProj (p : R →+ R) (hp : ∀ a, ‖p a‖ ≤ ‖a‖) :
    IsRestricted.subring (R := R) c →+ IsRestricted.subring (R := R) c where
  toFun f := ⟨fun t => p (coeff t (f : MvPowerSeries σ R)), by
    have hf : IsRestricted c (f : MvPowerSeries σ R) := f.2
    refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (prod_pow_pos t).le)
      (fun t => mul_le_mul_of_nonneg_right ?_ (prod_pow_pos t).le) hf
    exact hp _⟩
  map_zero' := by
    apply Subtype.ext
    ext t
    change p (coeff t (0 : MvPowerSeries σ R)) = coeff t (0 : MvPowerSeries σ R)
    simp
  map_add' f g := by
    apply Subtype.ext
    ext t
    change p (coeff t ((f + g : IsRestricted.subring (R := R) c) : MvPowerSeries σ R)) =
      p (coeff t (f : MvPowerSeries σ R)) + p (coeff t (g : MvPowerSeries σ R))
    rw [Subring.coe_add, map_add, map_add]

theorem coeff_coeffProj (p : R →+ R) (hp : ∀ a, ‖p a‖ ≤ ‖a‖)
    (f : IsRestricted.subring (R := R) c) (t : σ →₀ ℕ) :
    coeff t ((coeffProj p hp f : IsRestricted.subring (R := R) c) : MvPowerSeries σ R) =
      p (coeff t (f : MvPowerSeries σ R)) := rfl

theorem norm_coeffProj_le (p : R →+ R) (hp : ∀ a, ‖p a‖ ≤ ‖a‖)
    (f : IsRestricted.subring (R := R) c) : ‖coeffProj p hp f‖ ≤ ‖f‖ := by
  refine norm_le_iff.mpr fun t => ?_
  rw [coeff_coeffProj]
  exact (mul_le_mul_of_nonneg_right (hp _) (prod_pow_pos t).le).trans
    (norm_coeff_mul_prod_le f t)

theorem coeffProj_eq_self (p : R →+ R) (hp : ∀ a, ‖p a‖ ≤ ‖a‖)
    (f : IsRestricted.subring (R := R) c) (hf : ∀ t, p (coeff t (f : MvPowerSeries σ R)) =
      coeff t (f : MvPowerSeries σ R)) : coeffProj p hp f = f := by
  apply Subtype.ext
  ext t
  exact hf t

theorem coeffProj_mul (p : R →+ R) (hp : ∀ a, ‖p a‖ ≤ ‖a‖)
    (a f : IsRestricted.subring (R := R) c)
    (ha : ∀ t y, p (coeff t (a : MvPowerSeries σ R) * y) = coeff t (a : MvPowerSeries σ R) * p y) :
    coeffProj p hp (a * f) = a * coeffProj p hp f := by
  classical
  apply Subtype.ext
  ext t
  change p (coeff t ((a : MvPowerSeries σ R) * (f : MvPowerSeries σ R))) =
    coeff t ((a : MvPowerSeries σ R) *
      ((coeffProj p hp f : IsRestricted.subring (R := R) c) : MvPowerSeries σ R))
  rw [coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ha, coeff_coeffProj]

end Proj

/-! ## Coefficients in a subfield -/

section Coeff

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki]
variable {N₁ M : ℕ} {η : ℝ} [Fact (0 < η)]

/-- An element of `R` with coefficients in `L`. -/
def CoeffInB (L : Subfield Ki) (r : BaseRing Ki N₁ η) : Prop :=
  ∀ e, coeff e (r : MvPowerSeries (Fin N₁) Ki) ∈ L

/-- An element of `T` with coefficients in `L`. -/
def CoeffInT (L : Subfield Ki) (x : FibRing Ki N₁ M η) : Prop :=
  ∀ t, CoeffInB L (coeff t (x : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)))

/-- The monomial `z^t ∈ T`. -/
def zmono (t : Fin M →₀ ℕ) : FibRing Ki N₁ M η :=
  ⟨monomial t 1, isRestricted_monomial _ t 1⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **Descent of a decomposition** (coefficientwise retraction). If `x ∈ T` has coefficients in
`L` and `x = ∑ r_j m_j + ∑ H_i g_i` with `m_j, g_i` with coefficients in `L`, the same holds with
`r_j, H_i` with coefficients in `L` and no larger norms. -/
theorem descend_decomp (L : Subfield Ki) (π : Ki →+ Ki) (hπL : ∀ x, π x ∈ L)
    (hπid : ∀ a ∈ L, π a = a) (hπlin : ∀ a ∈ L, ∀ x, π (a * x) = a * π x)
    (hπn : ∀ x, ‖π x‖ ≤ ‖x‖) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : ι → FibRing Ki N₁ M η) (gs : κ → FibRing Ki N₁ M η) (hm : ∀ j, CoeffInT L (m j))
    (hg : ∀ i, CoeffInT L (gs i)) (x : FibRing Ki N₁ M η) (hx : CoeffInT L x)
    (r : ι → BaseRing Ki N₁ η) (H : κ → FibRing Ki N₁ M η)
    (hdec : x = ∑ j, algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (r j) * m j +
      ∑ i, H i * gs i) :
    ∃ (r' : ι → BaseRing Ki N₁ η) (H' : κ → FibRing Ki N₁ M η), (∀ j, CoeffInB L (r' j)) ∧
      (∀ i, CoeffInT L (H' i)) ∧ (∀ j, ‖r' j‖ ≤ ‖r j‖) ∧ (∀ i, ‖H' i‖ ≤ ‖H i‖) ∧
      x = ∑ j, algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (r' j) * m j +
        ∑ i, H' i * gs i := by
  classical
  set pB : BaseRing Ki N₁ η →+ BaseRing Ki N₁ η := coeffProj π hπn with hpB
  have hpBn : ∀ a, ‖pB a‖ ≤ ‖a‖ := norm_coeffProj_le π hπn
  set pT : FibRing Ki N₁ M η →+ FibRing Ki N₁ M η := coeffProj pB hpBn with hpT
  have hpBL : ∀ a, CoeffInB L (pB a) := fun a e => by
    rw [hpB, coeff_coeffProj]; exact hπL _
  have hpTL : ∀ x, CoeffInT L (pT x) := fun x t => by
    rw [hpT, coeff_coeffProj]; exact hpBL _
  have hpBmul : ∀ a y, CoeffInB L a → pB (a * y) = a * pB y := fun a y ha => by
    rw [hpB]; exact coeffProj_mul π hπn a y (fun t z => hπlin _ (ha t) z)
  have hpTmul : ∀ a y, CoeffInT L a → pT (a * y) = a * pT y := fun a y ha => by
    rw [hpT]; exact coeffProj_mul pB hpBn a y (fun t z => hpBmul _ z (ha t))
  have hpBid : ∀ a, CoeffInB L a → pB a = a := fun a ha => by
    rw [hpB]; exact coeffProj_eq_self π hπn a (fun e => hπid _ (ha e))
  have hpTid : ∀ x, CoeffInT L x → pT x = x := fun x hx => by
    rw [hpT]; exact coeffProj_eq_self pB hpBn x (fun t => hpBid _ (hx t))
  have hpTA : ∀ r, pT (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r) =
      algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (pB r) := by
    intro r
    apply Subtype.ext
    ext t
    rw [hpT, coeff_coeffProj, coe_algebraMap_isRestrictedSubring,
      coe_algebraMap_isRestrictedSubring, coeff_C, coeff_C]
    split_ifs <;> simp
  refine ⟨fun j => pB (r j), fun i => pT (H i), fun j => hpBL _, fun i => hpTL _,
    fun j => hpBn _, fun i => norm_coeffProj_le _ _ _, ?_⟩
  have h := congrArg pT hdec
  rw [hpTid x hx] at h
  rw [h, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, hpTmul _ _ (hm j), hpTA, mul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, hpTmul _ _ (hg i), mul_comm]

/-- The subring `R_L ⊆ R` of series with coefficients in `L`. -/
def subringB (L : Subfield Ki) : Subring (BaseRing Ki N₁ η) where
  carrier := {r | CoeffInB L r}
  mul_mem' {a b} ha hb e := by
    classical
    change coeff e ((a : MvPowerSeries (Fin N₁) Ki) * (b : MvPowerSeries (Fin N₁) Ki)) ∈ L
    rw [coeff_mul]
    exact L.sum_mem fun q _ => L.mul_mem (ha _) (hb _)
  one_mem' e := by
    classical
    change coeff e (1 : MvPowerSeries (Fin N₁) Ki) ∈ L
    rw [coeff_one]
    split_ifs
    · exact L.one_mem
    · exact L.zero_mem
  add_mem' {a b} ha hb e := by
    change coeff e ((a : MvPowerSeries (Fin N₁) Ki) + (b : MvPowerSeries (Fin N₁) Ki)) ∈ L
    rw [map_add]
    exact L.add_mem (ha e) (hb e)
  zero_mem' e := by
    change coeff e (0 : MvPowerSeries (Fin N₁) Ki) ∈ L
    rw [map_zero]
    exact L.zero_mem
  neg_mem' {a} ha e := by
    change coeff e (-(a : MvPowerSeries (Fin N₁) Ki)) ∈ L
    rw [map_neg]
    exact L.neg_mem (ha e)

/-- The subring `T_L ⊆ T` of series with coefficients in `L`. -/
def subringT (L : Subfield Ki) : Subring (FibRing Ki N₁ M η) where
  carrier := {x | CoeffInT L x}
  mul_mem' {a b} ha hb t := by
    classical
    change (coeff t ((a : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) *
      (b : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)))) ∈ subringB (N₁ := N₁) (η := η) L
    rw [coeff_mul]
    exact Subring.sum_mem _ fun q _ => Subring.mul_mem _ (ha _) (hb _)
  one_mem' t := by
    classical
    change coeff t (1 : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) ∈ subringB (N₁ := N₁) (η := η) L
    rw [coeff_one]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  add_mem' {a b} ha hb t := by
    change coeff t ((a : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) +
      (b : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))) ∈ subringB (N₁ := N₁) (η := η) L
    rw [map_add]
    exact Subring.add_mem _ (ha t) (hb t)
  zero_mem' t := by
    change coeff t (0 : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) ∈ subringB (N₁ := N₁) (η := η) L
    rw [map_zero]
    exact Subring.zero_mem _
  neg_mem' {a} ha t := by
    change coeff t (-(a : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))) ∈
      subringB (N₁ := N₁) (η := η) L
    rw [map_neg]
    exact Subring.neg_mem _ (ha t)

theorem coeffInT_algebraMap (L : Subfield Ki) (r : BaseRing Ki N₁ η) (hr : CoeffInB L r) :
    CoeffInT (M := M) L (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r) := by
  classical
  intro t
  rw [coe_algebraMap_isRestrictedSubring, coeff_C]
  split_ifs
  · exact hr
  · exact (subringB (N₁ := N₁) (η := η) L).zero_mem

theorem coeffInB_algebraMap (L : Subfield Ki) (a : Ki) (ha : a ∈ L) :
    CoeffInB (N₁ := N₁) (η := η) L (algebraMap Ki (BaseRing Ki N₁ η) a) := by
  classical
  intro e
  rw [coe_algebraMap_isRestrictedSubring, coeff_C]
  split_ifs
  · exact ha
  · exact L.zero_mem

theorem coeffInT_zmono (L : Subfield Ki) (t : Fin M →₀ ℕ) :
    CoeffInT L (zmono (N₁ := N₁) (η := η) t) := by
  classical
  intro s
  change coeff s (monomial t (1 : BaseRing Ki N₁ η)) ∈ subringB (N₁ := N₁) (η := η) L
  rw [coeff_monomial]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem coeffInT_liftCoeff (L : Subfield Ki) (g : polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))
    (hg : ∀ e, coeff e (g : MvPowerSeries (Fin M) Ki) ∈ L) :
    CoeffInT L (liftCoeff N₁ η g) := by
  intro t
  rw [liftCoeff, TauCeti.MvPowerSeries.coe_restrictedMap, MvPowerSeries.coeff_map]
  exact coeffInB_algebraMap L _ (hg t)

theorem coeffInT_liftF (L : Subfield Ki) (c : Fin N₁ → Ki) (hc : ∀ i, c i ∈ L)
    (F : MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))))
    (hF : ∀ α e, coeff e (F.coeff α : MvPowerSeries (Fin M) Ki) ∈ L) :
    CoeffInT L (liftF M η c F) := by
  change liftF M η c F ∈ subringT (N₁ := N₁) (η := η) L
  rw [liftF, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ (coeffInT_liftCoeff L _ (hF α)) ?_
  refine Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _
  refine coeffInT_algebraMap L _ ?_
  refine (subringB (N₁ := N₁) (η := η) L).add_mem (coeffInB_algebraMap L _ (hc i)) ?_
  intro e
  classical
  change coeff e (X i : MvPowerSeries (Fin N₁) Ki) ∈ L
  rw [coeff_X]
  split_ifs
  · exact L.one_mem
  · exact L.zero_mem

theorem monomial_eq_algebraMap_mul_zmono (t : Fin M →₀ ℕ) (a : BaseRing Ki N₁ η) :
    (⟨monomial t a, isRestricted_monomial _ t a⟩ : FibRing Ki N₁ M η) =
      algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) a * zmono t := by
  classical
  apply Subtype.ext
  rw [Subring.coe_mul, coe_algebraMap_isRestrictedSubring]
  change monomial t a = C a * monomial t (1 : BaseRing Ki N₁ η)
  ext s
  rw [coeff_C_mul, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem zmono_eq_prod (t : Fin M →₀ ℕ) :
    zmono (N₁ := N₁) (η := η) t =
      ∏ k ∈ t.support, (zvar (Ki := Ki) (N₁ := N₁) (η := η) k : FibRing Ki N₁ M η) ^ t k := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_finsetProd]
  simp only [SubmonoidClass.coe_pow]
  change monomial t (1 : BaseRing Ki N₁ η) = _
  rw [monomial_one_eq, Finsupp.prod]
  rfl

end Coeff

/-! ## Lying over -/

/-- **Extension along an integral map.** If `f : R → S` is integral and `ψ : R → K` (`K`
algebraically closed) kills `ker f`, then `ψ` extends to `φ : S → K` with `φ ∘ f = ψ`. -/
theorem exists_ringHom_ext {R S K : Type*} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K]
    (f : R →+* S) (hf : f.IsIntegral) (ψ : R →+* K) (hker : RingHom.ker f ≤ RingHom.ker ψ) :
    ∃ φ : S →+* K, φ.comp f = ψ := by
  classical
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral R S := ⟨hf⟩
  set P := RingHom.ker ψ with hP
  haveI : P.IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal S)
    (by
      intro x hx
      apply hker
      rw [RingHom.mem_ker]
      simp only [Ideal.under, Ideal.mem_comap, Submodule.mem_bot] at hx
      exact hx)
  have hQP' : Q.comap f = P := hQP
  set R' := R ⧸ P
  set S' := S ⧸ Q
  have hle : P ≤ Q.comap f := hQP'.ge
  let f' : R' →+* S' := Ideal.quotientMap Q f hle
  let ψ' : R' →+* K := RingHom.kerLift ψ
  have hf'inj : Function.Injective f' := by
    refine Ideal.quotientMap_injective' ?_
    exact hQP'.le
  have hψ'inj : Function.Injective ψ' := RingHom.kerLift_injective ψ
  letI : Algebra R' S' := f'.toAlgebra
  letI : Algebra R' K := ψ'.toAlgebra
  haveI : IsDomain R' := Ideal.Quotient.isDomain P
  haveI : IsDomain S' := Ideal.Quotient.isDomain Q
  haveI : Module.IsTorsionFree R' S' :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf'inj
  haveI : Module.IsTorsionFree R' K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hψ'inj
  haveI : Algebra.IsIntegral R' S' := by
    constructor
    intro s
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨p, hp, hev⟩ := hf s
    refine ⟨p.map (Ideal.Quotient.mk P), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap R' S').comp (Ideal.Quotient.mk P) = (Ideal.Quotient.mk Q).comp f := by
      ext r; rfl
    rw [this, ← Polynomial.hom_eval₂, hev, map_zero]
  haveI : Algebra.IsAlgebraic R' S' := Algebra.IsIntegral.isAlgebraic
  let g : S' →ₐ[R'] K := IsAlgClosed.lift
  refine ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext r
  change g (Ideal.Quotient.mk Q (f r)) = ψ r
  have h1 : Ideal.Quotient.mk Q (f r) = algebraMap R' S' (Ideal.Quotient.mk P r) := rfl
  rw [h1, g.commutes]
  rfl

/-! ## Bounded monomial generation -/

section Gen

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]
variable {N₁ M : ℕ} {η : ℝ} [Fact (0 < η)]

/-- `MixedTate.exists_eq_of_approx` with the bound `C ‖g‖` on the coefficients. -/
theorem exists_eq_of_approx_bdd {R T : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [CompleteSpace R] [NormedCommRing T] [IsUltrametricDist T] [CompleteSpace T] [Algebra R T]
    (hA : ∀ r, ‖algebraMap R T r‖ ≤ ‖r‖) {ι κ : Type*} [Fintype ι] [Fintype κ] (m : ι → T)
    (gs : κ → T) (lam C : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam < 1)
    (happ : ∀ g : T, ∃ (r : ι → R) (H : κ → T), (∀ j, ‖r j‖ ≤ C * ‖g‖) ∧
      (∀ i, ‖H i‖ ≤ C * ‖g‖) ∧
      ‖g - (∑ j, algebraMap R T (r j) * m j + ∑ i, H i * gs i)‖ ≤ lam * ‖g‖)
    (hC : 0 ≤ C) (g : T) : ∃ (r : ι → R) (H : κ → T), (∀ j, ‖r j‖ ≤ C * ‖g‖) ∧
      (∀ i, ‖H i‖ ≤ C * ‖g‖) ∧ g = ∑ j, algebraMap R T (r j) * m j + ∑ i, H i * gs i := by
  choose rr HH hr hH hE using happ
  set P : T → T := fun x => ∑ j, algebraMap R T (rr x j) * m j + ∑ i, HH x i * gs i with hP
  set e : ℕ → T := fun k => (fun x => x - P x)^[k] g with he
  have he_succ : ∀ k, e (k + 1) = e k - P (e k) := fun k => by
    simp only [he, Function.iterate_succ_apply']
  have hnorm : ∀ k, ‖e k‖ ≤ lam ^ k * ‖g‖ := by
    intro k
    induction k with
    | zero => simp [he]
    | succ k ih =>
      rw [he_succ, pow_succ]
      calc ‖e k - P (e k)‖ ≤ lam * ‖e k‖ := hE _
        _ ≤ lam * (lam ^ k * ‖g‖) := mul_le_mul_of_nonneg_left ih hlam0
        _ = lam ^ k * lam * ‖g‖ := by ring
  have hgeom : Filter.Tendsto (fun k : ℕ => |C| * (lam ^ k * ‖g‖)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam).mul_const ‖g‖
    simpa using this.const_mul |C|
  have hbd : ∀ k, C * ‖e k‖ ≤ |C| * (lam ^ k * ‖g‖) := fun k =>
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hnorm k) (abs_nonneg C))
  have hsr : ∀ j, Summable fun k => rr (e k) j := fun j => by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    exact squeeze_zero_norm (fun k => (hr _ j).trans (hbd k)) hgeom
  have hsH : ∀ i, Summable fun k => HH (e k) i := fun i => by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    exact squeeze_zero_norm (fun k => (hH _ i).trans (hbd k)) hgeom
  have hek : ∀ k, C * ‖e k‖ ≤ C * ‖g‖ := fun k => mul_le_mul_of_nonneg_left
    ((hnorm k).trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hlam0 hlam.le))) hC
  refine ⟨fun j => ∑' k, rr (e k) j, fun i => ∑' k, HH (e k) i,
    fun j => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
      fun k => (hr _ j).trans (hek k),
    fun i => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
      fun k => (hH _ i).trans (hek k), ?_⟩
  have hAc : Continuous (algebraMap R T) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap R T) 1 fun r => by simpa using hA r
  have hsum : HasSum (fun k => P (e k))
      (∑ j, algebraMap R T (∑' k, rr (e k) j) * m j + ∑ i, (∑' k, HH (e k) i) * gs i) := by
    refine HasSum.add (hasSum_sum fun j _ => ?_) (hasSum_sum fun i _ => ?_)
    · exact (((hsr j).hasSum.map (algebraMap R T) hAc)).mul_right (m j)
    · exact (hsH i).hasSum.mul_right (gs i)
  have hpart : ∀ N, ∑ k ∈ Finset.range N, P (e k) = g - e N := by
    intro N
    have : ∀ k, P (e k) = e k - e (k + 1) := fun k => by rw [he_succ]; abel
    simp only [this]
    rw [Finset.sum_range_sub']
    simp [he]
  have hlim : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, P (e k)) Filter.atTop (nhds g) := by
    simp only [hpart]
    have h0 : Filter.Tendsto e Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => hnorm k) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam).mul_const ‖g‖
    simpa using (tendsto_const_nhds (x := g)).sub h0
  exact tendsto_nhds_unique hlim hsum.tendsto_sum_nat

/-- **Truncation.** Every element of `T` is approximated by its finite monomial truncations. -/
theorem exists_trunc (x : FibRing Ki N₁ M η) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset (Fin M →₀ ℕ), ‖x - ∑ t ∈ S, (⟨monomial t
      (coeff t (x : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))), isRestricted_monomial _ t _⟩ :
        FibRing Ki N₁ M η)‖ ≤ δ := by
  classical
  have h := hasSum_monomial_restricted x
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp h δ hδ).exists
  refine ⟨S, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact hS.le

/-- **Uniform truncation** of finitely many elements of `T`. -/
theorem exists_trunc_family {ι : Type*} [Finite ι] (m : ι → FibRing Ki N₁ M η) (δ : ℝ)
    (hδ : 0 < δ) : ∃ S : Finset (Fin M →₀ ℕ), ∀ j, ‖m j - ∑ t ∈ S, (⟨monomial t
      (coeff t (m j : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))), isRestricted_monomial _ t _⟩ :
        FibRing Ki N₁ M η)‖ ≤ δ := by
  classical
  have h := fun j => Metric.tendsto_nhds.mp (hasSum_monomial_restricted (m j)) δ hδ
  obtain ⟨S, hS⟩ := (Filter.eventually_all.mpr h).exists
  exact ⟨S, fun j => by rw [← dist_eq_norm, dist_comm]; exact (hS j).le⟩

set_option synthInstance.maxHeartbeats 400000 in
/-- **Bounded generation by monomials.** If `T / (g_i)` is a finite `R`-module, it is generated by
finitely many monomials `z^t`, with decompositions of norm `O(‖x‖)`. -/
theorem exists_bounded_monomial_gen (hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1) {κ : Type*} [Fintype κ]
    (gs : κ → FibRing Ki N₁ M η)
    (hfin : Module.Finite (BaseRing Ki N₁ η) (FibRing Ki N₁ M η ⧸ Ideal.span (Set.range gs))) :
    ∃ (S : Finset (Fin M →₀ ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ x : FibRing Ki N₁ M η,
      ∃ (r : S → BaseRing Ki N₁ η) (H : κ → FibRing Ki N₁ M η), (∀ t, ‖r t‖ ≤ C * ‖x‖) ∧
        (∀ i, ‖H i‖ ≤ C * ‖x‖) ∧
        x = ∑ t, algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (r t) * zmono t.1 +
          ∑ i, H i * gs i := by
  classical
  letI : NontriviallyNormedField Ki := NontriviallyNormedField.ofNormNeOne hnt
  set A := algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) with hA
  set I := Ideal.span (Set.range gs) with hI
  obtain ⟨p, f, hf⟩ := Module.Finite.exists_fin (R := BaseRing Ki N₁ η)
    (M := FibRing Ki N₁ M η ⧸ I)
  choose m hm using fun j => Ideal.Quotient.mk_surjective (f j)
  have hAn : ∀ r, ‖A r‖ = ‖r‖ := fun r => norm_algebraMap_isRestrictedSubring r
  let Acl : BaseRing Ki N₁ η →L[Ki] FibRing Ki N₁ M η :=
    (IsScalarTower.toAlgHom Ki (BaseRing Ki N₁ η) (FibRing Ki N₁ M η)).toLinearMap.mkContinuous 1
      (fun r => by
        rw [one_mul, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom']
        exact (hAn r).le)
  have hAcl : ∀ r, Acl r = A r := fun r => rfl
  let Ψ₁ : (Fin p → BaseRing Ki N₁ η) →L[Ki] FibRing Ki N₁ M η :=
    ∑ j, ((ContinuousLinearMap.mul Ki (FibRing Ki N₁ M η)).flip (m j)).comp
      (Acl.comp (ContinuousLinearMap.proj j))
  let Ψ₂ : (κ → FibRing Ki N₁ M η) →L[Ki] FibRing Ki N₁ M η :=
    ∑ i, ((ContinuousLinearMap.mul Ki (FibRing Ki N₁ M η)).flip (gs i)).comp
      (ContinuousLinearMap.proj i)
  let Ψ : ((Fin p → BaseRing Ki N₁ η) × (κ → FibRing Ki N₁ M η)) →L[Ki] FibRing Ki N₁ M η :=
    Ψ₁.comp (ContinuousLinearMap.fst Ki _ _) + Ψ₂.comp (ContinuousLinearMap.snd Ki _ _)
  have hΨ : ∀ x, Ψ x = ∑ j, A (x.1 j) * m j + ∑ i, x.2 i * gs i := fun x => by
    simp [Ψ, Ψ₁, Ψ₂, hAcl, mul_comm]
  have hsurj : Function.Surjective Ψ := by
    intro g
    have hg : Ideal.Quotient.mk I g ∈ Submodule.span (BaseRing Ki N₁ η) (Set.range f) := by
      rw [hf]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hg
    have hmem : g - ∑ j, A (c j) * m j ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
      simp only [map_mul, hm, hA, Ideal.Quotient.mk_algebraMap]
      simp only [← Algebra.smul_def]
      rw [hc, sub_self]
    obtain ⟨G, hG⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hmem
    exact ⟨(c, G), by rw [hΨ]; simp only; rw [hG]; abel⟩
  haveI : CompleteSpace (BaseRing Ki N₁ η) := inferInstance
  haveI : CompleteSpace (FibRing Ki N₁ M η) := inferInstance
  haveI : CompleteSpace ((Fin p → BaseRing Ki N₁ η) × (κ → FibRing Ki N₁ M η)) := inferInstance
  obtain ⟨C', hC', hpre⟩ := Ψ.exists_preimage_norm_le hsurj
  have hdec1 : ∀ g : FibRing Ki N₁ M η, ∃ (r : Fin p → BaseRing Ki N₁ η)
      (H : κ → FibRing Ki N₁ M η), (∀ j, ‖r j‖ ≤ C' * ‖g‖) ∧ (∀ i, ‖H i‖ ≤ C' * ‖g‖) ∧
      g = ∑ j, A (r j) * m j + ∑ i, H i * gs i := by
    intro g
    obtain ⟨x, hx, hxn⟩ := hpre g
    refine ⟨x.1, x.2, fun j => ?_, fun i => ?_, by rw [← hx, hΨ]⟩
    · exact ((norm_le_pi_norm x.1 j).trans (norm_fst_le x)).trans hxn
    · exact ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans hxn
  -- truncation of the generators
  set δ : ℝ := 1 / (2 * (C' + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hCδ : C' * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨S, hS⟩ := exists_trunc_family m δ hδ0
  set a : Fin p → (Fin M →₀ ℕ) → BaseRing Ki N₁ η :=
    fun j t => coeff t (m j : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) with ha
  have hale : ∀ j t, ‖a j t‖ ≤ ‖m j‖ := fun j t => norm_coeff_le_norm (m j) t
  set P : Fin p → FibRing Ki N₁ M η := fun j => ∑ t : S, A (a j t.1) * zmono t.1 with hP
  have hPS : ∀ j, ‖m j - P j‖ ≤ δ := fun j => by
    have : P j = ∑ t ∈ S, (⟨monomial t (a j t), isRestricted_monomial _ t _⟩ :
        FibRing Ki N₁ M η) := by
      rw [hP]
      simp only
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun t _ => (monomial_eq_algebraMap_mul_zmono t.1 _).symm
    rw [this]
    exact hS j
  set Mx := ∑ j, ‖m j‖ with hMx
  have hMx0 : 0 ≤ Mx := Finset.sum_nonneg fun j _ => norm_nonneg _
  set Cf := C' * (Mx + 1) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  have happ : ∀ g : FibRing Ki N₁ M η, ∃ (r : S → BaseRing Ki N₁ η) (H : κ → FibRing Ki N₁ M η),
      (∀ t, ‖r t‖ ≤ Cf * ‖g‖) ∧ (∀ i, ‖H i‖ ≤ Cf * ‖g‖) ∧
      ‖g - (∑ t, A (r t) * zmono t.1 + ∑ i, H i * gs i)‖ ≤ 1 / 2 * ‖g‖ := by
    intro g
    obtain ⟨r0, H0, hr0, hH0, hg⟩ := hdec1 g
    refine ⟨fun t => ∑ j, r0 j * a j t.1, H0, fun t => ?_, fun i => ?_, ?_⟩
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖r0 j * a j t.1‖ ≤ ∑ j, C' * ‖g‖ * ‖m j‖ := Finset.sum_le_sum fun j _ =>
            (norm_mul_le _ _).trans (mul_le_mul (hr0 j) (hale j t.1) (norm_nonneg _)
              (by positivity))
        _ = C' * ‖g‖ * Mx := by rw [hMx, Finset.mul_sum]
        _ ≤ Cf * ‖g‖ := by
          rw [hCf]
          have : 0 ≤ C' * ‖g‖ := by positivity
          nlinarith
    · refine (hH0 i).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [hCf]
      nlinarith
    · have hid : ∑ t : S, A (∑ j, r0 j * a j t.1) * zmono t.1 = ∑ j, A (r0 j) * P j := by
        simp only [hP, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have hdiff : g - (∑ t : S, A (∑ j, r0 j * a j t.1) * zmono t.1 + ∑ i, H0 i * gs i) =
          ∑ j, A (r0 j) * (m j - P j) := by
        rw [hid]
        conv_lhs => rw [hg]
        simp only [mul_sub, Finset.sum_sub_distrib]
        abel
      rw [hdiff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
      refine (norm_mul_le _ _).trans ?_
      rw [hAn]
      calc ‖r0 j‖ * ‖m j - P j‖ ≤ (C' * ‖g‖) * δ :=
            mul_le_mul (hr0 j) (hPS j) (norm_nonneg _) (by positivity)
        _ = (C' * δ) * ‖g‖ := by ring
        _ ≤ 1 / 2 * ‖g‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg _)
  refine ⟨S, Cf, hCf0, fun x => ?_⟩
  exact exists_eq_of_approx_bdd (fun r => (hAn r).le) (fun t : S => zmono t.1) gs (1 / 2) Cf
    (by norm_num) (by norm_num) happ hCf0 x

end Gen

/-! ## The image -/

section Image

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki] [IsAlgClosed Ki]
variable {N₁ M : ℕ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **The image of a finite mixed map is analytic over `L`.** -/
theorem image_eq_anSetAt (hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1) (L : Subfield Ki) (hL : SphComplete L)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hFsL : ∀ F ∈ Fs, ∀ α e, coeff e (F.coeff α : MvPowerSeries (Fin M) Ki) ∈ L)
    (c : Fin N₁ → Ki) (hc : ∀ i, c i ∈ L) (η : ℝ) (hη : 0 < η)
    (hfin : letI : Fact (0 < η) := ⟨hη⟩
      Module.Finite (BaseRing Ki N₁ η) (FibRing Ki N₁ M η ⧸
        Ideal.span ((liftF M η c : _ → FibRing Ki N₁ M η) '' (Fs : Set _)))) :
    ∃ Hs : Finset (MvPowerSeries (Fin N₁) Ki),
      (∀ h ∈ Hs, MvPowerSeries.IsRestricted (fun _ => η) h) ∧
      coeffSet (Hs : Set (MvPowerSeries (Fin N₁) Ki)) ⊆ L ∧
      {y | y ∈ polydisc c (fun _ => η) ∧
        ∃ z : Fin M → Ki, (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z = 0} =
      anSetAt c (fun _ => η) Hs := by
  classical
  letI : Fact (0 < η) := ⟨hη⟩
  haveI : IsNoetherianRing (BaseRing Ki N₁ η) :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := Ki) (c := fun _ => η)
  set A := algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) with hA
  let κ := ↥(Fs : Set (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
  let gs : κ → FibRing Ki N₁ M η := fun F => liftF M η c F.1
  have hspan : Ideal.span ((liftF M η c : _ → FibRing Ki N₁ M η) '' (Fs : Set _)) =
      Ideal.span (Set.range gs) := by rw [Set.image_eq_range]
  rw [hspan] at hfin
  set I := Ideal.span (Set.range gs) with hI
  have hgsI : ∀ i, gs i ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨π, hπL, hπid, hπlin, hπn⟩ := exists_retraction L hL
  have hgsL : ∀ i, CoeffInT L (gs i) := fun i => coeffInT_liftF L c hc _ (hFsL _ i.2)
  obtain ⟨S, C, hC, hgen⟩ := exists_bounded_monomial_gen hnt gs hfin
  have hgenL : ∀ x : FibRing Ki N₁ M η, CoeffInT L x → ∃ (r : S → BaseRing Ki N₁ η)
      (H : κ → FibRing Ki N₁ M η), (∀ t, CoeffInB L (r t)) ∧ (∀ i, CoeffInT L (H i)) ∧
      (∀ t, ‖r t‖ ≤ C * ‖x‖) ∧ x = ∑ t, A (r t) * zmono t.1 + ∑ i, H i * gs i := by
    intro x hx
    obtain ⟨r, H, hr, hH, hdec⟩ := hgen x
    obtain ⟨r', H', hr'L, hH'L, hr', hH', hdec'⟩ := descend_decomp L π hπL hπid hπlin hπn
      (fun t : S => zmono t.1) gs (fun t => coeffInT_zmono L _) hgsL x hx r H hdec
    exact ⟨r', H', hr'L, hH'L, fun t => (hr' t).trans (hr t), hdec'⟩
  -- the ideal `J = {r ∈ R_L | r ∈ I}` and finitely many generators
  set J : Set (BaseRing Ki N₁ η) := {r | CoeffInB L r ∧ A r ∈ I} with hJ
  obtain ⟨J₀, hJ₀J, hJ₀span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset J).mp
    (IsNoetherian.noetherian (Ideal.span J))
  have hJ₀span' : Ideal.span J = Ideal.span (J₀ : Set (BaseRing Ki N₁ η)) := hJ₀span
  refine ⟨J₀.image (fun r : BaseRing Ki N₁ η => (r : MvPowerSeries (Fin N₁) Ki)), ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hh
    exact r.2
  · rintro a ⟨h, hh, e, rfl⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
    exact (hJ₀J hr).1 e
  ext y
  constructor
  · rintro ⟨hy, z, hz, hF⟩
    refine ⟨hy, fun g hg => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    have hy' : ∀ i, ‖(y - c) i‖ ≤ η := fun i => hy i
    set ev := evT (M := M) (y - c) hy' z hz with hev
    have hker : I ≤ RingHom.ker ev := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hev, evT_liftF]
      exact hF _ i.2
    have h0 := hker (hJ₀J hr).2
    rw [RingHom.mem_ker, hev, evT_algebraMap, evB_eq_evalPS] at h0
    exact h0
  · rintro ⟨hy, hg⟩
    refine ⟨hy, ?_⟩
    have hy' : ∀ i, ‖(y - c) i‖ ≤ η := fun i => hy i
    set evy := evB (y - c) hy' with hevy
    have hJker : ∀ r ∈ J, evy r = 0 := by
      intro r hr
      have hmem : r ∈ Ideal.span (J₀ : Set (BaseRing Ki N₁ η)) := by
        rw [← hJ₀span']; exact Ideal.subset_span hr
      have hle : Ideal.span (J₀ : Set (BaseRing Ki N₁ η)) ≤ RingHom.ker evy := by
        rw [Ideal.span_le]
        intro r' hr'
        rw [SetLike.mem_coe, RingHom.mem_ker, hevy, evB_eq_evalPS]
        exact hg _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hr'))
      exact hle hmem
    -- the subrings over `L`
    set RL := subringB (N₁ := N₁) (η := η) L with hRL
    set TL := subringT (N₁ := N₁) (M := M) (η := η) L with hTL
    let fL : RL →+* TL := (A.comp RL.subtype).codRestrict TL fun r =>
      coeffInT_algebraMap L r.1 r.2
    have hfL : ∀ r : RL, ((fL r : TL) : FibRing Ki N₁ M η) = A r := fun r => rfl
    set IL : Ideal TL := I.comap TL.subtype with hIL
    let q : TL →+* TL ⧸ IL := Ideal.Quotient.mk IL
    let f : RL →+* TL ⧸ IL := q.comp fL
    let zL : S → TL := fun t => ⟨zmono t.1, coeffInT_zmono L _⟩
    -- decomposition in `T_L`
    have hdecL : ∀ x : TL, ∃ r : S → RL, (∀ t, ‖(r t : BaseRing Ki N₁ η)‖ ≤ C * ‖(x : FibRing Ki N₁ M η)‖) ∧
        x - ∑ t, fL (r t) * zL t ∈ IL := by
      intro x
      obtain ⟨r, H, hrL, hHL, hr, hdec⟩ := hgenL x.1 x.2
      refine ⟨fun t => ⟨r t, hrL t⟩, hr, ?_⟩
      rw [hIL, Ideal.mem_comap]
      have : TL.subtype (x - ∑ t, fL ⟨r t, hrL t⟩ * zL t) = ∑ i, H i * gs i := by
        rw [map_sub, map_sum]
        simp only [map_mul, Subring.coe_subtype]
        rw [hdec]
        simp only [hfL]
        abel
      rw [this]
      exact Ideal.sum_mem _ fun i _ => I.mul_mem_left _ (hgsI i)
    -- integrality of `R_L → T_L / I_L`
    have hfint : f.IsIntegral := by
      letI : Algebra RL (TL ⧸ IL) := f.toAlgebra
      haveI : Module.Finite RL (TL ⧸ IL) := by
        refine Module.Finite.of_surjective
          (Fintype.linearCombination RL (fun t : S => q (zL t))) fun w => ?_
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
        obtain ⟨r, -, hr⟩ := hdecL x
        refine ⟨r, ?_⟩
        rw [Fintype.linearCombination_apply]
        have hx : q x = q (∑ t, fL (r t) * zL t) := by
          rw [← sub_eq_zero, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
        rw [hx, map_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, Algebra.smul_def]
        rfl
      exact fun w => Algebra.IsIntegral.isIntegral (R := RL) w
    have hker : RingHom.ker f ≤ RingHom.ker (evy.comp RL.subtype) := by
      intro r hr
      rw [RingHom.mem_ker] at hr ⊢
      have : fL r ∈ IL := Ideal.Quotient.eq_zero_iff_mem.mp hr
      exact hJker r.1 ⟨r.2, this⟩
    obtain ⟨φ0, hφ0⟩ := exists_ringHom_ext f hfint (evy.comp RL.subtype) hker
    let φ : TL →+* Ki := φ0.comp q
    have hφIL : ∀ x ∈ IL, φ x = 0 := fun x hx => by
      change φ0 (q x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    have hφA : ∀ r : RL, φ (fL r) = evy r := fun r => by
      have := congrArg (fun g => g r) hφ0
      exact this
    -- `φ` is bounded
    set K := C * ∑ t, ‖φ (zL t)‖ with hK
    have hK0 : 0 ≤ K := mul_nonneg hC (Finset.sum_nonneg fun t _ => norm_nonneg _)
    have hbd : ∀ x : TL, ‖φ x‖ ≤ K * ‖(x : FibRing Ki N₁ M η)‖ := by
      intro x
      obtain ⟨r, hr, hmem⟩ := hdecL x
      have hx : φ x = ∑ t, evy (r t) * φ (zL t) := by
        have h0 := hφIL _ hmem
        rw [map_sub, sub_eq_zero, map_sum] at h0
        rw [h0]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, hφA]
      rw [hx, hK, mul_assoc, mul_comm (∑ t, _), Finset.mul_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [norm_mul]
      calc ‖evy (r t)‖ * ‖φ (zL t)‖ ≤ (C * ‖(x : FibRing Ki N₁ M η)‖) * ‖φ (zL t)‖ :=
            mul_le_mul_of_nonneg_right ((norm_evB_le _ _ _).trans (hr t)) (norm_nonneg _)
        _ = _ := by ring
    -- the point `ζ`
    have hzvL : ∀ k : Fin M, CoeffInT L (zvar (N₁ := N₁) (η := η) k) := fun k =>
      coeffInT_zmono L (Finsupp.single k 1)
    let ζ : Fin M → Ki := fun k => φ ⟨zvar k, hzvL k⟩
    have hζ : ∀ k, ‖ζ k‖ ≤ 1 := by
      intro k
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K hlt
      have hn' : K < ‖ζ k‖ ^ (n + 1) := hn.trans_le (pow_le_pow_right₀ hlt.le (Nat.le_succ n))
      have hz1 : ‖(zvar k : FibRing Ki N₁ M η)‖ ≤ 1 := by
        change ‖(⟨monomial (Finsupp.single k 1) 1, _⟩ : FibRing Ki N₁ M η)‖ ≤ 1
        rw [MvPowerSeries.norm_monomial]
        simp
      have hz : ‖((⟨zvar k, hzvL k⟩ ^ (n + 1) : TL) : FibRing Ki N₁ M η)‖ ≤ 1 := by
        rw [SubmonoidClass.coe_pow]
        exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) hz1)
      have h2 : ‖ζ k‖ ^ (n + 1) ≤ K := by
        have := hbd (⟨zvar k, hzvL k⟩ ^ (n + 1))
        rw [map_pow, norm_pow] at this
        exact this.trans ((mul_le_mul_of_nonneg_left hz hK0).trans (mul_one K).le)
      linarith
    set ev := evT (M := M) (y - c) hy' ζ hζ with hev
    -- `φ = ev` on `T_L`
    have hagree : ∀ x : TL, φ x = ev x := by
      have hzv : ∀ k, φ ⟨zvar k, hzvL k⟩ = ev (zvar k) := fun k => by
        rw [hev, evT_zvar]
      have hmono : ∀ (t : Fin M →₀ ℕ) (a : BaseRing Ki N₁ η) (ha : CoeffInB L a),
          φ ⟨A a * zmono t, TL.mul_mem (show A a ∈ TL from coeffInT_algebraMap L a ha) (coeffInT_zmono L t)⟩ =
            ev (A a * zmono t) := by
        intro t a ha
        have hprod : (⟨A a * zmono t, TL.mul_mem (show A a ∈ TL from coeffInT_algebraMap L a ha)
            (coeffInT_zmono L t)⟩ : TL) =
            fL ⟨a, ha⟩ * ∏ k ∈ t.support, (⟨zvar k, hzvL k⟩ : TL) ^ t k := by
          apply Subtype.ext
          rw [Subring.coe_mul, SubmonoidClass.coe_finsetProd]
          simp only [SubmonoidClass.coe_pow, hfL]
          rw [zmono_eq_prod]
        rw [hprod, map_mul, map_prod, hφA, map_mul, zmono_eq_prod, map_prod]
        simp only [map_pow, hzv]
        rw [hev, evT_algebraMap]
      intro x
      refine eq_of_forall_dist_le fun δ hδ => ?_
      have hK1 : 0 < K + 1 := by linarith
      obtain ⟨S', hS'⟩ := exists_trunc (x : FibRing Ki N₁ M η) (δ / (K + 1)) (by positivity)
      have hmemt : ∀ t, CoeffInT L (A (coeff t ((x : FibRing Ki N₁ M η) :
          MvPowerSeries (Fin M) (BaseRing Ki N₁ η))) * zmono t) := fun t =>
        TL.mul_mem (show A _ ∈ TL from coeffInT_algebraMap L _ (x.2 t)) (coeffInT_zmono L t)
      set p : FibRing Ki N₁ M η := ∑ t ∈ S', (⟨monomial t
        (coeff t ((x : FibRing Ki N₁ M η) : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))),
          isRestricted_monomial _ t _⟩ : FibRing Ki N₁ M η) with hp
      have hp' : p = ∑ t ∈ S', A (coeff t ((x : FibRing Ki N₁ M η) :
          MvPowerSeries (Fin M) (BaseRing Ki N₁ η))) * zmono t := by
        rw [hp]
        exact Finset.sum_congr rfl fun t _ => monomial_eq_algebraMap_mul_zmono t _
      have hpL : CoeffInT L p := by
        rw [hp']
        exact TL.sum_mem fun t _ => hmemt t
      have hφp : φ ⟨p, hpL⟩ = ev p := by
        have : (⟨p, hpL⟩ : TL) = ∑ t ∈ S', (⟨_, hmemt t⟩ : TL) :=
          Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hp')
        rw [this, map_sum, hp', map_sum]
        exact Finset.sum_congr rfl fun t _ => hmono t _ (x.2 t)
      have hxp : ((x - ⟨p, hpL⟩ : TL) : FibRing Ki N₁ M η) = (x : FibRing Ki N₁ M η) - p := rfl
      have h1 : ‖φ x - φ ⟨p, hpL⟩‖ ≤ K * (δ / (K + 1)) := by
        rw [← map_sub]
        refine (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
        rw [hxp]
        exact hS'
      have h2 : ‖ev x - ev p‖ ≤ δ / (K + 1) := by
        rw [← map_sub, hev]
        exact (norm_restrictedEval₂_le _ _ _ _ _).trans hS'
      rw [dist_eq_norm]
      calc ‖φ x - ev x‖ = ‖(φ x - φ ⟨p, hpL⟩) - (ev x - ev p)‖ := by rw [hφp]; ring_nf
        _ ≤ ‖φ x - φ ⟨p, hpL⟩‖ + ‖ev x - ev p‖ := norm_sub_le _ _
        _ ≤ K * (δ / (K + 1)) + δ / (K + 1) := add_le_add h1 h2
        _ = δ := by field_simp
    refine ⟨ζ, hζ, fun F hF => ?_⟩
    rw [← evT_liftF c y hy' ζ hζ F]
    have : (⟨liftF M η c F, coeffInT_liftF L c hc F (hFsL F hF)⟩ : TL) ∈ IL := by
      rw [hIL, Ideal.mem_comap]
      exact hgsI ⟨F, hF⟩
    rw [← hφIL _ this, hagree]

end Image

end

end ZilberPinkLowDim.MixedImage
