module

public import DrinfeldZilberPinkLowDim.Infra.MixedTateImage
public import DrinfeldZilberPinkLowDim.Infra.RigidRename
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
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
# Fibre components infrastructure (Leaf B: `fibre_components_data`)

Reusable helpers for proving `fibre_components_data` in `Proofs/Sec7Strata.lean`:

1. `unNestRingEquiv`: the canonical ring equivalence
   `FibRing Ki N₁ M η ≃+* IsRestricted.subring (R := Ki) (Sum.elim (fun _ => η) (fun _ => 1))`
   identifying `Ki⟨w/η⟩⟨z⟩` with `Ki⟨w/η, z⟩` for `η > 0`, together with compatibility lemmas for
   the base inclusion `algebraMap`, the lift `liftF`, evaluation, and coefficient subfields `L`.
2. `image_ideal_eq_anSetAt`: generalization of `MixedImage.image_eq_anSetAt` from polynomial
   mixed equations `liftF F` to any finite family `gs : κ → FibRing Ki N₁ M η` with coefficients in
   a spherically complete subfield `L` such that `FibRing / (gs)` is finite over `BaseRing`.
3. `evalPS_eq_eval_of_unNest`: compatibility between `evalPS` on `T = Ki⟨(y - c)/η, z⟩` and
   `MixedTate.evT` on `FibRing`.
4. `isPrime_span_of_geomComponent`: a finite set `G` of restricted series whose zero set is
   nonempty, generates its own full vanishing ideal, and is geometrically irreducible spans a prime
   ideal of the Tate algebra.
-/

universe u

namespace ZilberPinkLowDim.RigidFibreComp

open _root_.MvPowerSeries TauCeti.MvPowerSeries DenisAxSchanuel WeakZilberPink ZilberPinkLowDim
open ZilberPinkLowDim.Rigid ZilberPinkLowDim.MixedTate ZilberPinkLowDim.MixedImage

noncomputable section

section UnNest

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki]
variable {N₁ M : ℕ} {η : ℝ} [Fact (0 < η)]

/-- The radii `Sum.elim (fun _ : Fin N₁ => η) (fun _ : Fin M => (1 : ℝ))`. -/
def sumRadii (N₁ M : ℕ) (η : ℝ) : Fin N₁ ⊕ Fin M → ℝ :=
  Sum.elim (fun _ : Fin N₁ => η) (fun _ : Fin M => (1 : ℝ))

instance factPosSumRadii (i : Fin N₁ ⊕ Fin M) : Fact (0 < sumRadii N₁ M η i) := by
  cases i with
  | inl _ => exact ⟨(Fact.out : 0 < η)⟩
  | inr _ => exact ⟨one_pos⟩

/-- `sumFinsuppEquivProdFinsupp.symm` preserves addition. -/
theorem sumFinsupp_symm_add {α β : Type*} (p q : (α →₀ ℕ) × (β →₀ ℕ)) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (p + q) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm p + Finsupp.sumFinsuppEquivProdFinsupp.symm q := by
  ext i; cases i <;> simp

/-- `sumFinsuppEquivProdFinsupp` preserves addition. -/
theorem sumFinsupp_add {α β : Type*} (s t : α ⊕ β →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (s + t) =
      Finsupp.sumFinsuppEquivProdFinsupp s + Finsupp.sumFinsuppEquivProdFinsupp t := by
  ext i <;> simp

/-- The product of radii for `t : Fin N₁ ⊕ Fin M →₀ ℕ` splits into the base part. -/
theorem prod_sumRadii (t : Fin N₁ ⊕ Fin M →₀ ℕ) :
    t.prod (fun i k => sumRadii N₁ M η i ^ k) =
      (Finsupp.sumFinsuppEquivProdFinsupp t).1.prod (fun _ k => η ^ k) := by
  set p := Finsupp.sumFinsuppEquivProdFinsupp t with hp
  have ht : t = Finsupp.sumFinsuppEquivProdFinsupp.symm p := by simp [hp]
  rw [ht]
  have hprod_b : ∀ b : Fin M →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : Fin N₁ →₀ ℕ), b)).prod
        (fun i k => sumRadii N₁ M η i ^ k) = 1 := by
    intro b
    induction b using Finsupp.induction_linear with
    | zero =>
      have : Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : Fin N₁ →₀ ℕ), (0 : Fin M →₀ ℕ)) = 0 := by
        ext i; cases i <;> simp
      rw [this, Finsupp.prod_zero_index]
    | add b₁ b₂ hb₁ hb₂ =>
      have : ((0 : Fin N₁ →₀ ℕ), b₁ + b₂) = ((0 : Fin N₁ →₀ ℕ), b₁) + (0, b₂) := by ext <;> simp
      rw [this, sumFinsupp_symm_add,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        hb₁, hb₂, mul_one]
    | single j m =>
      have : Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : Fin N₁ →₀ ℕ), Finsupp.single j m) =
          Finsupp.single (Sum.inr j) m := by
        ext i; cases i <;> simp [Finsupp.single_apply]
      rw [this, Finsupp.prod_single_index (by simp)]
      simp [sumRadii]
  have hprod_a : ∀ a : Fin N₁ →₀ ℕ,
      (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, (0 : Fin M →₀ ℕ))).prod
        (fun i k => sumRadii N₁ M η i ^ k) = a.prod (fun _ k => η ^ k) := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero =>
      have : Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : Fin N₁ →₀ ℕ), (0 : Fin M →₀ ℕ)) = 0 := by
        ext i; cases i <;> simp
      rw [this, Finsupp.prod_zero_index, Finsupp.prod_zero_index]
    | add a₁ a₂ ha₁ ha₂ =>
      have : (a₁ + a₂, (0 : Fin M →₀ ℕ)) = (a₁, 0) + (a₂, 0) := by ext <;> simp
      rw [this, sumFinsupp_symm_add,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        ha₁, ha₂]
    | single i n =>
      have : Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.single i n, (0 : Fin M →₀ ℕ)) =
          Finsupp.single (Sum.inl i) n := by
        ext j; cases j <;> simp [Finsupp.single_apply]
      rw [this, Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
      simp [sumRadii]
  have hsplit : p = (p.1, (0 : Fin M →₀ ℕ)) + ((0 : Fin N₁ →₀ ℕ), p.2) := by ext <;> simp
  conv_lhs => rw [hsplit]
  rw [sumFinsupp_symm_add,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    hprod_a, hprod_b, mul_one]

/-- Helper: `Finsupp.prod` of nonnegative terms is nonnegative. -/
theorem finsupp_prod_nonneg {ι : Type*} (t : ι →₀ ℕ) {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    0 ≤ t.prod (fun i k => ρ i ^ k) :=
  Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _

/-- Helper: `IsRestricted ρ f` implies `{t | ε ≤ ‖coeff t f‖ * ∏ ρ_i^{t_i}}` is finite. -/
theorem finite_of_isRestricted {ι R : Type*} [NormedCommRing R] {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {f : MvPowerSeries ι R} (hf : IsRestricted ρ f) {ε : ℝ} (hε : 0 < ε) :
    {t : ι →₀ ℕ | ε ≤ ‖coeff t f‖ * t.prod (fun i k => ρ i ^ k)}.Finite := by
  have h := Metric.tendsto_nhds.mp hf ε hε
  rw [Filter.eventually_cofinite] at h
  refine h.subset fun t ht => ?_
  rw [Set.mem_ofPred_eq] at ht
  simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (finsupp_prod_nonneg t hρ)), not_lt]
  exact ht

/-- Helper: if `{t | ε ≤ ‖coeff t f‖ * ∏ ρ_i^{t_i}}` is finite for all `ε > 0`, then
`IsRestricted ρ f`. -/
theorem isRestricted_of_finite {ι R : Type*} [NormedCommRing R] {ρ : ι → ℝ} (hρ : ∀ i, 0 ≤ ρ i)
    {f : MvPowerSeries ι R}
    (hf : ∀ ε : ℝ, 0 < ε → {t : ι →₀ ℕ | ε ≤ ‖coeff t f‖ * t.prod (fun i k => ρ i ^ k)}.Finite) :
    IsRestricted ρ f := by
  rw [IsRestricted, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  refine (hf ε hε).subset fun t ht => ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (finsupp_prod_nonneg t hρ)), not_lt] at ht
  exact ht

/-- Underlying power-series unnesting `R⟦z⟧ → Ki⟦w, z⟧`. -/
def unNestPS (f : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) :
    MvPowerSeries (Fin N₁ ⊕ Fin M) Ki :=
  fun t => coeff (Finsupp.sumFinsuppEquivProdFinsupp t).1
    ((coeff (Finsupp.sumFinsuppEquivProdFinsupp t).2 f : BaseRing Ki N₁ η) :
      MvPowerSeries (Fin N₁) Ki)

@[simp]
theorem coeff_unNestPS (f : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))
    (t : Fin N₁ ⊕ Fin M →₀ ℕ) :
    coeff t (unNestPS f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp t).1
      ((coeff (Finsupp.sumFinsuppEquivProdFinsupp t).2 f : BaseRing Ki N₁ η) :
        MvPowerSeries (Fin N₁) Ki) := rfl

theorem coeff_unNestPS_symm (f : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))
    (a : Fin N₁ →₀ ℕ) (b : Fin M →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (unNestPS f) =
      coeff a ((coeff b f : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) := by
  simp

theorem isRestricted_unNestPS (f : MvPowerSeries (Fin M) (BaseRing Ki N₁ η))
    (hf : IsRestricted (fun _ : Fin M => (1 : ℝ)) f) :
    IsRestricted (sumRadii N₁ M η) (unNestPS f) := by
  have hη0 : 0 ≤ η := (Fact.out : 0 < η).le
  have hρ0 : ∀ i, 0 ≤ sumRadii N₁ M η i := by rintro (i | k); exact hη0; exact zero_le_one
  refine isRestricted_of_finite hρ0 fun ε hε => ?_
  have hB : {b : Fin M →₀ ℕ | ε ≤ ‖coeff b f‖ * b.prod (fun _ k => (1 : ℝ) ^ k)}.Finite :=
    finite_of_isRestricted (fun _ => zero_le_one) hf hε
  have hB' : {b : Fin M →₀ ℕ | ε ≤ ‖coeff b f‖}.Finite := by
    refine hB.subset fun b hb => ?_
    simpa [Finsupp.prod] using hb
  have hfib : ∀ b : Fin M →₀ ℕ,
      {a : Fin N₁ →₀ ℕ | ε ≤ ‖coeff a ((coeff b f : BaseRing Ki N₁ η) :
        MvPowerSeries (Fin N₁) Ki)‖ * a.prod (fun _ k => η ^ k)}.Finite :=
    fun b => finite_of_isRestricted (fun _ => hη0) (coeff b f).2 hε
  set S : Set ((Fin N₁ →₀ ℕ) × (Fin M →₀ ℕ)) :=
    ⋃ b ∈ {b : Fin M →₀ ℕ | ε ≤ ‖coeff b f‖},
      (fun a => (a, b)) '' {a : Fin N₁ →₀ ℕ | ε ≤ ‖coeff a ((coeff b f : BaseRing Ki N₁ η) :
        MvPowerSeries (Fin N₁) Ki)‖ * a.prod (fun _ k => η ^ k)}
  have hSfin : S.Finite := hB'.biUnion fun b _ => (hfib b).image _
  refine (hSfin.image Finsupp.sumFinsuppEquivProdFinsupp.symm).subset ?_
  intro t ht
  set p := Finsupp.sumFinsuppEquivProdFinsupp t with hp
  refine ⟨p, ?_, by simp [hp]⟩
  rw [Set.mem_setOf_eq, prod_sumRadii, coeff_unNestPS] at ht
  refine Set.mem_biUnion ?_ ⟨p.1, ht, rfl⟩
  exact ht.trans (norm_coeff_mul_prod_le (coeff p.2 f) p.1)

/-- Nesting a restricted series in `Ki⟨w/η, z⟩` into `R⟦z⟧`. -/
def nestPS (g : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki)
    (hg : IsRestricted (sumRadii N₁ M η) g) :
    MvPowerSeries (Fin M) (BaseRing Ki N₁ η) :=
  fun b => ⟨fun a => coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) g, by
    have hη0 : 0 ≤ η := (Fact.out : 0 < η).le
    have hρ0 : ∀ i, 0 ≤ sumRadii N₁ M η i := by rintro (i | k); exact hη0; exact zero_le_one
    refine isRestricted_of_finite (fun _ => hη0) fun ε hε => ?_
    have hG := finite_of_isRestricted hρ0 hg hε
    refine (hG.preimage (fun a₁ _ a₂ _ h => by
      have h' : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (a₁, b)) =
          Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (a₂, b)) :=
        congrArg _ h
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
      exact congrArg Prod.fst h')).subset ?_
    intro a ha
    rw [Set.mem_ofPred_eq] at ha ⊢
    change ε ≤ ‖coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) g‖ *
      (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).prod (fun i k => sumRadii N₁ M η i ^ k)
    rw [prod_sumRadii, Equiv.apply_symm_apply]
    exact ha⟩

theorem isRestricted_nestPS (g : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki)
    (hg : IsRestricted (sumRadii N₁ M η) g) :
    IsRestricted (fun _ : Fin M => (1 : ℝ)) (nestPS g hg) := by
  have hη0 : 0 ≤ η := (Fact.out : 0 < η).le
  have hρ0 : ∀ i, 0 ≤ sumRadii N₁ M η i := by rintro (i | k); exact hη0; exact zero_le_one
  refine isRestricted_of_finite (fun _ => zero_le_one) fun ε hε => ?_
  have hG : {t : Fin N₁ ⊕ Fin M →₀ ℕ |
      ε ≤ ‖coeff t g‖ * t.prod (fun i k => sumRadii N₁ M η i ^ k)}.Finite :=
    finite_of_isRestricted hρ0 hg hε
  refine (hG.image (fun t => (Finsupp.sumFinsuppEquivProdFinsupp t).2)).subset ?_
  intro b hb
  rw [Set.mem_setOf_eq] at hb
  have hb' : ε ≤ ‖coeff b (nestPS g hg)‖ := by simpa using hb
  by_contra hnot
  have hlt : ∀ a : Fin N₁ →₀ ℕ,
      ‖coeff a ((coeff b (nestPS g hg) : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki)‖ *
        a.prod (fun _ k => η ^ k) < ε := by
    intro a
    by_contra hge
    push Not at hge
    apply hnot
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b), ?_, by simp⟩
    change ε ≤ ‖coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) g‖ *
      (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)).prod (fun i k => sumRadii N₁ M η i ^ k)
    rw [prod_sumRadii, Equiv.apply_symm_apply]
    exact hge
  have hle : ‖coeff b (nestPS g hg)‖ ≤ ε :=
    norm_le_iff.mpr (fun a => (hlt a).le)
  have : ε ≤ ‖coeff b (nestPS g hg)‖ := hb'
  -- In fact the sup is attained on the finite set `{a | ε/2 ≤ ...}`, so strictly `< ε`!
  have hfin := finite_of_isRestricted (fun _ => hη0) (coeff b (nestPS g hg)).2 (by linarith : 0 < ε / 2)
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image hfin.toFinset
      (fun a => ‖coeff a ((coeff b (nestPS g hg) : BaseRing Ki N₁ η) :
        MvPowerSeries (Fin N₁) Ki)‖ * a.prod (fun _ k => η ^ k)) hne
    have hle' : ‖coeff b (nestPS g hg)‖ ≤
        ‖coeff a ((coeff b (nestPS g hg) : BaseRing Ki N₁ η) :
          MvPowerSeries (Fin N₁) Ki)‖ * a.prod (fun _ k => η ^ k) := by
      refine norm_le_iff.mpr fun a' => ?_
      by_cases ha' : a' ∈ hfin.toFinset
      · exact hmax a' ha'
      · have h1 : ‖coeff a' ((coeff b (nestPS g hg) : BaseRing Ki N₁ η) :
            MvPowerSeries (Fin N₁) Ki)‖ * a'.prod (fun _ k => η ^ k) < ε / 2 := by
          simpa [Set.Finite.mem_toFinset] using ha'
        have h2 : ε / 2 ≤ ‖coeff a ((coeff b (nestPS g hg) : BaseRing Ki N₁ η) :
            MvPowerSeries (Fin N₁) Ki)‖ * a.prod (fun _ k => η ^ k) := by
          simpa [Set.Finite.mem_toFinset] using ha
        linarith
    linarith [hlt a]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hle' : ‖coeff b (nestPS g hg)‖ ≤ ε / 2 := norm_le_iff.mpr fun a' => by
      have : a' ∉ hfin.toFinset := by rw [hne]; exact Finset.notMem_empty a'
      have hnotge : ¬ (ε / 2 ≤ ‖coeff a' ((coeff b (nestPS g hg) : BaseRing Ki N₁ η) :
          MvPowerSeries (Fin N₁) Ki)‖ * a'.prod (fun _ k => η ^ k)) :=
        mt (Set.Finite.mem_toFinset hfin).mpr this
      exact (not_le.mp hnotge).le
    linarith

/-- The unnesting ring equivalence `FibRing Ki N₁ M η ≃+* Ki⟨w/η, z⟩`. -/
def unNestRingEquiv :
    FibRing Ki N₁ M η ≃+* IsRestricted.subring (R := Ki) (sumRadii N₁ M η) where
  toFun f := ⟨unNestPS f.1, isRestricted_unNestPS f.1 f.2⟩
  invFun g := ⟨nestPS g.1 g.2, isRestricted_nestPS g.1 g.2⟩
  left_inv f := by
    apply Subtype.ext; ext b a
    change coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (unNestPS f.1) = _
    simp [coeff_unNestPS]
  right_inv g := by
    apply Subtype.ext; ext t
    change coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.sumFinsuppEquivProdFinsupp t)) g.1 = _
    rw [Equiv.symm_apply_apply]
  map_mul' f g := by
    apply Subtype.ext; ext t
    set e : (Fin N₁ ⊕ Fin M →₀ ℕ) ≃ (Fin N₁ →₀ ℕ) × (Fin M →₀ ℕ) :=
      Finsupp.sumFinsuppEquivProdFinsupp with he
    set p := e t with hp
    simp only [Subring.coe_mul, coeff_unNestPS]
    rw [coeff_mul, coeff_mul, AddSubmonoidClass.coe_finsetSum, map_sum]
    have hmul_inner : ∀ y : (Fin M →₀ ℕ) × (Fin M →₀ ℕ),
        coeff p.1 ((coeff y.1 f.1 * coeff y.2 g.1 : BaseRing Ki N₁ η) :
          MvPowerSeries (Fin N₁) Ki) =
        ∑ z ∈ Finset.HasAntidiagonal.antidiagonal p.1,
          coeff z.1 ((coeff y.1 f.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) *
          coeff z.2 ((coeff y.2 g.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) := by
      intro y
      change coeff p.1 (((coeff y.1 f.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) *
        ((coeff y.2 g.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki)) = _
      exact coeff_mul _ _ _
    trans ∑ y ∈ Finset.HasAntidiagonal.antidiagonal p.2,
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal p.1,
        coeff z.1 ((coeff y.1 f.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) *
        coeff z.2 ((coeff y.2 g.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki)
    · exact Finset.sum_congr rfl fun y _ => hmul_inner y
    trans ∑ yz ∈ Finset.HasAntidiagonal.antidiagonal p.2 ×ˢ Finset.HasAntidiagonal.antidiagonal p.1,
        coeff yz.2.1 ((coeff yz.1.1 f.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) *
        coeff yz.2.2 ((coeff yz.1.2 g.1 : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki)
    · rw [Finset.sum_product]
    refine Finset.sum_bij
      (fun (yz : ((Fin M →₀ ℕ) × (Fin M →₀ ℕ)) × ((Fin N₁ →₀ ℕ) × (Fin N₁ →₀ ℕ))) _ =>
        (e.symm (yz.2.1, yz.1.1), e.symm (yz.2.2, yz.1.2)))
      ?_ ?_ ?_ ?_
    · intro ⟨y, z⟩ hyz
      rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.HasAntidiagonal.mem_antidiagonal] at hyz
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← sumFinsupp_symm_add]
      have hadd : (z.1, y.1) + (z.2, y.2) = p := Prod.ext hyz.2 hyz.1
      rw [hadd, hp, e.symm_apply_apply]
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      have h1 : (z₁.1, y₁.1) = (z₂.1, y₂.1) := e.symm.injective h.1
      have h2 : (z₁.2, y₁.2) = (z₂.2, y₂.2) := e.symm.injective h.2
      simp only [Prod.mk.injEq] at h1 h2
      exact Prod.ext (Prod.ext h1.2 h2.2) (Prod.ext h1.1 h2.1)
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hadd : e x.1 + e x.2 = p := by rw [← sumFinsupp_add, hx]
      refine ⟨(((e x.1).2, (e x.2).2), ((e x.1).1, (e x.2).1)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
          Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨congrArg Prod.snd hadd, congrArg Prod.fst hadd⟩
      · exact Prod.ext (e.symm_apply_apply x.1) (e.symm_apply_apply x.2)
    · intro ⟨y, z⟩ _
      simp only [coeff_unNestPS]
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
  map_add' f g := by
    apply Subtype.ext; ext t
    simp [coeff_unNestPS, map_add]

@[simp]
theorem coeff_unNestRingEquiv (f : FibRing Ki N₁ M η) (t : Fin N₁ ⊕ Fin M →₀ ℕ) :
    coeff t (unNestRingEquiv f : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp t).1
        ((coeff (Finsupp.sumFinsuppEquivProdFinsupp t).2 f.1 : BaseRing Ki N₁ η) :
          MvPowerSeries (Fin N₁) Ki) := by
  simp [unNestRingEquiv, coeff_unNestPS]

theorem unNestRingEquiv_algebraMap (r : BaseRing Ki N₁ η) :
    (unNestRingEquiv (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r) :
      MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) =
      rename Sum.inl (r : MvPowerSeries (Fin N₁) Ki) := by
  ext t
  rw [coeff_unNestRingEquiv]
  set p := Finsupp.sumFinsuppEquivProdFinsupp t with hp
  have ht : t = Finsupp.sumFinsuppEquivProdFinsupp.symm p := by simp [hp]
  by_cases h0 : p.2 = 0
  · rw [h0]
    have hcoeff : (coeff (0 : Fin M →₀ ℕ)
        ((algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r : FibRing Ki N₁ M η) :
          MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) : BaseRing Ki N₁ η) = r := by
      change coeff 0 (C r : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) = r
      simp
    rw [hcoeff, ht]
    have hmap : Finsupp.sumFinsuppEquivProdFinsupp.symm (p.1, (0 : Fin M →₀ ℕ)) =
        p.1.embDomain Function.Embedding.inl := by
      ext i; cases i <;> simp
    rw [show p = (p.1, p.2) from rfl, h0, hmap]
    exact (coeff_embDomain_rename Function.Embedding.inl (r : MvPowerSeries (Fin N₁) Ki) p.1).symm
  · have hcoeff : (coeff p.2
        ((algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r : FibRing Ki N₁ M η) :
          MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) : BaseRing Ki N₁ η) = 0 := by
      change coeff p.2 (C r : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) = 0
      simp [coeff_C, h0]
    rw [hcoeff]
    change coeff p.1 (0 : MvPowerSeries (Fin N₁) Ki) = _
    rw [map_zero]
    symm
    refine coeff_rename_eq_zero _ _ ?_
    rintro ⟨x, hx⟩
    apply h0
    have : p.2 = (Finsupp.sumFinsuppEquivProdFinsupp (x.mapDomain Sum.inl)).2 := by
      rw [hx, hp]
    rw [this]
    ext j
    simp [Finsupp.mapDomain_notin_range]

theorem unNestRingEquiv_liftCoeff (g : polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) :
    (unNestRingEquiv (liftCoeff N₁ η g) : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) =
      rename Sum.inr (g : MvPowerSeries (Fin M) Ki) := by
  ext t
  rw [coeff_unNestRingEquiv]
  set p := Finsupp.sumFinsuppEquivProdFinsupp t with hp
  have ht : t = Finsupp.sumFinsuppEquivProdFinsupp.symm p := by simp [hp]
  have hlc : coeff p.2 ((liftCoeff N₁ η g : FibRing Ki N₁ M η) :
      MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) =
      algebraMap Ki (BaseRing Ki N₁ η) (coeff p.2 (g : MvPowerSeries (Fin M) Ki)) := by
    rw [liftCoeff, TauCeti.MvPowerSeries.coeff_restrictedMap]
  rw [hlc]
  by_cases h0 : p.1 = 0
  · rw [h0]
    have hc : coeff (0 : Fin N₁ →₀ ℕ)
        ((algebraMap Ki (BaseRing Ki N₁ η) (coeff p.2 (g : MvPowerSeries (Fin M) Ki)) :
          BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) =
        coeff p.2 (g : MvPowerSeries (Fin M) Ki) := by
      change coeff 0 (C (coeff p.2 (g : MvPowerSeries (Fin M) Ki))) = _
      simp
    rw [hc, ht]
    have hmap : Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : Fin N₁ →₀ ℕ), p.2) =
        p.2.embDomain Function.Embedding.inr := by
      ext i; cases i <;> simp
    rw [show p = (p.1, p.2) from rfl, h0, hmap]
    exact (coeff_embDomain_rename Function.Embedding.inr (g : MvPowerSeries (Fin M) Ki) p.2).symm
  · have hc : coeff p.1
        ((algebraMap Ki (BaseRing Ki N₁ η) (coeff p.2 (g : MvPowerSeries (Fin M) Ki)) :
          BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) = 0 := by
      change coeff p.1 (C (coeff p.2 (g : MvPowerSeries (Fin M) Ki))) = 0
      simp [coeff_C, h0]
    rw [hc]
    symm
    refine coeff_rename_eq_zero _ _ ?_
    rintro ⟨x, hx⟩
    apply h0
    have : p.1 = (Finsupp.sumFinsuppEquivProdFinsupp (x.mapDomain Sum.inr)).1 := by
      rw [hx, hp]
    rw [this]
    ext i
    simp [Finsupp.mapDomain_notin_range]

theorem unNestRingEquiv_wvar (i : Fin N₁) :
    (unNestRingEquiv (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (wvar i)) :
      MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) = X (Sum.inl i) := by
  rw [unNestRingEquiv_algebraMap]
  change rename Sum.inl (X i) = X (Sum.inl i)
  exact rename_X Sum.inl i

theorem unNestRingEquiv_zvar (k : Fin M) :
    ((unNestRingEquiv (zvar (N₁ := N₁) (η := η) k) :
      IsRestricted.subring (R := Ki) (sumRadii N₁ M η)) :
      MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) = X (Sum.inr k) := by
  ext t
  rw [coeff_unNestRingEquiv]
  set p := Finsupp.sumFinsuppEquivProdFinsupp t with hp
  change coeff p.1 ((coeff p.2 (X k : MvPowerSeries (Fin M) (BaseRing Ki N₁ η)) :
    BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) =
    coeff t (X (Sum.inr k) : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki)
  rw [coeff_X, coeff_X]
  by_cases h1 : p.2 = Finsupp.single k 1
  · rw [if_pos h1]
    change coeff p.1 (1 : MvPowerSeries (Fin N₁) Ki) = _
    rw [coeff_one]
    by_cases h2 : p.1 = 0
    · rw [if_pos h2, if_pos]
      have : p = (0, Finsupp.single k 1) := Prod.ext h2 h1
      rw [← Finsupp.sumFinsuppEquivProdFinsupp.injective.eq_iff, ← hp, this]
      ext j
      · simp
      · simp [Finsupp.single_apply]
    · rw [if_neg h2, if_neg]
      intro h
      apply h2
      have := congrArg (fun x => (Finsupp.sumFinsuppEquivProdFinsupp x).1) h
      simpa [hp] using this
  · rw [if_neg h1]
    change coeff p.1 (0 : MvPowerSeries (Fin N₁) Ki) = _
    rw [map_zero, if_neg]
    intro h
    apply h1
    have := congrArg (fun x => (Finsupp.sumFinsuppEquivProdFinsupp x).2) h
    simpa [hp] using this

theorem coeffInT_iff_unNest (L : Subfield Ki) (f : FibRing Ki N₁ M η) :
    CoeffInT L f ↔ ∀ t : Fin N₁ ⊕ Fin M →₀ ℕ,
      coeff t (unNestRingEquiv f : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) ∈ L := by
  constructor
  · intro hf t
    rw [coeff_unNestRingEquiv]
    exact hf (Finsupp.sumFinsuppEquivProdFinsupp t).2 (Finsupp.sumFinsuppEquivProdFinsupp t).1
  · intro hf b a
    have := hf (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b))
    simpa [coeff_unNestRingEquiv] using this

end UnNest

section EvalCompat

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]
variable {N₁ M : ℕ} {η : ℝ} [Fact (0 < η)]

/-- Evaluation ring homomorphism on a Tate algebra over any finite index type, defined by
transporting along `Fintype.equivFin σ` to `TauCeti.MvPowerSeries.restrictedEval₂`. -/
def evalRestrictedHom {σ : Type*} [Fintype σ] {ρ : σ → ℝ} [∀ i, Fact (0 < ρ i)]
    (a : σ → Ki) (ha : ∀ i, ‖a i‖ ≤ ρ i) :
    IsRestricted.subring (R := Ki) ρ →+* Ki :=
  let e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  letI : ∀ j, Fact (0 < (ρ ∘ e.symm) j) := fun j => ‹∀ i, Fact (0 < ρ i)› (e.symm j)
  (restrictedEval₂ (RingHom.id Ki) (a ∘ e.symm) (fun _ => le_refl _) (fun j => ha (e.symm j))).comp
    (IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe).toRingHom

theorem evalRestrictedHom_apply {σ : Type*} [Fintype σ] {ρ : σ → ℝ} [∀ i, Fact (0 < ρ i)]
    (a : σ → Ki) (ha : ∀ i, ‖a i‖ ≤ ρ i) (f : IsRestricted.subring (R := Ki) ρ) :
    evalRestrictedHom a ha f = evalPS (f : MvPowerSeries σ Ki) a := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  letI : ∀ j, Fact (0 < (ρ ∘ e.symm) j) := fun j => ‹∀ i, Fact (0 < ρ i)› (e.symm j)
  change restrictedEval₂ (RingHom.id Ki) (a ∘ e.symm) (fun _ => le_refl _) (fun j => ha (e.symm j))
    (IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe f) = _
  rw [← evalPS_eq_restrictedEval₂, IsRestricted.coe_renameAlgEquivOfEq, evalPS_renameEquiv]
  congr 1; funext i; simp

theorem isRestricted_X {σ : Type*} (ρ : σ → ℝ) (i : σ) :
    (X i : MvPowerSeries σ Ki) ∈ IsRestricted.subring (R := Ki) ρ :=
  isRestricted_monomial ρ (Finsupp.single i 1) (1 : Ki)

theorem evalRestrictedHom_X {σ : Type*} [Fintype σ] {ρ : σ → ℝ} [∀ i, Fact (0 < ρ i)]
    (a : σ → Ki) (ha : ∀ i, ‖a i‖ ≤ ρ i) (i : σ)
    (hi : (X i : MvPowerSeries σ Ki) ∈ IsRestricted.subring (R := Ki) ρ) :
    evalRestrictedHom a ha ⟨X i, hi⟩ = a i := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext j; simp
  letI : ∀ j, Fact (0 < (ρ ∘ e.symm) j) := fun j => ‹∀ j, Fact (0 < ρ j)› (e.symm j)
  change restrictedEval₂ (RingHom.id Ki) (a ∘ e.symm) (fun _ => le_refl _) (fun j => ha (e.symm j))
    (IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe ⟨X i, hi⟩) = a i
  have hX : IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe ⟨X i, hi⟩ =
      ⟨X (e i), isRestricted_monomial _ (Finsupp.single (e i) 1) 1⟩ := by
    apply Subtype.ext
    rw [IsRestricted.coe_renameAlgEquivOfEq]
    change rename e (X i) = X (e i)
    exact rename_X e i
  rw [hX, restrictedEval₂_X]
  simp

theorem evalRestrictedHom_algebraMap {σ : Type*} [Fintype σ] {ρ : σ → ℝ} [∀ i, Fact (0 < ρ i)]
    (a : σ → Ki) (ha : ∀ i, ‖a i‖ ≤ ρ i) (c : Ki) :
    evalRestrictedHom a ha (algebraMap Ki (IsRestricted.subring (R := Ki) ρ) c) = c := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext j; simp
  letI : ∀ j, Fact (0 < (ρ ∘ e.symm) j) := fun j => ‹∀ j, Fact (0 < ρ j)› (e.symm j)
  change restrictedEval₂ (RingHom.id Ki) (a ∘ e.symm) (fun _ => le_refl _) (fun j => ha (e.symm j))
    (IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe
      (algebraMap Ki (IsRestricted.subring (R := Ki) ρ) c)) = c
  rw [AlgEquiv.commutes]
  exact restrictedEval₂_algebraMap (RingHom.id Ki) (a ∘ e.symm) (fun _ => le_refl _)
    (fun j => ha (e.symm j)) c

theorem norm_evalRestrictedHom_le {σ : Type*} [Fintype σ] {ρ : σ → ℝ} [∀ i, Fact (0 < ρ i)]
    (a : σ → Ki) (ha : ∀ i, ‖a i‖ ≤ ρ i) (f : IsRestricted.subring (R := Ki) ρ) :
    ‖evalRestrictedHom a ha f‖ ≤ ‖f‖ := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext j; simp
  letI : ∀ j, Fact (0 < (ρ ∘ e.symm) j) := fun j => ‹∀ j, Fact (0 < ρ j)› (e.symm j)
  refine (norm_restrictedEval₂_le (RingHom.id Ki) (a ∘ e.symm) (fun _ => le_refl _)
    (fun j => ha (e.symm j)) _).trans ?_
  refine norm_le_iff.mpr fun t => ?_
  change ‖coeff t ((IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe f :
      IsRestricted.subring (R := Ki) (ρ ∘ e.symm)) : MvPowerSeries _ Ki)‖ * _ ≤ ‖f‖
  rw [IsRestricted.coe_renameAlgEquivOfEq]
  have heq : t = (t.equivMapDomain e.symm).mapDomain e := by
    ext i; simp [Finsupp.mapDomain_equiv_apply]
  have hcoeff : coeff t (renameEquiv Ki e (f : MvPowerSeries σ Ki)) =
      coeff (t.equivMapDomain e.symm) (f : MvPowerSeries σ Ki) := by
    have h1 := coeff_equivMapDomain_rename e (f : MvPowerSeries σ Ki) (t.equivMapDomain e.symm)
    have h2 : (t.equivMapDomain e.symm).equivMapDomain e = t := by
      ext j; simp
    rw [h2] at h1
    exact h1
  rw [hcoeff]
  have hprod : t.prod (fun j k => ρ (e.symm j) ^ k) =
      (t.equivMapDomain e.symm).prod (fun i k => ρ i ^ k) := by
    change t.prod (fun j k => (ρ ∘ e.symm) j ^ k) = _
    rw [Finsupp.prod_equivMapDomain]
    rfl
  change ‖coeff (t.equivMapDomain e.symm) (f : MvPowerSeries σ Ki)‖ *
    t.prod (fun j k => ρ (e.symm j) ^ k) ≤ ‖f‖
  rw [hprod]
  exact norm_coeff_mul_prod_le f _

/-- Evaluation of `unNestRingEquiv f` at `(x, z)` agrees with `evT x hx z hz f`. -/
theorem evalPS_unNestRingEquiv (x : Fin N₁ → Ki) (hx : ∀ i, ‖x i‖ ≤ η)
    (z : Fin M → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) (f : FibRing Ki N₁ M η) :
    evalPS (unNestRingEquiv f : MvPowerSeries (Fin N₁ ⊕ Fin M) Ki) (Sum.elim x z) =
      evT x hx z hz f := by
  have hxz : ∀ i, ‖Sum.elim x z i‖ ≤ sumRadii N₁ M η i := by
    rintro (i | k)
    · exact hx i
    · exact hz k
  let φ₁ : FibRing Ki N₁ M η →+* Ki :=
    (evalRestrictedHom (Sum.elim x z) hxz).comp unNestRingEquiv.toRingHom
  let φ₂ : FibRing Ki N₁ M η →+* Ki := evT x hx z hz
  rw [← evalRestrictedHom_apply (Sum.elim x z) hxz]
  change φ₁ f = φ₂ f
  have hnorm_un : ∀ u : FibRing Ki N₁ M η,
      ‖(unNestRingEquiv u : IsRestricted.subring (R := Ki) (sumRadii N₁ M η))‖ ≤ ‖u‖ := by
    intro u
    refine norm_le_iff.mpr fun t => ?_
    rw [coeff_unNestRingEquiv, prod_sumRadii]
    exact (norm_coeff_mul_prod_le _ _).trans (by
      have := norm_coeff_mul_prod_le u (Finsupp.sumFinsuppEquivProdFinsupp t).2
      simpa using this)
  have hbd₁ : ∀ u : FibRing Ki N₁ M η, ‖φ₁ u‖ ≤ ‖u‖ := fun u =>
    (norm_evalRestrictedHom_le (Sum.elim x z) hxz _).trans (hnorm_un u)
  have hbd₂ : ∀ u : FibRing Ki N₁ M η, ‖φ₂ u‖ ≤ ‖u‖ := fun u =>
    norm_restrictedEval₂_le _ _ _ _ _
  have hzv : ∀ k : Fin M, φ₁ (zvar k) = φ₂ (zvar k) := fun k => by
    change evalRestrictedHom (Sum.elim x z) hxz (unNestRingEquiv (zvar k)) = evT x hx z hz (zvar k)
    rw [evT_zvar]
    have hX : unNestRingEquiv (zvar (Ki := Ki) (N₁ := N₁) (η := η) k) =
        ⟨X (Sum.inr k), isRestricted_X (sumRadii N₁ M η) (Sum.inr k)⟩ :=
      Subtype.ext (unNestRingEquiv_zvar (Ki := Ki) k)
    rw [hX, evalRestrictedHom_X]
    rfl
  have halg : ∀ r : BaseRing Ki N₁ η,
      φ₁ (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r) = evB x hx r := by
    intro r
    let ψ₁ : BaseRing Ki N₁ η →+* Ki :=
      φ₁.comp (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η))
    let ψ₂ : BaseRing Ki N₁ η →+* Ki := evB x hx
    change ψ₁ r = ψ₂ r
    have hψbd₁ : ∀ s : BaseRing Ki N₁ η, ‖ψ₁ s‖ ≤ ‖s‖ := fun s =>
      (hbd₁ _).trans (norm_algebraMap_isRestrictedSubring s).le
    have hψbd₂ : ∀ s : BaseRing Ki N₁ η, ‖ψ₂ s‖ ≤ ‖s‖ := fun s => norm_evB_le x hx s
    have hK : ∀ a : Ki, ψ₁ (algebraMap Ki (BaseRing Ki N₁ η) a) =
        ψ₂ (algebraMap Ki (BaseRing Ki N₁ η) a) := fun a => by
      rw [evB_algebraMap]
      change evalRestrictedHom (Sum.elim x z) hxz
        (unNestRingEquiv (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η)
          (algebraMap Ki (BaseRing Ki N₁ η) a))) = a
      have : unNestRingEquiv (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η)
          (algebraMap Ki (BaseRing Ki N₁ η) a)) =
          algebraMap Ki (IsRestricted.subring (R := Ki) (sumRadii N₁ M η)) a := by
        apply Subtype.ext
        rw [unNestRingEquiv_algebraMap]
        change rename Sum.inl (C a) = C a
        exact rename_C Sum.inl a
      rw [this, evalRestrictedHom_algebraMap]
    have hW : ∀ i : Fin N₁, ψ₁ (wvar i) = ψ₂ (wvar i) := fun i => by
      rw [evB_wvar]
      change evalRestrictedHom (Sum.elim x z) hxz
        (unNestRingEquiv (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (wvar i))) = x i
      have : unNestRingEquiv (algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (wvar i)) =
          ⟨X (Sum.inl i), isRestricted_X (sumRadii N₁ M η) (Sum.inl i)⟩ :=
        Subtype.ext (unNestRingEquiv_wvar i)
      rw [this, evalRestrictedHom_X]
      rfl
    refine eq_of_forall_dist_le fun δ hδ => ?_
    have hη0 : 0 ≤ η := (Fact.out : 0 < η).le
    have hfin := finite_of_isRestricted (fun _ => hη0) r.2 (by linarith : 0 < δ / 2)
    set S := hfin.toFinset
    set p : BaseRing Ki N₁ η := ∑ t ∈ S, ⟨monomial t (coeff t (r : MvPowerSeries (Fin N₁) Ki)),
      isRestricted_monomial _ t _⟩
    have hS : ‖r - p‖ ≤ δ / 2 := by
      refine norm_le_iff.mpr fun t => ?_
      have hcp : coeff t ((r - p : BaseRing Ki N₁ η) : MvPowerSeries (Fin N₁) Ki) =
          if t ∈ S then 0 else coeff t (r : MvPowerSeries (Fin N₁) Ki) := by
        rw [AddSubgroupClass.coe_sub, map_sub, AddSubmonoidClass.coe_finsetSum, map_sum]
        simp only [coeff_monomial]
        by_cases ht : t ∈ S
        · rw [if_pos ht, Finset.sum_ite_eq S t, if_pos ht, sub_self]
        · rw [if_neg ht, Finset.sum_ite_eq S t, if_neg ht, sub_zero]
      rw [hcp]
      by_cases ht : t ∈ S
      · rw [if_pos ht, norm_zero, zero_mul]; linarith
      · rw [if_neg ht]
        exact (not_le.mp (mt (Set.Finite.mem_toFinset hfin).mpr ht)).le
    have hmp : ψ₁ p = ψ₂ p := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hmt : (⟨monomial t (coeff t (r : MvPowerSeries (Fin N₁) Ki)),
          isRestricted_monomial _ t _⟩ : BaseRing Ki N₁ η) =
          algebraMap Ki (BaseRing Ki N₁ η) (coeff t (r : MvPowerSeries (Fin N₁) Ki)) *
            ∏ i ∈ t.support, wvar i ^ t i := by
        apply Subtype.ext
        rw [Subring.coe_mul, SubmonoidClass.coe_finsetProd]
        simp only [SubmonoidClass.coe_pow]
        change monomial t _ = C _ * ∏ i ∈ t.support, (X i : MvPowerSeries (Fin N₁) Ki) ^ t i
        have : monomial t (coeff t (r : MvPowerSeries (Fin N₁) Ki)) =
            C (coeff t (r : MvPowerSeries (Fin N₁) Ki)) * monomial t (1 : Ki) := by
          ext s; simp [coeff_C_mul, coeff_monomial]
        rw [this, monomial_one_eq, Finsupp.prod]
        rfl
      rw [hmt, map_mul, map_mul, hK, map_prod, map_prod]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by simp only [map_pow, hW]
    rw [dist_eq_norm]
    calc ‖ψ₁ r - ψ₂ r‖ = ‖(ψ₁ r - ψ₁ p) - (ψ₂ r - ψ₂ p)‖ := by rw [hmp]; ring_nf
      _ ≤ ‖ψ₁ r - ψ₁ p‖ + ‖ψ₂ r - ψ₂ p‖ := norm_sub_le _ _
      _ ≤ ‖r - p‖ + ‖r - p‖ := by
          rw [← map_sub, ← map_sub]
          exact add_le_add (hψbd₁ _) (hψbd₂ _)
      _ ≤ δ / 2 + δ / 2 := add_le_add hS hS
      _ = δ := by ring
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨S, hS⟩ := exists_trunc f (δ / 2) (by linarith)
  set p : FibRing Ki N₁ M η := ∑ t ∈ S, ⟨monomial t (coeff t (f : MvPowerSeries (Fin M) _)),
    isRestricted_monomial _ t _⟩
  have hmp : φ₁ p = φ₂ p := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hmt : (⟨monomial t (coeff t (f : MvPowerSeries (Fin M) _)),
        isRestricted_monomial _ t _⟩ : FibRing Ki N₁ M η) =
        algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) (coeff t (f : MvPowerSeries (Fin M) _)) *
          zmono t := by
      rw [← monomial_eq_algebraMap_mul_zmono]
    rw [hmt, map_mul, map_mul, halg, evT_algebraMap, zmono_eq_prod, map_prod, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun k _ => by simp only [map_pow, hzv]
  rw [dist_eq_norm]
  calc ‖φ₁ f - φ₂ f‖ = ‖(φ₁ f - φ₁ p) - (φ₂ f - φ₂ p)‖ := by rw [hmp]; ring_nf
    _ ≤ ‖φ₁ f - φ₁ p‖ + ‖φ₂ f - φ₂ p‖ := norm_sub_le _ _
    _ ≤ ‖f - p‖ + ‖f - p‖ := by
        rw [← map_sub, ← map_sub]
        exact add_le_add (hbd₁ _) (hbd₂ _)
    _ ≤ δ / 2 + δ / 2 := add_le_add hS hS
    _ = δ := by ring

end EvalCompat

section ImageIdeal

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki] [IsAlgClosed Ki]
variable {N₁ M : ℕ}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **The image of a finite ideal generated over `L` is analytic over `L`.** Generalizes
`MixedImage.image_eq_anSetAt` from mixed polynomial equations `liftF F` to any finite family
`gs : κ → FibRing Ki N₁ M η` with coefficients in a spherically complete subfield `L` such that
`FibRing ⧸ span (range gs)` is finite over `BaseRing`. -/
theorem image_ideal_eq_anSetAt (hnt : ∃ x : Ki, x ≠ 0 ∧ ‖x‖ ≠ 1) (L : Subfield Ki) (hL : SphComplete L)
    {κ : Type*} [Fintype κ] (η : ℝ) (hη : 0 < η)
    (gs : letI : Fact (0 < η) := ⟨hη⟩; κ → FibRing Ki N₁ M η)
    (hgsL : letI : Fact (0 < η) := ⟨hη⟩; ∀ i, CoeffInT L (gs i))
    (hfin : letI : Fact (0 < η) := ⟨hη⟩
      Module.Finite (BaseRing Ki N₁ η) (FibRing Ki N₁ M η ⧸ Ideal.span (Set.range gs)))
    (c : Fin N₁ → Ki) :
    ∃ Hs : Finset (MvPowerSeries (Fin N₁) Ki),
      (∀ h ∈ Hs, IsRestricted (fun _ => η) h) ∧
      coeffSet (Hs : Set (MvPowerSeries (Fin N₁) Ki)) ⊆ L ∧
      (∀ h ∈ Hs, letI : Fact (0 < η) := ⟨hη⟩
        ∃ r : BaseRing Ki N₁ η, (r : MvPowerSeries (Fin N₁) Ki) = h ∧
          algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) r ∈ Ideal.span (Set.range gs)) ∧
      {y | ∃ hy : y ∈ polydisc c (fun _ => η),
        ∃ z : Fin M → Ki, ∃ hz : (∀ k, ‖z k‖ ≤ 1),
          letI : Fact (0 < η) := ⟨hη⟩
          ∀ i, evT (y - c) (fun j => hy j) z hz (gs i) = 0} =
      anSetAt c (fun _ => η) Hs := by
  classical
  letI : Fact (0 < η) := ⟨hη⟩
  haveI : IsNoetherianRing (BaseRing Ki N₁ η) :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := Ki) (c := fun _ => η)
  set A := algebraMap (BaseRing Ki N₁ η) (FibRing Ki N₁ M η) with hA
  set I := Ideal.span (Set.range gs) with hI
  have hgsI : ∀ i, gs i ∈ I := fun i => Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨π, hπL, hπid, hπlin, hπn⟩ := exists_retraction L hL
  obtain ⟨S, C, hC, hgen⟩ := exists_bounded_monomial_gen hnt gs hfin
  have hgenL : ∀ x : FibRing Ki N₁ M η, CoeffInT L x → ∃ (r : S → BaseRing Ki N₁ η)
      (H : κ → FibRing Ki N₁ M η), (∀ t, CoeffInB L (r t)) ∧ (∀ i, CoeffInT L (H i)) ∧
      (∀ t, ‖r t‖ ≤ C * ‖x‖) ∧ x = ∑ t, A (r t) * zmono t.1 + ∑ i, H i * gs i := by
    intro x hx
    obtain ⟨r, H, hr, hH, hdec⟩ := hgen x
    obtain ⟨r', H', hr'L, hH'L, hr', hH', hdec'⟩ := descend_decomp L π hπL hπid hπlin hπn
      (fun t : S => zmono t.1) gs (fun t => coeffInT_zmono L _) hgsL x hx r H hdec
    exact ⟨r', H', hr'L, hH'L, fun t => (hr' t).trans (hr t), hdec'⟩
  set J : Set (BaseRing Ki N₁ η) := {r | CoeffInB L r ∧ A r ∈ I} with hJ
  obtain ⟨J₀, hJ₀J, hJ₀span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset J).mp
    (IsNoetherian.noetherian (Ideal.span J))
  have hJ₀span' : Ideal.span J = Ideal.span (J₀ : Set (BaseRing Ki N₁ η)) := hJ₀span
  refine ⟨J₀.image (fun r : BaseRing Ki N₁ η => (r : MvPowerSeries (Fin N₁) Ki)), ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hh
    exact r.2
  · rintro a ⟨h, hh, e, rfl⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
    exact (hJ₀J hr).1 e
  · intro h hh
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hh
    exact ⟨r, rfl, (hJ₀J hr).2⟩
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
      rw [SetLike.mem_coe, RingHom.mem_ker, hev]
      exact hF i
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
    set RL := subringB (N₁ := N₁) (η := η) L with hRL
    set TL := subringT (N₁ := N₁) (M := M) (η := η) L with hTL
    let fL : RL →+* TL := (A.comp RL.subtype).codRestrict TL fun r =>
      coeffInT_algebraMap L r.1 r.2
    have hfL : ∀ r : RL, ((fL r : TL) : FibRing Ki N₁ M η) = A r := fun r => rfl
    set IL : Ideal TL := I.comap TL.subtype with hIL
    let q : TL →+* TL ⧸ IL := Ideal.Quotient.mk IL
    let f : RL →+* TL ⧸ IL := q.comp fL
    let zL : S → TL := fun t => ⟨zmono t.1, coeffInT_zmono L _⟩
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
    have hφA : ∀ r : RL, φ (fL r) = evy r := fun r => congrArg (fun g => g r) hφ0
    set K := C * ∑ t, ‖φ (zL t)‖ with hK
    have hK0 : 0 ≤ K := mul_nonneg hC (Finset.sum_nonneg fun t _ => norm_nonneg _)
    have hbd : ∀ x : TL, ‖φ x‖ ≤ K * ‖(x : FibRing Ki N₁ M η)‖ := by
      intro x
      obtain ⟨r, hr, hmem⟩ := hdecL x
      have hx : φ x = ∑ t, evy (r t) * φ (zL t) := by
        have h0 := hφIL _ hmem
        rw [map_sub, sub_eq_zero, map_sum] at h0
        rw [h0]
        exact Finset.sum_congr rfl fun t _ => by rw [map_mul, hφA]
      rw [hx, hK, mul_assoc, mul_comm (∑ t, _), Finset.mul_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [norm_mul]
      calc ‖evy (r t)‖ * ‖φ (zL t)‖ ≤ (C * ‖(x : FibRing Ki N₁ M η)‖) * ‖φ (zL t)‖ :=
            mul_le_mul_of_nonneg_right ((norm_evB_le _ _ _).trans (hr t)) (norm_nonneg _)
        _ = _ := by ring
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
        rw [MvPowerSeries.norm_monomial]; simp
      have hz : ‖((⟨zvar k, hzvL k⟩ ^ (n + 1) : TL) : FibRing Ki N₁ M η)‖ ≤ 1 := by
        rw [SubmonoidClass.coe_pow]
        exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) hz1)
      have h2 : ‖ζ k‖ ^ (n + 1) ≤ K := by
        have := hbd (⟨zvar k, hzvL k⟩ ^ (n + 1))
        rw [map_pow, norm_pow] at this
        exact this.trans ((mul_le_mul_of_nonneg_left hz hK0).trans (mul_one K).le)
      linarith
    set ev := evT (M := M) (y - c) hy' ζ hζ with hev
    have hagree : ∀ x : TL, φ x = ev x := by
      have hzv : ∀ k, φ ⟨zvar k, hzvL k⟩ = ev (zvar k) := fun k => by rw [hev, evT_zvar]
      have hmono : ∀ (t : Fin M →₀ ℕ) (a : BaseRing Ki N₁ η) (ha : CoeffInB L a),
          φ ⟨A a * zmono t, TL.mul_mem (show A a ∈ TL from coeffInT_algebraMap L a ha)
            (coeffInT_zmono L t)⟩ = ev (A a * zmono t) := by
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
      have hpL : CoeffInT L p := by rw [hp']; exact TL.sum_mem fun t _ => hmemt t
      have hφp : φ ⟨p, hpL⟩ = ev p := by
        have : (⟨p, hpL⟩ : TL) = ∑ t ∈ S', (⟨_, hmemt t⟩ : TL) :=
          Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hp')
        rw [this, map_sum, hp', map_sum]
        exact Finset.sum_congr rfl fun t _ => hmono t _ (x.2 t)
      have hxp : ((x - ⟨p, hpL⟩ : TL) : FibRing Ki N₁ M η) = (x : FibRing Ki N₁ M η) - p := rfl
      have h1 : ‖φ x - φ ⟨p, hpL⟩‖ ≤ K * (δ / (K + 1)) := by
        rw [← map_sub]
        refine (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
        rw [hxp]; exact hS'
      have h2 : ‖ev x - ev p‖ ≤ δ / (K + 1) := by
        rw [← map_sub, hev]
        exact (norm_restrictedEval₂_le _ _ _ _ _).trans hS'
      rw [dist_eq_norm]
      calc ‖φ x - ev x‖ = ‖(φ x - φ ⟨p, hpL⟩) - (ev x - ev p)‖ := by rw [hφp]; ring_nf
        _ ≤ ‖φ x - φ ⟨p, hpL⟩‖ + ‖ev x - ev p‖ := norm_sub_le _ _
        _ ≤ K * (δ / (K + 1)) + δ / (K + 1) := add_le_add h1 h2
        _ = δ := by field_simp
    refine ⟨ζ, hζ, fun i => ?_⟩
    have : (⟨gs i, hgsL i⟩ : TL) ∈ IL := by
      rw [hIL, Ideal.mem_comap]
      exact hgsI i
    rw [← hagree ⟨gs i, hgsL i⟩, hφIL _ this]

end ImageIdeal

section Prime

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [CompleteSpace Ki]

/-- If `f` is in the ideal spanned by `G`, then `f` vanishes on `anSetAt c ρ G`. -/
theorem evalPS_eq_zero_of_mem_span_restricted {σ : Type*} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    [∀ i, Fact (0 < ρ i)] (G : Set (MvPowerSeries σ Ki))
    {f : IsRestricted.subring (R := Ki) ρ}
    (hf : f ∈ Ideal.span {t : IsRestricted.subring (R := Ki) ρ | (t : MvPowerSeries σ Ki) ∈ G})
    {x : σ → Ki} (hx : x ∈ anSetAt c ρ G) :
    evalPS (f : MvPowerSeries σ Ki) (x - c) = 0 := by
  have hx' : ∀ i, ‖(x - c) i‖ ≤ ρ i := fun i => hx.1 i
  rw [← evalRestrictedHom_apply (x - c) hx' f]
  have hle : Ideal.span {t : IsRestricted.subring (R := Ki) ρ | (t : MvPowerSeries σ Ki) ∈ G} ≤
      RingHom.ker (evalRestrictedHom (x - c) hx') := by
    rw [Ideal.span_le]
    intro t ht
    rw [SetLike.mem_coe, RingHom.mem_ker, evalRestrictedHom_apply]
    exact hx.2 t ht
  exact hle hf

/-- The zero set of the ideal spanned by `G` equals the zero set of `G`. -/
theorem anSetAt_span_eq {σ : Type*} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    [∀ i, Fact (0 < ρ i)] (G : Set (MvPowerSeries σ Ki))
    (hGr : ∀ g ∈ G, IsRestricted ρ g) :
    anSetAt c ρ (Subtype.val '' (Ideal.span {t : IsRestricted.subring (R := Ki) ρ |
      (t : MvPowerSeries σ Ki) ∈ G} : Set (IsRestricted.subring (R := Ki) ρ))) =
      anSetAt c ρ G := by
  ext x
  constructor
  · rintro ⟨hx, hvan⟩
    refine ⟨hx, fun g hg => ?_⟩
    exact hvan g ⟨⟨g, hGr g hg⟩, Ideal.subset_span hg, rfl⟩
  · rintro hx
    refine ⟨hx.1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact evalPS_eq_zero_of_mem_span_restricted c ρ G hf hx

set_option maxHeartbeats 800000 in
/-- A geometric component from `Rigid.exists_geomComponents_radii` spans a prime ideal. -/
theorem isPrime_span_of_geomComponent {σ : Type*} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    [∀ i, Fact (0 < ρ i)] (G : Finset (MvPowerSeries σ Ki))
    (hGr : ∀ g ∈ G, IsRestricted ρ g)
    (hne : (anSetAt c ρ (G : Set (MvPowerSeries σ Ki))).Nonempty)
    (hvan : ∀ f : MvPowerSeries σ Ki, IsRestricted ρ f →
      (∀ z ∈ anSetAt c ρ (G : Set (MvPowerSeries σ Ki)), evalPS f (z - c) = 0) →
      ∃ t ∈ Ideal.span {t : IsRestricted.subring (R := Ki) ρ |
        (t : MvPowerSeries σ Ki) ∈ (G : Set (MvPowerSeries σ Ki))}, (t : MvPowerSeries σ Ki) = f)
    (hirr : ∀ F : Finset (MvPowerSeries σ Ki), (∀ f ∈ F, IsRestricted ρ f) →
      (∀ z ∈ anSetAt c ρ (G : Set (MvPowerSeries σ Ki)), ∃ f ∈ F, evalPS f (z - c) = 0) →
      ∃ f ∈ F, ∀ z ∈ anSetAt c ρ (G : Set (MvPowerSeries σ Ki)), evalPS f (z - c) = 0) :
    (Ideal.span {t : IsRestricted.subring (R := Ki) ρ |
      (t : MvPowerSeries σ Ki) ∈ (G : Set (MvPowerSeries σ Ki))}).IsPrime := by
  classical
  set 𝔔 := Ideal.span {t : IsRestricted.subring (R := Ki) ρ |
    (t : MvPowerSeries σ Ki) ∈ (G : Set (MvPowerSeries σ Ki))}
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hne
    have h1 : (1 : IsRestricted.subring (R := Ki) ρ) ∈ 𝔔 := htop.symm ▸ Submodule.mem_top
    have := evalPS_eq_zero_of_mem_span_restricted c ρ (G : Set _) h1 hx
    rw [← evalRestrictedHom_apply (x - c) (fun i => hx.1 i), map_one] at this
    exact one_ne_zero this
  · intro f g hfg
    set F : Finset (MvPowerSeries σ Ki) := {(f : MvPowerSeries σ Ki), (g : MvPowerSeries σ Ki)}
    have hFr : ∀ h ∈ F, IsRestricted ρ h := by
      intro h hh
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> exact Subtype.property _
    have hcov : ∀ z ∈ anSetAt c ρ (G : Set (MvPowerSeries σ Ki)),
        ∃ h ∈ F, evalPS h (z - c) = 0 := by
      intro z hz
      have h0 : evalPS ((f * g : IsRestricted.subring (R := Ki) ρ) : MvPowerSeries σ Ki) (z - c) = 0 :=
        evalPS_eq_zero_of_mem_span_restricted c ρ (G : Set _) hfg hz
      have hz' : ∀ i, ‖(z - c) i‖ ≤ ρ i := fun i => hz.1 i
      let ev := evalRestrictedHom (z - c) hz'
      have hf_eq : ev f = evalPS (f : MvPowerSeries σ Ki) (z - c) := evalRestrictedHom_apply (z - c) hz' f
      have hg_eq : ev g = evalPS (g : MvPowerSeries σ Ki) (z - c) := evalRestrictedHom_apply (z - c) hz' g
      have hfg_eq : ev (f * g) = evalPS ((f * g : IsRestricted.subring (R := Ki) ρ) : MvPowerSeries σ Ki) (z - c) :=
        evalRestrictedHom_apply (z - c) hz' (f * g)
      have hmul : ev f * ev g = 0 := by rw [← map_mul, hfg_eq, h0]
      rcases mul_eq_zero.mp hmul with hf | hg
      · exact ⟨f.1, by simp [F], hf_eq ▸ hf⟩
      · exact ⟨g.1, by simp [F], hg_eq ▸ hg⟩
    obtain ⟨h, hhF, hh0⟩ := hirr F hFr hcov
    obtain ⟨t, ht, hth⟩ := hvan h (hFr h hhF) hh0
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hhF
    rcases hhF with rfl | rfl
    · left
      have hteq : t = f := by apply Subtype.ext; exact hth
      rwa [← hteq]
    · right
      have hteq : t = g := by apply Subtype.ext; exact hth
      rwa [← hteq]

end Prime

end

end ZilberPinkLowDim.RigidFibreComp
