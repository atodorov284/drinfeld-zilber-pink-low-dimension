module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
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
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
import all TauCeti.RingTheory.Huber.WeightedEval.Basic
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
set_option linter.style.haveILetI false

/-!
# Infinite affinoids contain positive-dimensional irreducible analytic pieces

`exists_irrAn_of_infinite_anZero`: if infinitely many points lie in `V(J) ⊆ B(0, R')`, then at one
of them, `z₀`, there are irreducible analytic subsets `V(𝔮) ⊆ B(z₀, r)` of dimension `≥ 1`
inside `V(J)` for arbitrarily small `r`. Proof: the points whose maximal ideal is a minimal prime
over `J` are finitely many (noetherianity); at another point `z₀`, a minimal prime `𝔭 ⊊ 𝔪_{z₀}`
gives `dim A/𝔭 ≥ 1`; equidimensionality (`exists_germ_component_proof`) gives a germ of the same
dimension at `z₀`, witnessed on small polydiscs by `exists_tate_of_ltSeries`.
Used for `lem:truncation`(a) (`Sec7Proofs.exists_irrAn_of_infinite_fibre`).
-/

universe u

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel ZilberPinkLowDim _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries

noncomputable section

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {m : ℕ}

/-- The ideal `(X_1 - x_1, …, X_m - x_m)` of the point `x`. -/
def ptIdeal (s : Fin m → ℝ) (x : Fin m → K) : Ideal (IsRestricted.subring (R := K) s) :=
  Ideal.span (Set.range fun i => tX (K := K) s i - algebraMap K _ (x i))

theorem mem_ptIdeal_iff {s : Fin m → ℝ} [∀ i, Fact (0 < s i)] (x : Fin m → K)
    (hx : ∀ i, ‖x i‖ ≤ s i) (f : IsRestricted.subring (R := K) s) :
    f ∈ ptIdeal s x ↔ evalPS (f : MvPowerSeries (Fin m) K) x = 0 := by
  constructor
  · intro hf
    have hle : ptIdeal s x ≤ RingHom.ker (restrictedEval₂ (RingHom.id K) x (fun _ => le_refl _) hx) := by
      rw [ptIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, ← evalPS_eq_restrictedEval₂]
      exact evalPS_tX_sub x hx i
    have := hle hf
    rwa [RingHom.mem_ker, ← evalPS_eq_restrictedEval₂] at this
  · exact mem_span_tX_sub x hx f

theorem ptIdeal_isPrime {s : Fin m → ℝ} [∀ i, Fact (0 < s i)] (x : Fin m → K)
    (hx : ∀ i, ‖x i‖ ≤ s i) : (ptIdeal s x).IsPrime := by
  have : ptIdeal s x = RingHom.ker (restrictedEval₂ (RingHom.id K) x (fun _ => le_refl _) hx) := by
    ext f
    rw [mem_ptIdeal_iff x hx, RingHom.mem_ker, evalPS_eq_restrictedEval₂]
  rw [this]
  exact RingHom.ker_isPrime _

theorem ptIdeal_injOn {s : Fin m → ℝ} [∀ i, Fact (0 < s i)] :
    Set.InjOn (ptIdeal (K := K) s) (polydisc 0 s) := by
  intro x hx y hy hxy
  have hx' : ∀ i, ‖x i‖ ≤ s i := fun i => by simpa using hx i
  have hy' : ∀ i, ‖y i‖ ≤ s i := fun i => by simpa using hy i
  funext i
  have hmem : tX (K := K) s i - algebraMap K _ (x i) ∈ ptIdeal s y := by
    rw [← hxy]; exact Ideal.subset_span ⟨i, rfl⟩
  rw [mem_ptIdeal_iff y hy', evalPS_eq_restrictedEval₂ _ y hy', map_sub, restrictedEval₂_algebraMap,
    tX, restrictedEval₂_X, RingHom.id_apply, sub_eq_zero] at hmem
  exact hmem.symm

/-- **An infinite affinoid has positive-dimensional irreducible pieces at all but finitely many of
its points.** If infinitely many points `F` lie in `V(J) ⊆ B(0, R')`, then at some `z₀ ∈ F` and on
arbitrarily small polydiscs `B(z₀, r)` there is an irreducible analytic subset of dimension `≥ 1`
through a point, contained in `V(J)`. -/
theorem exists_irrAn_of_infinite_anZero [IsAlgClosed K] (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1)
    {R' : ℝ} (hR'0 : 0 < R') (hR' : IsRadius K (fun _ : Fin m => R'))
    (J : Ideal (polydiscRing K (fun _ : Fin m => R'))) (F : Set (Fin m → K)) (hF : F.Infinite)
    (hFJ : F ⊆ anZeroAt 0 (fun _ => R') J) :
    ∃ z₀ ∈ F, ∀ ε : ℝ, 0 < ε → ∃ (r : ℝ) (Y : Set (Fin m → K)) (b : ℕ), 0 < r ∧ r ≤ ε ∧
      IsRadius K (fun _ : Fin m => r) ∧ 1 ≤ b ∧ IsIrrAnSubset z₀ (fun _ => r) Y b ∧
      Y.Nonempty ∧ Y ⊆ polydisc z₀ (fun _ => r) ∧ Y ⊆ anZeroAt 0 (fun _ => R') J := by
  classical
  haveI : ∀ i : Fin m, Fact (0 < (fun _ : Fin m => R') i) := fact_pos_of_isRadius hR'
  haveI : Fact (0 < R') := ⟨hR'0⟩
  set T := polydiscRing K (fun _ : Fin m => R')
  haveI : IsNoetherianRing T := (isAffinoidAlgebra_polydiscRing hR').isNoetherianRing
  have hFd : ∀ x ∈ F, ∀ i, ‖x i‖ ≤ R' := fun x hx i => by simpa using (hFJ hx).1 i
  have hJm : ∀ x ∈ F, J ≤ ptIdeal _ x := fun x hx f hf =>
    (mem_ptIdeal_iff x (hFd x hx) f).2 (by simpa using (hFJ hx).2 _ ⟨f, hf, rfl⟩)
  -- the points whose point ideal is a minimal prime over `J` are finitely many
  set B := {x ∈ F | ptIdeal (K := K) (fun _ : Fin m => R') x ∈ J.minimalPrimes}
  have hB : B.Finite := by
    refine Set.Finite.of_finite_image ?_ ((ptIdeal_injOn (K := K) (s := fun _ : Fin m => R')).mono fun x hx => ?_)
    · exact (Ideal.finite_minimalPrimes_of_isNoetherianRing T J).subset
        (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
    · intro i; simpa using hFd x hx.1 i
  obtain ⟨z₀, hz₀F, hz₀B⟩ := (hF.sdiff hB).nonempty
  haveI hz₀P := ptIdeal_isPrime (K := K) z₀ (hFd z₀ hz₀F)
  obtain ⟨𝔭, h𝔭min, h𝔭le⟩ := Ideal.exists_minimalPrimes_le (hJm z₀ hz₀F)
  have h𝔭ne : 𝔭 ≠ ptIdeal _ z₀ := fun h => hz₀B ⟨hz₀F, h ▸ h𝔭min⟩
  haveI h𝔭P : 𝔭.IsPrime := h𝔭min.1.1
  have hJ𝔭 : J ≤ 𝔭 := h𝔭min.1.2
  -- `dim T/𝔭 ≥ 1`
  have hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ 𝔭) := by
    let L : LTSeries (PrimeSpectrum T) :=
      ⟨1, ![⟨𝔭, h𝔭P⟩, ⟨ptIdeal _ z₀, hz₀P⟩], fun i => by
        fin_cases i
        exact lt_of_le_of_ne h𝔭le h𝔭ne⟩
    exact_mod_cast length_le_ringKrullDim_quotient L
  have hz₀V : z₀ ∈ anZeroAt 0 (fun _ => R') 𝔭 := by
    refine ⟨(hFJ hz₀F).1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [sub_zero]
    exact (mem_ptIdeal_iff z₀ (hFd z₀ hz₀F) f).1 (h𝔭le hf)
  obtain ⟨𝔓, h𝔓P, h𝔓ge, h𝔓dim⟩ :=
    exists_germ_component_proof hK 0 (fun _ => R') hR' 𝔭 h𝔭P z₀ hz₀V
  haveI := h𝔓P
  have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (convPS K (Fin m) ⧸ 𝔓) := by
    have h := h𝔓dim
    unfold germDim at h
    rw [h]; exact_mod_cast hdim
  obtain ⟨s, hs⟩ := Order.le_krullDim_iff.mp h1
  refine ⟨z₀, hz₀F, fun ε hε => ?_⟩
  obtain ⟨r, hr, hrε, hrad, hrdim⟩ := exists_tate_of_ltSeries hK 𝔓 (lt_min hε hR'0) s
  rw [hs] at hrdim
  have hrR : r ≤ R' := hrε.trans (min_le_right _ _)
  set 𝔮 := 𝔓.comap (tateToConv (K := K) (m := m) hr)
  haveI h𝔮P : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  haveI : ∀ i : Fin m, Fact (0 < (fun _ : Fin m => r) i) := fact_pos_of_isRadius hrad
  haveI : Fact (0 < r) := ⟨hr⟩
  -- finiteness of the dimension
  have hA : IsAffinoidAlgebra K (polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮) :=
    (isAffinoidAlgebra_polydiscRing hrad).of_surjective (Ideal.Quotient.mkₐ K 𝔮)
      (Ideal.Quotient.mkₐ_surjective K 𝔮)
  haveI : FiniteRingKrullDim (polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮) := hA.finiteRingKrullDim
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ringKrullDim (polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮) = b := by
    have h1 := ringKrullDim_lt_top (R := polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮)
    have h2 := ringKrullDim_nonneg_of_nontrivial (R := polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮)
    generalize ringKrullDim (polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮) = d at h1 h2
    induction d using WithBot.recBotCoe with
    | bot => exact absurd h2 (by simp)
    | coe d =>
      induction d using ENat.recTopCoe with
      | top => exact absurd h1 (by simp)
      | coe d => exact ⟨d, rfl⟩
  have hb1 : 1 ≤ b := by
    rw [hb] at hrdim; exact_mod_cast hrdim
  refine ⟨r, anZeroAt z₀ (fun _ => r) 𝔮, b, hr, hrε.trans (min_le_left _ _), hrad, hb1,
    ⟨𝔮, h𝔮P, hb, rfl⟩, ?_, anSetAt_subset_polydisc _ _ _, ?_⟩
  · -- a point of `V(𝔮)`
    obtain ⟨n, hn, h𝔮n⟩ := Ideal.exists_le_maximal 𝔮 h𝔮P.ne_top
    obtain ⟨a, ha, hna⟩ := exists_eq_span_of_isMaximal hrad n
    refine ⟨z₀ + a, fun i => by simpa using ha i, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have := h𝔮n hf
    rw [hna] at this
    rw [add_sub_cancel_left]
    exact (mem_ptIdeal_iff a ha f).1 this
  · intro x hx
    have hxz : ∀ i, ‖x i - z₀ i‖ ≤ r := hx.1
    have hxR : ∀ i, ‖x i - z₀ i‖ ≤ R' := fun i => (hxz i).trans hrR
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.zero_apply, sub_zero]
      calc ‖x i‖ = ‖z₀ i + (x i - z₀ i)‖ := by ring_nf
        _ ≤ max ‖z₀ i‖ ‖x i - z₀ i‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ R' := max_le (hFd z₀ hz₀F i) (hxR i)
    rintro _ ⟨f, hf, rfl⟩
    rw [sub_zero]
    set g := restrictedTranslate z₀ (hFd z₀ hz₀F) f
    have hgerm : tateIncl hR'0 (fun _ => le_rfl) g ∈ 𝔓 := by
      refine h𝔓ge (Ideal.subset_span ⟨R', hR'0, g.2, fun y hy hyp => ?_⟩)
      have hyp' : ∀ i, ‖(y - z₀) i‖ ≤ R' := hyp
      rw [coe_tateIncl, evalPS_restrictedTranslate z₀ _ f _ hyp', add_sub_cancel]
      simpa using hy.2 _ ⟨f, hJ𝔭 hf, rfl⟩
    have hres : resR hr (fun _ => hrR) g ∈ 𝔮 := by
      show tateToConv hr (resR hr (fun _ => hrR) g) ∈ 𝔓
      convert hgerm using 1
      exact Subtype.ext rfl
    have := hx.2 _ ⟨_, hres, rfl⟩
    rw [coe_restrictedRadiusHom] at this
    rw [evalPS_restrictedTranslate z₀ _ f _ (fun i => by simpa using hxR i), add_sub_cancel] at this
    exact this

end

end ZilberPinkLowDim.Rigid
