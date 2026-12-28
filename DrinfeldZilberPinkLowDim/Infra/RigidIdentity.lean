module

public import DrinfeldZilberPinkLowDim.Infra.RigidEquidim
public import DrinfeldZilberPinkLowDim.Infra.RigidGermNull
public import DrinfeldZilberPinkLowDim.Infra.RigidRename
public import DrinfeldZilberPinkLowDim.Infra.ConvNoether
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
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
# Identity theorem for prime ideals of the unit Tate algebra

`identity_of_prime` (ext-gemini-a, moved out of `RigidGeomComp.lean` by opus-zpl-leafa so that the
descent file `RigidGeomDescent.lean` can use it): if `𝔔` is a prime ideal of
`T = K⟨X_1, …, X_k⟩`, `y ∈ V(𝔔)`, and `f ∈ T` vanishes on `V(𝔔) ∩ B(y, r)` (`r > 0`), then
`f ∈ 𝔔`. Proof: Rückert's Nullstellensatz for germs and Krull's intersection theorem in the
Noetherian local ring `(T ⧸ 𝔔)_{𝔪_y}`.
-/

universe u w

namespace ZilberPinkLowDim.RigidGeomComp

open _root_.MvPowerSeries TauCeti.MvPowerSeries DenisAxSchanuel WeakZilberPink ZilberPinkLowDim
open ZilberPinkLowDim.Rigid

noncomputable section

section Identity

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Local copy of `Rigid.germIdeal_zeroSet_eq_radical` to avoid an import cycle with
`RigidStrata.lean`. -/
theorem germIdeal_zeroSet_eq_radical_local (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type*} [Fintype σ]
    (p : σ → K) {k : ℕ} (f : Fin k → convPS K σ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i, IsRestricted (fun _ => r) (f i : MvPowerSeries σ K)) :
    germIdeal p {x | x ∈ polydisc p (fun _ => r) ∧
        ∀ i, evalPS (f i : MvPowerSeries σ K) (x - p) = 0} =
      (Ideal.span (Set.range f)).radical := by
  apply le_antisymm
  · rw [germIdeal, Ideal.span_le]
    rintro g ⟨s, hs, hgs, hv⟩
    exact mem_radical_span_of_vanish hK p f hr hf g hs hgs fun x hx hxf =>
      hv x ⟨fun i => (hx i).trans (min_le_left _ _), hxf⟩
        (fun i => (hx i).trans (min_le_right _ _))
  · rw [(germIdeal_isRadical p _).radical_le_iff, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_germIdeal_of_vanish p _ (f i) r hr (hf i) fun x hx _ => hx.2 i

/-- Local copy of `Rigid.germDim_eq_of_minimal_prime` to avoid an import cycle with
`RigidStrata.lean`. -/
theorem germDim_eq_of_minimal_prime_local (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {m : ℕ} (c : Fin m → K)
    (ρ : Fin m → ℝ) (hρ : IsRadius K ρ) (𝔔 : Ideal (polydiscRing K ρ)) (h𝔔 : 𝔔.IsPrime)
    (p : Fin m → K) (hp : p ∈ anZeroAt c ρ 𝔔) :
    ∀ 𝔭 ∈ (germIdeal p (anZeroAt c ρ 𝔔)).minimalPrimes,
      germDim 𝔭 = ringKrullDim (polydiscRing K ρ ⧸ 𝔔) := by
  intro 𝔭 h𝔭
  obtain ⟨𝔔', h𝔔', hV, hdim⟩ := exists_translate c p hρ 𝔔 h𝔔 hp.1
  rw [hV] at hp h𝔭
  rw [← hdim]
  exact germDim_eq_of_minimal_centred hK p hρ 𝔔' h𝔔' hp 𝔭 h𝔭

/-- Truncation of a multivariate power series to monomials of total degree `< N`, as a
restricted series on the unit polydisc. -/
def truncPS {k : ℕ} (N : ℕ) (a : MvPowerSeries (Fin k) K) :
    polydiscRing K (fun _ : Fin k => (1 : ℝ)) :=
  let S : Finset (Fin k →₀ ℕ) :=
    (Fintype.piFinset fun _ : Fin k => Finset.range N).image Finsupp.equivFunOnFinite.symm
  ∑ ν ∈ S, if ν.degree < N then
    ⟨monomial ν (coeff ν a), isRestricted_monomial _ ν _⟩
  else 0

theorem coeff_truncPS_of_lt {k : ℕ} (N : ℕ) (a : MvPowerSeries (Fin k) K)
    {ν : Fin k →₀ ℕ} (hν : ν.degree < N) :
    coeff ν (truncPS N a : MvPowerSeries (Fin k) K) = coeff ν a := by
  classical
  have hmem : ν ∈ (Fintype.piFinset fun _ : Fin k => Finset.range N).image
      Finsupp.equivFunOnFinite.symm := by
    rw [Finset.mem_image]
    refine ⟨ν, ?_, by simp⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hle : ν i ≤ ν.degree := by
      rw [Finsupp.degree_apply]
      by_cases hi : i ∈ ν.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
    exact hle.trans_lt hν
  unfold truncPS
  rw [AddSubmonoidClass.coe_finsetSum, map_sum]
  rw [Finset.sum_eq_single ν]
  · simp [hν, coeff_monomial]
  · intro μ _ hμν
    split_ifs with hμ
    · simp [coeff_monomial, hμν.symm]
    · simp
  · intro h; exact absurd hmem h

/-- If `f ∈ T = K⟨X_1, …, X_k⟩` and `tateToConv f ∈ I · convPS` for an ideal `I` of `T`,
then `f ∈ I + (X_1, …, X_k)^N` in `T` for every `N : ℕ`. -/
theorem mem_sup_span_tX_pow_of_mem_map_tateToConv {k : ℕ}
    (I : Ideal (polydiscRing K (fun _ : Fin k => (1 : ℝ))))
    (f : polydiscRing K (fun _ : Fin k => (1 : ℝ)))
    (hf : tateToConv (one_pos (α := ℝ)) f ∈ I.map (tateToConv (one_pos (α := ℝ)))) (N : ℕ) :
    f ∈ I ⊔ (Ideal.span (Set.range (tX (K := K) (fun _ : Fin k => (1 : ℝ))))) ^ N := by
  classical
  haveI : IsNoetherianRing (polydiscRing K (fun _ : Fin k => (1 : ℝ))) :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K) (c := fun _ => (1 : ℝ))
  -- Use `Submodule.span_induction` on `I.map tateToConv`.
  have hgen : ∀ x ∈ I.map (tateToConv (one_pos (α := ℝ))),
      ∃ (n : ℕ) (a : Fin n → convPS K (Fin k))
        (g : Fin n → polydiscRing K (fun _ : Fin k => (1 : ℝ))),
        (∀ i, g i ∈ I) ∧ x = ∑ i, a i * tateToConv (one_pos (α := ℝ)) (g i) := by
    intro x hx
    rw [show I.map (tateToConv (one_pos (α := ℝ))) =
        Submodule.span (convPS K (Fin k))
          (tateToConv (one_pos (α := ℝ)) '' (I : Set _)) from rfl] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact ⟨1, fun _ => 1, fun _ => g, fun _ => hg, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n₁, a₁, g₁, hg₁, hx⟩ := hx
      obtain ⟨n₂, a₂, g₂, hg₂, hy⟩ := hy
      refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases g₁ g₂, fun i => ?_, ?_⟩
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hg₁ j
        · simpa using hg₂ j
      · rw [Fin.sum_univ_add]
        simp [hx, hy]
    | smul c x _ hx =>
      obtain ⟨n, a, g, hg, hx⟩ := hx
      refine ⟨n, fun i => c * a i, g, hg, ?_⟩
      rw [smul_eq_mul, hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨n, a, g, hgI, hfeq⟩ := hgen _ hf
  let p : Fin n → polydiscRing K (fun _ : Fin k => (1 : ℝ)) :=
    fun i => truncPS N (a i : MvPowerSeries (Fin k) K)
  let r : polydiscRing K (fun _ : Fin k => (1 : ℝ)) := f - ∑ i, p i * g i
  have hr : r ∈ (Ideal.span (Set.range (tX (K := K) (fun _ : Fin k => (1 : ℝ))))) ^ N := by
    rw [mem_span_tX_pow_iff (fun _ => one_pos) N r]
    intro ν hν
    have hcoeff_eq : coeff ν (f : MvPowerSeries (Fin k) K) =
        coeff ν ((∑ i, a i * tateToConv (one_pos (α := ℝ)) (g i) : convPS K (Fin k)) :
          MvPowerSeries (Fin k) K) := by
      have := congrArg (fun x : convPS K (Fin k) => coeff ν (x : MvPowerSeries (Fin k) K)) hfeq
      exact this
    rw [show (r : MvPowerSeries (Fin k) K) = (f : MvPowerSeries (Fin k) K) -
      ∑ i, (p i : MvPowerSeries (Fin k) K) * (g i : MvPowerSeries (Fin k) K) by
      simp [r, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]]
    rw [map_sub, hcoeff_eq, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Subring.coe_mul, coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have hp_lt : pq.1.degree < N := by
      have hadd : pq.1 + pq.2 = ν := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
      have hle : pq.1.degree ≤ ν.degree := by
        rw [← hadd, map_add]
        exact Nat.le_add_right _ _
      exact hle.trans_lt hν
    change coeff pq.1 (a i : MvPowerSeries (Fin k) K) * coeff pq.2 (g i : MvPowerSeries (Fin k) K) -
      coeff pq.1 (truncPS N (a i : MvPowerSeries (Fin k) K) : MvPowerSeries (Fin k) K) *
        coeff pq.2 (g i : MvPowerSeries (Fin k) K) = 0
    rw [coeff_truncPS_of_lt N (a i : MvPowerSeries (Fin k) K) hp_lt, sub_self]
  have hsumI : ∑ i, p i * g i ∈ I := Ideal.sum_mem I fun i _ => I.mul_mem_left _ (hgI i)
  have hf_split : f = ∑ i, p i * g i + r := by simp [r]
  rw [hf_split]
  exact Submodule.add_mem_sup hsumI hr

/-- **Identity theorem for prime ideals of the unit Tate algebra** (elementary, zero excellence!).
If `𝔔` is a prime ideal of `T = K⟨X_1, …, X_k⟩`, `y ∈ V(𝔔)`, and `f ∈ T` vanishes on
`V(𝔔) ∩ B(y, r)` (`r > 0`), then `f ∈ 𝔔`. -/
theorem identity_of_prime (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {k : ℕ}
    (𝔔 : Ideal (polydiscRing K (fun _ : Fin k => (1 : ℝ)))) (h𝔔 : 𝔔.IsPrime)
    (f : polydiscRing K (fun _ : Fin k => (1 : ℝ)))
    (y : Fin k → K) (hy : y ∈ anZeroAt 0 (fun _ => (1 : ℝ)) 𝔔) {r : ℝ} (hr : 0 < r)
    (hvan : ∀ z ∈ anZeroAt 0 (fun _ => (1 : ℝ)) 𝔔, z ∈ polydisc y (fun _ => r) →
      evalPS (f : MvPowerSeries (Fin k) K) z = 0) :
    f ∈ 𝔔 := by
  classical
  haveI : ∀ i : Fin k, Fact (0 < (fun _ : Fin k => (1 : ℝ)) i) := fun _ => ⟨one_pos⟩
  let T := polydiscRing K (fun _ : Fin k => (1 : ℝ))
  haveI : IsNoetherianRing T :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K) (c := fun _ => (1 : ℝ))
  -- Translate `y` to `0` so we work at the origin.
  have hya : ∀ i, ‖y i‖ ≤ (fun _ : Fin k => (1 : ℝ)) i := fun i => by simpa using hy.1 i
  have hnya : ∀ i, ‖(-y) i‖ ≤ (fun _ : Fin k => (1 : ℝ)) i := fun i => by simpa using hya i
  let τ : T ≃+* T := restrictedTranslateEquiv y hya
  let 𝔔' : Ideal T := 𝔔.map τ.toRingHom
  let f' : T := τ f
  have h𝔔' : 𝔔'.IsPrime := Ideal.map_isPrime_of_equiv τ
  have h0V : (0 : Fin k → K) ∈ anZeroAt 0 (fun _ => (1 : ℝ)) 𝔔' := by
    refine ⟨fun i => by simp, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨g₀, hg₀, rfl⟩ := (Ideal.mem_map_iff_of_surjective τ.toRingHom τ.surjective).mp hg
    rw [sub_zero]
    change evalPS ((restrictedTranslateEquiv y hya g₀ : T) : MvPowerSeries (Fin k) K) 0 = 0
    rw [coe_restrictedTranslateEquiv, evalPS_restrictedTranslate y hya g₀ 0 (fun _ => by simp),
      add_zero]
    have := hy.2 g₀ ⟨g₀, hg₀, rfl⟩
    rwa [sub_zero] at this
  have hvan' : ∀ z ∈ anZeroAt 0 (fun _ => (1 : ℝ)) 𝔔', z ∈ polydisc 0 (fun _ => r) →
      evalPS (f' : MvPowerSeries (Fin k) K) z = 0 := by
    intro z hz hzr
    change evalPS ((restrictedTranslateEquiv y hya f : T) : MvPowerSeries (Fin k) K) z = 0
    rw [coe_restrictedTranslateEquiv, evalPS_restrictedTranslate y hya f z (fun i => by simpa using hz.1 i)]
    refine hvan (y + z) ?_ ?_
    · refine ⟨fun i => ?_, ?_⟩
      · change ‖(y + z) i - 0‖ ≤ 1
        rw [sub_zero, Pi.add_apply]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hya i) (by simpa using hz.1 i))
      · rintro _ ⟨g, hg, rfl⟩
        rw [sub_zero]
        have hg' : τ g ∈ 𝔔' := Ideal.mem_map_of_mem _ hg
        have h0 := hz.2 (τ g) ⟨τ g, hg', rfl⟩
        rw [sub_zero] at h0
        change evalPS ((restrictedTranslateEquiv y hya g : T) : MvPowerSeries (Fin k) K) z = 0 at h0
        rw [coe_restrictedTranslateEquiv,
          evalPS_restrictedTranslate y hya g z (fun i => by simpa using hz.1 i)] at h0
        exact h0
    · intro i
      have := hzr i
      simpa [add_sub_cancel_left] using this
  -- Choose `s = min r 1 > 0` so `B(0, s) ⊆ B(0, 1) ∩ B(0, r)` and apply Rückert's Nullstellensatz.
  have hs0 : 0 < min r 1 := lt_min hr one_pos
  have hs1 : min r 1 ≤ 1 := min_le_right _ _
  have hsr : min r 1 ≤ r := min_le_left _ _
  -- Get finite generators of `𝔔'`
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian 𝔔'
  let gs : Fin S.card → convPS K (Fin k) :=
    fun i => tateToConv (one_pos (α := ℝ)) (S.equivFin.symm i : T)
  have hgs_res : ∀ i, IsRestricted (fun _ => min r 1) (gs i : MvPowerSeries (Fin k) K) := fun i =>
    isRestricted_of_le (S.equivFin.symm i : T).2 (fun _ => hs0.le) (fun _ => hs1)
  have hspan_conv : Ideal.span (Set.range gs) = 𝔔'.map (tateToConv (one_pos (α := ℝ))) := by
    rw [show 𝔔' = Ideal.span (S : Set T) from hS.symm, Ideal.map_span]
    refine congrArg Ideal.span (Set.ext fun x => ?_)
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨(S.equivFin.symm i : T), (S.equivFin.symm i).2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨S.equivFin ⟨t, ht⟩, by simp [gs]⟩
  -- `tateToConv f' ∈ germIdeal 0 {x ∈ B(0, s) | ∀ i, gs i x = 0} = (𝔔' · convPS).radical`
  have hf_germ : tateToConv (one_pos (α := ℝ)) f' ∈
      germIdeal 0 {x | x ∈ polydisc 0 (fun _ => min r 1) ∧
        ∀ i, evalPS (gs i : MvPowerSeries (Fin k) K) (x - 0) = 0} := by
    refine mem_germIdeal_of_vanish 0 _ _ (min r 1) hs0
      (isRestricted_of_le f'.2 (fun _ => hs0.le) (fun _ => hs1)) ?_
    rintro z ⟨hzs, hzgs⟩ _
    rw [sub_zero]
    refine hvan' z ⟨fun i => (by simpa using (hzs i).trans hs1), ?_⟩
      (fun i => (hzs i).trans hsr)
    rintro _ ⟨g, hg, rfl⟩
    rw [sub_zero]
    have hgS : g ∈ Ideal.span (S : Set T) := by
      show g ∈ Submodule.span T (S : Set T)
      rw [hS]; exact hg
    have hle : Ideal.span (S : Set T) ≤
        RingHom.ker (restrictedEval₂ (RingHom.id K) z (fun _ => le_refl _) (fun i => (by simpa using (hzs i).trans hs1))) := by
      rw [Ideal.span_le]
      intro t ht
      rw [SetLike.mem_coe, RingHom.mem_ker, ← evalPS_eq_restrictedEval₂]
      have := hzgs (S.equivFin ⟨t, ht⟩)
      rw [sub_zero] at this
      have heq : gs (S.equivFin ⟨t, ht⟩) = tateToConv (one_pos (α := ℝ)) t := by
        simp [gs]
      rw [heq] at this
      exact this
    rw [evalPS_eq_restrictedEval₂]
    exact hle hgS
  rw [germIdeal_zeroSet_eq_radical_local hK 0 gs hs0 hgs_res, hspan_conv] at hf_germ
  obtain ⟨m, hm⟩ := hf_germ
  rw [← map_pow] at hm
  -- By truncation, `(f')^m ∈ 𝔔' ⊔ 𝔪_0^N` for every `N : ℕ`.
  set 𝔪0 : Ideal T := Ideal.span (Set.range (tX (K := K) (fun _ : Fin k => (1 : ℝ)))) with h𝔪0
  have h𝔔'_le : 𝔔' ≤ 𝔪0 := by
    intro g hg
    have h0 := h0V.2 g ⟨g, hg, rfl⟩
    rw [sub_zero] at h0
    have := (mem_span_tX_pow_iff (fun _ => one_pos) 1 g).mpr fun ν hν => by
      have hν0 : ν = 0 := by
        ext i
        have hle : ν i ≤ ν.degree := by
          rw [Finsupp.degree_apply]
          by_cases hi : i ∈ ν.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
        have h0i : ν i = 0 := by omega
        exact h0i
      subst hν0
      simpa [evalPS_zero'] using h0
    simpa [pow_one] using this
  have h𝔪0_prime : 𝔪0.IsPrime := by
    have heq : 𝔪0 = RingHom.ker (restrictedEval₂ (RingHom.id K) (0 : Fin k → K)
        (fun _ => le_refl _) (fun _ => by simp)) := by
      ext g
      rw [RingHom.mem_ker, ← evalPS_eq_restrictedEval₂, evalPS_zero']
      constructor
      · intro hg
        have := (mem_span_tX_pow_iff (fun _ => one_pos) 1 g).mp (by simpa [pow_one] using hg) 0
          (by simp)
        exact this
      · intro h0
        have := (mem_span_tX_pow_iff (fun _ => one_pos) 1 g).mpr fun ν hν => by
          have hν0 : ν = 0 := by
            ext i
            have hle : ν i ≤ ν.degree := by
              rw [Finsupp.degree_apply]
              by_cases hi : i ∈ ν.support
              · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
              · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
            have h0i : ν i = 0 := by omega
            exact h0i
          subst hν0
          exact h0
        simpa [pow_one] using this
    rw [heq]
    exact RingHom.ker_isPrime _
  -- Pass to the Noetherian local ring `A = (T ⧸ 𝔔')_{𝔪0}` and apply Krull's intersection theorem.
  letI : 𝔪0.IsPrime := h𝔪0_prime
  set 𝔪A : Ideal (T ⧸ 𝔔') := 𝔪0.map (Ideal.Quotient.mk 𝔔') with h𝔪A
  have h𝔪A_prime : 𝔪A.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      rw [show RingHom.ker (Ideal.Quotient.mk 𝔔') = 𝔔' from Ideal.mk_ker]; exact h𝔔'_le)
  letI : 𝔪A.IsPrime := h𝔪A_prime
  have hmem_loc : ∀ N : ℕ,
      algebraMap (T ⧸ 𝔔') (Localization.AtPrime 𝔪A) (Ideal.Quotient.mk 𝔔' (f' ^ m)) ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪A)) ^ N := by
    intro N
    have hN : f' ^ m ∈ 𝔔' ⊔ 𝔪0 ^ N := mem_sup_span_tX_pow_of_mem_map_tateToConv 𝔔' (f' ^ m) hm N
    obtain ⟨g, hg, h, hh, hgh⟩ := Submodule.mem_sup.mp hN
    have hq : Ideal.Quotient.mk 𝔔' (f' ^ m) ∈ 𝔪A ^ N := by
      rw [← hgh, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hg, zero_add, h𝔪A, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hh
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hq
  have hbot : algebraMap (T ⧸ 𝔔') (Localization.AtPrime 𝔪A) (Ideal.Quotient.mk 𝔔' (f' ^ m)) = 0 := by
    have hmem : algebraMap (T ⧸ 𝔔') (Localization.AtPrime 𝔪A) (Ideal.Quotient.mk 𝔔' (f' ^ m)) ∈
        ⨅ N : ℕ, (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪A)) ^ N :=
      Ideal.mem_iInf.mpr hmem_loc
    have hinf : (⨅ N : ℕ, (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪A)) ^ N) = ⊥ := by
      haveI : IsNoetherianRing (Localization.AtPrime 𝔪A) :=
        IsLocalization.isNoetherianRing 𝔪A.primeCompl _ inferInstance
      exact Ideal.iInf_pow_eq_bot_of_isLocalRing (R := Localization.AtPrime 𝔪A)
        (I := IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪A))
        (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    change algebraMap (T ⧸ 𝔔') (Localization.AtPrime 𝔪A) (Ideal.Quotient.mk 𝔔' (f' ^ m)) = 0
    rw [← Submodule.mem_bot (R := Localization.AtPrime 𝔪A), ← hinf]
    exact hmem
  haveI : IsDomain (T ⧸ 𝔔') := Ideal.Quotient.isDomain 𝔔'
  have hinj : Function.Injective (algebraMap (T ⧸ 𝔔') (Localization.AtPrime 𝔪A)) :=
    IsLocalization.injective (Localization.AtPrime 𝔪A) 𝔪A.primeCompl_le_nonZeroDivisors
  have hf'm_zero : Ideal.Quotient.mk 𝔔' (f' ^ m) = 0 := hinj (by rwa [map_zero])
  have hf'm_mem : f' ^ m ∈ 𝔔' := Ideal.Quotient.eq_zero_iff_mem.mp hf'm_zero
  have hf'_mem : f' ∈ 𝔔' := h𝔔'.mem_of_pow_mem m hf'm_mem
  have hmemf : τ.symm f' ∈ 𝔔 := by
    obtain ⟨g, hg, hgt⟩ := (Ideal.mem_map_iff_of_surjective τ.toRingHom τ.surjective).mp hf'_mem
    have : g = τ.symm f' := τ.injective (by simpa using hgt)
    exact this ▸ hg
  exact (τ.symm_apply_apply f) ▸ hmemf

end Identity

end

end ZilberPinkLowDim.RigidGeomComp
