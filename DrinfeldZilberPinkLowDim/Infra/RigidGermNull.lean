module

public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Infra.RigidEquidim
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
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
# Germ Nullstellensatz and equidimensionality of the germs of an irreducible affinoid

Inputs (2) and (4) of `ZilberPinkLowDim.Infra.RigidStrata`. `K` is complete, algebraically closed,
with a nontrivial absolute value.

* `germIdeal_isRadical`: germ ideals are radical.
* `mem_radical_span_of_vanish`: a convergent series vanishing near `p` on the common zero set of
  `f_1, …, f_k` lies in the radical of `(f_1, …, f_k) K{x - p}`. Proof: on a small polydisc
  `B(p, t)`, `t ∈ |K^×|`, everything is restricted, and the affinoid Nullstellensatz
  (`mem_radical_of_forall_anZeroAt`, Jacobson property of Tate algebras) applies; map back along
  `K⟨X/t⟩ → K{X}`. General finite index types by renaming to `Fin m`.
* `germDim_eq_of_minimal_centred`: every irreducible germ at `p` of `V(𝔔)`, `𝔔` prime, has
  dimension `d = dim K⟨X/ρ⟩/𝔔`. Proof: `≤` is `germDim_le_of_germIdeal_le`. If a minimal prime
  `𝔭₁` of the germ ideal `I` had dimension `< d`, pick `g` in the other minimal primes but not in
  `𝔭₁` (prime avoidance), so `g 𝔭₁ ⊆ I` (`I` is radical). On a small polydisc `B_r` let
  `Q₁ = 𝔭₁ ∩ B_r`, so `dim B_r/Q₁ ≤ dim 𝔭₁ < d` (lower bound `exists_germ_component_centred`
  for `Q₁`, whose germ ideal contains `𝔭₁`). Near `p` there is `q ∈ V(𝔔)` with `g(q) ≠ 0`;
  near `q`, `V(𝔔) ⊆ V(Q₁)` off `g = 0`, so the germ ideal of `V(Q₁)` at `q` lies in a germ `P` of
  `V(𝔔)` at `q` of dimension `d` (`exists_germ_component_proof`, `g` being a unit at `q`), and the
  upper bound at `q` gives `d ≤ dim B_r/Q₁`, a contradiction.
-/

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel ZilberPinkLowDim _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-! ## Germ ideals are radical -/

theorem evalPS_one_series {σ : Type*} (v : σ → K) : evalPS (1 : MvPowerSeries σ K) v = 1 := by
  rw [← MvPolynomial.coe_one, evalPS_coe_poly', map_one]

theorem evalPS_pow_of_isRestricted {σ : Type*} [Fintype σ] {r : ℝ} {f : MvPowerSeries σ K}
    (hf : IsRestricted (fun _ => r) f) (v : σ → K) (hv : ∀ i, ‖v i‖ ≤ r) (n : ℕ) :
    evalPS (f ^ n) v = evalPS f v ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, evalPS_one_series]
  | succ n ih =>
    have hfn : IsRestricted (fun _ => r) (f ^ n) :=
      Subring.pow_mem (IsRestricted.subring (R := K) (fun _ : σ => r)) hf n
    rw [pow_succ, evalPS_mul_of_isRestricted hfn hf v hv, ih, pow_succ]

/-- **Germ ideals are radical.** -/
theorem germIdeal_isRadical {σ : Type*} [Fintype σ] (p : σ → K) (S : Set (σ → K)) :
    (germIdeal p S).IsRadical := by
  rintro g ⟨n, hn⟩
  obtain ⟨ρ, hρ, -, hv⟩ := eval_vanish_of_mem_germIdeal p S hn
  obtain ⟨s, hs, hgs⟩ := g.2
  have ht : 0 < min ρ s := lt_min hρ hs
  have hgt : IsRestricted (fun _ => min ρ s) (g : MvPowerSeries σ K) :=
    isRestricted_of_le hgs (fun _ => ht.le) (fun _ => min_le_right _ _)
  refine mem_germIdeal_of_vanish p S g _ ht hgt fun x hx hxp => ?_
  have h := hv x hx (fun i => (hxp i).trans (min_le_left _ _))
  rw [SubmonoidClass.coe_pow, evalPS_pow_of_isRestricted hgt (x - p) (fun i => hxp i)] at h
  exact (pow_eq_zero_iff'.mp h).1

/-- Germ dimension is antitone. -/
theorem germDim_antitone {σ : Type*} {𝔭 𝔮 : Ideal (convPS K σ)} (h : 𝔭 ≤ 𝔮) :
    germDim 𝔮 ≤ germDim 𝔭 :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

variable [IsAlgClosed K]

/-! ## The germ Nullstellensatz -/

/-- **Germ Nullstellensatz, `Fin m` form.** -/
theorem mem_radical_span_of_vanish_fin (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {m : ℕ}
    (p : Fin m → K) {k : ℕ} (f : Fin k → convPS K (Fin m)) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i, IsRestricted (fun _ => r) (f i : MvPowerSeries (Fin m) K))
    (g : convPS K (Fin m)) {s : ℝ} (hs : 0 < s)
    (hg : IsRestricted (fun _ => s) (g : MvPowerSeries (Fin m) K))
    (hv : ∀ x : Fin m → K, x ∈ polydisc p (fun _ => min r s) →
      (∀ i, evalPS (f i : MvPowerSeries (Fin m) K) (x - p) = 0) →
      evalPS (g : MvPowerSeries (Fin m) K) (x - p) = 0) :
    g ∈ (Ideal.span (Set.range f)).radical := by
  obtain ⟨b, hb0, hb⟩ := exists_radius_le hK (lt_min hr hs)
  have ht0 : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have htr : ‖b‖ ≤ r := hb.trans (min_le_left _ _)
  have hts : ‖b‖ ≤ s := hb.trans (min_le_right _ _)
  have hρ : IsRadius K (fun _ : Fin m => ‖b‖) := fun _ => ⟨b, hb0, rfl⟩
  let f' : Fin k → polydiscRing K (fun _ : Fin m => ‖b‖) := fun i =>
    ⟨f i, isRestricted_of_le (hf i) (fun _ => ht0.le) (fun _ => htr)⟩
  let g' : polydiscRing K (fun _ : Fin m => ‖b‖) :=
    ⟨g, isRestricted_of_le hg (fun _ => ht0.le) (fun _ => hts)⟩
  have hg' : g' ∈ (Ideal.span (Set.range f')).radical := by
    refine mem_radical_of_forall_anZeroAt p hρ _ g' fun x hx => ?_
    refine hv x (fun i => (hx.1 i).trans hb) fun i => ?_
    exact hx.2 _ ⟨f' i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
  obtain ⟨n, hn⟩ := hg'
  refine ⟨n, ?_⟩
  have := Ideal.mem_map_of_mem (tateToConv (K := K) (m := m) ht0) hn
  rw [map_pow, Ideal.map_span, ← Set.range_comp] at this
  have e1 : tateToConv (K := K) (m := m) ht0 g' = g := Subtype.ext rfl
  have e2 : (tateToConv (K := K) (m := m) ht0) ∘ f' = f := funext fun i => Subtype.ext rfl
  rwa [e1, e2] at this

theorem renameConv_symm_apply {σ τ : Type*} (e : σ ≃ τ) (u : convPS K σ) :
    renameConv (K := K) e.symm.toEmbedding (renameConv e.toEmbedding u) = u := by
  apply Subtype.ext
  show MvPowerSeries.rename e.symm.toEmbedding (MvPowerSeries.rename e.toEmbedding
    (u : MvPowerSeries σ K)) = u
  rw [MvPowerSeries.rename_rename]
  have : (⇑e.symm.toEmbedding ∘ ⇑e.toEmbedding) = id := by
    funext a; simp
  have key : ∀ (φ : σ → σ) [Filter.TendstoCofinite φ], φ = id →
      MvPowerSeries.rename φ (u : MvPowerSeries σ K) = u := by
    rintro φ _ rfl
    rw [MvPowerSeries.rename_id]; rfl
  exact key _ this

/-- **Germ Nullstellensatz** (any finite index type). -/
theorem mem_radical_span_of_vanish (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type*} [Fintype σ]
    (p : σ → K) {k : ℕ} (f : Fin k → convPS K σ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ i, IsRestricted (fun _ => r) (f i : MvPowerSeries σ K))
    (g : convPS K σ) {s : ℝ} (hs : 0 < s)
    (hg : IsRestricted (fun _ => s) (g : MvPowerSeries σ K))
    (hv : ∀ x : σ → K, x ∈ polydisc p (fun _ => min r s) →
      (∀ i, evalPS (f i : MvPowerSeries σ K) (x - p) = 0) →
      evalPS (g : MvPowerSeries σ K) (x - p) = 0) :
    g ∈ (Ideal.span (Set.range f)).radical := by
  set e := Fintype.equivFin σ
  let R := renameConv (K := K) e.toEmbedding
  let R' := renameConv (K := K) e.symm.toEmbedding
  have hRR : ∀ u, R' (R u) = u := renameConv_symm_apply e
  have hev : ∀ (u : convPS K σ) (y : Fin (Fintype.card σ) → K),
      evalPS ((R u : convPS K _) : MvPowerSeries _ K) (y - p ∘ e.symm) =
        evalPS (u : MvPowerSeries σ K) (y ∘ e - p) := fun u y => by
    show evalPS (MvPowerSeries.rename e.toEmbedding (u : MvPowerSeries σ K)) _ = _
    rw [evalPS_rename_emb]
    congr 1
    funext i
    simp
  obtain ⟨n, hn⟩ := mem_radical_span_of_vanish_fin hK (p ∘ e.symm) (fun i => R (f i)) hr
    (fun i => isRestricted_rename _ (hf i)) (R g) hs (isRestricted_rename _ hg)
    (fun y hy hyf => by
      rw [hev]
      refine hv (y ∘ e) (fun i => by simpa using hy (e i)) fun i => ?_
      rw [← hev]
      exact hyf i)
  refine ⟨n, ?_⟩
  have := Ideal.mem_map_of_mem R' hn
  rw [map_pow, hRR, Ideal.map_span, ← Set.range_comp] at this
  have e2 : R' ∘ (fun i => R (f i)) = f := funext fun i => hRR _
  rwa [e2] at this

/-! ## Equidimensionality of the germs of an irreducible affinoid -/

set_option maxHeartbeats 1000000 in
/-- **All irreducible germs of an irreducible affinoid have full dimension** (centred form). -/
theorem germDim_eq_of_minimal_centred (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) {m : ℕ}
    (p : Fin m → K) {ρ : Fin m → ℝ} (hρ : IsRadius K ρ) (𝔔 : Ideal (polydiscRing K ρ))
    (h𝔔 : 𝔔.IsPrime) (hp : p ∈ anZeroAt p ρ 𝔔) (𝔭₁ : Ideal (convPS K (Fin m)))
    (h𝔭₁ : 𝔭₁ ∈ (germIdeal p (anZeroAt p ρ 𝔔)).minimalPrimes) :
    germDim 𝔭₁ = ringKrullDim (polydiscRing K ρ ⧸ 𝔔) := by
  classical
  set V := anZeroAt p ρ 𝔔 with hV
  set I := germIdeal p V with hI
  haveI : IsNoetherianRing (convPS K (Fin m)) := convPS_isNoetherianRing_of_finite
  have hprime : 𝔭₁.IsPrime := h𝔭₁.1.1
  haveI := hprime
  have hI𝔭 : I ≤ 𝔭₁ := h𝔭₁.1.2
  refine le_antisymm (germDim_le_of_germIdeal_le hK p hρ 𝔔 h𝔔 𝔭₁ hprime hI𝔭) ?_
  by_contra hlt
  push Not at hlt
  -- an element in the other minimal primes but not in `𝔭₁`
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨g, hgmem, hg𝔭⟩ : ∃ g, (∀ 𝔭 ∈ I.minimalPrimes, 𝔭 ≠ 𝔭₁ → g ∈ 𝔭) ∧ g ∉ 𝔭₁ := by
    set s := (hfin.sdiff (t := {𝔭₁})).toFinset with hs
    have hns : ¬ s.inf id ≤ 𝔭₁ := by
      intro hle
      obtain ⟨𝔭, h𝔭s, h𝔭le⟩ := (Ideal.IsPrime.inf_le' hprime).mp hle
      rw [hs, Set.Finite.mem_toFinset] at h𝔭s
      exact h𝔭s.2 (le_antisymm h𝔭le (h𝔭₁.2 h𝔭s.1.1 h𝔭le))
    obtain ⟨g, hg1, hg2⟩ := Set.not_subset.mp hns
    refine ⟨g, fun 𝔭 h𝔭 hne => ?_, hg2⟩
    have h𝔭s : 𝔭 ∈ s := by
      rw [hs, Set.Finite.mem_toFinset]
      exact ⟨h𝔭, hne⟩
    exact (Finset.inf_le (f := id) h𝔭s) hg1
  have hgI : ∀ f ∈ 𝔭₁, g * f ∈ I := fun f hf => by
    have : g * f ∈ I.radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.mpr fun 𝔭 h𝔭 => ?_
      by_cases hne : 𝔭 = 𝔭₁
      · subst hne; exact Ideal.mul_mem_left _ _ hf
      · exact Ideal.mul_mem_right _ _ (hgmem 𝔭 h𝔭 hne)
    exact (germIdeal_isRadical p V) this
  -- generators of `𝔭₁` and a small radius `r ∈ |K^×|`
  obtain ⟨t, h, hspan⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian 𝔭₁)
  have hρ0 : ∀ i, 0 < ρ i := fun i => (fact_pos_of_isRadius hρ i).out
  obtain ⟨rρ, hrρ0, hrρ⟩ := exists_pos_le ρ hρ0
  choose rh hrh0 hrh using fun j => (h j).2
  obtain ⟨rH, hrH0, hrH⟩ := exists_pos_le rh hrh0
  obtain ⟨sg, hsg0, hsg⟩ := g.2
  obtain ⟨b, hb0, hb⟩ := exists_radius_le hK (lt_min (lt_min hrρ0 hrH0) hsg0)
  obtain ⟨r, hrb⟩ : ∃ r : ℝ, ‖b‖ = r := ⟨_, rfl⟩
  rw [hrb] at hb
  have hr0 : 0 < r := hrb ▸ norm_pos_iff.mpr hb0
  have hrρ' : ∀ i, r ≤ ρ i := fun i => (hb.trans ((min_le_left _ _).trans (min_le_left _ _))).trans
    (hrρ i)
  have hrh' : ∀ j, IsRestricted (fun _ => r) (h j : MvPowerSeries (Fin m) K) := fun j =>
    isRestricted_of_le (hrh j) (fun _ => hr0.le)
      (fun _ => (hb.trans ((min_le_left _ _).trans (min_le_right _ _))).trans (hrH j))
  have hgr : IsRestricted (fun _ => r) (g : MvPowerSeries (Fin m) K) :=
    isRestricted_of_le hsg (fun _ => hr0.le) (fun _ => hb.trans (min_le_right _ _))
  have hρr : IsRadius K (fun _ : Fin m => r) := fun _ => ⟨b, hb0, hrb⟩
  set Q1 : Ideal (polydiscRing K (fun _ : Fin m => r)) := 𝔭₁.comap (tateToConv hr0) with hQ1def
  haveI hQ1 : Q1.IsPrime := Ideal.comap_isPrime _ _
  -- `dim B_r/Q₁ ≤ dim 𝔭₁`
  have hdimQ1 : ringKrullDim (polydiscRing K (fun _ : Fin m => r) ⧸ Q1) ≤ germDim 𝔭₁ := by
    have hp1 : p ∈ anZeroAt p (fun _ => r) Q1 := by
      refine ⟨fun i => by simp [hr0.le], ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      rw [sub_self, evalPS_zero']
      exact constantCoeff_eq_zero_of_mem_prime (𝔭 := 𝔭₁) hf
    obtain ⟨𝔭', h𝔭', hle, hge⟩ := exists_germ_component_centred hK p hρr Q1 hQ1 hp1
    refine hge.trans (germDim_antitone ?_)
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hjQ : (⟨h j, hrh' j⟩ : polydiscRing K (fun _ : Fin m => r)) ∈ Q1 := by
      show tateToConv hr0 ⟨h j, hrh' j⟩ ∈ 𝔭₁
      rw [← hspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact hle (map_tateIncl_le_germIdeal p Q1 hr0 (fun _ => le_rfl)
      (Ideal.mem_map_of_mem _ hjQ))
  -- generators of `Q₁` and the radius `r''`
  haveI : IsNoetherianRing (polydiscRing K (fun _ : Fin m => r)) :=
    (isAffinoidAlgebra_polydiscRing hρr).isNoetherianRing
  obtain ⟨u, fq, hfq⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian Q1)
  have hfq1 : ∀ k, tateToConv hr0 (fq k) ∈ 𝔭₁ := fun k => by
    have : fq k ∈ Q1 := by rw [← hfq]; exact Submodule.subset_span ⟨k, rfl⟩
    exact this
  choose sk hsk0 hskr hskv using fun k => eval_vanish_of_mem_germIdeal p V (hgI _ (hfq1 k))
  obtain ⟨sK, hsK0, hsK⟩ := exists_pos_le sk hsk0
  set r'' := min r sK with hr''def
  have hr''0 : 0 < r'' := lt_min hr0 hsK0
  -- a point `q ∈ V(𝔔)` near `p` with `g(q) ≠ 0`
  obtain ⟨q, hqV, hqp, hgq⟩ : ∃ q ∈ V, q ∈ polydisc p (fun _ => r'') ∧
      evalPS (g : MvPowerSeries (Fin m) K) (q - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg𝔭 (hI𝔭 (mem_germIdeal_of_vanish p V g r'' hr''0
      (isRestricted_of_le hgr (fun _ => hr''0.le) (fun _ => min_le_left _ _)) hcon))
  -- a germ of dimension `d` at `q`
  obtain ⟨P, hP, hPle, hPdim⟩ := exists_germ_component_proof hK p ρ hρ 𝔔 h𝔔 q hqV
  have hqr : q ∈ polydisc p (fun _ : Fin m => r) := fun i => (hqp i).trans (min_le_left _ _)
  obtain ⟨Q1', hQ1', hVeq, hdimeq⟩ := exists_translate p q hρr Q1 hQ1 hqr
  have hle : germIdeal q (anZeroAt p (fun _ => r) Q1) ≤ P := by
    haveI := hP
    haveI : Fact (0 < r) := ⟨hr0⟩
    have hqpr : ∀ i, ‖(q - p) i‖ ≤ (fun _ : Fin m => r) i := hqr
    let gB : polydiscRing K (fun _ : Fin m => r) := ⟨g, hgr⟩
    let gq : polydiscRing K (fun _ : Fin m => r) := restrictedTranslate (R := K) (r := fun _ : Fin m => r) (q - p) hqpr gB
    have hgq_eval : ∀ y : Fin m → K, (∀ i, ‖y i‖ ≤ r) →
        evalPS (gq : MvPowerSeries (Fin m) K) y =
          evalPS (g : MvPowerSeries (Fin m) K) ((q - p) + y) :=
      fun y hy => evalPS_restrictedTranslate (q - p) hqpr gB y hy
    have hgqP : tateToConv hr0 gq ∉ P := by
      intro hmem
      have h0 := constantCoeff_eq_zero_of_mem_prime hmem
      have h1 : evalPS (gq : MvPowerSeries (Fin m) K) 0 =
          evalPS (g : MvPowerSeries (Fin m) K) (q - p) := by
        rw [hgq_eval 0 (fun i => by simp [hr0.le]), add_zero]
      rw [evalPS_zero'] at h1
      exact hgq (h1 ▸ h0)
    rw [germIdeal, Ideal.span_le]
    rintro F ⟨s, hs, hFs, hFv⟩
    have hmem : F * tateToConv hr0 gq ∈ germIdeal q V := by
      have ht0 : 0 < min s r'' := lt_min hs hr''0
      have hFt : IsRestricted (fun _ => min s r'') (F : MvPowerSeries (Fin m) K) :=
        isRestricted_of_le hFs (fun _ => ht0.le) (fun _ => min_le_left _ _)
      have hgqt : IsRestricted (fun _ => min s r'') (gq : MvPowerSeries (Fin m) K) :=
        isRestricted_of_le gq.2 (fun _ => ht0.le)
          (fun _ => (min_le_right _ _).trans (min_le_left _ _))
      refine mem_germIdeal_of_vanish q V _ _ ht0
        (by rw [Subring.coe_mul]; exact hFt.mul hgqt) fun x hxV hxq => ?_
      rw [Subring.coe_mul]
      change evalPS ((F : MvPowerSeries (Fin m) K) * (gq : MvPowerSeries (Fin m) K)) (x - q) = 0
      rw [evalPS_mul_of_isRestricted hFt hgqt (x - q) (fun i => hxq i)]
      have hxq_r : ∀ i, ‖(x - q) i‖ ≤ r := fun i =>
        (hxq i).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hgx : evalPS (gq : MvPowerSeries (Fin m) K) (x - q) =
          evalPS (g : MvPowerSeries (Fin m) K) (x - p) := by
        rw [hgq_eval _ hxq_r]
        congr 1
        abel
      rw [hgx]
      by_cases hg0 : evalPS (g : MvPowerSeries (Fin m) K) (x - p) = 0
      · rw [hg0, mul_zero]
      · have hxp'' : ∀ i, ‖x i - p i‖ ≤ r'' := fun i => by
          have : x i - p i = (x i - q i) + (q i - p i) := by ring
          rw [this]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le ((hxq i).trans (min_le_right _ _)) (hqp i))
        have hxpr : ∀ i, ‖(x - p) i‖ ≤ (fun _ : Fin m => r) i := fun i =>
          (hxp'' i).trans (min_le_left _ _)
        have hW : x ∈ anZeroAt p (fun _ => r) Q1 := by
          refine ⟨fun i => (hxp'' i).trans (min_le_left _ _), ?_⟩
          rintro _ ⟨f, hf, rfl⟩
          let ev := restrictedEval₂ (RingHom.id K) (x - p) (fun _ => le_refl _) hxpr
          have hker : Q1 ≤ RingHom.ker ev := by
            rw [← hfq, Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            show ev (fq k) = 0
            rw [← evalPS_eq_restrictedEval₂ (fq k) (x - p) hxpr]
            have hv := hskv k x hxV (fun i => (hxp'' i).trans ((min_le_right _ _).trans (hsK k)))
            have hfqr'' : IsRestricted (fun _ => r'') (fq k : MvPowerSeries (Fin m) K) :=
              isRestricted_of_le (fq k).2 (fun _ => hr''0.le) (fun _ => min_le_left _ _)
            have hgr'' : IsRestricted (fun _ => r'') (g : MvPowerSeries (Fin m) K) :=
              isRestricted_of_le hgr (fun _ => hr''0.le) (fun _ => min_le_left _ _)
            rw [Subring.coe_mul] at hv
            change evalPS ((g : MvPowerSeries (Fin m) K) * (fq k : MvPowerSeries (Fin m) K))
              (x - p) = 0 at hv
            rw [evalPS_mul_of_isRestricted hgr'' hfqr'' (x - p) (fun i => hxp'' i)] at hv
            exact (mul_eq_zero.mp hv).resolve_left hg0
          have := hker hf
          rw [RingHom.mem_ker, ← evalPS_eq_restrictedEval₂ f (x - p) hxpr] at this
          exact this
        rw [hFv x hW (fun i => (hxq i).trans (min_le_left _ _)), zero_mul]
    exact (hP.mem_or_mem (hPle hmem)).resolve_right hgqP
  rw [hVeq] at hle
  have hb := germDim_le_of_germIdeal_le hK q hρr Q1' hQ1' P hP hle
  rw [hdimeq, hPdim] at hb
  exact absurd (hb.trans hdimQ1) (not_le.mpr hlt)

end

end ZilberPinkLowDim.Rigid
