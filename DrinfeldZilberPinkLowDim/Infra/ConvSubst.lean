module

public import DrinfeldZilberPinkLowDim.Infra.RigidIFT
public import DrinfeldZilberPinkLowDim.Infra.RigidRename
public import DrinfeldZilberPinkLowDim.Infra.ConvLocal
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
# Substitution into convergent power series, evaluation, and transfer of germ ideals

General lemmas (any finite index types) used for `model_germ_transfer` in
`Proofs/Sec7Strata.lean`:

* `evalPS_add_of_isRestricted`, `evalPS_mul_of_isRestricted`: evaluation is additive and
  multiplicative on series restricted at a common radius, at points of that polydisc;
* `eval_vanish_of_mem_germIdeal`: an element of `germIdeal p S` vanishes on `S` near `p`;
* `subst_mem_convPS'`, `substConvF`: substitution of convergent series without constant term;
* `evalPS_subst_near`: near `0`, evaluating `f(a)` is evaluating `f` at the values of `a`;
* `evalPS_small`: a convergent series without constant term is small near `0`;
* `germIdeal_eq_comap_substConvF`: the abstract germ transfer along a substitution.
-/

namespace ZilberPinkLowDim.Rigid

open MvPowerSeries TauCeti.MvPowerSeries

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Evaluation of a renamed series: `(rename e f)(x) = f(x ∘ e)`. -/
theorem evalPS_rename_emb {σ τ : Type*} (e : σ ↪ τ)
    (f : MvPowerSeries σ K) (x : τ → K) :
    evalPS (MvPowerSeries.rename e f) x = evalPS f (x ∘ e) := by
  classical
  unfold evalPS
  rw [← (Finsupp.embDomain_injective e).tsum_eq]
  · refine tsum_congr fun m => ?_
    rw [MvPowerSeries.coeff_embDomain_rename, Finsupp.prod_embDomain]
    rfl
  · intro w hw
    by_contra hr
    apply hw
    have hr' : w ∉ Set.range (Finsupp.mapDomain e) := by
      rintro ⟨s, rfl⟩
      exact hr ⟨s, Finsupp.embDomain_eq_mapDomain e s⟩
    show MvPowerSeries.coeff w (MvPowerSeries.rename e f) * _ = 0
    rw [MvPowerSeries.coeff_rename_eq_zero _ _ hr', zero_mul]

/-- On a polynomial, `evalPS` is polynomial evaluation. -/
theorem evalPS_coe_poly' {σ : Type*} (P : MvPolynomial σ K) (a : σ → K) :
    evalPS (P : MvPowerSeries σ K) a = MvPolynomial.eval a P := by
  unfold evalPS
  rw [tsum_eq_sum (s := P.support) (fun e he => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp he, zero_mul]),
    MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_coe]
  rfl

theorem evalPS_eq_rename_fin {σ : Type*} [Fintype σ] (f : MvPowerSeries σ K) (v : σ → K) :
    evalPS f v = evalPS (MvPowerSeries.rename (Fintype.equivFin σ).toEmbedding f)
      (v ∘ (Fintype.equivFin σ).symm) := by
  rw [evalPS_rename_emb]
  congr 1
  funext i
  simp

variable [CompleteSpace K]

theorem evalPS_add_of_isRestricted {σ : Type*} [Fintype σ] {r : ℝ} {f g : MvPowerSeries σ K}
    (hf : IsRestricted (fun _ => r) f) (hg : IsRestricted (fun _ => r) g) (v : σ → K)
    (hv : ∀ i, ‖v i‖ ≤ r) : evalPS (f + g) v = evalPS f v + evalPS g v := by
  set e := (Fintype.equivFin σ).toEmbedding
  rw [evalPS_eq_rename_fin, evalPS_eq_rename_fin f, evalPS_eq_rename_fin g, map_add]
  exact evalPS_add (c := fun _ => r) ⟨_, isRestricted_rename e hf⟩ ⟨_, isRestricted_rename e hg⟩
    _ (fun i => hv _)

theorem evalPS_mul_of_isRestricted {σ : Type*} [Fintype σ] {r : ℝ} {f g : MvPowerSeries σ K}
    (hf : IsRestricted (fun _ => r) f) (hg : IsRestricted (fun _ => r) g) (v : σ → K)
    (hv : ∀ i, ‖v i‖ ≤ r) : evalPS (f * g) v = evalPS f v * evalPS g v := by
  set e := (Fintype.equivFin σ).toEmbedding
  rw [evalPS_eq_rename_fin, evalPS_eq_rename_fin f, evalPS_eq_rename_fin g, map_mul]
  exact evalPS_mul (c := fun _ => r) ⟨_, isRestricted_rename e hf⟩ ⟨_, isRestricted_rename e hg⟩
    _ (fun i => hv _)

theorem evalPS_zero_series {σ : Type*} (v : σ → K) : evalPS (0 : MvPowerSeries σ K) v = 0 := by
  simp [evalPS]

/-- An element of `germIdeal p S` vanishes on `S` near `p`. -/
theorem eval_vanish_of_mem_germIdeal {σ : Type*} [Fintype σ] (p : σ → K) (S : Set (σ → K))
    {f : convPS K σ} (hf : f ∈ germIdeal p S) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsRestricted (fun _ => ρ) (f : MvPowerSeries σ K) ∧
      ∀ x ∈ S, x ∈ polydisc p (fun _ => ρ) → evalPS (f : MvPowerSeries σ K) (x - p) = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨r, hr, hgr, hv⟩ := hg
    exact ⟨r, hr, hgr, hv⟩
  | zero =>
    exact ⟨1, one_pos, by simpa using isRestricted_zero (R := K) (fun _ : σ => (1 : ℝ)),
      fun x _ _ => by simpa using evalPS_zero_series (x - p)⟩
  | add g h _ _ ihg ihh =>
    obtain ⟨r, hr, hgr, hgv⟩ := ihg
    obtain ⟨s, hs, hhs, hhv⟩ := ihh
    refine ⟨min r s, lt_min hr hs, ?_, fun x hx hxp => ?_⟩
    · exact IsRestricted.add
        (isRestricted_of_le hgr (fun _ => (lt_min hr hs).le) (fun _ => min_le_left _ _))
        (isRestricted_of_le hhs (fun _ => (lt_min hr hs).le) (fun _ => min_le_right _ _))
    · rw [Subring.coe_add]
      rw [evalPS_add_of_isRestricted
        (isRestricted_of_le hgr (fun _ => (lt_min hr hs).le) (fun _ => min_le_left _ _))
        (isRestricted_of_le hhs (fun _ => (lt_min hr hs).le) (fun _ => min_le_right _ _))
        (x - p) (fun i => hxp i),
        hgv x hx (fun i => (hxp i).trans (min_le_left _ _)),
        hhv x hx (fun i => (hxp i).trans (min_le_right _ _)), add_zero]
  | smul c g _ ihg =>
    obtain ⟨r, hr, hgr, hgv⟩ := ihg
    obtain ⟨s, hs, hcs⟩ := c.2
    refine ⟨min r s, lt_min hr hs, ?_, fun x hx hxp => ?_⟩
    · rw [smul_eq_mul, Subring.coe_mul]
      exact IsRestricted.mul
        (isRestricted_of_le hcs (fun _ => (lt_min hr hs).le) (fun _ => min_le_right _ _))
        (isRestricted_of_le hgr (fun _ => (lt_min hr hs).le) (fun _ => min_le_left _ _))
    · rw [smul_eq_mul, Subring.coe_mul]
      rw [evalPS_mul_of_isRestricted
        (isRestricted_of_le hcs (fun _ => (lt_min hr hs).le) (fun _ => min_le_right _ _))
        (isRestricted_of_le hgr (fun _ => (lt_min hr hs).le) (fun _ => min_le_left _ _))
        (x - p) (fun i => hxp i),
        hgv x hx (fun i => (hxp i).trans (min_le_left _ _)), mul_zero]

/-- The value at the origin is the constant coefficient. -/
theorem evalPS_zero_pt {σ : Type*} (f : MvPowerSeries σ K) :
    evalPS f (0 : σ → K) = constantCoeff f := by
  classical
  unfold evalPS
  rw [tsum_eq_single 0]
  · simp
  · intro e he
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra h
      push Not at h
      exact he (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.mpr hi)
      (by simp [hi]), mul_zero]

/-- **Evaluation of a substitution near the origin** (finitely many variables numbered by `Fin`):
if `f` is restricted at radius `R` and the `a i` have no constant term and are restricted at
radius `r`, then near `0` the values `a(v)` lie in the polydisc of radius `R` and
`(f(a))(v) = f(a(v))`. -/
theorem evalPS_subst_fin {k m : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (f : MvPowerSeries (Fin k) K) (hf : IsRestricted (fun _ => R) f)
    (a : Fin k → MvPowerSeries (Fin m) K) (ha0 : ∀ i, constantCoeff (a i) = 0)
    (ha : ∀ i, IsRestricted (fun _ => r) (a i)) :
    ∃ s : ℝ, 0 < s ∧ ∀ v : Fin m → K, (∀ j, ‖v j‖ ≤ s) →
      (∀ i, ‖evalPS (a i) v‖ ≤ R) ∧
        evalPS (subst a f) v = evalPS f (fun i => evalPS (a i) v) := by
  have : Fact (0 < r) := ⟨hr⟩
  have : Fact (0 < R) := ⟨hR⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ,
      M = ∑ i, ‖(⟨a i, ha i⟩ : IsRestricted.subring (R := K) (fun _ : Fin m => r))‖ := ⟨_, rfl⟩
  have hM : 0 ≤ M := hMdef ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨s', hs'def⟩ : ∃ s' : ℝ, s' = r * R / (M + R) := ⟨_, rfl⟩
  have hs' : 0 < s' := by rw [hs'def]; positivity
  have hs'r : s' ≤ r := by
    rw [hs'def, div_le_iff₀ (by positivity)]; nlinarith
  have : Fact (0 < s') := ⟨hs'⟩
  let g : Fin k → IsRestricted.subring (R := K) (fun _ : Fin m => s') := fun i =>
    ⟨a i, isRestricted_of_le (ha i) (fun _ => hs'.le) (fun _ => hs'r)⟩
  have hg : ∀ i, ‖g i‖ ≤ (fun _ : Fin k => R) i := by
    intro i
    have h1 := norm_shrink_le (K := K) (τ := Fin m) (r := r) (s' := s') hs'r ⟨a i, ha i⟩ (ha0 i)
    have h2 : ‖g i‖ ≤ ‖(⟨a i, ha i⟩ : IsRestricted.subring (R := K) (fun _ : Fin m => r))‖ *
        (s' / r) := h1
    refine h2.trans ?_
    have hle : ‖(⟨a i, ha i⟩ : IsRestricted.subring (R := K) (fun _ : Fin m => r))‖ ≤ M :=
      Finset.single_le_sum (f := fun i =>
        ‖(⟨a i, ha i⟩ : IsRestricted.subring (R := K) (fun _ : Fin m => r))‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i) |>.trans_eq hMdef.symm
    calc _ ≤ M * (s' / r) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M * R / (M + R) := by rw [hs'def]; field_simp
      _ ≤ R := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsub : HasSubst fun i => ((g i : IsRestricted.subring (R := K) (fun _ : Fin m => s')) :
      MvPowerSeries (Fin m) K) := hasSubst_of_constantCoeff_zero ha0
  have h := coe_restrictedAnalyticSubst_eq_subst g hg hsub ⟨f, hf⟩
  refine ⟨s', hs', fun v hv => ?_⟩
  have hev : ∀ i, evalPS (a i) v =
      restrictedEval₂ (RingHom.id K) v (fun _ => le_refl _) hv (g i) := fun i =>
    evalPS_eq_restrictedEval₂ (g i) v hv
  have hbd : ∀ i, ‖evalPS (a i) v‖ ≤ R := fun i => by
    rw [hev]
    exact (norm_restrictedEval₂_le _ v _ hv (g i)).trans (hg i)
  refine ⟨hbd, ?_⟩
  have h' : subst a f = ((restrictedAnalyticSubst g hg ⟨f, hf⟩ :
      IsRestricted.subring (R := K) (fun _ : Fin m => s')) : MvPowerSeries (Fin m) K) := h.symm
  rw [h', evalPS_eq_restrictedEval₂ _ v hv, restrictedEval₂_restrictedAnalyticSubst,
    evalPS_eq_restrictedEval₂ (⟨f, hf⟩ : IsRestricted.subring (R := K) (fun _ : Fin k => R)) _ hbd]
  have key : ∀ (b b' : Fin k → K) (hb : ∀ i, ‖b i‖ ≤ R) (hb' : ∀ i, ‖b' i‖ ≤ R), b = b' →
      restrictedEval₂ (RingHom.id K) b (fun _ => le_refl _) hb
          (⟨f, hf⟩ : IsRestricted.subring (R := K) (fun _ : Fin k => R)) =
        restrictedEval₂ (RingHom.id K) b' (fun _ => le_refl _) hb' ⟨f, hf⟩ := by
    rintro b b' hb hb' rfl; rfl
  exact key _ _ _ _ (funext fun i => (hev i).symm)

/-- **Evaluation of a substitution near the origin** (finite index types). -/
theorem evalPS_subst {σ τ : Type*} [Fintype σ] [Fintype τ] {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (f : MvPowerSeries σ K) (hf : IsRestricted (fun _ => R) f)
    (a : σ → MvPowerSeries τ K) (ha0 : ∀ i, constantCoeff (a i) = 0)
    (ha : ∀ i, IsRestricted (fun _ => r) (a i)) :
    ∃ s : ℝ, 0 < s ∧ ∀ v : τ → K, (∀ j, ‖v j‖ ≤ s) →
      (∀ i, ‖evalPS (a i) v‖ ≤ R) ∧
        evalPS (subst a f) v = evalPS f (fun i => evalPS (a i) v) := by
  classical
  set eσ := Fintype.equivFin σ
  set eτ := Fintype.equivFin τ
  set a' : Fin (Fintype.card σ) → MvPowerSeries (Fin (Fintype.card τ)) K :=
    fun i => MvPowerSeries.rename eτ.toEmbedding (a (eσ.symm i)) with ha'def
  have ha'0 : ∀ i, constantCoeff (a' i) = 0 := fun i => by
    rw [ha'def, constantCoeff_rename]; exact ha0 _
  obtain ⟨s, hs, H⟩ := evalPS_subst_fin hR hr (MvPowerSeries.rename eσ.toEmbedding f)
    (isRestricted_rename _ hf) a' ha'0 (fun i => isRestricted_rename _ (ha _))
  refine ⟨s, hs, fun v hv => ?_⟩
  obtain ⟨H1, H2⟩ := H (v ∘ eτ.symm) (fun j => hv _)
  have hval : ∀ i, evalPS (a' i) (v ∘ eτ.symm) = evalPS (a (eσ.symm i)) v := by
    intro i
    rw [ha'def, evalPS_rename_emb]
    congr 1
    funext j
    simp
  refine ⟨fun i => ?_, ?_⟩
  · have := H1 (eσ i)
    rw [hval] at this
    simpa using this
  · have hX : HasSubst (X ∘ (eτ.toEmbedding : τ → Fin (Fintype.card τ)) :
        τ → MvPowerSeries (Fin (Fintype.card τ)) K) := HasSubst.X_comp _
    have hXσ : HasSubst (X ∘ (eσ.toEmbedding : σ → Fin (Fintype.card σ)) :
        σ → MvPowerSeries (Fin (Fintype.card σ)) K) := HasSubst.X_comp _
    have hsa : HasSubst a := hasSubst_of_constantCoeff_zero ha0
    have hsa' : HasSubst a' := hasSubst_of_constantCoeff_zero ha'0
    have hsubst : MvPowerSeries.rename eτ.toEmbedding (subst a f) =
        subst a' (MvPowerSeries.rename eσ.toEmbedding f) := by
      rw [rename_eq_subst, rename_eq_subst, subst_comp_subst_apply hsa hX,
        subst_comp_subst_apply hXσ hsa']
      congr 1
      funext i
      simp only [Function.comp_apply]
      rw [subst_X hsa', ha'def]
      simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      rw [rename_eq_subst]
    calc evalPS (subst a f) v
        = evalPS (MvPowerSeries.rename eτ.toEmbedding (subst a f)) (v ∘ eτ.symm) := by
          rw [evalPS_rename_emb]; congr 1; funext j; simp
      _ = evalPS (subst a' (MvPowerSeries.rename eσ.toEmbedding f)) (v ∘ eτ.symm) := by
          rw [hsubst]
      _ = evalPS (MvPowerSeries.rename eσ.toEmbedding f)
            (fun i => evalPS (a' i) (v ∘ eτ.symm)) := H2
      _ = evalPS f (fun i => evalPS (a i) v) := by
          rw [evalPS_rename_emb]; congr 1; funext i; simp [hval]

/-- Membership in a germ ideal is the generator property: the germ ideal is the set of
convergent series that vanish on `S` near `p`. -/
theorem mem_germIdeal_of_vanish {σ : Type*} (p : σ → K) (S : Set (σ → K)) (f : convPS K σ)
    (ρ : ℝ) (hρ : 0 < ρ) (hf : IsRestricted (fun _ => ρ) (f : MvPowerSeries σ K))
    (hv : ∀ x ∈ S, x ∈ polydisc p (fun _ => ρ) → evalPS (f : MvPowerSeries σ K) (x - p) = 0) :
    f ∈ germIdeal p S :=
  Ideal.subset_span ⟨ρ, hρ, hf, hv⟩

/-- **Abstract germ transfer along a substitution.** Let `A = substConv' a` with `a(v)` the
centred coordinates of `φ(q + v)` near `0`, let `φ` map `T` into `S`, let `ψ` map `S` into `T`
continuously at `p` (with `ψ p = q` in the limit sense), and `φ ∘ ψ = id` on `S`. Then the germ ideal
of `S` at `p` is the pull-back along `A` of the germ ideal of `T` at `q`. -/
theorem germIdeal_eq_comap_substConv' {σ τ : Type*} [Fintype σ] [Fintype τ]
    (p : σ → K) (q : τ → K) (S : Set (σ → K)) (T : Set (τ → K))
    (a : σ → convPS K τ) (ha0 : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0)
    (φ : (τ → K) → (σ → K)) (ψ : (σ → K) → (τ → K))
    (hφ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : τ → K, (∀ j, ‖v j‖ ≤ ρ) →
      ∀ i, evalPS (a i : MvPowerSeries τ K) v = φ (q + v) i - p i)
    (hψ : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ m : σ → K, (∀ i, ‖m i - p i‖ ≤ δ) →
      ∀ j, ‖ψ m j - q j‖ ≤ ε)
    (hφT : ∀ x ∈ T, φ x ∈ S) (hψS : ∀ m ∈ S, ψ m ∈ T) (hφψ : ∀ m ∈ S, φ (ψ m) = m) :
    germIdeal p S = (germIdeal q T).comap (substConv' a ha0) := by
  obtain ⟨ρφ, hρφ, hφv⟩ := hφ
  obtain ⟨r, hr, har⟩ := exists_common_radius a
  ext h
  rw [Ideal.mem_comap]
  constructor
  · intro hh
    obtain ⟨ρ, hρ, hhρ, hvan⟩ := eval_vanish_of_mem_germIdeal p S hh
    obtain ⟨s, hs, H⟩ := evalPS_subst hρ hr (h : MvPowerSeries σ K) hhρ
      (fun i => (a i : MvPowerSeries τ K)) ha0 har
    obtain ⟨ρA, hρA, hA⟩ := (substConv' a ha0 h).2
    set ρ' := min (min s ρφ) ρA
    have hρ' : 0 < ρ' := lt_min (lt_min hs hρφ) hρA
    refine mem_germIdeal_of_vanish q T _ ρ' hρ'
      (isRestricted_of_le hA (fun _ => hρ'.le) (fun _ => min_le_right _ _)) fun x hx hxq => ?_
    have hv : ∀ j, ‖(x - q) j‖ ≤ s := fun j => (hxq j).trans ((min_le_left _ _).trans
      (min_le_left _ _))
    have hvφ : ∀ j, ‖(x - q) j‖ ≤ ρφ := fun j => (hxq j).trans ((min_le_left _ _).trans
      (min_le_right _ _))
    obtain ⟨H1, H2⟩ := H (x - q) hv
    have hpt : (fun i => evalPS (a i : MvPowerSeries τ K) (x - q)) = φ x - p := by
      funext i
      rw [hφv _ hvφ i, add_sub_cancel]
      rfl
    rw [coe_substConv', H2, hpt]
    refine hvan _ (hφT x hx) fun i => ?_
    have := H1 i
    rw [show evalPS (a i : MvPowerSeries τ K) (x - q) = (φ x - p) i from congrFun hpt i] at this
    exact this
  · intro hh
    obtain ⟨ρ1, hρ1, hAρ, hvan⟩ := eval_vanish_of_mem_germIdeal q T hh
    obtain ⟨ρh, hρh, hhρ⟩ := h.2
    obtain ⟨s, hs, H⟩ := evalPS_subst hρh hr (h : MvPowerSeries σ K) hhρ
      (fun i => (a i : MvPowerSeries τ K)) ha0 har
    obtain ⟨δ, hδ, hψδ⟩ := hψ (min (min s ρφ) ρ1) (lt_min (lt_min hs hρφ) hρ1)
    refine mem_germIdeal_of_vanish p S h (min ρh δ) (lt_min hρh hδ)
      (isRestricted_of_le hhρ (fun _ => (lt_min hρh hδ).le) (fun _ => min_le_left _ _))
      fun m hm hmp => ?_
    have hw : ∀ j, ‖ψ m j - q j‖ ≤ min (min s ρφ) ρ1 :=
      hψδ m fun i => (hmp i).trans (min_le_right _ _)
    have hv : ∀ j, ‖(ψ m - q) j‖ ≤ s := fun j => (hw j).trans ((min_le_left _ _).trans
      (min_le_left _ _))
    have hvφ : ∀ j, ‖(ψ m - q) j‖ ≤ ρφ := fun j => (hw j).trans ((min_le_left _ _).trans
      (min_le_right _ _))
    obtain ⟨-, H2⟩ := H (ψ m - q) hv
    have hpt : (fun i => evalPS (a i : MvPowerSeries τ K) (ψ m - q)) = m - p := by
      funext i
      rw [hφv _ hvφ i, add_sub_cancel, hφψ m hm]
      rfl
    have h0 := hvan (ψ m) (hψS m hm) fun j => (hw j).trans (min_le_right _ _)
    rw [coe_substConv', H2, hpt] at h0
    exact h0

end

end ZilberPinkLowDim.Rigid
