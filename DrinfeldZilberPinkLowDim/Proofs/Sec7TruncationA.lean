module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Proofs.Sec7PosFibres
public import DrinfeldZilberPinkLowDim.Proofs.Sec7TrAux
public import DrinfeldZilberPinkLowDim.Unified.Consequences.Intersections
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
set_option linter.style.haveILetI false

/-!
# `lem:truncation`(a) (Section 7 draft, `truncation_a`)

`truncation_a_of_posfibres` proves the statement of `ZilberPinkLowDim.Sec7Draft.truncation_a`
from the conclusion of `lem:posfibres` (`Sec7Draft.posfibres`, task of `opus-zpl-s7b`), as in the
manuscript: an infinite fibre of a Laurent piece contains an irreducible positive-dimensional
analytic set `Y₁` (`exists_irrAn_of_infinite_fibre`, proved via `Rigid.exists_irrAn_of_infinite_anZero` in `Proofs/Sec7TrAux.lean`), whose
image lies in `V^{an,s}` (`lem:posfibres`), hence in `𝒜` (`Rigid.anLocus_baseExt_subset`), where
`g_j ∘ e_{G'}` vanishes, against `|g_j ∘ e_{G'}| ≥ δ₀ > 0`.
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

/-! ## Helpers for `exists_irrAn_of_infinite_fibre` -/

section TrAux

variable {G}
variable [CompleteSpace Ki]

/-- The linear map `z ↦ [I | M] z`. -/
def trRowLin (ch : Chart G) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) :
    (Fin G.n → Ki) →ₗ[Ki] (ch.RIdx → Ki) where
  toFun := ch.rowEq M
  map_add' x y := by
    funext r
    simp only [Chart.rowEq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    funext r
    simp only [Chart.rowEq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

omit [IsUltrametricDist Ki] [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
theorem trRowLin_apply (ch : Chart G) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (z : Fin G.n → Ki) : trRowLin ch M z = ch.rowEq M z := rfl

theorem trPiv_inj (ch : Chart G) {r r' : ch.RIdx}
    (h : (ch.piv r.1 r.2).1 = (ch.piv r'.1 r'.2).1) : r = r' := by
  obtain ⟨l, i⟩ := r
  obtain ⟨l', i'⟩ := r'
  have hl : l = l' :=
    calc l = G.cd.cls (ch.piv l i).1 := (ch.piv l i).2.symm
      _ = G.cd.cls (ch.piv l' i').1 := by rw [h]
      _ = l' := (ch.piv l' i').2
  subst hl
  have : ch.piv l i = ch.piv l i' := Subtype.ext h
  rw [(ch.piv l).injective this]

omit [IsUltrametricDist Ki] [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
theorem trRowLin_surj (ch : Chart G) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) :
    Function.Surjective (trRowLin ch M) := by
  classical
  intro v
  refine ⟨fun j => if h : ∃ r : ch.RIdx, (ch.piv r.1 r.2).1 = j then v h.choose else 0, ?_⟩
  funext r
  rw [trRowLin_apply]
  simp only [Chart.rowEq]
  have hp : ∃ r' : ch.RIdx, (ch.piv r'.1 r'.2).1 = (ch.piv r.1 r.2).1 := ⟨r, rfl⟩
  rw [dif_pos hp, trPiv_inj ch hp.choose_spec, Finset.sum_eq_zero, add_zero]
  intro c _
  rw [dif_neg, mul_zero]
  rintro ⟨r', hr'⟩
  apply c.2
  have hl : r'.1 = r.1 :=
    calc r'.1 = G.cd.cls (ch.piv r'.1 r'.2).1 := (ch.piv r'.1 r'.2).2.symm
      _ = G.cd.cls c.1.1 := by rw [hr']
      _ = r.1 := c.1.2
  obtain ⟨l', i'⟩ := r'
  simp only at hl hr'
  subst hl
  exact ⟨i', Subtype.ext hr'⟩

omit [IsUltrametricDist Ki] [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
theorem trFinrank_ker (ch : Chart G) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) :
    Module.finrank Ki (LinearMap.ker (trRowLin ch M)) + ch.m = G.n := by
  have h := LinearMap.finrank_range_add_finrank_ker (trRowLin ch M)
  rw [LinearMap.range_eq_top.mpr (trRowLin_surj ch M), finrank_top,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Fintype.card_sigma] at h
  simp only [Fintype.card_fin] at h
  rw [Chart.m]
  omega

variable (G)

/-- Evaluation of an additive series `∑ a_m X_k^{Q^m}`. -/
theorem trEvalPS_addX {M : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → Ki) (k : Fin M) (z : Fin M → Ki) :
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

/-- `e_{φ_i}(X_i)` as a restricted series on the polydisc `B(0, |r|)`. -/
def trExpR (r : Ki) (i : Fin G.n) : polydiscRing Ki (fun _ : Fin G.n => ‖r‖) :=
  ⟨addX (G.φ i).Q0 (G.expCoeffC Ki i) i,
    addX_isRestricted_of_summable _ (two_le_Q0 (G.φ i)) _ i _ r (by simp) (by
      have := summable_expCoeff ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)) r
      simp only [DrinfeldData.expCoeff_mapAlgHom, DrinfeldData.mapAlgHom_Q0,
        IsScalarTower.coe_toAlgHom'] at this
      simpa only [ProdModule.expCoeffC] using this)⟩

theorem trEv_expR (r : Ki) (i : Fin G.n) (x : Fin G.n → Ki) (hx : ∀ k, ‖x k‖ ≤ ‖r‖) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hx (trExpR G r i) =
      G.expPt Ki x i := by
  rw [← evalPS_eq_restrictedEval₂ _ x hx, trExpR, trEvalPS_addX _ (two_le_Q0 (G.φ i))]
  rfl

/-- `h(e_{G'}(X))` as a restricted series on `B(0, |r|)`. -/
def trCompR (h : MvPolynomial (Fin G.n) Kb) (r : Ki) : polydiscRing Ki (fun _ : Fin G.n => ‖r‖) :=
  MvPolynomial.eval₂ ((algebraMap Ki _).comp (algebraMap Kb Ki)) (fun i => trExpR G r i) h

theorem trEv_compR (h : MvPolynomial (Fin G.n) Kb) (r : Ki) (x : Fin G.n → Ki)
    (hx : ∀ k, ‖x k‖ ≤ ‖r‖) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hx (trCompR G h r) =
      evalKb h (G.expPt Ki x) := by
  rw [trCompR, MvPolynomial.eval₂_comp_left, evalKb]
  congr 1
  · ext a
    simp only [RingHom.comp_apply, MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply]
  · funext i
    rw [Function.comp_apply, trEv_expR]

variable {G}

/-- The row `[I | M] X - w` as a restricted series on `B(0, |r|)`. -/
def trRowR (ch : Chart G) (r : Ki) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (w : ch.RIdx → Ki) (ρ' : ch.RIdx) : polydiscRing Ki (fun _ : Fin G.n => ‖r‖) :=
  tX (K := Ki) _ (ch.piv ρ'.1 ρ'.2).1 +
    ∑ c : ch.NP ρ'.1, algebraMap Ki _ (M ρ'.1 ρ'.2 c) * tX (K := Ki) _ c.1.1 -
    algebraMap Ki _ (w ρ')

theorem trEv_rowR (ch : Chart G) (r : Ki) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (w : ch.RIdx → Ki) (ρ' : ch.RIdx) (x : Fin G.n → Ki) (hx : ∀ k, ‖x k‖ ≤ ‖r‖) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hx (trRowR ch r M w ρ') =
      ch.rowEq M x ρ' - w ρ' := by
  simp only [trRowR, map_add, map_sub, map_sum, map_mul, tX, MvPowerSeries.restrictedEval₂_X,
    MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply, Chart.rowEq]

/-- Points of `V(Ki)` through finitely many generators of the vanishing ideal. -/
theorem trMem_baseExt_iff {σ : Type*} (V : Set (σ → Kb)) (gens : Finset (MvPolynomial σ Kb))
    (hg : Ideal.span (gens : Set (MvPolynomial σ Kb)) = MvPolynomial.vanishingIdeal Kb V)
    (x : σ → Ki) : x ∈ baseExt V ↔ ∀ h ∈ gens, evalKb h x = 0 := by
  have hev : ∀ h : MvPolynomial σ Kb,
      MvPolynomial.aeval x (MvPolynomial.map (algebraMap Kb Ki) h) = evalKb h x := fun h => by
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_def, evalKb]
  constructor
  · intro hx h hh
    rw [← hev]
    refine hx _ (Ideal.mem_map_of_mem _ ?_)
    rw [← hg]
    exact Ideal.subset_span hh
  · intro hx p hp
    have hle : Ideal.map (MvPolynomial.map (algebraMap Kb Ki) : MvPolynomial σ Kb →+* _)
        (MvPolynomial.vanishingIdeal Kb V) ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
      rw [Ideal.map_le_iff_le_comap, ← hg, Ideal.span_le]
      intro h hh
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      rw [hev]
      exact hx h hh
    exact hle hp

end TrAux

/-- **Infinite fibres of a Laurent piece**. The fibre over `y`
is `Z_R ∩ L_y ∩ {|g(e_{G'}(z))| ≥ δ₀}`, with `L_y` an affine space of dimension `n - m`. If it is
infinite, it is an affinoid (in `(z, w)`, `w g(e_{G'}(z)) = 1`) of positive dimension, so it has an
irreducible component of positive dimension; near one of its points `|g ∘ e_{G'}|` is constant,
and the component restricted to a small polydisc there is an irreducible positive-dimensional
analytic subset `Y₁` of the polydisc inside the fibre. -/
theorem exists_irrAn_of_infinite_fibre (ch : Chart G) (P : PeriodData G Ki)
    (V : Set (Fin G.n → Kb)) (R : ℝ) (g : MvPolynomial (Fin G.n) Kb) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (y : ch.PIdx → Ki)
    (hinf : {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R g δ₀}.Infinite) :
    ∃ (a : Fin G.n → Ki) (L₀ : Submodule Ki (Fin G.n → Ki)) (c : Fin G.n → Ki)
      (ρ : Fin G.n → ℝ) (Y₁ : Set (Fin G.n → Ki)) (b : ℕ),
      Module.finrank Ki L₀ + ch.m = G.n ∧ IsRadius Ki ρ ∧ 1 ≤ b ∧ IsIrrAnSubset c ρ Y₁ b ∧
      Y₁.Nonempty ∧ Y₁ ⊆ ZR G V R ∩ transl a (L₀ : Set (Fin G.n → Ki)) ∧
      Y₁ ⊆ {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R g δ₀} := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  set Fb := {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R g δ₀} with hFb
  have hK := exists_norm_pos_lt_one_of_cinfField Fq Ki
  -- `R > 0`
  obtain ⟨z₁, hz₁, hz₁0⟩ := (hinf.sdiff (Set.finite_singleton (0 : Fin G.n → Ki))).nonempty
  have hRpos : 0 < R := by
    obtain ⟨i, hi⟩ : ∃ i, z₁ i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz₁0 (funext h : z₁ = 0)
    exact (norm_pos_iff.mpr hi).trans_le (hz₁.1.1.1 i)
  -- a radius `|r'| ≥ R`
  obtain ⟨a₀, ha₀, ha₁⟩ := hK
  have ha₀' : a₀ ≠ 0 := norm_pos_iff.mp ha₀
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R (one_lt_inv_iff₀.mpr ⟨ha₀, ha₁⟩)
  set r' : Ki := a₀⁻¹ ^ N with hr'
  have hr'0 : r' ≠ 0 := pow_ne_zero _ (inv_ne_zero ha₀')
  have hRr' : R ≤ ‖r'‖ := by
    rw [hr', norm_pow, norm_inv]; exact hN.le
  have hr'pos : 0 < ‖r'‖ := norm_pos_iff.mpr hr'0
  have hrad' : IsRadius Ki (fun _ : Fin G.n => ‖r'‖) := fun _ => ⟨r', hr'0, rfl⟩
  haveI : ∀ i : Fin G.n, Fact (0 < (fun _ : Fin G.n => ‖r'‖) i) := fun _ => ⟨hr'pos⟩
  haveI : Fact (0 < ‖r'‖) := ⟨hr'pos⟩
  -- the ideal `J` of `Z_{R'} ∩ L_y`
  obtain ⟨gens, hgens⟩ := (IsNoetherian.noetherian (MvPolynomial.vanishingIdeal Kb V) :
    (MvPolynomial.vanishingIdeal Kb V).FG)
  set M := ch.Mof P y
  set w := ch.omegaMap P (ch.uOf y)
  set J : Ideal (polydiscRing Ki (fun _ : Fin G.n => ‖r'‖)) := Ideal.span (Set.range
    (Sum.elim (fun h : gens => trCompR G h.1 r') (trRowR ch r' M w))) with hJ
  have hJev : ∀ (x : Fin G.n → Ki) (hx : ∀ k, ‖x k‖ ≤ ‖r'‖),
      J ≤ RingHom.ker (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hx) ↔
        G.expPt Ki x ∈ baseExt V ∧ ch.rowEq M x = w := by
    intro x hx
    rw [hJ, Ideal.span_le, Set.range_subset_iff, trMem_baseExt_iff V gens hgens]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, SetLike.mem_coe, RingHom.mem_ker,
      trEv_compR, trEv_rowR, sub_eq_zero, Subtype.forall, funext_iff]
  have hFJ : Fb ⊆ anZeroAt 0 (fun _ => ‖r'‖) J := by
    intro z hz
    have hz' : ∀ k, ‖z k‖ ≤ ‖r'‖ := fun k => (hz.1.1.1 k).trans hRr'
    have hle := (hJev z hz').mpr ⟨hz.1.1.2, hz.1.2⟩
    refine ⟨fun i => by simpa using hz' i, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rw [sub_zero, evalPS_eq_restrictedEval₂ _ z hz']
    exact hle hf
  obtain ⟨z₀, hz₀F, H⟩ :=
    exists_irrAn_of_infinite_anZero ⟨a₀, ha₀, ha₁⟩ hr'pos hrad' J Fb hinf hFJ
  have hz₀' : ∀ k, ‖z₀ k‖ ≤ ‖r'‖ := fun k => (hz₀F.1.1.1 k).trans hRr'
  -- local constancy of `|g ∘ e_{G'}|` at `z₀`
  set gz₀ := evalKb g (G.expPt Ki z₀) with hgz₀
  have hδg : δ₀ ≤ ‖gz₀‖ := hz₀F.2
  set f := trCompR G g r' - algebraMap Ki _ gz₀ with hf
  have hfz₀ : evalPS (f : MvPowerSeries (Fin G.n) Ki) z₀ = 0 := by
    rw [evalPS_eq_restrictedEval₂ _ z₀ hz₀', hf, map_sub, trEv_compR,
      MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply, sub_self]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (mem_span_tX_sub z₀ hz₀' f hfz₀)
  set C := ∑ i, ‖c i‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ => norm_nonneg _
  set ε := min R (δ₀ / (2 * (C + 1))) with hε
  have hεpos : 0 < ε := lt_min hRpos (by positivity)
  obtain ⟨r, Y, b, hr, hrε, hrad, hb1, hirr, hne, hYpd, hYJ⟩ := H ε hεpos
  have hloc : ∀ x ∈ Y, ∃ hx : ∀ k, ‖x k‖ ≤ ‖r'‖, (∀ i, ‖x i‖ ≤ R) ∧
      G.expPt Ki x ∈ baseExt V ∧ ch.rowEq M x = w ∧ δ₀ ≤ ‖evalKb g (G.expPt Ki x)‖ := by
    intro x hx
    have hx1 : ∀ i, ‖x i - z₀ i‖ ≤ r := hYpd hx
    have hx2 := hYJ hx
    have hxd : ∀ k, ‖x k‖ ≤ ‖r'‖ := fun k => by simpa using hx2.1 k
    have hle : J ≤ RingHom.ker
        (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hxd) := by
      intro f' hf'
      rw [RingHom.mem_ker, ← evalPS_eq_restrictedEval₂]
      simpa using hx2.2 _ ⟨f', hf', rfl⟩
    obtain ⟨hxV, hxrow⟩ := (hJev x hxd).mp hle
    refine ⟨hxd, fun i => ?_, hxV, hxrow, ?_⟩
    · calc ‖x i‖ = ‖z₀ i + (x i - z₀ i)‖ := by ring_nf
        _ ≤ max ‖z₀ i‖ ‖x i - z₀ i‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ R := max_le (hz₀F.1.1.1 i) ((hx1 i).trans (hrε.trans (min_le_left _ _)))
    · set ev := MvPowerSeries.restrictedEval₂ (RingHom.id Ki) x (fun _ => le_refl _) hxd
      have hevf : ev f = ∑ i, ev (c i) * (x i - z₀ i) := by
        rw [← hc, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul, map_mul, map_sub, tX, MvPowerSeries.restrictedEval₂_X,
          MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply]
      have hbound : ‖ev f‖ < ‖gz₀‖ := by
        rw [hevf]
        calc ‖∑ i, ev (c i) * (x i - z₀ i)‖ ≤ ∑ i, ‖ev (c i) * (x i - z₀ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i, ‖c i‖ * r := Finset.sum_le_sum fun i _ => by
              rw [norm_mul]
              exact mul_le_mul (MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ _) (hx1 i)
                (norm_nonneg _) (norm_nonneg _)
          _ = C * r := by rw [hC, Finset.sum_mul]
          _ ≤ (C + 1) * (δ₀ / (2 * (C + 1))) := mul_le_mul (by linarith) (hrε.trans
              (min_le_right _ _)) hr.le (by linarith)
          _ = δ₀ / 2 := by field_simp
          _ < δ₀ := by linarith
          _ ≤ ‖gz₀‖ := hδg
      have hgx : evalKb g (G.expPt Ki x) = gz₀ + ev f := by
        rw [hf, map_sub, trEv_compR, MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply]
        ring
      rw [hgx, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hbound.ne',
        max_eq_left hbound.le]
      exact hδg
  refine ⟨z₀, LinearMap.ker (trRowLin ch M), z₀, fun _ => r, Y, b, trFinrank_ker ch M, hrad, hb1,
    hirr, hne, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨hxd, hxR, hxV, hxrow, -⟩ := hloc x hx
    refine ⟨⟨hxR, hxV⟩, x - z₀, ?_, by simp⟩
    have hz₀row : ch.rowEq M z₀ = w := hz₀F.1.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, trRowLin_apply, trRowLin_apply, hxrow,
      hz₀row, sub_self]
  · obtain ⟨hxd, hxR, hxV, hxrow, hxg⟩ := hloc x hx
    exact ⟨⟨⟨hxR, hxV⟩, hxrow⟩, hxg⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] in
/-- A generator `g_j` of the ideal of `𝒜` vanishes on `𝒜(C_∞)`. -/
theorem evalKb_eq_zero_of_mem_baseExt {n l : ℕ} (A : Set (Fin n → Kb))
    (g : Fin l → MvPolynomial (Fin n) Kb)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (j : Fin l)
    (w : Fin n → Ki) (hw : w ∈ baseExt A) : evalKb (g j) w = 0 := by
  have hgj : g j ∈ MvPolynomial.vanishingIdeal Kb A := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [hgA] at hx
    exact hx (g j) (Ideal.subset_span ⟨j, rfl⟩)
  have := hw _ (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap Kb Ki)) hgj)
  rw [evalKb, ← MvPolynomial.eval_map]
  exact this

/-- **`lem:truncation`(a) from `lem:posfibres`.** `hpos` is the conclusion of `posfibres`
(second assertion, `s ≤ m`) for the charts with `m ≥ s`. -/
theorem truncation_a_of_posfibres (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (ch : Chart G) (hch : s ≤ ch.m) (R : ℝ) (hR : ∃ r : Ki, r ≠ 0 ∧ ‖r‖ = R) (δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (j : Fin l) (y : ch.PIdx → Ki)
    (hpos : ∀ (a : Fin G.n → Ki) (L₀ : Submodule Ki (Fin G.n → Ki)),
      Module.finrank Ki L₀ + ch.m = G.n → ∀ (c : Fin G.n → Ki) (ρ : Fin G.n → ℝ), IsRadius Ki ρ →
      ∀ (Y₁ : Set (Fin G.n → Ki)) (b : ℕ), 1 ≤ b → IsIrrAnSubset c ρ Y₁ b →
      Y₁ ⊆ ZR G V R ∩ transl a (L₀ : Set (Fin G.n → Ki)) →
      G.expPt Ki '' Y₁ ⊆ anLocus G Ki s (baseExt V)) :
    {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀}.Finite := by
  by_contra hinf
  obtain ⟨a, L₀, c, ρ, Y₁, b, hL₀, hρ, hb, hY₁, ⟨z, hz⟩, hYZ, hYL⟩ :=
    exists_irrAn_of_infinite_fibre G ch P V R (g j) δ₀ hδ₀ y hinf
  have hAcl : IsZarClosed A := ⟨_, hgA⟩
  have h1 : G.expPt Ki z ∈ anLocus G Ki s (baseExt V) :=
    hpos a L₀ hL₀ c ρ hρ Y₁ b hb hY₁ hYZ ⟨z, hz, rfl⟩
  have h2 : G.expPt Ki z ∈ baseExt A := anLocus_baseExt_subset hP hT G V hV s A hAcl hanA h1
  have h3 := evalKb_eq_zero_of_mem_baseExt A g hgA j _ h2
  have h4 := (hYL hz).2
  simp only [pairPt, Sum.elim_inr] at h4
  rw [h3, norm_zero] at h4
  linarith

/-- **`lem:truncation`(a).** -/
theorem truncation_a_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (ch : Chart G) (hch : s ≤ ch.m) (R : ℝ) (hR : ∃ r : Ki, r ≠ 0 ∧ ‖r‖ = R) (δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (j : Fin l) (y : ch.PIdx → Ki) :
    {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀}.Finite :=
  truncation_a_of_posfibres G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne hanA g hgK hgA
    P ch hch R hR δ₀ hδ₀ j y fun a L₀ hL₀ c ρ hρ Y₁ b hb hY₁ hY =>
      (Sec7PosFibres.posfibres_proof G hP hT hG V hV d hd R ch.m (hs.trans hch) a L₀ hL₀ c ρ hρ
        Y₁ b hb hY₁ hY).2 s hch

end

end ZilberPinkLowDim.Sec7Proofs
