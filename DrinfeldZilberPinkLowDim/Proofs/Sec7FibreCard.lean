module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7TruncationA
public import DrinfeldZilberPinkLowDim.Proofs.Sec7FinitePres
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Strata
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
# Bounded fibres of the Laurent pieces (`fibre_card`, proof of `thm:rigid`)

Proves the statement of `ZilberPinkLowDim.Sec7Proofs.fibre_card` (`Proofs/Sec7CountIncid.lean`)
as `fibre_card_proof`, as in the manuscript ("each `y_σ` comes from at most `c₁` embeddings by
Theorem `thm:finitepres`(3)"), from three proved helpers:

* `param_bound`: the `k`-points `(M'_0, u)` with `|M'_0| ≤ c_M` and nonempty fibre of `Ŵ` lie in a
  polydisc `Π` of radius `ρ ∈ |k^×|` (from `Sec7Proofs.incid_u_bound`).
* `finitepres_fibreBd`: item (3) of `thm:finitepres` without the hypothesis that the coefficients
  lie in a finite extension of `k_∞` (that hypothesis is used only for item (2), in
  `imageAn_of_finite`; items (1) and (3) come from `local_finite`, `monicEqs_of_finAt`,
  `fibreBd_of_monic` and compactness of `D_0(k_∞)`).
* `laurent_mixed`: a Laurent piece with `R, δ ∈ |k^×|` is Zariski closed in a polydisc after
  rescaling `z = r z'` (`|r| = R`) and adding the coordinate `w` with `w g(e_{G'}(r z')) = c`
  (`|c| = δ`): its fibres are, through an injective map `ι_y`, the fibres of finitely many mixed
  equations (polynomial in `y`, restricted in `(z', w)`). The exponential composed with a
  polynomial is the restricted series `compS` (`e_{φ_i}(r X)` is `expS`, an additive series with
  coefficients `e_m r^{Q^m}`, restricted because `e_{φ_i}` is entire).

The proof: enlarge `R` to `R' ∈ |k^×|` and shrink `δ₀` to `δ₁ ∈ |k^×|` (fibres only grow), apply
`thm:finitepres` (`finitepres_proof`) to the mixed equations of the `(R', δ₁)`-piece over
`D_0 = Π`, with the finiteness hypothesis from `lem:truncation`(a) (`truncation_a_proof`), and
read off item (3) on the ball containing the parameter point.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7FibreCard

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-! ## Elements of `k` of large and small norm -/

omit [IsUltrametricDist Ki] in
theorem norm_theta_pow (n : ℕ) :
    ‖algebraMap (RatFunc Fq) Ki (RatFunc.X ^ n)‖ = (Fintype.card Fq : ℝ) ^ n := by
  rw [map_pow, norm_pow]
  exact congrArg (· ^ n) (CinfField.norm_theta (Fq := Fq) (K := Ki))

omit [IsUltrametricDist Ki] in
/-- Every real number is bounded by some `|θ^n|`. -/
theorem exists_k_norm_ge (x : ℝ) :
    ∃ e : RatFunc Fq, e ≠ 0 ∧ x ≤ ‖algebraMap (RatFunc Fq) Ki e‖ := by
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hq
  exact ⟨RatFunc.X ^ n, pow_ne_zero _ RatFunc.X_ne_zero, (norm_theta_pow (Fq := Fq) (Ki := Ki) n).symm ▸ hn.le⟩

omit [IsUltrametricDist Ki] in
/-- Every positive real number bounds some `|θ^{-n}| > 0`. -/
theorem exists_k_norm_le {x : ℝ} (hx : 0 < x) :
    ∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ ≤ x := by
  obtain ⟨e, he, hle⟩ := exists_k_norm_ge (Fq := Fq) (Ki := Ki) x⁻¹
  refine ⟨e⁻¹, inv_ne_zero he, ?_⟩
  have hpos : 0 < ‖algebraMap (RatFunc Fq) Ki e‖ := norm_pos_iff.mpr ((map_ne_zero _).mpr he)
  rw [map_inv₀, norm_inv]
  exact (inv_le_comm₀ hpos hx).mpr hle

/-! ## The parameter polydisc `Π` -/

/-- **The parameter polydisc `Π`.** The `k`-points `(M'_0, u)` with `|M'_0| ≤ c_M` over which `Ŵ`
has a point lie in a polydisc of radius `ρ ∈ |k^×|` about `0`: `|u| ≤ C` by
`Sec7Proofs.incid_u_bound` (`Ω_Λ u = [I | M'_0] z` has norm `≤ c R`, and `u ↦ Ω_Λ u` is bounded
below on `k_∞^{UIdx}` because the periods are `k_∞`-independent). -/
theorem param_bound (P : PeriodData G Ki) (ch : Chart G) (V : Set (Fin G.n → Kb)) (R cM : ℝ) :
    ∃ ρ : ℝ, (∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = ρ) ∧
      ∀ (M₀ : ch.MIdx → RatFunc Fq) (u : ch.UIdx → RatFunc Fq) (z : Fin G.n → Ki),
        (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
        pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈ incid ch P V R →
        ∀ a, ‖ch.ptK (Ki := Ki) (Sum.elim M₀ u) a‖ ≤ ρ := by
  obtain ⟨C, hC⟩ := Sec7Proofs.incid_u_bound G V P ch R cM
  obtain ⟨e, he, hle⟩ := exists_k_norm_ge (Fq := Fq) (Ki := Ki) (max cM C)
  refine ⟨_, ⟨e, he, rfl⟩, fun M₀ u z hM hinc a => ?_⟩
  rcases a with b | b
  · exact (hM b).trans ((le_max_left _ _).trans hle)
  · exact (hC M₀ u z hM hinc b).trans ((le_max_right _ _).trans hle)

/-! ## Items (1) and (3) of `thm:finitepres` without the field of definition

`imageAn_of_finite` (item (2)) is the only step of `thm:finitepres` that uses the hypothesis that the
coefficients lie in a finite extension of `k_∞`. Items (1) and (3) follow from `local_finite`,
`monicEqs_of_finAt`, `fibreBd_of_monic` and compactness of `D_0(k_∞)` alone. -/

open Sec7FinitePres in
/-- **`thm:finitepres`(3) without the field of definition.** If every fibre over `D_0(k_∞)` is
finite, the fibres over `D_0(k_∞)` have uniformly bounded cardinality. -/
theorem finitepres_fibreBd {N₁ M : ℕ} (c₀ : Fin N₁ → RatFunc Fq) (ρ₀ : Fin N₁ → ℝ)
    (hρ₀ : IsKRadius Fq Ki ρ₀)
    (Fs : Finset (MvPolynomial (Fin N₁) (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))))
    (hfin : ∀ y₀ : Fin N₁ → Ki, y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ →
      (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite) :
    ∃ c₁ : ℕ, ∀ y₀ : Fin N₁ → Ki,
      y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki (c₀ i)) ρ₀ → (∀ i, y₀ i ∈ kinf Fq Ki) →
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite ∧
      {z : Fin M → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.ncard ≤ c₁ := by
  classical
  set D := {y : Fin N₁ → Ki | y ∈ polydisc (ctr Fq Ki c₀) ρ₀ ∧ ∀ i, y i ∈ kinf Fq Ki} with hD
  have hloc : ∀ y ∈ D, ∃ (U : (Fin N₁ → RatFunc Fq) × ℝ) (c₁ : ℕ), BallOK Fq Ki c₀ ρ₀ U ∧
      y ∈ polydisc (ctr Fq Ki U.1) (fun _ => U.2) ∧ FibreBd Fs U c₁ := fun y hy => by
    obtain ⟨U, hok, hmem, hf⟩ := local_finite c₀ ρ₀ hρ₀ Fs hfin y hy.1 hy.2
    obtain ⟨c₁, hm⟩ := monicEqs_of_finAt Fs U hf
    exact ⟨U, c₁ ^ M, hok, hmem, fibreBd_of_monic Fs U c₁ hm⟩
  choose! Uf cf hUok hUmem hUbd using hloc
  obtain ⟨t, htD, htfin, hcov⟩ := (isCompact_D0 Fq Ki c₀ ρ₀).elim_finite_subcover_image
    (b := D) (c := fun y => polydisc (ctr Fq Ki (Uf y).1) (fun _ => (Uf y).2))
    (fun y hy => by
      obtain ⟨⟨e, he, hne⟩, -⟩ := hUok y hy
      exact isOpen_polydisc _ (hne ▸ norm_pos_iff.mpr ((map_ne_zero _).mpr he)))
    (fun y hy => Set.mem_biUnion hy (hUmem y hy))
  refine ⟨htfin.toFinset.sup cf, fun y₀ hy₀ hy₀k => ?_⟩
  obtain ⟨y, hy, hy₀y⟩ := Set.mem_iUnion₂.mp (hcov ⟨hy₀, hy₀k⟩)
  obtain ⟨h1, h2⟩ := hUbd y (htD hy) y₀ hy₀y
  exact ⟨h1, h2.trans (Finset.le_sup (f := cf) (htfin.mem_toFinset.mpr hy))⟩

/-! ## Mixed equations of a Laurent piece -/

section MixedEqs

variable [CompleteSpace Ki]

/-- A mixed equation evaluated at `(y, z)`, `|z| ≤ 1`, is `MvPolynomial.eval₂` of the evaluation
homomorphism at `z`. -/
theorem evalMixed_eq_eval₂ {ι : Type*} {M : ℕ}
    (F : MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) (y : ι → Ki)
    (z : Fin M → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) :
    evalMixed F y z =
      MvPolynomial.eval₂ (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z (fun _ => le_refl _) hz) y F := by
  rw [MvPolynomial.eval₂_eq, evalMixed]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [evalPS_eq_restrictedEval₂ _ z hz, Finsupp.prod]

variable (Ki) in
/-- The variable `X_k` of the unit polydisc ring. -/
def xS (M : ℕ) (k : Fin M) : polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) :=
  ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_monomial _ (Finsupp.single k 1) 1⟩

theorem evR_xS {M : ℕ} (z : Fin M → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) (k : Fin M) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z (fun _ => le_refl _) hz (xS Ki M k) = z k :=
  MvPowerSeries.restrictedEval₂_X _ _ _ _ k

/-- Evaluation of an additive series `∑ a_m X_k^{Q^m}`. -/
theorem evalPS_addX {M : ℕ} (Q : ℕ) (hQ : 2 ≤ Q) (a : ℕ → Ki) (k : Fin M) (z : Fin M → Ki) :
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

/-- `e_{φ_i}(r X_k)` as a restricted series on the unit polydisc. -/
def expS {M : ℕ} (i : Fin G.n) (r : Ki) (k : Fin M) : polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) :=
  ⟨addX (G.φ i).Q0 (fun m => G.expCoeffC Ki i m * r ^ ((G.φ i).Q0 ^ m)) k,
    addX_isRestricted_of_summable _ (two_le_Q0 (G.φ i)) _ k _ 1 (by simp) (by
      have := summable_expCoeff ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)) r
      simp only [DrinfeldData.expCoeff_mapAlgHom, DrinfeldData.mapAlgHom_Q0,
        IsScalarTower.coe_toAlgHom'] at this
      simpa only [one_pow, mul_one, ProdModule.expCoeffC] using this)⟩

theorem evR_expS {M : ℕ} (i : Fin G.n) (r : Ki) (k : Fin M) (z : Fin M → Ki)
    (hz : ∀ k, ‖z k‖ ≤ 1) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z (fun _ => le_refl _) hz (expS G i r k) =
      G.expPt Ki (fun _ => r * z k) i := by
  rw [← evalPS_eq_restrictedEval₂ _ z hz, expS, evalPS_addX _ (two_le_Q0 (G.φ i))]
  simp only [expPt, addConst]
  refine tsum_congr fun m => ?_
  rw [mul_pow, mul_assoc]

/-- `h(e_{G'}(r X))` for a polynomial `h` over `k̄`, as a restricted series in the first `n` of
`n + 1` variables. -/
def compS (h : MvPolynomial (Fin G.n) Kb) (r : Ki) :
    polydiscRing Ki (fun _ : Fin (G.n + 1) => (1 : ℝ)) :=
  MvPolynomial.eval₂ ((algebraMap Ki _).comp (algebraMap Kb Ki))
    (fun i => expS G i r (Fin.castSucc i)) h

theorem evR_compS (h : MvPolynomial (Fin G.n) Kb) (r : Ki)
    (z : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z (fun _ => le_refl _) hz (compS G h r) =
      evalKb h (G.expPt Ki (fun i => r * z (Fin.castSucc i))) := by
  rw [compS, MvPolynomial.eval₂_comp_left, evalKb]
  congr 1
  · ext a
    simp only [RingHom.comp_apply, MvPowerSeries.restrictedEval₂_algebraMap, RingHom.id_apply]
  · funext i
    rw [Function.comp_apply, evR_expS]
    rfl

end MixedEqs

/-- Points of `V(Ki)` through finitely many generators of the vanishing ideal. -/
theorem mem_baseExt_iff {σ : Type*} (V : Set (σ → Kb)) (gens : Finset (MvPolynomial σ Kb))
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

/-- **Mixed equations of a Laurent piece** ("Zariski closed in a larger polydisc after adding a
coordinate `w` with `w g_j(e_{G'}(z)) = 1`", before `lem:dominance`). For `R, δ ∈ |k^×|` there are
finitely many mixed equations in the base coordinates `y` (reindexed along `Fintype.equivFin`) and
the fibre coordinates `(z/r, w) ∈ B^{n+1}` (`|r| = R`, `|c| = δ`), whose fibre over every `y` is the
image of the fibre of the Laurent piece under the injective map `ι_y(z) = (z/r, c / g(e_{G'}(z)))`.
The equations are `h(e_{G'}(r z')) = 0` for generators `h` of the vanishing ideal of `V`, the rows
of `[I | M'(y)] (r z') = Ω_Λ u`, and `w g(e_{G'}(r z')) = c`.

The manuscript also records that the coefficients lie in a finite extension of `k_∞`; this is used
only for item (2) of `thm:finitepres`, not for item (3) (`finitepres_fibreBd`), and is not needed
here. -/
theorem laurent_mixed (P : PeriodData G Ki) (ch : Chart G) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (hR : ∃ r : RatFunc Fq, r ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki r‖ = R)
    (g : MvPolynomial (Fin G.n) Kb) (δ : ℝ)
    (hδ : ∃ c : RatFunc Fq, c ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki c‖ = δ) :
    ∃ (Fs : Finset (MvPolynomial (Fin (Fintype.card ch.PIdx))
        (polydiscRing Ki (fun _ : Fin (G.n + 1) => (1 : ℝ)))))
      (ι : (ch.PIdx → Ki) → (Fin G.n → Ki) → (Fin (G.n + 1) → Ki)),
      ∀ y : ch.PIdx → Ki,
        Set.InjOn (ι y) {z | pairPt ch y z ∈ laurentPiece ch P V R g δ} ∧
        ι y '' {z | pairPt ch y z ∈ laurentPiece ch P V R g δ} =
          {z' | (∀ i, ‖z' i‖ ≤ 1) ∧
            ∀ F ∈ Fs, evalMixed F (y ∘ (Fintype.equivFin ch.PIdx).symm) z' = 0} := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨r₀, hr₀, hrR⟩ := hR
  obtain ⟨c₀, hc₀, hcδ⟩ := hδ
  set r : Ki := algebraMap (RatFunc Fq) Ki r₀ with hr
  set c : Ki := algebraMap (RatFunc Fq) Ki c₀ with hc
  have hr0 : r ≠ 0 := (map_ne_zero _).mpr hr₀
  have hc0 : c ≠ 0 := (map_ne_zero _).mpr hc₀
  have hRpos : 0 < R := hrR ▸ norm_pos_iff.mpr hr0
  obtain ⟨gens, hgens⟩ := (IsNoetherian.noetherian (MvPolynomial.vanishingIdeal Kb V) :
    (MvPolynomial.vanishingIdeal Kb V).FG)
  set eP := Fintype.equivFin ch.PIdx with heP
  set S := polydiscRing Ki (fun _ : Fin (G.n + 1) => (1 : ℝ)) with hS
  let Yv : ch.PIdx → MvPolynomial (Fin (Fintype.card ch.PIdx)) S := fun a => MvPolynomial.X (eP a)
  let aS : Ki → S := fun x => algebraMap Ki S x
  let zS : Fin G.n → S := fun i => xS Ki (G.n + 1) (Fin.castSucc i)
  let rowF : ch.RIdx → MvPolynomial (Fin (Fintype.card ch.PIdx)) S := fun ρ =>
    MvPolynomial.C (aS r * zS (ch.piv ρ.1 ρ.2).1) +
      ∑ cc : ch.NP ρ.1, ∑ j, Yv (Sum.inl ⟨ρ.1, j, ρ.2, cc⟩) *
        MvPolynomial.C (aS (algebraMap Kb Ki (P.ε ρ.1 j)) * (aS r * zS cc.1.1)) -
      ∑ j, Yv (Sum.inr ⟨ρ.1, ρ.2, j⟩) * MvPolynomial.C (aS (P.ω ρ.1 j))
  let Fs : Finset (MvPolynomial (Fin (Fintype.card ch.PIdx)) S) :=
    gens.image (fun h => MvPolynomial.C (compS G h r)) ∪ Finset.univ.image rowF ∪
      {MvPolynomial.C (xS Ki (G.n + 1) (Fin.last G.n) * compS G g r - aS c)}
  let ι : (ch.PIdx → Ki) → (Fin G.n → Ki) → (Fin (G.n + 1) → Ki) := fun _ z =>
    Fin.snoc (α := fun _ => Ki) (fun i => z i / r) (c / evalKb g (G.expPt Ki z))
  refine ⟨Fs, ι, fun y => ?_⟩
  -- evaluation of the equations
  set y' := y ∘ eP.symm with hy'
  have hY : ∀ (z' : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z' k‖ ≤ 1) (a : ch.PIdx),
      MvPolynomial.eval₂ (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z' (fun _ => le_refl _) hz) y' (Yv a) =
        y a := fun z' hz a => by
    simp [Yv, hy']
  have haS : ∀ (z' : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z' k‖ ≤ 1) (x : Ki),
      MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z' (fun _ => le_refl _) hz (aS x) = x :=
    fun z' hz x => MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ x
  have hrow : ∀ (z' : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z' k‖ ≤ 1) (ρ : ch.RIdx),
      evalMixed (rowF ρ) y' z' =
        ch.rowEq (ch.Mof P y) (fun i => r * z' (Fin.castSucc i)) ρ -
          ch.omegaMap P (ch.uOf y) ρ := fun z' hz ρ => by
    rw [evalMixed_eq_eval₂ _ _ _ hz]
    simp only [rowF, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hY z' hz, haS z' hz, map_mul, zS, evR_xS, Chart.rowEq, Chart.Mof, Chart.omegaMap, Chart.uOf, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun cc _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hgen : ∀ (z' : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z' k‖ ≤ 1) (h : MvPolynomial (Fin G.n) Kb),
      evalMixed (MvPolynomial.C (compS G h r)) y' z' =
        evalKb h (G.expPt Ki (fun i => r * z' (Fin.castSucc i))) := fun z' hz h => by
    rw [evalMixed_eq_eval₂ _ _ _ hz, MvPolynomial.eval₂_C, evR_compS]
  have hw : ∀ (z' : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z' k‖ ≤ 1),
      evalMixed (MvPolynomial.C (xS Ki (G.n + 1) (Fin.last G.n) * compS G g r - aS c) :
          MvPolynomial (Fin (Fintype.card ch.PIdx)) S) y' z' =
        z' (Fin.last G.n) * evalKb g (G.expPt Ki (fun i => r * z' (Fin.castSucc i))) - c :=
    fun z' hz => by
      rw [evalMixed_eq_eval₂ _ _ _ hz, MvPolynomial.eval₂_C, map_sub, map_mul, evR_xS,
        evR_compS, haS z' hz]
  have hFs : ∀ (z' : Fin (G.n + 1) → Ki) (hz : ∀ k, ‖z' k‖ ≤ 1),
      (∀ F ∈ Fs, evalMixed F y' z' = 0) ↔
        (∀ h ∈ gens, evalKb h (G.expPt Ki (fun i => r * z' (Fin.castSucc i))) = 0) ∧
        (∀ ρ, ch.rowEq (ch.Mof P y) (fun i => r * z' (Fin.castSucc i)) ρ =
          ch.omegaMap P (ch.uOf y) ρ) ∧
        z' (Fin.last G.n) * evalKb g (G.expPt Ki (fun i => r * z' (Fin.castSucc i))) = c :=
    fun z' hz => by
      simp only [Fs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro H
        refine ⟨fun h hh => ?_, fun ρ => ?_, ?_⟩
        · rw [← hgen z' hz]
          exact H _ (Or.inl (Or.inl ⟨h, hh, rfl⟩))
        · rw [← sub_eq_zero, ← hrow z' hz]
          exact H _ (Or.inl (Or.inr ⟨ρ, rfl⟩))
        · rw [← sub_eq_zero, ← hw z' hz]
          exact H _ (Or.inr rfl)
      · rintro ⟨H1, H2, H3⟩ F hF
        rcases hF with (⟨h, hh, rfl⟩ | ⟨ρ, rfl⟩) | rfl
        · rw [hgen z' hz]
          exact H1 h hh
        · rw [hrow z' hz, H2 ρ, sub_self]
        · rw [hw z' hz, H3, sub_self]
  have hrz : ∀ z : Fin G.n → Ki, (fun i => r * (z i / r)) = z := fun z => by
    funext i
    field_simp
  refine ⟨fun z₁ _ z₂ _ h12 => ?_, ?_⟩
  · funext i
    have := congr_fun h12 (Fin.castSucc i)
    simp only [ι, Fin.snoc_castSucc] at this
    exact (div_left_inj₀ hr0).mp this
  ext z'
  constructor
  · rintro ⟨z, ⟨⟨⟨hzR, hzV⟩, hzrow⟩, hzg⟩, rfl⟩
    have hgpos : 0 < ‖evalKb g (G.expPt Ki z)‖ :=
      lt_of_lt_of_le (hcδ ▸ norm_pos_iff.mpr hc0) hzg
    have hz1 : ∀ k, ‖ι y z k‖ ≤ 1 := fun k => by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [ι, Fin.snoc_last, norm_div]
        rw [div_le_one hgpos]
        exact hcδ ▸ hzg
      · simp only [ι, Fin.snoc_castSucc, norm_div]
        rw [div_le_one (norm_pos_iff.mpr hr0)]
        exact hrR ▸ hzR i
    refine ⟨hz1, (hFs _ hz1).mpr ?_⟩
    have hzz : (fun i => r * ι y z (Fin.castSucc i)) = z := by
      simp only [ι, Fin.snoc_castSucc]
      exact hrz z
    rw [hzz]
    refine ⟨(mem_baseExt_iff V gens hgens _).mp hzV, fun ρ => congr_fun hzrow ρ, ?_⟩
    simp only [ι, Fin.snoc_last]
    exact div_mul_cancel₀ c (norm_pos_iff.mp hgpos)
  · rintro ⟨hz1, hF⟩
    obtain ⟨H1, H2, H3⟩ := (hFs z' hz1).mp hF
    set z : Fin G.n → Ki := fun i => r * z' (Fin.castSucc i) with hzdef
    have hg0 : evalKb g (G.expPt Ki z) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at H3
      exact hc0 H3.symm
    refine ⟨z, ⟨⟨⟨fun i => ?_, (mem_baseExt_iff V gens hgens _).mpr H1⟩, funext H2⟩, ?_⟩, ?_⟩
    · show ‖r * z' (Fin.castSucc i)‖ ≤ R
      rw [norm_mul, ← hrR]
      exact mul_le_of_le_one_right (norm_nonneg _) (hz1 _)
    · show δ ≤ ‖evalKb g (G.expPt Ki z)‖
      have h3 := congr_arg norm H3
      rw [norm_mul] at h3
      rw [← hcδ, ← h3]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz1 _)
    · funext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp only [ι, Fin.snoc_last]
        rw [div_eq_iff hg0, ← H3]
      · simp only [ι, Fin.snoc_castSucc, hzdef]
        field_simp

/-! ## Monotonicity of Laurent pieces -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
theorem laurentPiece_mono (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb))
    {R R' δ δ' : ℝ} (hR : R ≤ R') (hδ : δ' ≤ δ) (g : MvPolynomial (Fin G.n) Kb) :
    laurentPiece ch P V R g δ ⊆ laurentPiece ch P V R' g δ' := by
  rintro w ⟨⟨⟨hz, hV⟩, hrow⟩, hg⟩
  exact ⟨⟨⟨fun i => (hz i).trans hR, hV⟩, hrow⟩, hδ.trans hg⟩

/-! ## The theorem -/

theorem fibre_card_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V) (d : ℕ)
    (hd : varDim V = d) (hd1 : 1 ≤ d) (s : ℕ) (hs : d ≤ s) (A : Set (Fin G.n → Kb))
    (hAV : A ⊆ V) (hAne : A ≠ V) (hanA : anLocus G Kb s V ⊆ A) {l : ℕ}
    (g : Fin l → MvPolynomial (Fin G.n) Kb) (hgK : ∀ j e, (g j).coeff e ∈ K)
    (hgA : A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g))) (P : PeriodData G Ki)
    (R : ℝ) (hR : 0 < R) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (cM : ℝ) (ch : Chart G) (hch : s ≤ ch.m) :
    ∃ c₁ : ℕ, ∀ M₀ : ch.MIdx → RatFunc Fq, (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) →
      ∀ (u : ch.UIdx → RatFunc Fq) (j : Fin l),
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.Finite ∧
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.ncard ≤ c₁ := by
  -- `R ≤ R' ∈ |k^×|`, `δ₀ ≥ δ₁ ∈ |k^×|`
  obtain ⟨r, hr0, hrR⟩ := exists_k_norm_ge (Fq := Fq) (Ki := Ki) R
  obtain ⟨c, hc0, hcδ⟩ := exists_k_norm_le (Fq := Fq) (Ki := Ki) hδ₀
  set R' := ‖algebraMap (RatFunc Fq) Ki r‖ with hR'
  set δ₁ := ‖algebraMap (RatFunc Fq) Ki c‖ with hδ₁
  have hR'k : ∃ r' : Ki, r' ≠ 0 ∧ ‖r'‖ = R' := ⟨_, (map_ne_zero _).mpr hr0, rfl⟩
  have hδ₁pos : 0 < δ₁ := norm_pos_iff.mpr ((map_ne_zero _).mpr hc0)
  -- the polydisc `Π`
  obtain ⟨ρ, hρk, hρ⟩ := param_bound G P ch V R cM
  set eP := Fintype.equivFin ch.PIdx with heP
  have hsub : ∀ (y : ch.PIdx → Ki) (j : Fin l),
      {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀} ⊆
        {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R' (g j) δ₁} :=
    fun y j z hz => laurentPiece_mono G ch P V hrR hcδ (g j) hz
  -- per piece
  have hpiece : ∀ j : Fin l, ∃ c₁ : ℕ, ∀ M₀ : ch.MIdx → RatFunc Fq,
      (∀ b, ‖algebraMap (RatFunc Fq) Ki (M₀ b)‖ ≤ cM) → ∀ u : ch.UIdx → RatFunc Fq,
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.Finite ∧
        {z : Fin G.n → Ki | pairPt ch (ch.ptK (Sum.elim M₀ u)) z ∈
            laurentPiece ch P V R (g j) δ₀}.ncard ≤ c₁ := by
    intro j
    obtain ⟨Fs, ι, hι⟩ := laurent_mixed G P ch V R' ⟨r, hr0, rfl⟩ (g j) δ₁ ⟨c, hc0, rfl⟩
    have hfibre : ∀ y : Fin (Fintype.card ch.PIdx) → Ki,
        {z' : Fin (G.n + 1) → Ki | (∀ i, ‖z' i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y z' = 0} =
          ι (y ∘ eP) '' {z | pairPt ch (y ∘ eP) z ∈ laurentPiece ch P V R' (g j) δ₁} := by
      intro y
      rw [(hι (y ∘ eP)).2]
      have : (y ∘ eP) ∘ (Fintype.equivFin ch.PIdx).symm = y := by
        funext i
        simp [heP]
      rw [this]
    have hfin : ∀ y₀ : Fin (Fintype.card ch.PIdx) → Ki,
        y₀ ∈ polydisc (fun i => algebraMap (RatFunc Fq) Ki ((0 : Fin (Fintype.card ch.PIdx) → RatFunc Fq) i))
          (fun _ => ρ) → (∀ i, y₀ i ∈ kinf Fq Ki) →
        {z : Fin (G.n + 1) → Ki | (∀ i, ‖z i‖ ≤ 1) ∧ ∀ F ∈ Fs, evalMixed F y₀ z = 0}.Finite := by
      intro y₀ _ _
      rw [hfibre]
      exact (Sec7Proofs.truncation_a_proof G hP hT hG hmax K hK V hV hVK d hd hd1 s hs A hAV hAne
        hanA g hgK hgA P ch hch R' hR'k δ₁ hδ₁pos j (y₀ ∘ eP)).image _
    obtain ⟨c₁, hc₁⟩ := finitepres_fibreBd (Fq := Fq) (Ki := Ki)
      (0 : Fin (Fintype.card ch.PIdx) → RatFunc Fq) (fun _ => ρ) (fun _ => hρk) Fs hfin
    refine ⟨c₁, fun M₀ hM₀ u => ?_⟩
    set y : ch.PIdx → Ki := ch.ptK (Sum.elim M₀ u) with hy
    set Zf := {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R (g j) δ₀} with hZf
    rcases Set.eq_empty_or_nonempty Zf with hE | ⟨z₀, hz₀⟩
    · rw [hE]
      simp
    -- the parameter point lies in `Π` and is a `k_∞`-point
    have hy₀ : y ∘ eP.symm ∈ polydisc
        (fun i => algebraMap (RatFunc Fq) Ki ((0 : Fin (Fintype.card ch.PIdx) → RatFunc Fq) i)) (fun _ => ρ) := by
      intro i
      simp only [Pi.zero_apply, map_zero, sub_zero, Function.comp_apply]
      exact hρ M₀ u z₀ hM₀ hz₀.1 _
    have hyk : ∀ i, (y ∘ eP.symm) i ∈ kinf Fq Ki := fun i =>
      Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.mpr ⟨_, rfl⟩)
    obtain ⟨hmfin, hmcard⟩ := hc₁ _ hy₀ hyk
    have hmix := hfibre (y ∘ eP.symm)
    have hyy : (y ∘ eP.symm) ∘ eP = y := by
      funext i
      simp
    rw [hyy] at hmix
    set Z' := {z : Fin G.n → Ki | pairPt ch y z ∈ laurentPiece ch P V R' (g j) δ₁} with hZ'
    have hinj := (hι y).1
    have hZ'fin : Z'.Finite := by
      refine Set.Finite.of_finite_image ?_ hinj
      rw [← hmix]
      exact hmfin
    have hZ'card : Z'.ncard ≤ c₁ := by
      rw [← hinj.ncard_image, ← hmix]
      exact hmcard
    exact ⟨hZ'fin.subset (hsub y j), (Set.ncard_le_ncard (hsub y j) hZ'fin).trans hZ'card⟩
  choose cf hcf using hpiece
  refine ⟨Finset.univ.sup cf, fun M₀ hM₀ u j => ?_⟩
  obtain ⟨h1, h2⟩ := hcf j M₀ hM₀ u
  exact ⟨h1, h2.trans (Finset.le_sup (f := cf) (Finset.mem_univ j))⟩

end

end ZilberPinkLowDim.Sec7FibreCard
