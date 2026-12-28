module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7TruncationA
public import DrinfeldZilberPinkLowDim.Proofs.Sec7FinitePres
public import DrinfeldZilberPinkLowDim.Infra.KinfPeriods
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
# The Laurent piece as a mixed system over a finite extension of `k_∞`

Proves `laurent_model_aux`, the content of `Sec7Proofs.laurent_model` (`Proofs/Sec7Strata.lean`,
piece (a) of `strata_local`), with the zero set `modelZero` written out (this file cannot import
`Sec7Strata`).

For `r, c_δ ∈ k^×` the Laurent piece `Ŵ_{|r|} ∩ {|g(e_{G'}(z))| ≥ |c_δ|}` is, after `z = r z̃` and
with `w̃ = c_δ / g(e_{G'}(z))`, the zero set in `Ki^{PIdx} × B(0, 1)^{n+1}` of the mixed equations
`h(e_{G'}(r z̃)) = 0` (generators `h` of the vanishing ideal of `V`), the rows of
`[I | M'(y)] (r z̃) = Ω_Λ u`, and `w̃ g(e_{G'}(r z̃)) = c_δ` (as in `Sec7FibreCard.laurent_mixed`,
whose helpers `xS`, `expS`, `compS`, `mem_baseExt_iff` are repeated here because
`Sec7FibreCard` imports `Sec7Strata`).

The coefficients of these equations lie in `k_∞(s)` for the finite set `s` of: the images in `Ki` of
the coefficients of the generators `h`, of `g`, of the `φ_i` and of the `ε_{λ,j}` (algebraic over
`k`), and finitely many elements generating fields containing the periods `ω_{λ,j}`
(`KinfPeriods.period_mem_closure`). The coefficients of `e_{φ_i}` lie in `k_∞(κ(φ_i))`
(`KinfPeriods.expCoeff_mem`), and `r, c_δ ∈ k`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7LaurentModel

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-! ## Restricted series of a Laurent piece (as in `Sec7FibreCard`) -/

section MixedEqs

variable [CompleteSpace Ki]

theorem evalMixed_eq_eval₂ {ι : Type*} {M : ℕ}
    (F : MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) (y : ι → Ki)
    (z : Fin M → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) :
    evalMixed F y z =
      MvPolynomial.eval₂ (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z (fun _ => le_refl _) hz) y F := by
  rw [MvPolynomial.eval₂_eq, evalMixed]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [evalPS_eq_restrictedEval₂ _ z hz, Finsupp.prod]

variable (Ki) in
def xS (M : ℕ) (k : Fin M) : polydiscRing Ki (fun _ : Fin M => (1 : ℝ)) :=
  ⟨MvPowerSeries.X k, MvPowerSeries.isRestricted_monomial _ (Finsupp.single k 1) 1⟩

theorem evR_xS {M : ℕ} (z : Fin M → Ki) (hz : ∀ k, ‖z k‖ ≤ 1) (k : Fin M) :
    MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z (fun _ => le_refl _) hz (xS Ki M k) = z k :=
  MvPowerSeries.restrictedEval₂_X _ _ _ _ k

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

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] in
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

/-! ## Series and mixed equations with coefficients in a subfield -/

section Coeffs

/-- Power series with all coefficients in `S`. -/
def psSub (M : ℕ) (S : Subfield Ki) : Subring (MvPowerSeries (Fin M) Ki) where
  carrier := {f | ∀ e, MvPowerSeries.coeff e f ∈ S}
  mul_mem' := fun {f g} hf hg e => by
    rw [MvPowerSeries.coeff_mul]
    exact S.sum_mem fun p _ => S.mul_mem (hf _) (hg _)
  one_mem' := fun e => by
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  add_mem' := fun {f g} hf hg e => by rw [map_add]; exact S.add_mem (hf e) (hg e)
  zero_mem' := fun e => by rw [map_zero]; exact S.zero_mem
  neg_mem' := fun {f} hf e => by rw [map_neg]; exact S.neg_mem (hf e)

/-- Restricted series with all coefficients in `S`. -/
def qSub (M : ℕ) (S : Subfield Ki) : Subring (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) :=
  (psSub M S).comap (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : Fin M => (1 : ℝ))).subtype

theorem mem_qSub {M : ℕ} {S : Subfield Ki} (f : polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) :
    f ∈ qSub M S ↔ ∀ e, MvPowerSeries.coeff e (f : MvPowerSeries (Fin M) Ki) ∈ S := Iff.rfl

/-- Mixed polynomials whose coefficient series have coefficients in `S`. -/
def rSub (ι : Type*) (M : ℕ) (S : Subfield Ki) :
    Subring (MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) :=
  (MvPolynomial.map (qSub M S).subtype).range

theorem mixedCoeffs_subset {ι : Type*} {M : ℕ} {S : Subfield Ki}
    {F : MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))} (hF : F ∈ rSub ι M S) :
    mixedCoeffs F ⊆ S := by
  rintro c ⟨α, e, rfl⟩
  obtain ⟨F', rfl⟩ := hF
  rw [MvPolynomial.coeff_map]
  exact (F'.coeff α).2 e

theorem C_mem_rSub {ι : Type*} {M : ℕ} {S : Subfield Ki}
    {a : polydiscRing Ki (fun _ : Fin M => (1 : ℝ))} (ha : a ∈ qSub M S) :
    (MvPolynomial.C a : MvPolynomial ι _) ∈ rSub ι M S :=
  ⟨MvPolynomial.C ⟨a, ha⟩, by rw [MvPolynomial.map_C]; rfl⟩

theorem X_mem_rSub {ι : Type*} {M : ℕ} {S : Subfield Ki} (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) ∈
      rSub ι M S :=
  ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩

theorem algebraMap_mem_qSub {M : ℕ} {S : Subfield Ki} {x : Ki} (hx : x ∈ S) :
    algebraMap Ki (polydiscRing Ki (fun _ : Fin M => (1 : ℝ))) x ∈ qSub M S := by
  intro e
  change MvPowerSeries.coeff e (MvPowerSeries.C x) ∈ S
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hx
  · exact S.zero_mem

theorem xS_mem_qSub {M : ℕ} {S : Subfield Ki} (k : Fin M) : xS Ki M k ∈ qSub M S := by
  classical
  intro e
  change MvPowerSeries.coeff e (MvPowerSeries.X k) ∈ S
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

end Coeffs

/-! ## The model -/

/-- **The Laurent piece as a mixed system over a finite extension of `k_∞`**
(`Sec7Proofs.laurent_model` with `modelZero` written out). -/
theorem laurent_model_aux (V : Set (Fin G.n → Kb)) (P : PeriodData G Ki) (ch : Chart G)
    (g : MvPolynomial (Fin G.n) Kb) (r cδ : RatFunc Fq) (hr : r ≠ 0) (hcδ : cδ ≠ 0) :
    ∃ Fs : Finset (MvPolynomial ch.PIdx (polydiscRing Ki (fun _ : Fin (G.n + 1) => (1 : ℝ)))),
      IsOverFiniteKinf Fq Ki (⋃ F ∈ Fs, mixedCoeffs F) ∧
      ∀ x : ch.PIdx ⊕ Fin (G.n + 1) → Ki,
        ((∀ k, ‖x (Sum.inr k)‖ ≤ 1) ∧
          ∀ F ∈ Fs, evalMixed F (fun a => x (Sum.inl a)) (fun k => x (Sum.inr k)) = 0) ↔
        pairPt ch (fun a => x (Sum.inl a))
            (fun i => algebraMap (RatFunc Fq) Ki r * x (Sum.inr (Fin.castSucc i))) ∈
          laurentPiece ch P V ‖algebraMap (RatFunc Fq) Ki r‖ g
            ‖algebraMap (RatFunc Fq) Ki cδ‖ ∧
        x (Sum.inr (Fin.last G.n)) = algebraMap (RatFunc Fq) Ki cδ /
          evalKb g (G.expPt Ki
            (fun i => algebraMap (RatFunc Fq) Ki r * x (Sum.inr (Fin.castSucc i)))) := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  set rK : Ki := algebraMap (RatFunc Fq) Ki r with hrK
  set c : Ki := algebraMap (RatFunc Fq) Ki cδ with hc
  have hr0 : rK ≠ 0 := (map_ne_zero _).mpr hr
  have hc0 : c ≠ 0 := (map_ne_zero _).mpr hcδ
  obtain ⟨gens, hgens⟩ := (IsNoetherian.noetherian (MvPolynomial.vanishingIdeal Kb V) :
    (MvPolynomial.vanishingIdeal Kb V).FG)
  set S := polydiscRing Ki (fun _ : Fin (G.n + 1) => (1 : ℝ)) with hS
  let Yv : ch.PIdx → MvPolynomial ch.PIdx S := fun a => MvPolynomial.X a
  let aS : Ki → S := fun x => algebraMap Ki S x
  let zS : Fin G.n → S := fun i => xS Ki (G.n + 1) (Fin.castSucc i)
  let rowF : ch.RIdx → MvPolynomial ch.PIdx S := fun ρ =>
    MvPolynomial.C (aS rK * zS (ch.piv ρ.1 ρ.2).1) +
      ∑ cc : ch.NP ρ.1, ∑ j, Yv (Sum.inl ⟨ρ.1, j, ρ.2, cc⟩) *
        MvPolynomial.C (aS (algebraMap Kb Ki (P.ε ρ.1 j)) * (aS rK * zS cc.1.1)) -
      ∑ j, Yv (Sum.inr ⟨ρ.1, ρ.2, j⟩) * MvPolynomial.C (aS (P.ω ρ.1 j))
  let Fs : Finset (MvPolynomial ch.PIdx S) :=
    gens.image (fun h => MvPolynomial.C (compS G h rK)) ∪ Finset.univ.image rowF ∪
      {MvPolynomial.C (xS Ki (G.n + 1) (Fin.last G.n) * compS G g rK - aS c)}
  refine ⟨Fs, ?_, ?_⟩
  /- coefficients -/
  · -- the finite set `s`
    have hKb : ∀ a : Kb, IsAlgebraic (kinf Fq Ki) (algebraMap Kb Ki a) := by
      intro a
      have h1 := (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) a).algHom
        (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)
      rw [IsScalarTower.coe_toAlgHom'] at h1
      exact KinfPeriods.isAlgebraic_kinf_of_ratFunc h1
    let φK : Fin G.cd.ℓ → DrinfeldData Fq Ki := fun lam =>
      (G.cd.ψ lam).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)
    have hper : ∀ lam j, ∃ T : Finset Ki, (∀ x ∈ T, IsAlgebraic (kinf Fq Ki) x) ∧
        P.ω lam j ∈ Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (T : Set Ki)) := by
      intro lam j
      refine KinfPeriods.period_mem_closure (φK lam)
        (fun i => KinfPeriods.isAlgebraic_kinf_of_ratFunc ((φK lam).κ_alg i)) _ ?_
      have := (P.hω lam).1 j
      rw [periodLattice, Set.mem_setOf_eq, expPsi_eq_expVal] at this
      exact this
    choose Tω hTalg hTmem using hper
    let sKb : Finset Kb :=
      gens.biUnion (fun h => h.support.image h.coeff) ∪ g.support.image g.coeff ∪
        Finset.univ.biUnion (fun i : Fin G.n => (Finset.range ((G.φ i).r + 1)).image (G.φ i).κ) ∪
        Finset.univ.biUnion (fun lam : Fin G.cd.ℓ => Finset.univ.image (P.ε lam))
    let s : Finset Ki := sKb.image (algebraMap Kb Ki) ∪
      Finset.univ.biUnion (fun lam : Fin G.cd.ℓ => Finset.univ.biUnion (Tω lam))
    have hsalg : ∀ x ∈ s, IsAlgebraic (kinf Fq Ki) x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
        exact hKb a
      · obtain ⟨lam, -, hx⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.mp hx
        exact hTalg lam j x hx
    refine ⟨s, hsalg, ?_⟩
    set S0 := Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (s : Set Ki)) with hS0
    have hkS0 : ∀ a : RatFunc Fq, algebraMap (RatFunc Fq) Ki a ∈ S0 := fun a =>
      Subfield.subset_closure (Or.inl (KinfPeriods.algebraMap_mem_kinf a))
    have hKbS0 : ∀ a ∈ sKb, algebraMap Kb Ki a ∈ S0 := fun a ha =>
      Subfield.subset_closure (Or.inr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))
    have hωS0 : ∀ lam j, P.ω lam j ∈ S0 := fun lam j =>
      Subfield.closure_mono (Set.union_subset_union_right _ (fun x hx =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lam, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩⟩))) (hTmem lam j)
    have hεS0 : ∀ lam j, algebraMap Kb Ki (P.ε lam j) ∈ S0 := fun lam j =>
      hKbS0 _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨lam, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
    have hexpS0 : ∀ i m, G.expCoeffC Ki i m ∈ S0 := by
      intro i m
      have := KinfPeriods.expCoeff_mem
        ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)) S0 (hkS0 RatFunc.X)
        (fun j => ?_) m
      · simpa only [DrinfeldData.expCoeff_mapAlgHom, IsScalarTower.coe_toAlgHom',
          ProdModule.expCoeffC] using this
      · show algebraMap Kb Ki ((G.φ i).κ j) ∈ S0
        by_cases hj : j ≤ (G.φ i).r
        · exact hKbS0 _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
              ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩)))
        · rw [(G.φ i).κ_supp j (Or.inr (by omega)), map_zero]; exact S0.zero_mem
    have hexpS : ∀ i k, expS G i rK k ∈ qSub (G.n + 1) S0 := by
      intro i k e
      change MvPowerSeries.coeff e (addX (G.φ i).Q0
        (fun m => G.expCoeffC Ki i m * rK ^ ((G.φ i).Q0 ^ m)) k) ∈ S0
      change (if h : ∃ m, e = Finsupp.single k ((G.φ i).Q0 ^ m) then
        G.expCoeffC Ki i (Nat.find h) * rK ^ ((G.φ i).Q0 ^ (Nat.find h)) else 0) ∈ S0
      split_ifs
      · exact S0.mul_mem (hexpS0 i _) (S0.pow_mem (hkS0 r) _)
      · exact S0.zero_mem
    have hcompS : ∀ h : MvPolynomial (Fin G.n) Kb, (∀ d ∈ h.support, h.coeff d ∈ sKb) →
        compS G h rK ∈ qSub (G.n + 1) S0 := by
      intro h hh
      rw [compS, MvPolynomial.eval₂_eq]
      refine Subring.sum_mem _ fun d hd => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ =>
        Subring.pow_mem _ (hexpS i _) _)
      exact algebraMap_mem_qSub (hKbS0 _ (hh d hd))
    have hgensS : ∀ h ∈ gens, ∀ d ∈ h.support, h.coeff d ∈ sKb := fun h hh d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image_of_mem _ hd⟩)))
    have hgS : ∀ d ∈ g.support, g.coeff d ∈ sKb := fun d hd =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hd)))
    have haS : ∀ x ∈ S0, aS x ∈ qSub (G.n + 1) S0 := fun x hx => algebraMap_mem_qSub hx
    have hFsR : ∀ F ∈ Fs, F ∈ rSub ch.PIdx (G.n + 1) S0 := by
      intro F hF
      simp only [Fs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hF
      rcases hF with (⟨h, hh, rfl⟩ | ⟨ρ, rfl⟩) | rfl
      · exact C_mem_rSub (hcompS h (hgensS h hh))
      · refine Subring.sub_mem _ (Subring.add_mem _ (C_mem_rSub (Subring.mul_mem _
          (haS _ (hkS0 r)) (xS_mem_qSub _))) (Subring.sum_mem _ fun cc _ => Subring.sum_mem _
          fun j _ => Subring.mul_mem _ (X_mem_rSub _) (C_mem_rSub ?_)))
          (Subring.sum_mem _ fun j _ => Subring.mul_mem _ (X_mem_rSub _)
            (C_mem_rSub (haS _ (hωS0 _ _))))
        exact Subring.mul_mem _ (haS _ (hεS0 _ _))
          (Subring.mul_mem _ (haS _ (hkS0 r)) (xS_mem_qSub _))
      · exact C_mem_rSub (Subring.sub_mem _ (Subring.mul_mem _ (xS_mem_qSub _) (hcompS g hgS))
          (haS _ (hkS0 cδ)))
    intro c' hc'
    obtain ⟨F, ⟨hF, hc'F⟩⟩ := Set.mem_iUnion₂.mp hc'
    exact mixedCoeffs_subset (hFsR F hF) hc'F
  /- the zero set -/
  intro x
  set y : ch.PIdx → Ki := fun a => x (Sum.inl a) with hy
  set z' : Fin (G.n + 1) → Ki := fun k => x (Sum.inr k) with hz'
  have hY : ∀ (hz : ∀ k, ‖z' k‖ ≤ 1) (a : ch.PIdx),
      MvPolynomial.eval₂ (MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z' (fun _ => le_refl _) hz)
        y (Yv a) = y a := fun hz a => by
    simp [Yv]
  have haS : ∀ (hz : ∀ k, ‖z' k‖ ≤ 1) (x : Ki),
      MvPowerSeries.restrictedEval₂ (RingHom.id Ki) z' (fun _ => le_refl _) hz (aS x) = x :=
    fun hz x => MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ x
  have hrow : ∀ (hz : ∀ k, ‖z' k‖ ≤ 1) (ρ : ch.RIdx),
      evalMixed (rowF ρ) y z' =
        ch.rowEq (ch.Mof P y) (fun i => rK * z' (Fin.castSucc i)) ρ -
          ch.omegaMap P (ch.uOf y) ρ := fun hz ρ => by
    rw [evalMixed_eq_eval₂ _ _ _ hz]
    simp only [rowF, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, hY hz, haS hz, map_mul, zS, evR_xS,
      Chart.rowEq, Chart.Mof, Chart.omegaMap, Chart.uOf, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun cc _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
  have hgen : ∀ (hz : ∀ k, ‖z' k‖ ≤ 1) (h : MvPolynomial (Fin G.n) Kb),
      evalMixed (MvPolynomial.C (compS G h rK) : MvPolynomial ch.PIdx S) y z' =
        evalKb h (G.expPt Ki (fun i => rK * z' (Fin.castSucc i))) := fun hz h => by
    rw [evalMixed_eq_eval₂ _ _ _ hz, MvPolynomial.eval₂_C, evR_compS]
  have hw : ∀ (hz : ∀ k, ‖z' k‖ ≤ 1),
      evalMixed (MvPolynomial.C (xS Ki (G.n + 1) (Fin.last G.n) * compS G g rK - aS c) :
          MvPolynomial ch.PIdx S) y z' =
        z' (Fin.last G.n) * evalKb g (G.expPt Ki (fun i => rK * z' (Fin.castSucc i))) - c :=
    fun hz => by
      rw [evalMixed_eq_eval₂ _ _ _ hz, MvPolynomial.eval₂_C, map_sub, map_mul, evR_xS,
        evR_compS, haS hz]
  have hFs : ∀ (hz : ∀ k, ‖z' k‖ ≤ 1),
      (∀ F ∈ Fs, evalMixed F y z' = 0) ↔
        (∀ h ∈ gens, evalKb h (G.expPt Ki (fun i => rK * z' (Fin.castSucc i))) = 0) ∧
        (∀ ρ, ch.rowEq (ch.Mof P y) (fun i => rK * z' (Fin.castSucc i)) ρ =
          ch.omegaMap P (ch.uOf y) ρ) ∧
        z' (Fin.last G.n) * evalKb g (G.expPt Ki (fun i => rK * z' (Fin.castSucc i))) = c :=
    fun hz => by
      simp only [Fs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro H
        refine ⟨fun h hh => ?_, fun ρ => ?_, ?_⟩
        · rw [← hgen hz]
          exact H _ (Or.inl (Or.inl ⟨h, hh, rfl⟩))
        · rw [← sub_eq_zero, ← hrow hz]
          exact H _ (Or.inl (Or.inr ⟨ρ, rfl⟩))
        · rw [← sub_eq_zero, ← hw hz]
          exact H _ (Or.inr rfl)
      · rintro ⟨H1, H2, H3⟩ F hF
        rcases hF with (⟨h, hh, rfl⟩ | ⟨ρ, rfl⟩) | rfl
        · rw [hgen hz]
          exact H1 h hh
        · rw [hrow hz, H2 ρ, sub_self]
        · rw [hw hz, H3, sub_self]
  set z : Fin G.n → Ki := fun i => rK * z' (Fin.castSucc i) with hzdef
  constructor
  · rintro ⟨hz1, hF⟩
    obtain ⟨H1, H2, H3⟩ := (hFs hz1).mp hF
    have hg0 : evalKb g (G.expPt Ki z) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at H3
      exact hc0 H3.symm
    refine ⟨⟨⟨⟨fun i => ?_, (mem_baseExt_iff V gens hgens _).mpr H1⟩, funext H2⟩, ?_⟩, ?_⟩
    · show ‖rK * z' (Fin.castSucc i)‖ ≤ ‖rK‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hz1 _)
    · show ‖c‖ ≤ ‖evalKb g (G.expPt Ki z)‖
      have h3 := congr_arg norm H3
      rw [norm_mul] at h3
      rw [← h3]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz1 _)
    · show z' (Fin.last G.n) = c / evalKb g (G.expPt Ki z)
      rw [eq_div_iff hg0, H3]
  · rintro ⟨⟨⟨⟨hzR, hzV⟩, hzrow⟩, hzg⟩, hlast⟩
    change ‖c‖ ≤ ‖evalKb g (G.expPt Ki z)‖ at hzg
    change z' (Fin.last G.n) = c / evalKb g (G.expPt Ki z) at hlast
    have hgpos : 0 < ‖evalKb g (G.expPt Ki z)‖ :=
      lt_of_lt_of_le (norm_pos_iff.mpr hc0) hzg
    have hz1 : ∀ k, ‖z' k‖ ≤ 1 := fun k => by
      refine Fin.lastCases ?_ (fun i => ?_) k
      · rw [hlast, norm_div, div_le_one hgpos]
        exact hzg
      · have := hzR i
        change ‖rK * z' (Fin.castSucc i)‖ ≤ ‖rK‖ at this
        rw [norm_mul] at this
        exact le_of_mul_le_mul_left (by rwa [mul_one]) (norm_pos_iff.mpr hr0)
    refine ⟨hz1, (hFs hz1).mpr ⟨(mem_baseExt_iff V gens hgens _).mp hzV,
      fun ρ => congr_fun hzrow ρ, ?_⟩⟩
    rw [hlast]
    exact div_mul_cancel₀ c (norm_pos_iff.mp hgpos)

end

end ZilberPinkLowDim.Sec7LaurentModel
