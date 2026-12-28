module

public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.VarDim
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale
public import TauCeti.RingTheory.MvPowerSeries.Rescale
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import all Mathlib.RingTheory.MvPowerSeries.Rename
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Rescale

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `H_BinyaminiKato` on a ball (`bk_ball`, proof of `thm:rigid`)

Proves the statement of `ZilberPinkLowDim.Sec7Proofs.bk_ball` (`Proofs/Sec7CountIncid.lean`) as
`bk_ball_proof`: the `k`-rational affine rescaling `y = cy + e f` (`|e| = η`, BK section 5.2.2)
moves the analytic subset `anSetAt cy η Hs` of the ball to the unit polydisc, where
`H_BinyaminiKato` applies (base the `M'`-coordinates, fibre the `u`-coordinates, reindexed along
`Fintype.equivFin`). Ingredients:

* `evalPS_rescale`, `evalPS_renameEquiv`: evaluation of rescaled and renamed series (termwise);
* `hdeg_sub_div_le`: `H((u - c)/e) ≤ H(u) H(c) H(e)` on `k = 𝔽_q(θ)`;
* the affine map `A f = cy_u + e f` is a polynomial map with polynomial inverse, so it preserves
  `varDim`, Zariski closedness and Zariski closures;
* the Tate algebra isomorphism `K⟨f⟩ ≃ K⟨(u - cy_u)/η⟩` (`restrictedRescaleEquiv` followed by
  `IsRestricted.renameAlgEquiv`) transports the BK primes `𝔔` with their dimension.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7BKBall

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Rigid
  MvPolynomial

noncomputable section

/-! ## Evaluation of rescaled and renamed series -/

section Eval

variable {K : Type*} [NormedField K] {σ τ : Type*}

theorem evalPS_rescale (a : σ → K) (f : MvPowerSeries σ K) (x : σ → K) :
    evalPS (MvPowerSeries.rescale a f) x = evalPS f (a * x) := by
  unfold evalPS
  refine tsum_congr fun n => ?_
  rw [MvPowerSeries.coeff_rescale]
  have : (n.prod fun i k => (a * x) i ^ k) =
      (n.prod fun i k => a i ^ k) * n.prod fun i k => x i ^ k := by
    simp only [Pi.mul_apply, mul_pow]
    exact Finsupp.prod_mul
  rw [this]
  ring

theorem evalPS_renameEquiv (e : σ ≃ τ) (f : MvPowerSeries σ K) (y : τ → K) :
    evalPS (MvPowerSeries.renameEquiv K e f) y = evalPS f (y ∘ e) := by
  unfold evalPS
  rw [← (Finsupp.equivCongrLeft e).tsum_eq]
  refine tsum_congr fun s => ?_
  simp only [Finsupp.equivCongrLeft_apply, Finsupp.prod_equivMapDomain, Function.comp_apply]
  rw [show MvPowerSeries.renameEquiv K e f = MvPowerSeries.rename e f from rfl,
    MvPowerSeries.coeff_equivMapDomain_rename]

end Eval

/-! ## Heights on `k = 𝔽_q(θ)` -/

section Height

variable {Fq : Type w} [Field Fq]

/-- The degree height `max(deg a, deg b)` of `a/b` in lowest terms. -/
def hdeg (x : RatFunc Fq) : ℕ := max x.num.natDegree x.denom.natDegree

theorem hdeg_div_le (p q : Polynomial Fq) (hq : q ≠ 0) :
    hdeg (algebraMap _ (RatFunc Fq) p / algebraMap _ _ q) ≤ max p.natDegree q.natDegree := by
  by_cases hp : p = 0
  · subst hp
    simp [hdeg]
  exact max_le_max (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd p hq) hp)
    (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq)

/-- `H((a - b)/c) ≤ H(a) H(b) H(c)`. -/
theorem hdeg_sub_div_le (a b c : RatFunc Fq) (hc : c ≠ 0) :
    hdeg ((a - b) / c) ≤ hdeg a + hdeg b + hdeg c := by
  set p := (a.num * b.denom - b.num * a.denom) * c.denom with hp
  set q := a.denom * b.denom * c.num with hq
  have hcn : c.num ≠ 0 := RatFunc.num_ne_zero hc
  have hq0 : q ≠ 0 := mul_ne_zero (mul_ne_zero a.denom_ne_zero b.denom_ne_zero) hcn
  have hx : (a - b) / c = algebraMap _ (RatFunc Fq) p / algebraMap _ _ q := by
    have h1 : algebraMap _ (RatFunc Fq) a.denom ≠ 0 := RatFunc.algebraMap_ne_zero a.denom_ne_zero
    have h2 : algebraMap _ (RatFunc Fq) b.denom ≠ 0 := RatFunc.algebraMap_ne_zero b.denom_ne_zero
    have h3 : algebraMap _ (RatFunc Fq) c.denom ≠ 0 := RatFunc.algebraMap_ne_zero c.denom_ne_zero
    have h4 : algebraMap _ (RatFunc Fq) c.num ≠ 0 := RatFunc.algebraMap_ne_zero hcn
    conv_lhs => rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b,
      ← RatFunc.num_div_denom c]
    simp only [hp, hq, map_mul, map_sub]
    field_simp
  rw [hx]
  refine (hdeg_div_le p q hq0).trans (max_le ?_ ?_)
  · have m1 : (a.num * b.denom).natDegree ≤ a.num.natDegree + b.denom.natDegree :=
      Polynomial.natDegree_mul_le
    have m2 : (b.num * a.denom).natDegree ≤ b.num.natDegree + a.denom.natDegree :=
      Polynomial.natDegree_mul_le
    have s1 := Polynomial.natDegree_sub_le (a.num * b.denom) (b.num * a.denom)
    have m3 : p.natDegree ≤ (a.num * b.denom - b.num * a.denom).natDegree + c.denom.natDegree :=
      Polynomial.natDegree_mul_le
    have := le_max_left a.num.natDegree a.denom.natDegree
    have := le_max_right a.num.natDegree a.denom.natDegree
    have := le_max_left b.num.natDegree b.denom.natDegree
    have := le_max_right b.num.natDegree b.denom.natDegree
    have := le_max_right c.num.natDegree c.denom.natDegree
    simp only [hdeg]
    omega
  · have m1 : (a.denom * b.denom).natDegree ≤ a.denom.natDegree + b.denom.natDegree :=
      Polynomial.natDegree_mul_le
    have m3 : q.natDegree ≤ (a.denom * b.denom).natDegree + c.num.natDegree :=
      Polynomial.natDegree_mul_le
    have := le_max_right a.num.natDegree a.denom.natDegree
    have := le_max_right b.num.natDegree b.denom.natDegree
    have := le_max_left c.num.natDegree c.denom.natDegree
    simp only [hdeg]
    omega

variable [Fintype Fq]

theorem pow_hdeg_le_multHeightT {ι : Type*} [Finite ι] (y : ι → RatFunc Fq) (i : ι) :
    (Fintype.card Fq : ℝ) ^ hdeg (y i) ≤ multHeightT Fq y :=
  le_max_of_le_right (le_ciSup (f := fun i => (Fintype.card Fq : ℝ) ^ hdeg (y i))
    (Set.finite_range _).bddAbove i)

end Height

/-! ## Polynomial maps with polynomial inverses -/

section PolyIso

variable {σ τ : Type*} {C : Type*} [Field C]

/-- For a polynomial map `A = WeakZilberPink.polyMap P` with a polynomial inverse `WeakZilberPink.polyMap Q`
(`aeval P (Q j) = X j`, `WeakZilberPink.polyMap Q ∘ WeakZilberPink.polyMap P = id`), the Zariski closure of `A '' S` is the
image of the Zariski closure of `S`. -/
theorem closure_image_polyMap (P : τ → MvPolynomial σ C) (Q : σ → MvPolynomial τ C)
    (hPQ : ∀ j, aeval P (Q j) = X j) (hQP : ∀ x, WeakZilberPink.polyMap Q (WeakZilberPink.polyMap P x) = x)
    (hPQ' : ∀ y, WeakZilberPink.polyMap P (WeakZilberPink.polyMap Q y) = y) (S : Set (σ → C)) :
    zeroLocus C (vanishingIdeal C (WeakZilberPink.polyMap P '' S)) =
      WeakZilberPink.polyMap P '' zeroLocus C (vanishingIdeal C S) := by
  have hcomp : ((aeval P).comp (aeval Q) : MvPolynomial σ C →ₐ[C] MvPolynomial σ C) =
      AlgHom.id C _ := MvPolynomial.algHom_ext fun j => by
        simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]; exact hPQ j
  rw [WeakZilberPink.vanishingIdeal_image_polyMap]
  ext y
  constructor
  · intro hy
    refine ⟨WeakZilberPink.polyMap Q y, ?_, hPQ' y⟩
    rw [MvPolynomial.mem_zeroLocus_iff] at hy ⊢
    intro q hq
    change MvPolynomial.eval _ q = 0
    rw [← WeakZilberPink.eval_aeval_polyMap]
    refine hy _ ?_
    rw [Ideal.mem_comap]
    have := congrArg (fun φ => φ q) hcomp
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
    rwa [this]
  · rintro ⟨x, hx, rfl⟩
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro p hp
    change MvPolynomial.eval _ p = 0
    rw [← WeakZilberPink.eval_aeval_polyMap]
    exact hx _ (Ideal.mem_comap.mp hp)

theorem zeroLocus_vanishingIdeal_of_isZarClosed {Z : Set (σ → C)} (hZ : IsZarClosed Z) :
    zeroLocus C (vanishingIdeal C Z) = Z := by
  obtain ⟨I, rfl⟩ := hZ
  refine le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I)) ?_
  exact zeroLocus_vanishingIdeal_le _

end PolyIso

/-! ## `bk_ball` -/

section BK

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [CinfField Fq Ki] [IsScalarTower (RatFunc Fq) Kb Ki] [IsUltrametricDist Ki] in
theorem algebraMap_mem_kinf (x : RatFunc Fq) : algebraMap (RatFunc Fq) Ki x ∈ kinf Fq Ki :=
  Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.mpr ⟨x, rfl⟩)

theorem bk_ball_proof (hBK : H_BinyaminiKato Fq Ki) (ch : Rigid.Chart G)
    (cy : ch.PIdx → RatFunc Fq) (η : ℝ)
    (hη : ∃ e : RatFunc Fq, e ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki e‖ = η)
    (Hs : Finset (MvPowerSeries ch.PIdx Ki))
    (hHs : ∀ h ∈ Hs, MvPowerSeries.IsRestricted (fun _ => η) h)
    (hHsK : IsOverFiniteKinf Fq Ki (coeffSet (Hs : Set (MvPowerSeries ch.PIdx Ki)))) :
    ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (c₀ Nl : ℕ), 0 ≤ C ∧
      ∀ (M₀ : ch.MIdx → RatFunc Fq) (Ht : ℝ), 1 ≤ Ht →
      ∃ pieces : Finset (Set (ch.UIdx → Ki)), (pieces.card : ℝ) ≤ C * Ht ^ ε ∧
        {u' : ch.UIdx → Ki | (∃ u : ch.UIdx → RatFunc Fq,
            u' = (fun a => algebraMap (RatFunc Fq) Ki (u a)) ∧
            multHeightT Fq (Sum.elim M₀ u) ≤ Ht) ∧
          Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) u' ∈
            anSetAt (ch.ptK cy) (fun _ => η) (Hs : Set (MvPowerSeries ch.PIdx Ki))} ⊆
          ⋃₀ (pieces : Set (Set (ch.UIdx → Ki))) ∧
        ∀ Pc ∈ pieces, (Pc.Finite ∧ Pc.ncard ≤ c₀) ∨
          ∃ (b : ℕ) (Zs : Fin Nl → Set (ch.UIdx → Ki)), 1 ≤ b ∧
            (∀ a, IsZarClosed (Zs a) ∧ varDim (Zs a) = (b : WithBot ℕ∞)) ∧
            ∀ p ∈ Pc, ∃ (a : Fin Nl) (c : ch.UIdx → Ki) (ρ : ch.UIdx → ℝ)
              (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)),
              IsRadius Ki ρ ∧ 𝔔.IsPrime ∧
              ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) = b ∧
              p ∈ anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ∧
              anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ⊆
                {u' | Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) u' ∈
                  anSetAt (ch.ptK cy) (fun _ => η) (Hs : Set (MvPowerSeries ch.PIdx Ki))} ∧
              MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki
                (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))) =
                Zs a := by
  classical
  intro ε hε
  obtain ⟨e, he0, heη⟩ := hη
  set E : Ki := algebraMap (RatFunc Fq) Ki e with hE
  have hE0 : E ≠ 0 := (map_ne_zero _).mpr he0
  have hηpos : 0 < η := heη ▸ norm_pos_iff.mpr hE0
  have hEn : ‖E‖ = η := heη
  set N := Fintype.card ch.MIdx
  set m := Fintype.card ch.UIdx
  let eM : ch.MIdx ≃ Fin N := Fintype.equivFin _
  let eU : ch.UIdx ≃ Fin m := Fintype.equivFin _
  let eP : ch.PIdx ≃ Fin N ⊕ Fin m := Equiv.sumCongr eM eU
  let resc : MvPowerSeries ch.PIdx Ki → MvPowerSeries (Fin N ⊕ Fin m) Ki :=
    fun h => MvPowerSeries.renameEquiv Ki eP (MvPowerSeries.rescale (fun _ => E) h)
  have hresc : ∀ h y, evalPS (resc h) y = evalPS h ((fun _ => E) * (y ∘ eP)) := fun h y => by
    simp only [resc]
    rw [evalPS_renameEquiv, evalPS_rescale]
  let gs : Set (MvPowerSeries (Fin N ⊕ Fin m) Ki) := resc '' (Hs : Set _)
  have hgsfin : gs.Finite := Hs.finite_toSet.image _
  have hgsres : ∀ g ∈ gs, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) g := by
    rintro _ ⟨h, hh, rfl⟩
    refine (MvPowerSeries.isRestricted_renameEquiv_iff eP).mpr ?_
    exact (MvPowerSeries.isRestricted_rescale_iff (fun _ => E)
      (fun _ => (TauCeti.isNormMulUnit_iff_isUnit _).mpr (IsUnit.mk0 _ hE0))
      (fun _ => by rw [hEn]; exact mul_one η) h).mpr (hHs h hh)
  have hgsK : IsOverFiniteKinf Fq Ki (coeffSet gs) := by
    obtain ⟨S, hSalg, hSsub⟩ := hHsK
    refine ⟨S, hSalg, ?_⟩
    rintro _ ⟨_, ⟨h, hh, rfl⟩, n, rfl⟩
    set t := n.equivMapDomain eP.symm with ht
    have hn : n = t.equivMapDomain eP := by
      ext i
      simp [ht]
    have hEcl : E ∈ Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (S : Set Ki)) :=
      Subfield.subset_closure (Or.inl (algebraMap_mem_kinf e))
    rw [hn, show resc h = MvPowerSeries.rename eP (MvPowerSeries.rescale (fun _ => E) h) from rfl,
      MvPowerSeries.coeff_equivMapDomain_rename, MvPowerSeries.coeff_rescale]
    refine mul_mem (prod_mem fun i _ => pow_mem hEcl _) (hSsub ⟨h, hh, t, rfl⟩)
  obtain ⟨CB, c₀, Nl, hBKc⟩ := hBK N m gs hgsfin hgsres hgsK ε hε
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  set D : ℕ := (Finset.univ.sup fun a : ch.UIdx => hdeg (cy (Sum.inr a))) + hdeg e with hD
  set Hc : ℝ := q ^ D with hHc
  have hHc1 : 1 ≤ Hc := one_le_pow₀ hq1
  refine ⟨max CB 0 * Hc ^ ε, c₀, Nl, mul_nonneg (le_max_right _ _)
    (Real.rpow_nonneg (by linarith) _), ?_⟩
  intro M₀ Ht hHt
  set M₀' : ch.MIdx → Ki := fun a => algebraMap (RatFunc Fq) Ki (M₀ a) with hM₀'
  set cK : ch.PIdx → Ki := ch.ptK cy with hcK
  let α : Fin N → Ki := fun j => E⁻¹ * (M₀' (eM.symm j) - cK (Sum.inl (eM.symm j)))
  let A : (Fin m → Ki) → (ch.UIdx → Ki) := fun f a => cK (Sum.inr a) + E * f (eU a)
  let Ainv : (ch.UIdx → Ki) → (Fin m → Ki) :=
    fun u' j => E⁻¹ * (u' (eU.symm j) - cK (Sum.inr (eU.symm j)))
  have hAA : ∀ u', A (Ainv u') = u' := fun u' => funext fun a => by
    simp only [A, Ainv, Equiv.symm_apply_apply]
    field_simp
    ring
  have hAinvA : ∀ f, Ainv (A f) = f := fun f => funext fun j => by
    simp only [A, Ainv, Equiv.apply_symm_apply]
    field_simp
    ring
  have hnonneg : 0 ≤ max CB 0 * Hc ^ ε * Ht ^ ε :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (by linarith) _)
  -- the key equivalence
  have KE : ∀ f : Fin m → Ki, (∀ j, ‖f j‖ ≤ 1) → (∀ j, ‖α j‖ ≤ 1) →
      (Sum.elim M₀' (A f) ∈ anSetAt cK (fun _ => η) (Hs : Set (MvPowerSeries ch.PIdx Ki)) ↔
        ∀ g ∈ gs, evalPS g (Sum.elim α f) = 0) := by
    intro f hf hα
    have hdiff : Sum.elim M₀' (A f) - cK = (fun _ => E) * (Sum.elim α f ∘ eP) := by
      funext p
      cases p with
      | inl b =>
        simp only [Pi.sub_apply, Sum.elim_inl, Pi.mul_apply, Function.comp_apply, eP,
          Equiv.sumCongr_apply, Sum.map_inl, α, Equiv.symm_apply_apply]
        field_simp
      | inr a =>
        simp only [Pi.sub_apply, Sum.elim_inr, Pi.mul_apply, Function.comp_apply, eP,
          Equiv.sumCongr_apply, Sum.map_inr, A]
        ring
    have hpd : Sum.elim M₀' (A f) ∈ polydisc cK (fun _ => η) := by
      intro p
      have : Sum.elim M₀' (A f) p - cK p = E * (Sum.elim α f (eP p)) := congrFun hdiff p
      rw [this, norm_mul, hEn]
      refine mul_le_of_le_one_right hηpos.le ?_
      rcases eP p with j | j
      · exact hα j
      · exact hf j
    constructor
    · rintro ⟨-, hz⟩ _ ⟨h, hh, rfl⟩
      rw [hresc, ← hdiff]
      exact hz h hh
    · intro H
      refine ⟨hpd, fun h hh => ?_⟩
      have := H _ ⟨h, hh, rfl⟩
      rwa [hresc, ← hdiff] at this
  by_cases hα : ∀ j, ‖α j‖ ≤ 1
  swap
  · refine ⟨∅, by simpa using hnonneg, ?_, by simp⟩
    rintro u' ⟨-, hpd, -⟩
    exfalso
    apply hα
    intro j
    have h1 := hpd (Sum.inl (eM.symm j))
    simp only [Sum.elim_inl] at h1
    simp only [α, norm_mul, norm_inv, hEn]
    rw [inv_mul_le_iff₀ hηpos, mul_one]
    exact h1
  have hαk : ∀ j, α j ∈ kinf Fq Ki := fun j => by
    have : α j = algebraMap (RatFunc Fq) Ki ((M₀ (eM.symm j) - cy (Sum.inl (eM.symm j))) / e) := by
      simp only [α, map_div₀, map_sub, hM₀', hcK, Rigid.Chart.ptK, hE]
      field_simp
    rw [this]
    exact algebraMap_mem_kinf _
  have hHt' : 1 ≤ Hc * Ht := one_le_mul_of_one_le_of_one_le hHc1 hHt
  obtain ⟨pcs, hcard, hcov, hkind⟩ := hBKc α hαk hα (Hc * Ht) hHt'
  refine ⟨pcs.image (fun P => A '' P), ?_, ?_, ?_⟩
  · calc ((pcs.image (fun P => A '' P)).card : ℝ) ≤ pcs.card := by
          exact_mod_cast Finset.card_image_le
      _ ≤ CB * (Hc * Ht) ^ ε := hcard
      _ ≤ max CB 0 * (Hc * Ht) ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ = max CB 0 * Hc ^ ε * Ht ^ ε := by
          rw [Real.mul_rpow (by linarith) (by linarith), mul_assoc]
  · rintro u' ⟨⟨u, rfl, hht⟩, hmem⟩
    set f := Ainv (fun a => algebraMap (RatFunc Fq) Ki (u a)) with hfdef
    have hf1 : ∀ j, ‖f j‖ ≤ 1 := fun j => by
      have h1 := hmem.1 (Sum.inr (eU.symm j))
      simp only [Sum.elim_inr] at h1
      simp only [hfdef, Ainv, norm_mul, norm_inv, hEn]
      rw [inv_mul_le_iff₀ hηpos, mul_one]
      exact h1
    set y : Fin m → RatFunc Fq := fun j => (u (eU.symm j) - cy (Sum.inr (eU.symm j))) / e with hy
    have hfy : ∀ j, f j = algebraMap (RatFunc Fq) Ki (y j) := fun j => by
      simp only [hfdef, Ainv, hy, map_div₀, map_sub, hcK, Rigid.Chart.ptK, hE]
      field_simp
    have hyH : multHeight Fq y ≤ Hc * Ht := by
      refine max_le hHt' (Real.iSup_le (fun j => ?_) (by linarith))
      set a := eU.symm j
      have h1 : hdeg (y j) ≤ hdeg (u a) + D := by
        have := hdeg_sub_div_le (u a) (cy (Sum.inr a)) e he0
        have h2 : hdeg (cy (Sum.inr a)) ≤ Finset.univ.sup fun a : ch.UIdx => hdeg (cy (Sum.inr a)) :=
          Finset.le_sup (f := fun a : ch.UIdx => hdeg (cy (Sum.inr a))) (Finset.mem_univ a)
        simp only [hD]
        change hdeg ((u a - cy (Sum.inr a)) / e) ≤ _
        omega
      have h3 : q ^ hdeg (u a) ≤ Ht := by
        have := pow_hdeg_le_multHeightT (Sum.elim M₀ u) (Sum.inr a)
        simp only [Sum.elim_inr] at this
        exact this.trans hht
      calc q ^ hdeg (y j) ≤ q ^ (hdeg (u a) + D) := pow_le_pow_right₀ hq1 h1
        _ = q ^ hdeg (u a) * Hc := by rw [pow_add]
        _ ≤ Ht * Hc := mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = Hc * Ht := mul_comm _ _
    have hfmem : f ∈ {f : Fin m → Ki | (∀ i, ‖f i‖ ≤ 1) ∧
        (∀ g ∈ gs, evalPS g (Sum.elim α f) = 0) ∧
        ∃ y : Fin m → RatFunc Fq, (∀ i, f i = algebraMap (RatFunc Fq) Ki (y i)) ∧
          multHeight Fq y ≤ Hc * Ht} := by
      refine ⟨hf1, (KE f hf1 hα).mp ?_, y, hfy, hyH⟩
      have := hAA (fun a => algebraMap (RatFunc Fq) Ki (u a))
      rw [hfdef, this]
      exact hmem
    obtain ⟨P, hP, hfP⟩ := Set.mem_sUnion.mp (hcov hfmem)
    have hAAu := hAA (fun a => algebraMap (RatFunc Fq) Ki (u a))
    rw [← hfdef] at hAAu
    refine Set.mem_sUnion.mpr ⟨A '' P, ?_, f, hfP, hAAu⟩
    rw [Finset.coe_image]
    exact ⟨P, hP, rfl⟩
  · -- polynomial description of `A` and its inverse
    let Pp : ch.UIdx → MvPolynomial (Fin m) Ki := fun a => C (cK (Sum.inr a)) + C E * X (eU a)
    let Qp : Fin m → MvPolynomial ch.UIdx Ki :=
      fun j => C E⁻¹ * (X (eU.symm j) - C (cK (Sum.inr (eU.symm j))))
    have hApoly : A = WeakZilberPink.polyMap Pp := funext fun f => funext fun a => by
      simp [A, Pp, WeakZilberPink.polyMap]
    have hAinvpoly : Ainv = WeakZilberPink.polyMap Qp := funext fun f => funext fun j => by
      simp [Ainv, Qp, WeakZilberPink.polyMap]
    have hPQ : ∀ j, aeval Pp (Qp j) = X j := fun j => by
      simp only [Qp, Pp, map_mul, map_sub, aeval_X, aeval_C, Equiv.apply_symm_apply,
        MvPolynomial.algebraMap_eq]
      rw [add_sub_cancel_left, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hE0, C_1, one_mul]
    have hsurj : Function.Surjective
        (aeval Pp : MvPolynomial ch.UIdx Ki →ₐ[Ki] MvPolynomial (Fin m) Ki) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a => exact ⟨C a, by simp⟩
      | add p q hp hq =>
        obtain ⟨p', rfl⟩ := hp
        obtain ⟨q', rfl⟩ := hq
        exact ⟨p' + q', map_add _ _ _⟩
      | mul_X p j hp =>
        obtain ⟨p', rfl⟩ := hp
        exact ⟨p' * Qp j, by rw [map_mul, hPQ]⟩
    have hcl : ∀ S : Set (Fin m → Ki), zeroLocus Ki (vanishingIdeal Ki (A '' S)) =
        A '' zeroLocus Ki (vanishingIdeal Ki S) := fun S => by
      rw [hApoly]
      exact closure_image_polyMap Pp Qp hPQ
        (fun x => by rw [← hApoly, ← hAinvpoly]; exact hAinvA x)
        (fun y => by rw [← hApoly, ← hAinvpoly]; exact hAA y) S
    have hdimA : ∀ S : Set (Fin m → Ki), varDim (A '' S) = varDim S := fun S => by
      rw [hApoly]
      exact WeakZilberPink.varDim_image_polyMap Pp hsurj S
    -- the Tate algebra isomorphism
    let U : Fin m → Kiˣ := fun _ => (Units.mk0 E hE0)⁻¹
    have hU : ∀ i, ((U i : Kiˣ) : Ki) = E⁻¹ := fun i => by simp [U]
    let Φ1 := TauCeti.MvPowerSeries.restrictedRescaleEquiv (R := Ki)
      (r := fun _ : Fin m => (1 : ℝ)) (s := fun _ : Fin m => η) U
      (fun i => (TauCeti.isNormMulUnit_iff_isUnit _).mpr (U i).isUnit)
      (fun i => by
        show ‖((U i : Kiˣ) : Ki)‖ * η = 1
        rw [hU i, norm_inv, hEn, inv_mul_cancel₀ hηpos.ne'])
    let Φ2 := MvPowerSeries.IsRestricted.renameAlgEquiv (R := Ki) eU.symm (fun _ : ch.UIdx => η)
    let Φ : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : Fin m => (1 : ℝ)) ≃ₐ[Ki]
        MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : ch.UIdx => η) := Φ1.trans Φ2
    have hΦ : ∀ g z, evalPS ((Φ g : MvPowerSeries.IsRestricted.subring (R := Ki)
        (fun _ : ch.UIdx => η)) : MvPowerSeries ch.UIdx Ki) z =
          evalPS (g : MvPowerSeries (Fin m) Ki) (fun j => E⁻¹ * z (eU.symm j)) := by
      intro g z
      have : ((Φ g : MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : ch.UIdx => η)) :
          MvPowerSeries ch.UIdx Ki) = MvPowerSeries.renameEquiv Ki eU.symm
            (MvPowerSeries.rescale (fun i => ((U i : Kiˣ) : Ki)) (g : MvPowerSeries (Fin m) Ki)) :=
        rfl
      rw [this, evalPS_renameEquiv, evalPS_rescale]
      congr 1
    set cU : ch.UIdx → Ki := fun a => cK (Sum.inr a) with hcU
    intro Pc hPc
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hPc
    rcases hkind P hP with ⟨hfin, hcardP⟩ | ⟨b, Zs, hb, hZs, hpts⟩
    · exact Or.inl ⟨hfin.image _, (Set.ncard_image_le hfin).trans hcardP⟩
    refine Or.inr ⟨b, fun a => A '' Zs a, hb, fun a => ⟨?_, ?_⟩, ?_⟩
    · refine ⟨vanishingIdeal Ki (A '' Zs a), ?_⟩
      rw [hcl, zeroLocus_vanishingIdeal_of_isZarClosed (hZs a).1]
    · rw [hdimA]
      exact (hZs a).2
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, 𝔔, h𝔔, hdim, hmem, hsub, hzar⟩ := hpts f hf
    set 𝔔' : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) (fun _ : ch.UIdx => η)) :=
      𝔔.map Φ with h𝔔'
    have hanset : anSetAt cU (fun _ => η) ((↑) '' (𝔔' : Set (MvPowerSeries.IsRestricted.subring
        (R := Ki) (fun _ : ch.UIdx => η)))) = A '' anZero 𝔔 := by
      ext x
      constructor
      · rintro ⟨hpd, hz⟩
        refine ⟨Ainv x, ⟨fun j => ?_, fun g hg => ?_⟩, hAA x⟩
        · have h1 := hpd (eU.symm j)
          simp only [Ainv, norm_mul, norm_inv, hEn]
          rw [inv_mul_le_iff₀ hηpos, mul_one]
          exact h1
        · have := hz _ ⟨Φ g, Ideal.mem_map_of_mem _ hg, rfl⟩
          rw [hΦ] at this
          exact this
      · rintro ⟨f', ⟨hf1, hf2⟩, rfl⟩
        refine ⟨fun a' => ?_, ?_⟩
        · simp only [A, hcU, add_sub_cancel_left, norm_mul, hEn]
          exact mul_le_of_le_one_right hηpos.le (hf1 _)
        · rintro _ ⟨g', hg', rfl⟩
          obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_of_equiv Φ g').mp hg'
          rw [hΦ]
          have : (fun j => E⁻¹ * (A f' - cU) (eU.symm j)) = f' := funext fun j => by
            simp only [Pi.sub_apply, A, hcU, add_sub_cancel_left, Equiv.apply_symm_apply]
            field_simp
          rw [this]
          exact hf2 g hg
    refine ⟨a, cU, fun _ => η, 𝔔', fun _ => ⟨E, hE0, hEn⟩, Ideal.map_isPrime_of_equiv Φ, ?_, ?_,
      ?_, ?_⟩
    · rw [← hdim]
      have hmap : 𝔔' = 𝔔.map (Φ.toRingEquiv : MvPowerSeries.IsRestricted.subring (R := Ki)
          (fun _ : Fin m => (1 : ℝ)) →+* MvPowerSeries.IsRestricted.subring (R := Ki)
            (fun _ : ch.UIdx => η)) := by
        rw [h𝔔']
        rfl
      exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv 𝔔 𝔔' Φ.toRingEquiv hmap)).symm
    · rw [hanset]
      exact ⟨f, hmem, rfl⟩
    · rw [hanset]
      rintro _ ⟨f', hf', rfl⟩
      have h1 := hsub hf'
      exact (KE f' h1.1 hα).mpr h1.2
    · rw [hanset, hcl, hzar]

end BK

end

end ZilberPinkLowDim.Sec7BKBall
