module

public import DrinfeldZilberPinkLowDim.Infra.AlgGroup
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Wire
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructureAux
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-1: `lem:normalized`(a) and (b), first part

`normalized_blocks_proof` and `normalized_divisible_proof` have the types of the draft statements
`ZilberPinkLowDim.normalized_blocks` and `normalized_divisible` (`Statement.lean`).

## Divisibility (`normalized_divisible`)

Let `H` be a connected algebraic subgroup with `Φ_T(H) ⊆ H` and `a ≠ 0`.

* `Φ_b(H) ⊆ H` for every `b ∈ A` (`phi_mapsTo_of_phiT`): the argument of
  `SubmoduleLinear.phiT_stable_proof` with `θ` replaced by `b(θ)`. The germ of `H` in logarithmic
  coordinates is homogeneous, hence stable under every rescaling, in particular by `b(θ)`. (This
  covers the constants `b ∈ 𝔽_q`, for which `Φ_T`-stability alone gives nothing directly.)
* `H ⊆ Φ_a(H)` (`subset_image_phi`): `C[H]` is integral over `C[Y]` via `Y_i ↦ φ_{i,a}(X_i)`
  (each `φ_{i,a}` is a polynomial with nonzero leading coefficient), so the closure of `Φ_a(H)` has
  dimension `≥ dim H` (`TauCeti.ringKrullDim_le_of_isIntegral`) and equals `H`; lying over
  (`exists_preimage_of_isIntegralElem`) shows that `Φ_a(H)` is closed.

## Blocks (`normalized_blocks`)

Relation systems with all relations on the coordinates of a block cut out coordinates:
`coord_eq_zero_of_top` (from the definition of `H_L` through formal families: `ν(x)_i = 0` forces
`x_i = 0` and then `e_{φ_i}(x_i) = 0`). With `Rin λ` (all relations on block `λ`), `Rout λ` (all
relations off block `λ`) and `Rstar λ` (relations `R_λ` on block `λ`, all relations elsewhere),
`H_{Lie G} = H_{Rin} + H_{Rout}` and `H_{blockRel R λ} = H_{Rstar} + H_{Rin}`
(`specialSet_sumL`), which gives `H_{Rin λ} = {y : y_i = 0 on block λ}` and both assertions.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace ZL1

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-! ## 1. Stability under all `Φ_b` -/

open WeakZilberPink.Intrinsic WeakZilberPink.SubmoduleLinear in
/-- A connected algebraic subgroup with `Φ_T(H) ⊆ H` is stable under every `Φ_b`. -/
theorem phi_mapsTo_of_phiT (H : Set (Fin G.n → C)) (hH : IsConnAlgSubgroup H)
    (hT : ∀ y ∈ H, G.Phi C Polynomial.X y ∈ H) (b : Polynomial Fq) :
    ∀ y ∈ H, G.Phi C b y ∈ H := by
  haveI := germIdeal_isPrime G H hH
  have hX : 0 < (Polynomial.X : Polynomial Fq).natDegree := by
    rw [Polynomial.natDegree_X]; exact one_pos
  have hθ := fun g (hg : g ∈ G.germIdeal C H) => rescale_mem_of_hc _
    (hc_mem_germIdeal G _ hX H hH hT) (alphaC (Kb := Kb) (C := C) b) hg
  intro y hy
  rw [← zeroLocus_vanishingIdeal_of_closed hH.1.closed, MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  rw [← eval_phiComp]
  have hmem : MvPolynomial.aeval (phiPoly (C := C) G b) f ∈ MvPolynomial.vanishingIdeal C H := by
    refine mem_vanishingIdeal_of_eval_eS G H hH.2 hH.1.zero_mem _ ?_
    rw [eval_eS_eq, Ideal.Quotient.eq_zero_iff_mem, aeval_expSeries_comp]
    refine hθ _ ?_
    rw [germIdeal_eq]
    exact Ideal.subset_span ⟨f, hf, rfl⟩
  exact (MvPolynomial.mem_vanishingIdeal_iff.1 hmem) y hy

/-! ## 2. `Φ_a` maps `H` onto `H` -/

/-- `φ_{i,a}(X_i)` as a polynomial over `C`. -/
def PP (a : Polynomial Fq) (i : Fin G.n) : MvPolynomial (Fin G.n) C :=
  Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin G.n) C) (Invariant.phiAPoly (G.φ i) a)

theorem eval_PP (a : Polynomial Fq) (w : Fin G.n → C) (i : Fin G.n) :
    MvPolynomial.eval w (PP (C := C) G a i) = G.Phi C a w i := by
  rw [ZilberPink.Infra.Phi_apply, ZilberPink.Infra.evalAdd_phiAG_eq_aeval, PP,
    Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def]
  congr 1
  · ext c
    exact MvPolynomial.eval_C _
  · simp

theorem eval_aeval_PP (a : Polynomial Fq) (w : Fin G.n → C) (g : MvPolynomial (Fin G.n) C) :
    MvPolynomial.eval w (MvPolynomial.aeval (R := C) (PP (C := C) G a) g) =
      MvPolynomial.eval (G.Phi C a w) g := by
  induction g using MvPolynomial.induction_on with
  | C k => rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
      MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X, eval_PP]

theorem aeval_aeval_PP (a : Polynomial Fq) (w : Fin G.n → C) (g : MvPolynomial (Fin G.n) C) :
    MvPolynomial.aeval w (MvPolynomial.aeval (R := C) (PP (C := C) G a) g) =
      MvPolynomial.aeval (G.Phi C a w) g := by
  exact eval_aeval_PP (C := C) G a w g

theorem image_phi_eq_polyMap (a : Polynomial Fq) (H : Set (Fin G.n → C)) :
    G.Phi C a '' H = WeakZilberPink.polyMap (PP (C := C) G a) '' H := by
  congr 1
  funext w i
  rw [WeakZilberPink.polyMap, eval_PP]

/-- The monic relation of `X_i` over `C[Y]` under `Y_i ↦ φ_{i,a}(X_i)`. -/
theorem exists_monic_rel (a : Polynomial Fq) (ha : a ≠ 0) (i : Fin G.n) :
    ∃ p : Polynomial (MvPolynomial (Fin G.n) C), p.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval (R := C) (PP (C := C) G a)).toRingHom (MvPolynomial.X i) p = 0 := by
  classical
  obtain ⟨P0, hP0⟩ : ∃ P0 : Polynomial Kb, P0 = Invariant.phiAPoly (G.φ i) a := ⟨_, rfl⟩
  have hPP : PP (C := C) G a i = Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin G.n) C) P0 := by
    rw [hP0]; rfl
  have hdeg : P0.natDegree = Fintype.card Fq ^ ((G.φ i).r * a.natDegree) := by
    rw [hP0]; exact Invariant.phiAPoly_natDegree' (G.φ i) ha
  have hdpos : 0 < P0.natDegree := by rw [hdeg]; exact pow_pos Fintype.card_pos _
  have hP0ne : P0 ≠ 0 := by rintro h; rw [h, Polynomial.natDegree_zero] at hdpos; exact hdpos.ne rfl
  set c := P0.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0ne
  set Pm := Polynomial.C c⁻¹ * P0
  have hPm : Pm.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc)
  have hPmd : Pm.natDegree = P0.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hc)
  set R := MvPolynomial (Fin G.n) C
  refine ⟨Pm.map (algebraMap Kb R) - Polynomial.C (algebraMap Kb R c⁻¹ * MvPolynomial.X i), ?_, ?_⟩
  · refine (hPm.map _).sub_of_left ?_
    refine (Polynomial.degree_C_le).trans_lt ?_
    rw [Polynomial.degree_map_eq_of_injective (algebraMap Kb R).injective,
      ← Polynomial.natDegree_pos_iff_degree_pos, hPmd]
    exact hdpos
  · rw [Polynomial.eval₂_sub, Polynomial.eval₂_map, Polynomial.eval₂_C]
    have hcomp : (MvPolynomial.aeval (R := C) (PP (C := C) G a)).toRingHom.comp (algebraMap Kb R) =
        algebraMap Kb R := by
      refine RingHom.ext fun x => ?_
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        IsScalarTower.algebraMap_apply Kb C R, AlgHom.commutes]
    rw [hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, MvPolynomial.aeval_X]
    have hal : (MvPolynomial.aeval (R := C) (PP (C := C) G a) : R →ₐ[C] R) (algebraMap Kb R c⁻¹) =
        algebraMap Kb R c⁻¹ := by
      rw [IsScalarTower.algebraMap_apply Kb C R, AlgHom.commutes]
    rw [hal, ← Polynomial.aeval_def, Polynomial.aeval_mul, Polynomial.aeval_C, hPP, sub_self]

/-- `H ⊆ Φ_a(H)` for an irreducible `Φ_a`-stable `H` and `a ≠ 0`. -/
theorem subset_image_phi (H : Set (Fin G.n → C)) (hH : IsIrred H) (a : Polynomial Fq)
    (ha : a ≠ 0) (hinv : ∀ y ∈ H, G.Phi C a y ∈ H) : H ⊆ G.Phi C a '' H := by
  classical
  set R := MvPolynomial (Fin G.n) C
  set φ : R →ₐ[C] R := MvPolynomial.aeval (R := C) (PP (C := C) G a)
  set J := vanishingIdeal C H
  set I := vanishingIdeal C (G.Phi C a '' H)
  haveI : J.IsPrime := hH.2
  have hIprime : I.IsPrime := by
    show (vanishingIdeal C (G.Phi C a '' H)).IsPrime
    rw [image_phi_eq_polyMap]; exact DimCoset.isPrime_image_polyMap _ hH.2
  -- `I = φ⁻¹(J)`
  have hIJ : ∀ g, g ∈ I ↔ φ g ∈ J := by
    intro g
    rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h x hx
      rw [aeval_aeval_PP]
      exact h _ ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      rw [← aeval_aeval_PP]
      exact h x hx
  -- the closure `Z` of `Φ_a(H)`
  set Z := zeroLocus C I
  have hZirr : IsIrred Z := DimCoset.isIrred_closure hIprime
  have hZH : Z ⊆ H := DimCoset.closure_subset hH.1 (by rintro _ ⟨y, hy, rfl⟩; exact hinv y hy)
  have hvZ : vanishingIdeal C Z = I := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hIprime.radical]
  -- integrality of `C[X]/J` over `C[Y]/I`
  have hker : ∀ g ∈ I, (Ideal.Quotient.mk J) (φ g) = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.2 ((hIJ g).1 hg)
  let f : R ⧸ I →+* R ⧸ J := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp φ.toRingHom) hker
  letI : Algebra (R ⧸ I) (R ⧸ J) := f.toAlgebra
  have hf : ∀ g, algebraMap (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk I g) = Ideal.Quotient.mk J (φ g) :=
    fun g => rfl
  have hXint : ∀ i, IsIntegral (R ⧸ I) (Ideal.Quotient.mk J (MvPolynomial.X i)) := by
    intro i
    obtain ⟨p, hpm, hp⟩ := exists_monic_rel (C := C) G a ha i
    refine ⟨p.map (Ideal.Quotient.mk I), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap (R ⧸ I) (R ⧸ J)).comp (Ideal.Quotient.mk I) =
        (Ideal.Quotient.mk J).comp φ.toRingHom := by
      ext g <;> rfl
    rw [this, ← Polynomial.hom_eval₂, hp, map_zero]
  haveI : Algebra.IsIntegral (R ⧸ I) (R ⧸ J) := by
    constructor
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction g using MvPolynomial.induction_on with
    | C k =>
      have : Ideal.Quotient.mk J (MvPolynomial.C k) =
          algebraMap (R ⧸ I) (R ⧸ J) (Ideal.Quotient.mk I (MvPolynomial.C k)) := by
        rw [hf]; show _ = Ideal.Quotient.mk J (MvPolynomial.aeval (R := C) (PP (C := C) G a) _)
        rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hXint i)
  have hdim : varDim H ≤ varDim Z := by
    unfold varDim
    rw [hvZ]
    exact TauCeti.ringKrullDim_le_of_isIntegral
  have hZeq : Z = H := Periodic.eq_of_subset_of_varDim_le hZirr hH hZH hdim
  -- lying over
  intro z hz
  have hz' : z ∈ zeroLocus C I := by rw [← hZeq] at hz; exact hz
  have hint : ∀ i : Fin G.n, ((Ideal.Quotient.mk J).comp φ.toRingHom).IsIntegralElem
      (Ideal.Quotient.mk J (MvPolynomial.X i)) := by
    intro i
    obtain ⟨p, hpm, hp⟩ := exists_monic_rel (C := C) G a ha i
    refine ⟨p, hpm, ?_⟩
    rw [← Polynomial.hom_eval₂, hp, map_zero]
  have hcomap : J.comap φ ≤ I := fun g hg => (hIJ g).2 hg
  obtain ⟨w, hw, hwz⟩ := exists_preimage_of_isIntegralElem φ J I hcomap hint hz'
  refine ⟨w, ?_, ?_⟩
  · rwa [Intrinsic.zeroLocus_vanishingIdeal_of_closed hH.1] at hw
  · funext k
    rw [← hwz k]
    show _ = MvPolynomial.aeval w (MvPolynomial.aeval (R := C) (PP (C := C) G a) (MvPolynomial.X k))
    rw [MvPolynomial.aeval_X]
    exact (eval_PP G a w k).symm

/-! ## 3. Coordinates cut out by full relation spaces -/

/-- If `R_{λ(i)}` contains all relations, the coordinate `y_i` vanishes on `H_R`. -/
theorem coord_eq_zero_of_top (R : G.RelSys) (i : Fin G.n) (htop : R.R (G.cd.cls i) = ⊤) :
    ∀ y ∈ R.specialSet C, y i = 0 := by
  classical
  intro y hy
  have hX : (MvPolynomial.X i : MvPolynomial (Fin G.n) C) ∈ R.specialIdeal C := by
    unfold RelSys.specialIdeal
    refine (Submodule.mem_iInf _).2 fun 𝔭 => ?_
    obtain ⟨𝔭, hprime, hsat⟩ := 𝔭
    haveI := hprime
    rw [RingHom.mem_ker, MvPolynomial.eval₂Hom_X']
    let c : G.Idx (G.cd.cls i) → G.E (G.cd.cls i) := Pi.single ⟨i, rfl⟩ 1
    have hc : c ∈ R.R (G.cd.cls i) := by rw [htop]; trivial
    have hform : G.form (SS C G.n 𝔭) (G.cd.cls i) c (G.nu (G.xS C 𝔭)) = 0 := by
      have h1 := hsat
      unfold RelSys.Sat RelSys.subspace at h1
      have h2 := (Submodule.mem_iInf _).1 h1 (G.cd.cls i)
      have h3 := (Submodule.mem_iInf _).1 h2 c
      exact (Submodule.mem_iInf _).1 h3 hc
    have hval : G.form (SS C G.n 𝔭) (G.cd.cls i) c (G.nu (G.xS C 𝔭)) =
        G.nu (G.xS C 𝔭) i := by
      rw [ProdModule.form, LinearMap.sum_apply,
        Finset.sum_eq_single (⟨i, rfl⟩ : G.Idx (G.cd.cls i))]
      · simp [c]
      · intro j _ hj
        simp [c, Pi.single_apply, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval, ProdModule.nu] at hform
    have hβ : algebraMap Kb (SS C G.n 𝔭) (G.β i) ≠ 0 := by
      intro h
      exact G.β_ne_zero i ((algebraMap Kb (SS C G.n 𝔭)).injective (h.trans (map_zero _).symm))
    haveI : IsDomain (SS C G.n 𝔭) := Ideal.Quotient.isDomain 𝔭
    have hx : G.xS C 𝔭 i = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hform).resolve_left hβ)
    · have hXp : (MvPowerSeries.X i : MvPowerSeries (Fin G.n) C) ∈ 𝔭 :=
        Ideal.Quotient.eq_zero_iff_mem.1 hx
      show Ideal.Quotient.mk 𝔭 (G.expSeries C i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hdvd : (MvPowerSeries.X i : MvPowerSeries (Fin G.n) C) ∣ G.expSeries C i := by
        rw [MvPowerSeries.X_dvd_iff]
        intro m hm
        show addX (G.φ i).Q0 (G.expCoeffC C i) i m = 0
        unfold addX
        rw [dif_neg]
        rintro ⟨k, rfl⟩
        simp only [Finsupp.single_eq_same] at hm
        exact pow_ne_zero _ (pow_ne_zero _ Fintype.card_ne_zero) hm
      obtain ⟨g, hg⟩ := hdvd
      rw [hg]
      exact Ideal.mul_mem_right _ _ hXp
  have := (MvPolynomial.mem_zeroLocus_iff.1 hy) _ hX
  simpa using this

/-! ## 4. Blocks -/

/-- All relations on block `λ`, none elsewhere (`L = {v : v_i = 0 on block λ}`). -/
def Rin (lam : Fin G.cd.ℓ) : G.RelSys := ⟨fun mu => if mu = lam then ⊤ else ⊥⟩

/-- All relations off block `λ`, none on it. -/
def Rout (lam : Fin G.cd.ℓ) : G.RelSys := ⟨fun mu => if mu = lam then ⊥ else ⊤⟩

/-- The relations `R_λ` on block `λ`, all relations elsewhere. -/
def Rstar (R : G.RelSys) (lam : Fin G.cd.ℓ) : G.RelSys :=
  ⟨fun mu => if mu = lam then R.R mu else ⊤⟩

variable {G}

theorem specialSet_anti {R R' : G.RelSys} (h : ∀ lam, R.R lam ≤ R'.R lam) :
    R'.specialSet C ⊆ R.specialSet C := by
  refine SpecialGeneric.specialSet_mono C ?_
  intro v hv
  simp only [RelSys.subspace, Submodule.mem_iInf] at hv ⊢
  exact fun lam c hc => hv lam c (h lam hc)

theorem specialSet_Rin_subset (lam : Fin G.cd.ℓ) :
    (Rin G lam).specialSet C ⊆ {y | ∀ i, G.cd.cls i = lam → y i = 0} := fun y hy i hi =>
  coord_eq_zero_of_top G (Rin G lam) i (by simp [Rin, hi]) y hy

theorem specialSet_Rout_subset (lam : Fin G.cd.ℓ) :
    (Rout G lam).specialSet C ⊆ {y | ∀ i, G.cd.cls i ≠ lam → y i = 0} := fun y hy i hi =>
  coord_eq_zero_of_top G (Rout G lam) i (by simp [Rout, hi]) y hy

theorem specialSet_Rstar_subset (R : G.RelSys) (lam : Fin G.cd.ℓ) :
    (Rstar G R lam).specialSet C ⊆ {y | ∀ i, G.cd.cls i ≠ lam → y i = 0} := fun y hy i hi =>
  coord_eq_zero_of_top G (Rstar G R lam) i (by simp [Rstar, hi]) y hy

theorem lieAll_eq_sumL (lam : Fin G.cd.ℓ) : (RelSys.lieAll : G.RelSys) = (Rin G lam).sumL (Rout G lam) := by
  show (⟨_⟩ : G.RelSys) = ⟨_⟩
  congr 1
  funext mu
  by_cases h : mu = lam
  · simp only [RelSys.lieAll, RelSys.sumL, Rin, Rout, if_pos h, inf_bot_eq]
  · simp only [RelSys.lieAll, RelSys.sumL, Rin, Rout, if_neg h, bot_inf_eq]

theorem blockRel_eq_sumL (R : G.RelSys) (lam : Fin G.cd.ℓ) :
    blockRel R lam = (Rstar G R lam).sumL (Rin G lam) := by
  show (⟨_⟩ : G.RelSys) = ⟨_⟩
  congr 1
  funext mu
  by_cases h : mu = lam
  · simp only [blockRel, RelSys.sumL, Rstar, Rin, if_pos h, inf_top_eq]
  · simp only [blockRel, RelSys.sumL, Rstar, Rin, if_neg h, inf_bot_eq]

/-- `H_{Rin λ}` is the coordinate subgroup `{y : y_i = 0 on block λ}`. -/
theorem specialSet_Rin_eq (lam : Fin G.cd.ℓ) :
    (Rin G lam).specialSet C = {y | ∀ i, G.cd.cls i = lam → y i = 0} := by
  refine Set.Subset.antisymm (specialSet_Rin_subset lam) fun v hv => ?_
  have hu : v ∈ (RelSys.lieAll : G.RelSys).specialSet C := by
    rw [SpecialGeneric.specialSet_lieAll C]; trivial
  rw [lieAll_eq_sumL lam, SpecialGeneric.specialSet_sumL C] at hu
  obtain ⟨a, ha, b, hb, rfl⟩ := hu
  have hb0 : b = 0 := by
    funext i
    by_cases hi : G.cd.cls i = lam
    · have h1 := hv i hi
      have h2 := specialSet_Rin_subset lam ha i hi
      simp only [Pi.add_apply] at h1
      rw [h2, zero_add] at h1
      exact h1
    · exact specialSet_Rout_subset lam hb i hi
  subst hb0
  simpa using ha

theorem block_local (R : G.RelSys) (lam : Fin G.cd.ℓ) {y y' : Fin G.n → C}
    (hyy : ∀ i, G.cd.cls i = lam → y i = y' i) (hy : y ∈ (blockRel R lam).specialSet C) :
    y' ∈ (blockRel R lam).specialSet C := by
  have hS := (special_isConnAlgSubgroup_proof G (blockRel R lam) (C := C)).1.1
  have hd : y' - y ∈ (blockRel R lam).specialSet C := by
    refine specialSet_anti (R := blockRel R lam) (R' := Rin G lam) (fun mu => ?_) ?_
    · by_cases h : mu = lam
      · simp [blockRel, Rin, h]
      · simp [blockRel, Rin, h]
    · rw [specialSet_Rin_eq]
      intro i hi
      simp [hyy i hi]
  have := hS.add_mem _ hy _ hd
  simpa using this

end ZL1

/-- **`lem:normalized`(a)**, the draft `normalized_blocks`. -/
theorem normalized_blocks_proof (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hG : IsNormalized G) (R : G.RelSys) :
    R.specialSet C = ⋂ lam, (blockRel R lam).specialSet C ∧
      ∀ (lam : Fin G.cd.ℓ) (y y' : Fin G.n → C), (∀ i, G.cd.cls i = lam → y i = y' i) →
        (y ∈ (blockRel R lam).specialSet C ↔ y' ∈ (blockRel R lam).specialSet C) := by
  classical
  refine ⟨Set.Subset.antisymm ?_ ?_, fun lam y y' hyy =>
    ⟨ZL1.block_local R lam hyy, ZL1.block_local R lam fun i hi => (hyy i hi).symm⟩⟩
  · refine Set.subset_iInter fun lam => ZL1.specialSet_anti fun mu => ?_
    by_cases h : mu = lam
    · simp [blockRel, h]
    · simp [blockRel, h]
  · intro y hy
    rw [Set.mem_iInter] at hy
    have hS := (special_isConnAlgSubgroup_proof G R (C := C)).1.1
    let yl : Fin G.cd.ℓ → Fin G.n → C := fun lam i => if G.cd.cls i = lam then y i else 0
    have hyl : ∀ lam, yl lam ∈ R.specialSet C := by
      intro lam
      have h1 : yl lam ∈ (blockRel R lam).specialSet C :=
        ZL1.block_local R lam (fun i hi => by simp [yl, hi]) (hy lam)
      rw [ZL1.blockRel_eq_sumL, SpecialGeneric.specialSet_sumL C] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      have hb0 : b = 0 := by
        funext i
        by_cases hi : G.cd.cls i = lam
        · rw [ZL1.specialSet_Rin_eq] at hb
          exact hb i hi
        · have h2 := ZL1.specialSet_Rstar_subset R lam ha i hi
          have h3 : yl lam i = 0 := by simp [yl, hi]
          rw [← hab] at h3
          simp only [Pi.add_apply, h2, zero_add] at h3
          exact h3
      subst hb0
      rw [← hab]
      simp only [add_zero]
      refine ZL1.specialSet_anti (fun mu => ?_) ha
      by_cases h : mu = lam
      · simp [ZL1.Rstar, h]
      · simp [ZL1.Rstar, h]
    have hsum : y = ∑ lam, yl lam := by
      funext i
      simp [yl, Finset.sum_apply]
    rw [hsum]
    exact Finset.sum_induction _ (· ∈ R.specialSet C) (fun a b ha hb => hS.add_mem a ha b hb)
      hS.zero_mem fun lam _ => hyl lam

/-- **`lem:normalized`(b), first part**, the draft `normalized_divisible`. -/
theorem normalized_divisible_proof (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hG : IsNormalized G) (H : Set (Fin G.n → C))
    (hH : G.IsSubModule C H) (a : Polynomial Fq) (ha : a ≠ 0) : G.Phi C a '' H = H := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ZL1.phi_mapsTo_of_phiT G H hH.1 hH.2 a y hy
  · exact ZL1.subset_image_phi G H ⟨hH.1.1.closed, hH.1.2⟩ a ha
      (ZL1.phi_mapsTo_of_phiT G H hH.1 hH.2 a)

end

end ZilberPinkLowDim
