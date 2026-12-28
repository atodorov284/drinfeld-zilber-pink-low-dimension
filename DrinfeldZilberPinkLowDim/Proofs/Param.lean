module

public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Wire
public import DrinfeldZilberPinkLowDim.Proofs.ZL3

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-8: `lem:param` (statement-first split)

Goal document `goals/zilber-pink-low-dim/STATEMENTS.md` §4, task ZL-8 (`opus-zpl-w1d`). The frozen
`param` is reduced to the frozen `normalized_map` (task ZL-3), carried as the hypothesis
`NormalizedMapHyp` (its exact statement, universally quantified), and to the helpers below.

Route (manuscript proof of `lem:param`, with one change). Write `H = H_R = ∏_λ e(L_λ)` and choose
columns `N_λ ∈ B_λ^{n_λ × h_λ}` forming an `E_λ`-basis of `L_λ`; `g = f_N : G'_H → G'`. Since `N_λ` has
full column rank over `E_λ`, there are `M_λ` over `B_λ` and `a ≠ 0` with `M_λ N_λ = a I`; then
`ρ = f_M : G' → G'_H` satisfies `ρ ∘ g = Φ_a`. This left inverse replaces flatness: `Φ_a` is an
admissible endomorphism of `G'_H` (by `normalized_map`), so `g` is finite (integral pullback, kernel
inside `ker Φ_a`) and the arguments of `lem:invariants` apply.

Helpers (exact statements):
* `param_construction_proof` (proved, `ZilberPinkLowDim.Proofs.ParamConstruction`): `G'_H`, `g`,
  `ρ`, `a` with the properties above; the assembly `param_of_normalizedMap` is also there.
* `param_from_data`: the remaining assertions of `lem:param` from these data. All proved:
  `image_special_of_leftInv`, `param_preimage` (directly from `ZL3.preimage_component_special`,
  which needs neither surjectivity nor `S ⊆ H_L`), `param_invariants` (`specialDim_image`,
  `closureDim_image`, as in `ZilberPinkLowDim.Proofs.Admissible`), `param_opt`
  (`exists_component_image_eq`, `optimal_lift`; for points the lift is a single point because
  `ker g` is finite). The hypothesis `hmap` is kept in the statements but no longer used.

Proved here: `finite_ker_of_leftInv` (`ker g ⊆ ker Φ_a`), `isIntegral_of_leftInv` (integral
pullback of `g`, using `Phi_surjective'`), hence `varDim_image_of_leftInv` and
`isZarClosed_image_of_leftInv` (the `dim` part of `lem:param` and closed images).
The frozen `param` is `param_proof` in `ZilberPinkLowDim.Proofs.ParamConstruction`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (Fq Kb) in
/-- The frozen statement `normalized_map` (`lem:normalized`(d)), as a hypothesis (task ZL-3). -/
def NormalizedMapHyp : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], H_Pink.{u} Fq → H_Tate.{u} Fq →
    ∀ (G₁ G₂ : ProdModule Fq Kb), IsNormalized G₁ → IsNormalized G₂ →
    ∀ (P : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb), IsALinear G₁ G₂ C P →
      Function.Surjective (polyMap P C) →
      (∀ S : Set (Fin G₁.n → C), IsSpecialVar G₁ C S → IsSpecialVar G₂ C (polyMap P C '' S)) ∧
        ∀ (S' : Set (Fin G₂.n → C)) (Z : Set (Fin G₁.n → C)), IsSpecialVar G₂ C S' →
          IsComponentOf Z (polyMap P C ⁻¹' S') → IsSpecialVar G₁ C Z

namespace ParamProof

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- The kernel of `g` is finite: it lies in `ker Φ_a`. -/
theorem finite_ker_of_leftInv {GH : ProdModule Fq Kb} {g : Fin G.n → MvPolynomial (Fin GH.n) Kb}
    {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb} {a : Polynomial Fq} (ha : a ≠ 0)
    (hlin : IsALinear GH G C g) (hρ : IsALinear G GH C ρ)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) :
    {w : Fin GH.n → C | polyMap g C w = 0}.Finite := by
  have hfin : {w : Fin GH.n → C | GH.Phi C a w = 0}.Finite := by
    have hc := Infra.card_ker_Phi (G := GH) (C := C) ha
    have hne : Nat.card {x : Fin GH.n → C // GH.Phi C a x = 0} ≠ 0 := by
      rw [hc]
      exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ Fintype.card_ne_zero
    exact Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero hne)
  refine hfin.subset fun w (hw : polyMap g C w = 0) => ?_
  show GH.Phi C a w = 0
  have h0 : polyMap ρ C 0 = 0 := by
    have h := hρ.1 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  rw [← hinv w, hw, h0]

/-- `Φ_a` is surjective on `G(C)` for `a ≠ 0` (each `φ_{i,a}` is a nonconstant
polynomial over the algebraically closed `C`). -/
theorem Phi_surjective' (G' : ProdModule Fq Kb) {a : Polynomial Fq} (ha : a ≠ 0) :
    Function.Surjective (G'.Phi C a) := by
  classical
  intro y
  have hex : ∀ i, ∃ x : C, evalAdd (Fintype.card Fq) (phiAG (G'.φ i) a) x = y i := by
    intro i
    set p := (Invariant.phiAPoly (G'.φ i) a).map (algebraMap Kb C)
    have hdeg : p.natDegree = Fintype.card Fq ^ ((G'.φ i).r * a.natDegree) := by
      rw [Polynomial.natDegree_map]; exact Invariant.phiAPoly_natDegree' _ ha
    have hpos : 0 < p.natDegree := by rw [hdeg]; exact pow_pos Fintype.card_pos _
    have hdeg' : (p - Polynomial.C (y i)).degree ≠ 0 := by
      rw [Polynomial.degree_sub_C (by
        rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hpos)]
        exact_mod_cast hpos)]
      rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hpos)]
      exact_mod_cast hpos.ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg'
    refine ⟨x, ?_⟩
    rw [Infra.evalAdd_phiAG_eq_aeval]
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hx
    rw [← hx, Polynomial.eval_map, Polynomial.aeval_def]
  choose x hx using hex
  exact ⟨x, funext hx⟩

/-- `g` has an integral pullback: `ρ ∘ g = Φ_a` is an additive surjection of `G'_H`, hence has an
integral pullback (`Infra.isIntegral_aeval_of_additive`), and `C[G'_H]` is integral over the
smaller ring `C[ρ ∘ g] ⊆ C[g]`. -/
theorem isIntegral_of_leftInv {GH : ProdModule Fq Kb} {g : Fin G.n → MvPolynomial (Fin GH.n) Kb}
    {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb} {a : Polynomial Fq} (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) :
    (aeval (AdmissibleProof.mapC GH (C := C) g) :
      MvPolynomial (Fin G.n) C →ₐ[C] MvPolynomial (Fin GH.n) C).toRingHom.IsIntegral := by
  classical
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  let φ : Fq →+* C := (algebraMap Kb C).comp
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq)))
  haveI : CharP C (ringChar Fq) := charP_of_injective_ringHom φ.injective (ringChar Fq)
  set gC := AdmissibleProof.mapC GH (C := C) g
  set ρC := AdmissibleProof.mapC G (C := C) ρ
  set Q : Fin GH.n → MvPolynomial (Fin GH.n) C := fun i => aeval gC (ρC i)
  have hQ : WeakZilberPink.polyMap Q = GH.Phi C a := by
    funext w i
    have h1 := congrFun (hinv w) i
    rw [AdmissibleProof.polyMap_eq G ρ, AdmissibleProof.polyMap_eq GH g] at h1
    rw [← h1]
    simp only [WeakZilberPink.polyMap, Q]
    exact eval_aeval_polyMap gC w (ρC i)
  have hint : (aeval Q : MvPolynomial (Fin GH.n) C →ₐ[C] MvPolynomial (Fin GH.n) C
      ).toRingHom.IsIntegral := by
    refine Infra.isIntegral_aeval_of_additive (ringChar Fq) le_rfl Q (fun i x y => ?_) ?_
    · have h := congrFun (Infra.Phi_add' GH C a x y) i
      rw [← hQ] at h
      exact h
    · rw [hQ]; exact Phi_surjective' GH ha
  have hcomp : (aeval Q : MvPolynomial (Fin GH.n) C →ₐ[C] MvPolynomial (Fin GH.n) C).toRingHom =
      (aeval gC : MvPolynomial (Fin G.n) C →ₐ[C] _).toRingHom.comp
        (aeval ρC : MvPolynomial (Fin GH.n) C →ₐ[C] _).toRingHom := by
    have h := congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval (R := C) ρC (aeval gC))
    exact h.symm
  rw [hcomp] at hint
  exact RingHom.IsIntegral.tower_top _ _ hint

/-- `g` preserves dimensions. -/
theorem varDim_image_of_leftInv {GH : ProdModule Fq Kb} {g : Fin G.n → MvPolynomial (Fin GH.n) Kb}
    {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb} {a : Polynomial Fq} (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) (W : Set (Fin GH.n → C)) :
    varDim (polyMap g C '' W) = varDim W := by
  rw [AdmissibleProof.polyMap_eq GH g]
  exact Infra.varDim_image_of_isIntegral _ (isIntegral_of_leftInv G ha hinv) W

/-- `g` maps closed sets onto closed sets. -/
theorem isZarClosed_image_of_leftInv {GH : ProdModule Fq Kb}
    {g : Fin G.n → MvPolynomial (Fin GH.n) Kb} {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb}
    {a : Polynomial Fq} (ha : a ≠ 0) (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    {W : Set (Fin GH.n → C)} (hW : IsZarClosed W) : IsZarClosed (polyMap g C '' W) := by
  rw [AdmissibleProof.polyMap_eq GH g]
  exact Infra.isZarClosed_image_of_isIntegral _ (isIntegral_of_leftInv G ha hinv) hW

/-- `A`-linear maps are additive: `g(0) = 0`. -/
theorem map_zero_of_lin {G₁ G₂ : ProdModule Fq Kb} {g : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb}
    (hlin : IsALinear G₁ G₂ C g) : polyMap g C 0 = 0 := by
  have h := hlin.1 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem map_neg_of_lin {G₁ G₂ : ProdModule Fq Kb} {g : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb}
    (hlin : IsALinear G₁ G₂ C g) (x : Fin G₁.n → C) : polyMap g C (-x) = -polyMap g C x := by
  have h := hlin.1 x (-x)
  rw [add_neg_cancel, map_zero_of_lin hlin] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- `A`-linear maps send torsion points to torsion points. -/
theorem isTorsion_map {G₁ G₂ : ProdModule Fq Kb} {g : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb}
    (hlin : IsALinear G₁ G₂ C g) {t : Fin G₁.n → C} (ht : IsTorsion G₁ C t) :
    IsTorsion G₂ C (polyMap g C t) := by
  obtain ⟨b, hb, hbt⟩ := ht
  exact ⟨b, hb, by rw [← hlin.2, hbt, map_zero_of_lin hlin]⟩

/-- Special subgroups of a normalized product are stable under `Φ_T`. -/
theorem specialSet_phiT_stable {G' : ProdModule Fq Kb} (hG' : IsNormalized G') (R : G'.RelSys) :
    ∀ y ∈ R.specialSet C, G'.Phi C Polynomial.X y ∈ R.specialSet C := by
  have h := (submodule_iff_blocks_proof G' (C := C) R).2 fun v hv μ => by
    by_cases hμ : μ = 1
    · subst hμ
      simpa [hG'.1] using hv
    · have : (fun i => if G'.m i = μ then v i else 0) = 0 := by
        funext i; simp [hG'.1 i, Ne.symm hμ]
      rw [this]; exact Submodule.zero_mem _
  exact h.2

/-- **`lem:param`, first assertion.** `g` maps special subvarieties of `G'_H` onto special
subvarieties: `g(t + H') = g(t) + g(H')`, `g(t)` is torsion, and `g(H')` is a connected algebraic
subgroup (closed image, prime vanishing ideal) stable under `Φ_T`, hence special
(`prop:W2`, `submodule_special_proof`). -/
theorem image_special_of_leftInv (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {GH : ProdModule Fq Kb}
    (hGH : IsNormalized GH) {g : Fin G.n → MvPolynomial (Fin GH.n) Kb}
    {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb} {a : Polynomial Fq} (ha : a ≠ 0)
    (hlin : IsALinear GH G C g) (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    (S : Set (Fin GH.n → C)) (hS : IsSpecialVar GH C S) :
    IsSpecialVar G C (polyMap g C '' S) := by
  obtain ⟨t, R', ht, rfl⟩ := hS
  have hH := (special_isConnAlgSubgroup_proof GH (C := C) R').1
  set H := R'.specialSet C
  have himg : polyMap g C '' transl t H = transl (polyMap g C t) (polyMap g C '' H) := by
    ext y
    simp only [transl, Set.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun h => and_congr_right fun _ => ?_
    rw [hlin.1]
  have hconn : IsConnAlgSubgroup (polyMap g C '' H) := by
    refine ⟨⟨isZarClosed_image_of_leftInv G ha hinv hH.1.closed,
      ⟨0, hH.1.zero_mem, map_zero_of_lin hlin⟩, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨x + y, hH.1.add_mem x hx y hy, hlin.1 x y⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, hH.1.neg_mem x hx, map_neg_of_lin hlin x⟩
    · rw [AdmissibleProof.polyMap_eq GH g, WeakZilberPink.vanishingIdeal_image_polyMap]
      have := hH.2
      exact Ideal.comap_isPrime _ _
  have hstab : ∀ y ∈ polyMap g C '' H, G.Phi C Polynomial.X y ∈ polyMap g C '' H := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, specialSet_phiT_stable hGH R' x hx, hlin.2 _ x⟩
  obtain ⟨R, hR⟩ := (submodule_special_proof G hP hT Polynomial.X
    (by rw [Polynomial.natDegree_X]; exact Nat.one_pos) _ hconn hstab).2
  exact ⟨polyMap g C t, R, isTorsion_map hlin ht, by rw [himg, hR]⟩

/-! ### Auxiliary facts for the remaining assertions -/

theorem isIrred_image_of_leftInv {GH : ProdModule Fq Kb}
    {g : Fin G.n → MvPolynomial (Fin GH.n) Kb} {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb}
    {a : Polynomial Fq} (ha : a ≠ 0) (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    {W : Set (Fin GH.n → C)} (hW : IsIrred W) : IsIrred (polyMap g C '' W) := by
  refine ⟨isZarClosed_image_of_leftInv G ha hinv hW.1, ?_⟩
  rw [AdmissibleProof.polyMap_eq GH g, WeakZilberPink.vanishingIdeal_image_polyMap]
  haveI := hW.2
  exact Ideal.comap_isPrime _ _

theorem image_transl_of_lin {G₁ G₂ : ProdModule Fq Kb}
    {g : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb} (hlin : IsALinear G₁ G₂ C g)
    (t : Fin G₁.n → C) (X : Set (Fin G₁.n → C)) :
    polyMap g C '' transl t X = transl (polyMap g C t) (polyMap g C '' X) := by
  unfold transl
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => hlin.1 t x

theorem isIrred_specialSet' {G' : ProdModule Fq Kb} (R : G'.RelSys) :
    IsIrred (R.specialSet C) :=
  ⟨(special_isConnAlgSubgroup_proof G' (C := C) R).1.1.closed,
    (special_isConnAlgSubgroup_proof G' (C := C) R).1.2⟩

theorem isIrred_univ' (G' : ProdModule Fq Kb) : IsIrred (Set.univ : Set (Fin G'.n → C)) := by
  have h := isIrred_specialSet' (C := C) (RelSys.lieAll : G'.RelSys)
  rwa [SpecialGeneric.specialSet_lieAll] at h

theorem transl_neg_transl {σ : Type*} (t : σ → C) (X : Set (σ → C)) :
    transl (-t) (transl t X) = X := by
  ext x
  simp [transl]

theorem transl_transl_neg {σ : Type*} (t : σ → C) (X : Set (σ → C)) :
    transl t (transl (-t) X) = X := by
  ext x
  simp [transl]

theorem specialDim_transl_le {G' : ProdModule Fq Kb} {t : Fin G'.n → C}
    (ht : IsTorsion G' C t) (X : Set (Fin G'.n → C)) :
    specialDim G' C (transl t X) ≤ specialDim G' C X := by
  obtain ⟨s, R, hs, hR, hX⟩ := AdmissibleProof.specialDim_spec (C := C) X
  rw [← hR]
  refine AdmissibleProof.specialDim_le (ZilberPink.Infra.isTorsion_add ht hs) ?_
  rw [← ALProof.transl_transl]
  exact Set.image_mono hX

theorem specialDim_transl {G' : ProdModule Fq Kb} {t : Fin G'.n → C}
    (ht : IsTorsion G' C t) (X : Set (Fin G'.n → C)) :
    specialDim G' C (transl t X) = specialDim G' C X := by
  refine le_antisymm (specialDim_transl_le ht X) ?_
  have h := specialDim_transl_le (ZilberPink.Infra.isTorsion_neg ht) (transl t X)
  rwa [transl_neg_transl] at h

theorem vanishingIdeal_univ' {σ : Type*} : vanishingIdeal C (Set.univ : Set (σ → C)) = ⊥ := by
  ext f
  simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simpa using h x
  · rintro rfl x
    simp

theorem varDim_univ' {m : ℕ} : varDim (Set.univ : Set (Fin m → C)) = (m : WithBot ℕ∞) := by
  unfold varDim
  rw [vanishingIdeal_univ', ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem closureDim_spec' {G' : ProdModule Fq Kb} {X : Set (Fin G'.n → C)} (hX : X.Nonempty) :
    ∃ R : G'.RelSys, R.dim = G'.closureDim C X ∧ ∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C) := by
  have hne : {d | ∃ R : G'.RelSys, R.dim = d ∧ ∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX
    refine ⟨_, RelSys.lieAll, rfl, x₀, hx₀, ?_⟩
    rw [SpecialGeneric.specialSet_lieAll]
    intro x _
    exact ⟨x - x₀, trivial, by abel⟩
  exact Nat.sInf_mem hne

theorem closureDim_le' {G' : ProdModule Fq Kb} {X : Set (Fin G'.n → C)} {R : G'.RelSys}
    {x₀ : Fin G'.n → C} (hx₀ : x₀ ∈ X) (hX : X ⊆ transl x₀ (R.specialSet C)) :
    G'.closureDim C X ≤ R.dim :=
  Nat.sInf_le ⟨R, rfl, x₀, hx₀, hX⟩

variable {G}
variable {GH : ProdModule Fq Kb} {g : Fin G.n → MvPolynomial (Fin GH.n) Kb}
  {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb} {a : Polynomial Fq}

/-- `g` maps the special subgroup `H_R` of `G'_H` onto a special subgroup of `G` of the same
dimension. -/
theorem image_specialSet (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hGH : IsNormalized GH)
    (ha : a ≠ 0) (hlin : IsALinear GH G C g)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) (R : GH.RelSys) :
    ∃ R₁ : G.RelSys, polyMap g C '' R.specialSet C = R₁.specialSet C ∧ R₁.dim = R.dim := by
  obtain ⟨t₁, R₁, -, himg⟩ := image_special_of_leftInv G hP hT hGH ha hlin hinv
    (R.specialSet C) ⟨0, R, ZilberPink.Infra.isTorsion_zero, (AdmissibleProof.transl_zero _).symm⟩
  have h0 : (0 : Fin G.n → C) ∈ transl t₁ (R₁.specialSet C) := by
    rw [← himg]
    exact ⟨0, GH.zero_mem_specialSet C R, map_zero_of_lin hlin⟩
  rw [AdmissibleProof.transl_eq_of_zero_mem R₁ t₁ h0] at himg
  refine ⟨R₁, himg, ?_⟩
  have hd : (R₁.dim : WithBot ℕ∞) = R.dim := by
    rw [← AdmissibleProof.varDim_specialSet' (C := C) R₁,
      ← AdmissibleProof.varDim_specialSet' (C := C) R, ← himg,
      varDim_image_of_leftInv G ha hinv]
  exact_mod_cast hd

/-- `g` preserves `dim ⟨·⟩` (as `invariants_specialDim`, with `normalized_map`-type preimages from
`ZL3.preimage_component_special`). -/
theorem specialDim_image (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hGH : IsNormalized GH) (ha : a ≠ 0) (hlin : IsALinear GH G C g)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) (W : Set (Fin GH.n → C))
    (hW : IsIrred W) : specialDim G C (polyMap g C '' W) = specialDim GH C W := by
  apply le_antisymm
  · obtain ⟨t, R, ht, hR, hWS⟩ := AdmissibleProof.specialDim_spec (C := C) W
    obtain ⟨t₁, R₁, ht₁, himg⟩ := image_special_of_leftInv G hP hT hGH ha hlin hinv _
      ⟨t, R, ht, rfl⟩
    have hd : (R₁.dim : WithBot ℕ∞) = R.dim := by
      rw [← AdmissibleProof.varDim_specialSet' (C := C) R₁,
        ← AdmissibleProof.varDim_specialSet' (C := C) R,
        ← WeakZilberPink.varDim_transl t₁, ← himg, varDim_image_of_leftInv G ha hinv,
        WeakZilberPink.varDim_transl]
    have hd' : R₁.dim = R.dim := by exact_mod_cast hd
    rw [← hR, ← hd']
    exact AdmissibleProof.specialDim_le ht₁ (himg ▸ Set.image_mono hWS)
  · obtain ⟨t₁, R₁, ht₁, hR₁, hfW⟩ := AdmissibleProof.specialDim_spec (C := C) (polyMap g C '' W)
    have hS' : IsSpecialVar G C (transl t₁ (R₁.specialSet C)) := ⟨t₁, R₁, ht₁, rfl⟩
    obtain ⟨Z, hZ, hWZ⟩ := Optimal.exists_component_superset
      (AdmissibleProof.isZarClosed_preimage (G := GH) (P := g)
        (AdmissibleProof.isZarClosed_specialVar hS')) hW (Set.image_subset_iff.1 hfW)
    obtain ⟨t, R, ht, rfl⟩ := ZL3.preimage_component_special GH G hP hT hGH hG g hlin _ Z hS' hZ
    have hle : (R.dim : WithBot ℕ∞) ≤ R₁.dim := by
      rw [← AdmissibleProof.varDim_specialSet' (C := C) R₁,
        ← AdmissibleProof.varDim_specialSet' (C := C) R,
        ← WeakZilberPink.varDim_transl t, ← WeakZilberPink.varDim_transl t₁,
        ← varDim_image_of_leftInv G ha hinv]
      exact varDim_mono (Set.image_subset_iff.2 hZ.2.1)
    have hle' : R.dim ≤ R₁.dim := by exact_mod_cast hle
    rw [← hR₁]
    exact (AdmissibleProof.specialDim_le ht hWZ).trans hle'

/-- `g` preserves `dim J`. -/
theorem closureDim_image (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hGH : IsNormalized GH) (ha : a ≠ 0) (hlin : IsALinear GH G C g)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) (W : Set (Fin GH.n → C))
    (hW : IsIrred W) : G.closureDim C (polyMap g C '' W) = GH.closureDim C W := by
  have hne := DimCoset.nonempty_of_irred hW
  apply le_antisymm
  · obtain ⟨R, hR, x₀, hx₀, hWx₀⟩ := closureDim_spec' hne
    obtain ⟨R₁, himg, hd⟩ := image_specialSet hP hT hGH ha hlin hinv R
    rw [← hR, ← hd]
    refine closureDim_le' (Set.mem_image_of_mem _ hx₀) ?_
    rw [← himg, ← image_transl_of_lin hlin]
    exact Set.image_mono hWx₀
  · obtain ⟨R₁, hR₁, y₀, ⟨x₀, hx₀, rfl⟩, hsub⟩ := closureDim_spec' (hne.image (polyMap g C))
    let W₀ := transl (-x₀) W
    have hW₀ : IsIrred W₀ := ALProof.isIrred_transl _ hW
    have h0W₀ : (0 : Fin GH.n → C) ∈ W₀ := ⟨x₀, hx₀, neg_add_cancel x₀⟩
    have hW₀sub : W₀ ⊆ polyMap g C ⁻¹' R₁.specialSet C := by
      rintro _ ⟨w, hw, rfl⟩
      have h1 := hsub (Set.mem_image_of_mem _ hw)
      rw [ALProof.mem_transl_iff] at h1
      show polyMap g C (-x₀ + w) ∈ R₁.specialSet C
      rwa [neg_add_eq_sub, ZL3.polyMap_sub hlin.1]
    obtain ⟨Z, hZ, hW₀Z⟩ := Optimal.exists_component_superset
      (AdmissibleProof.isZarClosed_preimage (G := GH) (P := g)
        (SpecialGeneric.specialSet_isZarClosed C R₁)) hW₀ hW₀sub
    obtain ⟨t, R'', -, rfl⟩ := ZL3.preimage_component_special GH G hP hT hGH hG g hlin
      (R₁.specialSet C) Z ⟨0, R₁, ZilberPink.Infra.isTorsion_zero,
        (AdmissibleProof.transl_zero _).symm⟩ hZ
    rw [AdmissibleProof.transl_eq_of_zero_mem R'' t (hW₀Z h0W₀)] at hZ hW₀Z
    have hWsub : W ⊆ transl x₀ (R''.specialSet C) := by
      intro w hw
      rw [ALProof.mem_transl_iff]
      exact hW₀Z ⟨w, hw, by abel⟩
    have hle : (R''.dim : WithBot ℕ∞) ≤ R₁.dim := by
      rw [← AdmissibleProof.varDim_specialSet' (C := C) R₁,
        ← AdmissibleProof.varDim_specialSet' (C := C) R'',
        ← varDim_image_of_leftInv G ha hinv]
      exact varDim_mono (Set.image_subset_iff.2 hZ.2.1)
    have hle' : R''.dim ≤ R₁.dim := by exact_mod_cast hle
    rw [← hR₁]
    exact (closureDim_le' hx₀ hWsub).trans hle'

/-- The components of `X ∩ g^{-1}(Z')` have closed images covering `Z'`; one maps onto `Z'`. -/
theorem exists_component_image_eq (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) {X : Set (Fin GH.n → C)}
    (hX : IsZarClosed X) {Z' : Set (Fin G.n → C)} (hZ' : IsIrred Z')
    (hcov : Z' ⊆ polyMap g C '' X) :
    ∃ Z, IsComponentOf Z (X ∩ polyMap g C ⁻¹' Z') ∧ polyMap g C '' Z = Z' := by
  classical
  have hY : IsZarClosed (X ∩ polyMap g C ⁻¹' Z') :=
    Infra.isZarClosed_inter hX (AdmissibleProof.isZarClosed_preimage (G := GH) (P := g) hZ'.1)
  have hfin : {Z | IsComponentOf Z (X ∩ polyMap g C ⁻¹' Z')}.Finite :=
    Infra.setOf_isComponentOf_finite hY
  have hcov' : Z' ⊆ ⋃ Z ∈ hfin.toFinset, polyMap g C '' Z := by
    intro z' hz'
    obtain ⟨y, hyX, rfl⟩ := hcov hz'
    obtain ⟨Z, hZ, hyZ⟩ := Optimal.exists_component_superset hY (Anomalous.isIrred_singleton y)
      (Set.singleton_subset_iff.2 ⟨hyX, hz'⟩)
    exact Set.mem_iUnion₂.2 ⟨Z, hfin.mem_toFinset.2 hZ, y, hyZ rfl, rfl⟩
  obtain ⟨Z₀, hZ₀mem, hZ'Z₀⟩ := AdmissibleProof.irred_subset_biUnion hZ' _ _
    (fun Z hZ => isZarClosed_image_of_leftInv G ha hinv (hfin.mem_toFinset.1 hZ).1.1) hcov'
  have hZ₀ := hfin.mem_toFinset.1 hZ₀mem
  exact ⟨Z₀, hZ₀, le_antisymm
    (Set.image_subset_iff.2 (hZ₀.2.1.trans Set.inter_subset_right)) hZ'Z₀⟩

/-- Optimality lifts along `g`: if `t + g(W')` is optimal in `t + g(Y')` and `W'` is maximal in
`Y'` among irreducible sets with the same image, then `W'` is optimal in `Y'`. -/
theorem optimal_lift (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hGH : IsNormalized GH) (ha : a ≠ 0) (hlin : IsALinear GH G C g)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) {t : Fin G.n → C}
    (ht : IsTorsion G C t) {W' Y' : Set (Fin GH.n → C)} (hW' : IsIrred W') (hW'Y' : W' ⊆ Y')
    (hmax : ∀ W'' : Set (Fin GH.n → C), IsIrred W'' → W' ⊆ W'' → W'' ⊆ Y' →
      polyMap g C '' W'' = polyMap g C '' W' → W'' = W')
    (hopt : IsOptimal G C (transl t (polyMap g C '' W')) (transl t (polyMap g C '' Y'))) :
    IsOptimal GH C W' Y' := by
  refine ⟨hW', hW'Y', fun W'' hW''irr hW'W'' hW''Y' hne => ?_⟩
  have hirr : IsIrred (transl t (polyMap g C '' W'')) :=
    ALProof.isIrred_transl _ (isIrred_image_of_leftInv G ha hinv hW''irr)
  have hne' : transl t (polyMap g C '' W'') ≠ transl t (polyMap g C '' W') := by
    intro h
    have h' := congrArg (transl (-t)) h
    rw [transl_neg_transl, transl_neg_transl] at h'
    exact hne (hmax W'' hW''irr hW'W'' hW''Y' h')
  have := hopt.2.2 _ hirr (Set.image_mono (Set.image_mono hW'W''))
    (Set.image_mono (Set.image_mono hW''Y')) hne'
  rwa [specialDim_transl ht, specialDim_transl ht, WeakZilberPink.varDim_transl,
    WeakZilberPink.varDim_transl, specialDim_image hP hT hG hGH ha hlin hinv _ hW',
    specialDim_image hP hT hG hGH ha hlin hinv _ hW''irr, varDim_image_of_leftInv G ha hinv,
    varDim_image_of_leftInv G ha hinv] at this

variable (G)

/-- **Preimages** (second assertion of `lem:param`). Components of `g^{-1}(S)` are special for
every special `S` (`ZL3.preimage_component_special`; the hypotheses `hmap`, `S ⊆ H_L` are not
needed). -/
theorem param_preimage (hmap : NormalizedMapHyp.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (hG : IsNormalized G) (t : Fin G.n → C) (ht : IsTorsion G C t)
    (R : G.RelSys) (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb)
    (ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb) (a : Polynomial Fq) (hGH : IsNormalized GH)
    (hlin : IsALinear GH G C g) (hρ : IsALinear G GH C ρ) (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    (hrange : Set.range (polyMap g C) = R.specialSet C) :
    (∀ (S : Set (Fin G.n → C)) (Z : Set (Fin GH.n → C)), IsSpecialVar G C S →
        S ⊆ R.specialSet C → IsComponentOf Z (polyMap g C ⁻¹' S) → IsSpecialVar GH C Z) :=
  fun S Z hS _ hZ => ZL3.preimage_component_special GH G hP hT hGH hG g hlin S Z hS hZ

/-- **Invariants.** `g` preserves `dim`, `dim ⟨·⟩` and `dim J`. -/
theorem param_invariants (hmap : NormalizedMapHyp.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (hG : IsNormalized G) (t : Fin G.n → C) (ht : IsTorsion G C t)
    (R : G.RelSys) (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb)
    (ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb) (a : Polynomial Fq) (hGH : IsNormalized GH)
    (hlin : IsALinear GH G C g) (hρ : IsALinear G GH C ρ) (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    (hrange : Set.range (polyMap g C) = R.specialSet C) :
    (∀ W : Set (Fin GH.n → C), IsIrred W → varDim (polyMap g C '' W) = varDim W ∧
        specialDim G C (polyMap g C '' W) = specialDim GH C W ∧
        G.closureDim C (polyMap g C '' W) = GH.closureDim C W) :=
  fun W hW => ⟨varDim_image_of_leftInv G ha hinv W,
    specialDim_image hP hT hG hGH ha hlin hinv W hW,
    closureDim_image hP hT hG hGH ha hlin hinv W hW⟩

/-- **Optimal subvarieties.** The last assertion of `lem:param`. -/
theorem param_opt (hmap : NormalizedMapHyp.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (hG : IsNormalized G) (t : Fin G.n → C) (ht : IsTorsion G C t)
    (R : G.RelSys) (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb)
    (ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb) (a : Polynomial Fq) (hGH : IsNormalized GH)
    (hlin : IsALinear GH G C g) (hρ : IsALinear G GH C ρ) (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    (hrange : Set.range (polyMap g C) = R.specialSet C) :
    (∀ Y : Set (Fin G.n → C), IsIrred Y →
        IsSpecialClosure G C (transl t (R.specialSet C)) Y →
        ∃ Y' : Set (Fin GH.n → C), IsComponentOf Y' (polyMap g C ⁻¹' transl (-t) Y) ∧
          polyMap g C '' Y' = transl (-t) Y ∧ IsSpecialClosure GH C Set.univ Y' ∧
          optimalSet G C Y ⊆ (fun W' => transl t (polyMap g C '' W')) '' optimalSet GH C Y' ∧
          optimalPoints G C Y ⊆ (fun w => t + polyMap g C w) '' optimalPoints GH C Y') := by
  intro Y hY hYS
  set Y₀ := transl (-t) Y with hY₀def
  have hY₀ : IsIrred Y₀ := ALProof.isIrred_transl _ hY
  have hY₀H : Y₀ ⊆ R.specialSet C := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h, hh, rfl⟩ := hYS.2.1 hy
    simpa using hh
  have hrange' : polyMap g C '' Set.univ = R.specialSet C := by
    rw [Set.image_univ, hrange]
  obtain ⟨Y', hY'c, hY'img⟩ := exists_component_image_eq (g := g) ha hinv
    (X := Set.univ) (isIrred_univ' GH).1 hY₀ (hrange' ▸ hY₀H)
  rw [Set.univ_inter] at hY'c
  have hY'irr := hY'c.1
  -- `dim H_R = dim G'_H`
  have hRn : (R.dim : WithBot ℕ∞) = GH.n := by
    rw [← AdmissibleProof.varDim_specialSet' (C := C) R, ← hrange',
      varDim_image_of_leftInv G ha hinv, varDim_univ']
  have hTY : transl t Y₀ = Y := transl_transl_neg t Y
  have huniv : IsSpecialVar GH C (Set.univ : Set (Fin GH.n → C)) :=
    ⟨0, RelSys.lieAll, ZilberPink.Infra.isTorsion_zero, by
      rw [SpecialGeneric.specialSet_lieAll, AdmissibleProof.transl_zero]⟩
  have hclos : IsSpecialClosure GH C Set.univ Y' := by
    refine ⟨huniv, Set.subset_univ _, fun S' hS' hY'S' => ?_⟩
    have himg := image_special_of_leftInv G hP hT hGH ha hlin hinv S' hS'
    have hsp := ZilberPink.Infra.isSpecialVar_transl G C himg ht
    have hsub : transl t (R.specialSet C) ⊆ transl t (polyMap g C '' S') := by
      refine hYS.2.2 _ hsp ?_
      rw [← hTY, ← hY'img]
      exact Set.image_mono (Set.image_mono hY'S')
    obtain ⟨s, R', -, rfl⟩ := hS'
    have hle := varDim_mono hsub
    rw [WeakZilberPink.varDim_transl, WeakZilberPink.varDim_transl,
      varDim_image_of_leftInv G ha hinv, AdmissibleProof.varDim_specialSet' (C := C) R, hRn,
      ← varDim_univ' (C := C) (m := GH.n)] at hle
    by_contra hne
    have hss : transl s (R'.specialSet C) ⊂ Set.univ :=
      ⟨Set.subset_univ _, fun h => hne h⟩
    have := Infra.varDim_lt_of_ssubset (ALProof.isIrred_transl s (isIrred_specialSet' R'))
      (isIrred_univ' GH) hss
    exact absurd hle (not_le.2 this)
  refine ⟨Y', hY'c, hY'img, hclos, ?_, ?_⟩
  · intro W hW
    have hWirr : IsIrred W := hW.1
    set W₀ := transl (-t) W
    have hW₀ : IsIrred W₀ := ALProof.isIrred_transl _ hWirr
    have hW₀Y : W₀ ⊆ polyMap g C '' Y' := hY'img ▸ Set.image_mono hW.2.1
    obtain ⟨W', hW'c, hW'img⟩ := exists_component_image_eq (g := g) ha hinv hY'irr.1 hW₀ hW₀Y
    have hW'W : transl t (polyMap g C '' W') = W := by
      rw [hW'img]; exact transl_transl_neg t W
    have hopt : IsOptimal G C (transl t (polyMap g C '' W')) (transl t (polyMap g C '' Y')) := by
      rw [hW'W, hY'img, hTY]; exact hW
    refine ⟨W', optimal_lift hP hT hG hGH ha hlin hinv ht hW'c.1
      (hW'c.2.1.trans Set.inter_subset_left) (fun W'' h1 h2 h3 h4 => ?_) hopt, hW'W⟩
    refine hW'c.2.2 W'' h1 h2 fun z hz => ⟨h3 hz, ?_⟩
    show polyMap g C z ∈ W₀
    rw [← hW'img, ← h4]
    exact Set.mem_image_of_mem _ hz
  · intro x hx
    have hxY₀ : -t + x ∈ polyMap g C '' Y' := by
      rw [hY'img]; exact ⟨x, hx.2.1 rfl, rfl⟩
    obtain ⟨w, hwY', hwx⟩ := hxY₀
    have hfin := finite_ker_of_leftInv G ha hlin hρ hinv
    have hopt : IsOptimal G C (transl t (polyMap g C '' {w})) (transl t (polyMap g C '' Y')) := by
      rw [hY'img, hTY, Set.image_singleton, hwx]
      have e : transl t {-t + x} = {x} := by
        rw [transl, Set.image_singleton, add_neg_cancel_left]
      rw [e]; exact hx
    refine ⟨w, optimal_lift hP hT hG hGH ha hlin hinv ht (Anomalous.isIrred_singleton w)
      (Set.singleton_subset_iff.2 hwY') (fun W'' h1 h2 h3 h4 => ?_) hopt, ?_⟩
    · have hsub : W'' ⊆ ⋃ k ∈ hfin.toFinset, ({w + k} : Set (Fin GH.n → C)) := by
        intro z hz
        have hgz : polyMap g C z = polyMap g C w := by
          have : polyMap g C z ∈ polyMap g C '' {w} := h4 ▸ Set.mem_image_of_mem _ hz
          rwa [Set.image_singleton] at this
        refine Set.mem_iUnion₂.2 ⟨z - w, ?_, by simp⟩
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ZL3.polyMap_sub hlin.1, hgz, sub_self]
      obtain ⟨k, -, hk⟩ := AdmissibleProof.irred_subset_biUnion h1 _ _
        (fun k _ => (Anomalous.isIrred_singleton (w + k)).1) hsub
      have hwk := hk (h2 rfl)
      refine Set.Subset.antisymm (fun z hz => ?_) h2
      rw [Set.mem_singleton_iff] at hwk ⊢
      rw [hk hz, ← hwk]
    · show t + polyMap g C w = x
      rw [hwx, add_neg_cancel_left]

/-- The remaining assertions of `lem:param`, from the construction data and `normalized_map`. -/
theorem param_from_data (hmap : NormalizedMapHyp.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (hG : IsNormalized G) (t : Fin G.n → C) (ht : IsTorsion G C t)
    (R : G.RelSys) (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb)
    (ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb) (a : Polynomial Fq) (hGH : IsNormalized GH)
    (hlin : IsALinear GH G C g) (hρ : IsALinear G GH C ρ) (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w)
    (hrange : Set.range (polyMap g C) = R.specialSet C) :
    (∀ S, IsSpecialVar GH C S → IsSpecialVar G C (polyMap g C '' S)) ∧
      (∀ (S : Set (Fin G.n → C)) (Z : Set (Fin GH.n → C)), IsSpecialVar G C S →
        S ⊆ R.specialSet C → IsComponentOf Z (polyMap g C ⁻¹' S) → IsSpecialVar GH C Z) ∧
      (∀ W : Set (Fin GH.n → C), IsIrred W → varDim (polyMap g C '' W) = varDim W ∧
        specialDim G C (polyMap g C '' W) = specialDim GH C W ∧
        G.closureDim C (polyMap g C '' W) = GH.closureDim C W) ∧
      (∀ Y : Set (Fin G.n → C), IsIrred Y →
        IsSpecialClosure G C (transl t (R.specialSet C)) Y →
        ∃ Y' : Set (Fin GH.n → C), IsComponentOf Y' (polyMap g C ⁻¹' transl (-t) Y) ∧
          polyMap g C '' Y' = transl (-t) Y ∧ IsSpecialClosure GH C Set.univ Y' ∧
          optimalSet G C Y ⊆ (fun W' => transl t (polyMap g C '' W')) '' optimalSet GH C Y' ∧
          optimalPoints G C Y ⊆ (fun w => t + polyMap g C w) '' optimalPoints GH C Y') :=
  ⟨image_special_of_leftInv G hP hT hGH ha hlin hinv,
    param_preimage G hmap hP hT hG t ht R GH g ρ a hGH hlin hρ ha hinv hrange,
    param_invariants G hmap hP hT hG t ht R GH g ρ a hGH hlin hρ ha hinv hrange,
    param_opt G hmap hP hT hG t ht R GH g ρ a hGH hlin hρ ha hinv hrange⟩

end ParamProof

end

end ZilberPinkLowDim
