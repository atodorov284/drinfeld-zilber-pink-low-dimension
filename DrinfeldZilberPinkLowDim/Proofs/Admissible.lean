module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.AdditiveFinite
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Anomalous
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.ALAux
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-7: `lem:invariants` and `thm:witness`

Goal document `goals/zilber-pink-low-dim/STATEMENTS.md` §4, task ZL-7 (`opus-zpl-w1d`). Proves
`admissible_invariants`, `admissible_lift` and `witness` of `ZilberPinkLowDim.Statement` as
`admissible_invariants_proof`, `admissible_lift_proof`, `witness_proof`.

Route. An admissible `f = polyMap P` is additive, surjective, with finite kernel, between affine
spaces of the same dimension, so its pullback on coordinate rings is integral
(`Infra.isIntegral_aeval_of_additive`). Hence `f` preserves dimensions and maps closed sets onto
closed sets. The manuscript's going-down step in `lem:invariants` is replaced by: the components of
`f^{-1}(Z')` have closed images covering the irreducible `Z'`, so one of them maps onto `Z'`, and
translating it by an element of `ker f` makes it pass through `x`; it lies in
`f^{-1}(f(V)) = ⋃_{t ∈ ker f} (V + t)`, a finite union of closed sets, hence in one `V + t`.
The hypotheses `H_Pink`, `H_Tate` of the frozen statements are not used.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace AdmissibleProof

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Geometry

variable {C : Type u} [Field C] [IsAlgClosed C]

/-- An irreducible set inside a finite union of closed sets lies in one of them. -/
theorem irred_subset_biUnion {σ ι : Type*} [Finite σ] {X : Set (σ → C)} (hX : IsIrred X)
    (S : Finset ι) (B : ι → Set (σ → C)) (hB : ∀ j ∈ S, IsZarClosed (B j))
    (h : X ⊆ ⋃ j ∈ S, B j) : ∃ j ∈ S, X ⊆ B j := by
  haveI := hX.2
  obtain ⟨j, hj, hle⟩ := Anomalous.exists_vanishingIdeal_le S B _ (vanishingIdeal_anti_mono h)
  refine ⟨j, hj, fun x hx => ?_⟩
  rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed (hB j hj)]
  exact fun g hg => (mem_vanishingIdeal_iff.1 (hle hg)) x hx

theorem transl_zero {σ : Type*} (X : Set (σ → C)) : transl 0 X = X := by
  simp [transl]

end Geometry

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- The polynomials of `P` over `C`. -/
def mapC {G₁ : ProdModule Fq Kb} (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) :
    Fin G₁.n → MvPolynomial (Fin G.n) C :=
  fun i => MvPolynomial.map (algebraMap Kb C) (P i)

theorem polyMap_eq {G₁ : ProdModule Fq Kb} (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) :
    ZilberPinkLowDim.polyMap P C = WeakZilberPink.polyMap (mapC G (C := C) P) := by
  funext x i
  simp [ZilberPinkLowDim.polyMap, WeakZilberPink.polyMap, mapC, MvPolynomial.aeval_def,
    MvPolynomial.eval_map]

variable {G}
variable {G₁ : ProdModule Fq Kb} {P : Fin G₁.n → MvPolynomial (Fin G.n) Kb}

theorem isIntegral (hf : IsAdmissible G G₁ C P) :
    (aeval (mapC G (C := C) P) : MvPolynomial (Fin G₁.n) C →ₐ[C] MvPolynomial (Fin G.n) C
      ).toRingHom.IsIntegral := by
  classical
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  let φ : Fq →+* C := (algebraMap Kb C).comp
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq)))
  haveI : CharP C (ringChar Fq) := charP_of_injective_ringHom φ.injective (ringChar Fq)
  refine Infra.isIntegral_aeval_of_additive (ringChar Fq) ?_ _ ?_ ?_
  · simp [hf.dim_eq]
  · intro i x y
    have h := congrFun (hf.add x y) i
    rw [polyMap_eq] at h
    exact h
  · rw [← polyMap_eq]; exact hf.surj

theorem varDim_image (hf : IsAdmissible G G₁ C P) (X : Set (Fin G.n → C)) :
    varDim (polyMap P C '' X) = varDim X := by
  rw [polyMap_eq]
  exact Infra.varDim_image_of_isIntegral _ (isIntegral hf) X

theorem isZarClosed_image (hf : IsAdmissible G G₁ C P) {X : Set (Fin G.n → C)}
    (hX : IsZarClosed X) : IsZarClosed (polyMap P C '' X) := by
  rw [polyMap_eq]
  exact Infra.isZarClosed_image_of_isIntegral _ (isIntegral hf) hX

theorem isZarClosed_preimage {X : Set (Fin G₁.n → C)} (hX : IsZarClosed X) :
    IsZarClosed (polyMap P C ⁻¹' X) := by
  rw [polyMap_eq]
  exact Anomalous.isZarClosed_preimage_polyMap _ hX

theorem map_zero' (hf : IsAdmissible G G₁ C P) : polyMap P C 0 = 0 := by
  have h := hf.add 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem map_sub (hf : IsAdmissible G G₁ C P) (x y : Fin G.n → C) :
    polyMap P C (x - y) = polyMap P C x - polyMap P C y := by
  have h := hf.add (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem image_transl (hf : IsAdmissible G G₁ C P) (t : Fin G.n → C) (X : Set (Fin G.n → C)) :
    polyMap P C '' transl t X = transl (polyMap P C t) (polyMap P C '' X) := by
  unfold transl
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => hf.add t x

/-- `f^{-1}(f(V)) = ⋃_{t ∈ ker f} (V + t)`. -/
theorem preimage_image_subset (hf : IsAdmissible G G₁ C P) (V : Set (Fin G.n → C)) :
    polyMap P C ⁻¹' (polyMap P C '' V) ⊆
      ⋃ t ∈ hf.finite_ker.toFinset, transl t V := by
  rintro z ⟨v, hv, hvz⟩
  refine Set.mem_iUnion₂.2 ⟨z - v, ?_, v, hv, sub_add_cancel z v⟩
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, map_sub hf, hvz, sub_self]

/-- Special subvarieties are closed. -/
theorem isZarClosed_specialVar {G : ProdModule Fq Kb} {S : Set (Fin G.n → C)}
    (hS : IsSpecialVar G C S) : IsZarClosed S := by
  obtain ⟨t, R, -, rfl⟩ := hS
  exact Infra.isZarClosed_transl t (SpecialGeneric.specialSet_isZarClosed C R)

theorem varDim_specialSet' {G : ProdModule Fq Kb} (R : G.RelSys) :
    varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) :=
  (special_isConnAlgSubgroup_proof G R).2

/-- A torsion translate of a special subgroup containing `0` is the subgroup itself. -/
theorem transl_eq_of_zero_mem {G : ProdModule Fq Kb} (R : G.RelSys) (t : Fin G.n → C)
    (h0 : (0 : Fin G.n → C) ∈ transl t (R.specialSet C)) :
    transl t (R.specialSet C) = R.specialSet C := by
  have hH := (special_isConnAlgSubgroup_proof G (C := C) R).1.1
  obtain ⟨h, hh, hth⟩ := h0
  have ht : t = -h := eq_neg_of_add_eq_zero_left hth
  ext y
  rw [ALProof.mem_transl_iff]
  constructor
  · intro hy
    have := hH.add_mem _ hy _ (hH.neg_mem _ hh)
    rw [ht] at this
    simpa using this
  · intro hy
    rw [ht, sub_neg_eq_add]
    exact hH.add_mem _ hy _ hh

theorem specialDim_spec {G : ProdModule Fq Kb} (W : Set (Fin G.n → C)) :
    ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = specialDim G C W ∧
      W ⊆ transl t (R.specialSet C) := by
  have hne : {d | ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = d ∧
      W ⊆ transl t (R.specialSet C)}.Nonempty := by
    refine ⟨_, 0, RelSys.lieAll, Infra.isTorsion_zero, rfl, ?_⟩
    rw [SpecialGeneric.specialSet_lieAll, transl_zero]
    exact Set.subset_univ W
  exact Nat.sInf_mem hne

theorem specialDim_le {G : ProdModule Fq Kb} {W : Set (Fin G.n → C)} {t : Fin G.n → C}
    {R : G.RelSys} (ht : IsTorsion G C t) (hW : W ⊆ transl t (R.specialSet C)) :
    specialDim G C W ≤ R.dim :=
  Nat.sInf_le ⟨t, R, ht, rfl, hW⟩

/-! ### `lem:invariants` -/

theorem invariants_closure (hf : IsAdmissible G G₁ C P) (W : Set (Fin G.n → C)) (hW : IsIrred W)
    (S : Set (Fin G.n → C)) (hS : IsSpecialClosure G C S W) :
    IsSpecialClosure G₁ C (polyMap P C '' S) (polyMap P C '' W) := by
  refine ⟨hf.image_special S hS.1, Set.image_mono hS.2.1, fun S' hS' hWS' => ?_⟩
  have hsub : W ⊆ polyMap P C ⁻¹' S' := Set.image_subset_iff.1 hWS'
  obtain ⟨Z, hZ, hWZ⟩ := Optimal.exists_component_superset
    (isZarClosed_preimage (isZarClosed_specialVar hS')) hW hsub
  have hSZ := hS.2.2 Z (hf.preimage_special S' Z hS' hZ) hWZ
  exact (Set.image_mono hSZ).trans (Set.image_subset_iff.2 hZ.2.1)

theorem invariants_J (hf : IsAdmissible G G₁ C P) (W : Set (Fin G.n → C)) (hW : IsIrred W)
    (R : G.RelSys) (hR : R.IsClosureOf C W) : ∃ R₁ : G₁.RelSys,
      R₁.IsClosureOf C (polyMap P C '' W) ∧ polyMap P C '' R.specialSet C = R₁.specialSet C := by
  obtain ⟨⟨x₀, hx₀, hWx₀⟩, hmin⟩ := hR
  obtain ⟨t₁, R₁, -, himg⟩ := hf.image_special (R.specialSet C)
    ⟨0, R, Infra.isTorsion_zero, (transl_zero _).symm⟩
  have h0 : (0 : Fin G₁.n → C) ∈ transl t₁ (R₁.specialSet C) := by
    rw [← himg]
    exact ⟨0, G.zero_mem_specialSet C R, map_zero' hf⟩
  rw [transl_eq_of_zero_mem R₁ t₁ h0] at himg
  refine ⟨R₁, ⟨⟨polyMap P C x₀, Set.mem_image_of_mem _ hx₀, ?_⟩, ?_⟩, himg⟩
  · rw [← himg, ← image_transl hf]
    exact Set.image_mono hWx₀
  · rintro R' ⟨y₀, ⟨w₀, hw₀, rfl⟩, hsub⟩
    let W₀ := transl (-w₀) W
    have hW₀ : IsIrred W₀ := ALProof.isIrred_transl _ hW
    have h0W₀ : (0 : Fin G.n → C) ∈ W₀ := ⟨w₀, hw₀, neg_add_cancel w₀⟩
    have hW₀sub : W₀ ⊆ polyMap P C ⁻¹' R'.specialSet C := by
      rintro _ ⟨w, hw, rfl⟩
      have h1 := hsub (Set.mem_image_of_mem _ hw)
      rw [ALProof.mem_transl_iff] at h1
      show polyMap P C (-w₀ + w) ∈ R'.specialSet C
      rwa [neg_add_eq_sub, map_sub hf]
    obtain ⟨Z, hZ, hW₀Z⟩ := Optimal.exists_component_superset
      (isZarClosed_preimage (SpecialGeneric.specialSet_isZarClosed C R')) hW₀ hW₀sub
    obtain ⟨t, R'', -, rfl⟩ := hf.preimage_special (R'.specialSet C) Z
      ⟨0, R', Infra.isTorsion_zero, (transl_zero _).symm⟩ hZ
    rw [transl_eq_of_zero_mem R'' t (hW₀Z h0W₀)] at hZ hW₀Z
    have hWsub : W ⊆ transl w₀ (R''.specialSet C) := by
      intro w hw
      rw [ALProof.mem_transl_iff]
      exact hW₀Z ⟨w, hw, by abel⟩
    have := hmin R'' ⟨w₀, hw₀, hWsub⟩
    rw [← himg]
    exact Set.image_subset_iff.2 (this.trans hZ.2.1)

theorem invariants_specialDim (hf : IsAdmissible G G₁ C P) (W : Set (Fin G.n → C))
    (hW : IsIrred W) : specialDim G₁ C (polyMap P C '' W) = specialDim G C W := by
  apply le_antisymm
  · obtain ⟨t, R, ht, hR, hWS⟩ := specialDim_spec W
    obtain ⟨t₁, R₁, ht₁, himg⟩ := hf.image_special _ ⟨t, R, ht, rfl⟩
    have hd : (R₁.dim : WithBot ℕ∞) = R.dim := by
      rw [← varDim_specialSet' (C := C) R₁, ← varDim_specialSet' (C := C) R,
        ← WeakZilberPink.varDim_transl t₁,
        ← himg, varDim_image hf, WeakZilberPink.varDim_transl]
    have hd' : R₁.dim = R.dim := by exact_mod_cast hd
    rw [← hR, ← hd']
    exact specialDim_le ht₁ (himg ▸ Set.image_mono hWS)
  · obtain ⟨t₁, R₁, ht₁, hR₁, hfW⟩ := specialDim_spec (polyMap P C '' W)
    have hS' : IsSpecialVar G₁ C (transl t₁ (R₁.specialSet C)) := ⟨t₁, R₁, ht₁, rfl⟩
    obtain ⟨Z, hZ, hWZ⟩ := Optimal.exists_component_superset
      (isZarClosed_preimage (isZarClosed_specialVar hS')) hW (Set.image_subset_iff.1 hfW)
    obtain ⟨t, R, ht, rfl⟩ := hf.preimage_special _ Z hS' hZ
    have hle : (R.dim : WithBot ℕ∞) ≤ R₁.dim := by
      rw [← varDim_specialSet' (C := C) R₁, ← varDim_specialSet' (C := C) R,
        ← WeakZilberPink.varDim_transl t,
        ← WeakZilberPink.varDim_transl t₁, ← varDim_image hf]
      exact varDim_mono (Set.image_subset_iff.2 hZ.2.1)
    have hle' : R.dim ≤ R₁.dim := by exact_mod_cast hle
    rw [← hR₁]
    exact (specialDim_le ht hWZ).trans hle'

/-! ### Lifting (`lem:invariants`, second part) -/

theorem lift (hf : IsAdmissible G G₁ C P)
    (V : Set (Fin G.n → C)) (hV : IsIrred V) (x : Fin G.n → C) (hx : x ∈ V)
    (Z' : Set (Fin G₁.n → C)) (hZ' : IsIrred Z') (hZ'V : Z' ⊆ polyMap P C '' V)
    (hxZ' : polyMap P C x ∈ Z') :
    ∃ t : Fin G.n → C, polyMap P C t = 0 ∧ ∃ Z : Set (Fin G.n → C), IsIrred Z ∧
      Z ⊆ transl t V ∧ x ∈ Z ∧ polyMap P C '' Z = Z' := by
  classical
  have hY : IsZarClosed (polyMap P C ⁻¹' Z') := isZarClosed_preimage hZ'.1
  have hfin : {Z | IsComponentOf Z (polyMap P C ⁻¹' Z')}.Finite :=
    Infra.setOf_isComponentOf_finite hY
  have hcov : Z' ⊆ ⋃ Z ∈ hfin.toFinset, polyMap P C '' Z := by
    intro z' hz'
    obtain ⟨y, rfl⟩ := hf.surj z'
    obtain ⟨Z, hZ, hyZ⟩ := Optimal.exists_component_superset hY (Anomalous.isIrred_singleton y)
      (Set.singleton_subset_iff.2 hz')
    exact Set.mem_iUnion₂.2 ⟨Z, hfin.mem_toFinset.2 hZ, y, hyZ rfl, rfl⟩
  obtain ⟨Z₀, hZ₀mem, hZ'Z₀⟩ := irred_subset_biUnion hZ' _ _
    (fun Z hZ => isZarClosed_image hf (hfin.mem_toFinset.1 hZ).1.1) hcov
  have hZ₀ := hfin.mem_toFinset.1 hZ₀mem
  have hfZ₀ : polyMap P C '' Z₀ = Z' :=
    le_antisymm (Set.image_subset_iff.2 hZ₀.2.1) hZ'Z₀
  obtain ⟨z₀, hz₀, hz₀x⟩ : polyMap P C x ∈ polyMap P C '' Z₀ := hfZ₀ ▸ hxZ'
  have ht₀ : polyMap P C (x - z₀) = 0 := by rw [map_sub hf, hz₀x, sub_self]
  have hZirr : IsIrred (transl (x - z₀) Z₀) := ALProof.isIrred_transl _ hZ₀.1
  have hxZ : x ∈ transl (x - z₀) Z₀ := ⟨z₀, hz₀, sub_add_cancel x z₀⟩
  have hfZ : polyMap P C '' transl (x - z₀) Z₀ = Z' := by
    rw [image_transl hf, ht₀, hfZ₀, transl_zero]
  have hZsub : transl (x - z₀) Z₀ ⊆ ⋃ t ∈ hf.finite_ker.toFinset, transl t V := by
    refine fun z hz => preimage_image_subset hf V ?_
    exact hZ'V (hfZ ▸ Set.mem_image_of_mem _ hz)
  obtain ⟨t, ht, hZt⟩ := irred_subset_biUnion hZirr _ _
    (fun t _ => Infra.isZarClosed_transl t hV.1) hZsub
  refine ⟨t, ?_, _, hZirr, hZt, hxZ, hfZ⟩
  simpa using ht

/-! ### Witness descent -/

theorem mem_witnessSet_self (V : Set (Fin G.n → C)) : V ∈ witnessSet G G₁ C P V :=
  Set.mem_sInter.2 fun _ h => h.1

theorem witnessSet_closed {V Y : Set (Fin G.n → C)} (hY : Y ∈ witnessSet G G₁ C P V)
    {t : Fin G.n → C} (ht : polyMap P C t = 0) (hne : transl t Y ≠ Y) {Z : Set (Fin G.n → C)}
    (hZ : IsComponentOf Z (Y ∩ transl t Y)) : Z ∈ witnessSet G G₁ C P V :=
  Set.mem_sInter.2 fun 𝒴 h => h.2 Y (Set.mem_sInter.1 hY 𝒴 h) t ht hne Z hZ

theorem witnessSet_subset_of {V : Set (Fin G.n → C)} {𝒴 : Set (Set (Fin G.n → C))}
    (h1 : V ∈ 𝒴) (h2 : ∀ Y ∈ 𝒴, ∀ t : Fin G.n → C, polyMap P C t = 0 → transl t Y ≠ Y →
      ∀ Z : Set (Fin G.n → C), IsComponentOf Z (Y ∩ transl t Y) → Z ∈ 𝒴) :
    witnessSet G G₁ C P V ⊆ 𝒴 :=
  fun _ hY => Set.mem_sInter.1 hY 𝒴 ⟨h1, h2⟩

theorem witnessSet_mono {V Y : Set (Fin G.n → C)} (hY : Y ∈ witnessSet G G₁ C P V) :
    witnessSet G G₁ C P Y ⊆ witnessSet G G₁ C P V :=
  witnessSet_subset_of hY fun _ hY' _ ht hne _ hZ => witnessSet_closed hY' ht hne hZ

theorem witness_irred (V : Set (Fin G.n → C)) (hV : IsIrred V) :
    ∀ Y ∈ witnessSet G G₁ C P V, IsIrred Y ∧ Y ⊆ V :=
  witnessSet_subset_of (𝒴 := {Y | IsIrred Y ∧ Y ⊆ V}) ⟨hV, subset_rfl⟩
    fun _ hY _ _ _ _ hZ => ⟨hZ.1, hZ.2.1.trans (Set.inter_subset_left.trans hY.2)⟩

theorem varDim_component_lt {Y : Set (Fin G.n → C)} (hY : IsIrred Y) {t : Fin G.n → C}
    (hne : transl t Y ≠ Y) {Z : Set (Fin G.n → C)} (hZ : IsComponentOf Z (Y ∩ transl t Y)) :
    varDim Z < varDim Y := by
  refine Infra.varDim_lt_of_ssubset hZ.1 hY ⟨hZ.2.1.trans Set.inter_subset_left, fun hYZ => ?_⟩
  have h1 : Y ⊆ transl t Y := hYZ.trans (hZ.2.1.trans Set.inter_subset_right)
  have h2 : ¬ transl t Y ⊆ Y := fun h => hne (Set.Subset.antisymm h h1)
  have := Infra.varDim_lt_of_ssubset hY (ALProof.isIrred_transl t hY) ⟨h1, h2⟩
  rw [WeakZilberPink.varDim_transl] at this
  exact lt_irrefl _ this

theorem witness_finite_aux (hf : IsAdmissible G G₁ C P) (k : ℕ) :
    ∀ V : Set (Fin G.n → C), IsIrred V → varDim V = k → (witnessSet G G₁ C P V).Finite := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V hV hk
  classical
  have hcomp : ∀ t : Fin G.n → C, {Z | IsComponentOf Z (V ∩ transl t V)}.Finite := fun t =>
    Infra.setOf_isComponentOf_finite
      (Infra.isZarClosed_inter hV.1 (Infra.isZarClosed_transl t hV.1))
  let 𝒰 : Set (Set (Fin G.n → C)) := {V} ∪ ⋃ t ∈ hf.finite_ker.toFinset,
    ⋃ Z ∈ {Z | IsComponentOf Z (V ∩ transl t V) ∧ transl t V ≠ V}, witnessSet G G₁ C P Z
  have hfinU : 𝒰.Finite := by
    refine (Set.finite_singleton V).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun t _ => ?_)
    refine Set.Finite.biUnion ((hcomp t).subset
      (t := {Z | IsComponentOf Z (V ∩ transl t V) ∧ transl t V ≠ V}) fun Z hZ => hZ.1)
      fun Z hZ => ?_
    obtain ⟨j, hj⟩ := Infra.varDim_irred_nat hZ.1.1
    have hlt := varDim_component_lt hV hZ.2 hZ.1
    rw [hj, hk] at hlt
    exact ih j (by exact_mod_cast hlt) Z hZ.1.1 hj
  refine hfinU.subset (witnessSet_subset_of (Or.inl rfl) ?_)
  intro Y hY t ht hne Z hZ
  rcases hY with hY | hY
  · rw [Set.mem_singleton_iff] at hY
    subst hY
    refine Or.inr (Set.mem_iUnion₂.2 ⟨t, ?_, Set.mem_iUnion₂.2
      ⟨Z, ⟨hZ, hne⟩, mem_witnessSet_self Z⟩⟩)
    simpa using ht
  · obtain ⟨t', ht', hY'⟩ := Set.mem_iUnion₂.1 hY
    obtain ⟨Z', hZ', hYZ'⟩ := Set.mem_iUnion₂.1 hY'
    exact Or.inr (Set.mem_iUnion₂.2 ⟨t', ht', Set.mem_iUnion₂.2
      ⟨Z', hZ', witnessSet_closed hYZ' ht hne hZ⟩⟩)

theorem witness_finite (hf : IsAdmissible G G₁ C P) (V : Set (Fin G.n → C)) (hV : IsIrred V) :
    (witnessSet G G₁ C P V).Finite := by
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hV
  exact witness_finite_aux hf k V hV hk

theorem witness_cover_aux (hf : IsAdmissible G G₁ C P) (k : ℕ) :
    ∀ V : Set (Fin G.n → C), IsIrred V → varDim V = k →
      optimalPoints G C V ⊆ ⋃ Y ∈ witnessSet G G₁ C P V,
        Y ∩ polyMap P C ⁻¹' optimalPoints G₁ C (polyMap P C '' Y) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V hV hk x hx
  have hxV : x ∈ V := hx.2.1 rfl
  by_cases hfx : polyMap P C x ∈ optimalPoints G₁ C (polyMap P C '' V)
  · exact Set.mem_iUnion₂.2 ⟨V, mem_witnessSet_self V, hxV, hfx⟩
  have hnot : ∃ W' : Set (Fin G₁.n → C), IsIrred W' ∧ {polyMap P C x} ⊆ W' ∧
      W' ⊆ polyMap P C '' V ∧ W' ≠ {polyMap P C x} ∧
      ¬ ((specialDim G₁ C {polyMap P C x} : WithBot ℕ∞) + varDim W' <
        (specialDim G₁ C W' : WithBot ℕ∞) + varDim ({polyMap P C x} : Set (Fin G₁.n → C))) := by
    by_contra hcon
    push_neg at hcon
    exact hfx ⟨Anomalous.isIrred_singleton _,
      Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ hxV),
      fun W' h1 h2 h3 h4 => hcon W' h1 h2 h3 h4⟩
  obtain ⟨W', hW'irr, hxW', hW'V, hW'ne, hW'le⟩ := hnot
  obtain ⟨t, ht, Z, hZirr, hZt, hxZ, hfZ⟩ := lift hf V hV x hxV W' hW'irr hW'V (hxW' rfl)
  have hsd1 : specialDim G₁ C {polyMap P C x} = specialDim G C {x} := by
    rw [← Set.image_singleton]
    exact invariants_specialDim hf {x} (Anomalous.isIrred_singleton x)
  have hvd1 : varDim ({polyMap P C x} : Set (Fin G₁.n → C)) = varDim ({x} : Set (Fin G.n → C)) := by
    rw [← Set.image_singleton]
    exact varDim_image hf {x}
  have hsd2 : specialDim G₁ C W' = specialDim G C Z := hfZ ▸ invariants_specialDim hf Z hZirr
  have hvd2 : varDim W' = varDim Z := hfZ ▸ varDim_image hf Z
  by_cases htV : transl t V = V
  · exfalso
    have hZV : Z ⊆ V := htV ▸ hZt
    have hZne : Z ≠ {x} := by
      rintro rfl
      exact hW'ne (by rw [← hfZ, Set.image_singleton])
    have := hx.2.2 Z hZirr (Set.singleton_subset_iff.2 hxZ) hZV hZne
    rw [hsd1, hvd1, hsd2, hvd2] at hW'le
    exact hW'le this
  · have hxI : x ∈ V ∩ transl t V := ⟨hxV, hZt hxZ⟩
    obtain ⟨Y₁, hY₁, hxY₁⟩ := Optimal.exists_component_superset
      (Infra.isZarClosed_inter hV.1 (Infra.isZarClosed_transl t hV.1))
      (Anomalous.isIrred_singleton x) (Set.singleton_subset_iff.2 hxI)
    have hY₁mem : Y₁ ∈ witnessSet G G₁ C P V :=
      witnessSet_closed (mem_witnessSet_self V) ht htV hY₁
    have hxopt : x ∈ optimalPoints G C Y₁ := ⟨hx.1, hxY₁, fun W'' h1 h2 h3 h4 =>
      hx.2.2 W'' h1 h2 (h3.trans (hY₁.2.1.trans Set.inter_subset_left)) h4⟩
    obtain ⟨j, hj⟩ := Infra.varDim_irred_nat hY₁.1
    have hlt := varDim_component_lt hV htV hY₁
    rw [hj, hk] at hlt
    obtain ⟨Y, hY, hxY⟩ := Set.mem_iUnion₂.1
      (ih j (by exact_mod_cast hlt) Y₁ hY₁.1 hj hxopt)
    exact Set.mem_iUnion₂.2 ⟨Y, witnessSet_mono hY₁mem hY, hxY⟩

theorem witness_cover (hf : IsAdmissible G G₁ C P) (V : Set (Fin G.n → C)) (hV : IsIrred V) :
    optimalPoints G C V ⊆ ⋃ Y ∈ witnessSet G G₁ C P V,
        Y ∩ polyMap P C ⁻¹' optimalPoints G₁ C (polyMap P C '' Y) := by
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hV
  exact witness_cover_aux hf k V hV hk

end AdmissibleProof

open AdmissibleProof

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **`lem:invariants`, first part** (frozen `admissible_invariants`). -/
theorem admissible_invariants_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (G₁ : ProdModule Fq Kb)
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (hf : IsAdmissible G G₁ C P)
    (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    varDim (polyMap P C '' W) = varDim W ∧
      (∀ S, IsSpecialClosure G C S W →
        IsSpecialClosure G₁ C (polyMap P C '' S) (polyMap P C '' W)) ∧
      (∀ R : G.RelSys, R.IsClosureOf C W → ∃ R₁ : G₁.RelSys,
        R₁.IsClosureOf C (polyMap P C '' W) ∧ polyMap P C '' R.specialSet C = R₁.specialSet C) ∧
      specialDim G₁ C (polyMap P C '' W) = specialDim G C W :=
  ⟨varDim_image hf W, invariants_closure hf W hW, invariants_J hf W hW,
    invariants_specialDim hf W hW⟩

/-- **`lem:invariants`, second part** (frozen `admissible_lift`). -/
theorem admissible_lift_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G₁ : ProdModule Fq Kb)
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (hf : IsAdmissible G G₁ C P)
    (V : Set (Fin G.n → C)) (hV : IsIrred V) (x : Fin G.n → C) (hx : x ∈ V)
    (Z' : Set (Fin G₁.n → C)) (hZ' : IsIrred Z') (hZ'V : Z' ⊆ polyMap P C '' V)
    (hxZ' : polyMap P C x ∈ Z') :
    ∃ t : Fin G.n → C, polyMap P C t = 0 ∧ ∃ Z : Set (Fin G.n → C), IsIrred Z ∧
      Z ⊆ transl t V ∧ x ∈ Z ∧ polyMap P C '' Z = Z' :=
  lift hf V hV x hx Z' hZ' hZ'V hxZ'

/-- **`thm:witness` (witness descent)** (frozen `witness`). -/
theorem witness_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G₁ : ProdModule Fq Kb)
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (hf : IsAdmissible G G₁ C P)
    (V : Set (Fin G.n → C)) (hV : IsIrred V) :
    (witnessSet G G₁ C P V).Finite ∧ (∀ Y ∈ witnessSet G G₁ C P V, IsIrred Y ∧ Y ⊆ V) ∧
      optimalPoints G C V ⊆ ⋃ Y ∈ witnessSet G G₁ C P V,
        Y ∩ polyMap P C ⁻¹' optimalPoints G₁ C (polyMap P C '' Y) :=
  ⟨witness_finite hf V hV, witness_irred V hV, witness_cover hf V hV⟩

end

end ZilberPinkLowDim
