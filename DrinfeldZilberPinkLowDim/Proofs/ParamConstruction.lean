module

public import DrinfeldZilberPinkLowDim.Proofs.Param
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Periodic
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCKummerRow

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-8: the construction for `lem:param`

Helpers for `ZilberPinkLowDim.ParamProof.param_construction` (`opus-zpl-w1i`).

* `subProd G e`: the sub-product of `G` on the coordinates `e : Fin k → Fin G.n` (injective), with
  the classes that occur, reindexed. It is normalized with maximal orders when `G` is.
* `endoPoly`: the polynomial map `w ↦ (∑_j N_{ij}(w_j))_i` of a matrix of endomorphisms
  `N_{ij} : φ_j → φ'_i` (finite supports); it is `A`-linear (`isALinear_endoPoly`).
* `range_eq_of_subset`: a map with a left inverse up to `Φ_a`, from a product of dimension `dim L`
  into `H_L`, is onto `H_L` (closed irreducible image of the same dimension).
* Pivots (`emb`, `prel`, `xco`): the free coordinates `J` of `L` (`SpecialGeneric.Jset`) index a
  basis `u^k` of `L` in reduced echelon form over the `E_λ`; `x^k_j = β_j^{-1} u^k_j`.
* `range_subset_of_sat`: if the differentials of `N` have columns in `S_L`, then `f_N` maps into
  `H_L` (`e_G(ι(N) X) = f_N(e_{G'}(X))` formally, `formal_criterion`, algebraic independence of
  `e_{G'}(X)`).
* `param_construction_proof`: `G'_H = subProd G J`, `g = f_N` with `ι(N_{jk}) = a(θ) x^k_j`
  (common denominator `a ∈ A`, maximal orders), `ρ_k = Q_k ∘ P_k ∘ pr_{e(k)}`, so
  `ρ ∘ g = Φ_a`, and `g(G'_H) = H_L`. No use of `H_Pink`, `H_Tate`.
* `param_of_normalizedMap`: the frozen `param` from `normalized_map` and `param_from_data`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace ParamConstr

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. Sub-products -/

section SubProd

variable (G : ProdModule Fq Kb) {k : ℕ} (e : Fin k → Fin G.n)

/-- The classes occurring among the coordinates `e`. -/
def clsSet : Finset (Fin G.cd.ℓ) := Finset.univ.image (fun j => G.cd.cls (e j))

theorem cls_mem_clsSet (j : Fin k) : G.cd.cls (e j) ∈ clsSet G e :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Reindexing of the occurring classes. -/
def clsEquiv : clsSet G e ≃ Fin (clsSet G e).card := (clsSet G e).equivFin

/-- The class data of the sub-product. -/
def subCD : ClassData (prodFamily (fun j => G.φ (e j))) (fun j => G.N (e j)) where
  ℓ := (clsSet G e).card
  cls j := clsEquiv G e ⟨G.cd.cls (e j), cls_mem_clsSet G e j⟩
  cls_surj := by
    intro μ
    obtain ⟨⟨lam, hlam⟩, rfl⟩ := (clsEquiv G e).surjective μ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hlam
    exact ⟨j, rfl⟩
  ψ μ := G.cd.ψ ((clsEquiv G e).symm μ).1
  ψ_s μ := G.cd.ψ_s _
  iso j := G.cd.iso (e j)
  iso_morph j := by
    simp only [Equiv.symm_apply_apply]
    exact G.cd.iso_morph (e j)
  iso_ne j := G.cd.iso_ne (e j)
  sep μ μ' hne b hb := by
    refine G.cd.sep _ _ ?_ b hb
    intro h
    exact hne ((clsEquiv G e).symm.injective (Subtype.ext h))

/-- The sub-product of `G` on the coordinates `e`. -/
def subProd : ProdModule Fq Kb where
  n := k
  φ j := G.φ (e j)
  s_eq j := G.s_eq (e j)
  N j := G.N (e j)
  cd := subCD G e

theorem subProd_φ (j : Fin k) : (subProd G e).φ j = G.φ (e j) := rfl

theorem subProd_m (j : Fin k) : (subProd G e).m j = G.m (e j) := rfl

theorem subProd_ψ_cls (j : Fin k) :
    (subProd G e).cd.ψ ((subProd G e).cd.cls j) = G.cd.ψ (G.cd.cls (e j)) := by
  change G.cd.ψ ((clsEquiv G e).symm (clsEquiv G e _)).1 = _
  rw [Equiv.symm_apply_apply]

theorem subProd_isNormalized (hG : IsNormalized G) : IsNormalized (subProd G e) :=
  ⟨fun j => hG.1 (e j), fun j => (subProd_φ G e j).trans ((hG.2 (e j)).trans
    (subProd_ψ_cls G e j).symm)⟩

theorem subProd_hasMaxOrders (hmax : HasMaxOrders G) : HasMaxOrders (subProd G e) :=
  fun _ => hmax _

theorem subProd_factor (hG : IsNormalized G) (j : Fin k) :
    ∃ lam, (subProd G e).φ j = G.cd.ψ lam :=
  ⟨G.cd.cls (e j), hG.2 (e j)⟩

end SubProd


/-! ## 2. Matrices of endomorphisms -/

section EndoMat

variable {C : Type u} [Field C] [Algebra Kb C]

/-- `C` as a `k`-algebra through `k̄`. -/
abbrev algRC : Algebra (RatFunc Fq) C :=
  ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra

/-- An endomorphism of `ψ` commutes with every `ψ_a` on `C`. -/
theorem morph_comm_phiAG (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) {b : ℕ → Kb}
    (hb : IsMorphG ψ ψ b) (a : Polynomial Fq) (z : C) :
    evalAdd (Fintype.card Fq) b (evalAdd (Fintype.card Fq) (phiAG ψ a) z) =
      evalAdd (Fintype.card Fq) (phiAG ψ a) (evalAdd (Fintype.card Fq) b z) := by
  let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
  obtain ⟨N, hN⟩ := hb.2.2.1
  let E : AddMonoid.End C :=
    { toFun := evalAdd (Fintype.card Fq) b
      map_zero' := by
        have h := endo_eval_add (Fq := Fq) (Ω := C) hN 0 0
        rw [add_zero] at h
        exact (left_eq_add.mp h)
      map_add' := endo_eval_add (Fq := Fq) (Ω := C) hN }
  have hE : ∀ z, E z = evalAdd (Fintype.card Fq) b z := fun _ => rfl
  have hc : ∀ a : Polynomial Fq, Commute E (Infra.phiEnd ψ C a) := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
    | monomial n c =>
      have h1 : Infra.phiEnd ψ C (Polynomial.C c) = Infra.scalarEnd (K₀ := Kb) C c :=
        Polynomial.eval₂_C _ _
      have h2 : Infra.phiEnd ψ C Polynomial.X = Infra.phiTEnd ψ C := Polynomial.eval₂_X _ _
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, h1, h2]
      refine Commute.mul_right ?_ (Commute.pow_right ?_ n)
      · refine AddMonoidHom.ext fun z => ?_
        show E (Periodic.iotaK (Kb := Kb) C c * z) = Periodic.iotaK (Kb := Kb) C c * E z
        exact endo_eval_smul (Ω := C) hN c z
      · refine AddMonoidHom.ext fun z => ?_
        exact endo_comm_psiT (Ω := C) ψ hs hb z
  have h := congrArg (fun f : AddMonoid.End C => f z) (hc a).eq
  change E (Infra.phiEnd ψ C a z) = Infra.phiEnd ψ C a (E z) at h
  rwa [Infra.phiEnd_apply, Infra.phiEnd_apply, hE, hE] at h

variable (G₁ G₂ : ProdModule Fq Kb)

/-- The polynomial map `w ↦ (∑_j M_{ij}(w_j))_i`, coefficients truncated at `B`. -/
def endoPoly (M : Fin G₂.n → Fin G₁.n → ℕ → Kb) (B : ℕ) :
    Fin G₂.n → MvPolynomial (Fin G₁.n) Kb := fun i =>
  ∑ j, ∑ l ∈ Finset.range (B + 1), MvPolynomial.C (M i j l) * MvPolynomial.X j ^ (Fintype.card Fq ^ l)

variable {G₁ G₂}

theorem polyMap_endoPoly {M : Fin G₂.n → Fin G₁.n → ℕ → Kb} {B : ℕ}
    (hB : ∀ i j l, B < l → M i j l = 0) (w : Fin G₁.n → C) (i : Fin G₂.n) :
    polyMap (endoPoly G₁ G₂ M B) C w i = ∑ j, evalAdd (Fintype.card Fq) (M i j) (w j) := by
  let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
  simp only [polyMap, endoPoly, map_sum, map_mul, MvPolynomial.aeval_C, map_pow,
    MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [endo_eval_sum (Ω := C) (hB i j)]

/-- A matrix of endomorphisms (entries zero or endomorphisms between equal factors) gives an
`A`-linear map. -/
theorem isALinear_endoPoly {M : Fin G₂.n → Fin G₁.n → ℕ → Kb} {B : ℕ}
    (hB : ∀ i j l, B < l → M i j l = 0)
    (hM : ∀ i j, M i j = 0 ∨ (G₁.φ j = G₂.φ i ∧ IsMorphG (G₁.φ j) (G₁.φ j) (M i j))) :
    IsALinear G₁ G₂ C (endoPoly G₁ G₂ M B) := by
  let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
  refine ⟨fun x y => funext fun i => ?_, fun a x => funext fun i => ?_⟩
  · simp only [polyMap_endoPoly hB, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => endo_eval_add (Ω := C) (hB i j) _ _
  · rw [polyMap_endoPoly hB]
    change _ = evalAdd _ (phiAG (G₂.φ i) a) (polyMap (endoPoly G₁ G₂ M B) C x i)
    rw [polyMap_endoPoly hB]
    have hsum : ∀ (s : Finset (Fin G₁.n)) (g : Fin G₁.n → C),
        evalAdd (Fintype.card Fq) (phiAG (G₂.φ i) a) (∑ j ∈ s, g j) =
          ∑ j ∈ s, evalAdd (Fintype.card Fq) (phiAG (G₂.φ i) a) (g j) := by
      intro s g
      simp only [← Infra.phiEnd_apply, map_sum]
    rw [hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hM i j with h0 | ⟨heq, hm⟩
    · simp [h0, evalAdd]
    · change evalAdd _ (M i j) (evalAdd _ (phiAG (G₁.φ j) a) (x j)) = _
      rw [morph_comm_phiAG (G₁.φ j) (G₁.s_eq j) hm a (x j), heq]

end EndoMat


/-! ## 3. Images of maps with a left inverse up to `Φ_a` -/

section Image

variable {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem vanishingIdeal_univ {σ : Type*} : vanishingIdeal C (Set.univ : Set (σ → C)) = ⊥ := by
  ext f
  simp only [mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simpa using h x
  · rintro rfl x
    simp

theorem varDim_univ {m : ℕ} : varDim (Set.univ : Set (Fin m → C)) = (m : WithBot ℕ∞) := by
  unfold varDim
  rw [vanishingIdeal_univ, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

variable (G : ProdModule Fq Kb)

/-- A map `g : G'_H → G` with a left inverse up to `Φ_a`, `dim G'_H = dim L` and image inside
`H_L`, has image `H_L`. -/
theorem range_eq_of_subset {GH : ProdModule Fq Kb} {g : Fin G.n → MvPolynomial (Fin GH.n) Kb}
    {ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb} {a : Polynomial Fq} (ha : a ≠ 0)
    (hinv : ∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) (R : G.RelSys) (hn : GH.n = R.dim)
    (hsub : Set.range (polyMap g C) ⊆ R.specialSet C) :
    Set.range (polyMap g C) = R.specialSet C := by
  have hrange : Set.range (polyMap g C) = polyMap g C '' Set.univ := Set.image_univ.symm
  have hcl : IsZarClosed (Set.range (polyMap g C)) := by
    rw [hrange]
    exact ParamProof.isZarClosed_image_of_leftInv G ha hinv ⟨⊥, (zeroLocus_bot).symm⟩
  have hirr : IsIrred (Set.range (polyMap g C)) := by
    refine ⟨hcl, ?_⟩
    rw [hrange, AdmissibleProof.polyMap_eq GH g, WeakZilberPink.vanishingIdeal_image_polyMap,
      vanishingIdeal_univ]
    exact Ideal.comap_isPrime _ _
  have hY := WeakZilberPink.special_isConnAlgSubgroup_proof G (C := C) R
  have hYirr : IsIrred (R.specialSet C) := ⟨hY.1.1.closed, hY.1.2⟩
  refine Periodic.eq_of_subset_of_varDim_le hirr hYirr hsub ?_
  rw [hY.2, hrange, ParamProof.varDim_image_of_leftInv G ha hinv, varDim_univ, hn]

end Image


/-! ## 4. Endomorphism differentials in a normalized product -/

section Diffs

variable (G : ProdModule Fq Kb)

/-- In a normalized product, `β_j = dQ_j` is the differential of an endomorphism of `ψ_{λ(j)}`
(namely `Q_j ∘ P_j`). -/
theorem beta_mem_endDiffs (hG : IsNormalized G) (j : Fin G.n) :
    G.β j ∈ endDiffs (G.cd.ψ (G.cd.cls j)) := by
  have hm : (G.N j).m = 1 := hG.1 j
  have hcoeff : (G.N j).φnat.phiCoeffsG = (G.N j).φ'.phiCoeffsG := by
    funext l
    rw [(G.N j).φnat_coeff, hm, pow_one, ← (G.N j).D_pow, hm]
    change _ = addCompG (Fintype.card Fq) (G.N j).D addIdG l
    rw [addCompG_addIdG_right]
  have hiso : IsMorphG (G.N j).φ' (G.cd.ψ (G.cd.cls j)) (G.cd.iso j) := by
    have h := G.cd.iso_morph j
    refine ⟨(G.N j).P_morph.2.1, h.2.1, ?_⟩
    rw [← hcoeff]
    exact h.2.2
  have hP := (G.N j).P_morph
  have hcomp := isMorphG_comp_any hP hiso
  have hφ : G.φ j = G.cd.ψ (G.cd.cls j) := hG.2 j
  refine ⟨addCompG (Fintype.card Fq) (G.cd.iso j) (G.N j).P, ?_, ?_⟩
  · have h' : IsMorphG (G.φ j) (G.cd.ψ (G.cd.cls j))
        (addCompG (Fintype.card Fq) (G.cd.iso j) (G.N j).P) := hcomp
    have hi := h'.2.2
    rw [congrArg DrinfeldData.phiCoeffsG hφ] at hi
    exact ⟨G.cd.ψ_s _, G.cd.ψ_s _, hi⟩
  · rw [addCompG_zero_apply, (G.N j).P_zero, mul_one]
    rfl

theorem endDiffs_subset_endField (ψ : DrinfeldData Fq Kb) {d : Kb} (hd : d ∈ endDiffs ψ) :
    d ∈ endField ψ :=
  IntermediateField.subset_adjoin _ _ hd

theorem polyToK_mem_endDiffs (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (a : Polynomial Fq) :
    polyToK (Fq := Fq) (Kb := Kb) a ∈ endDiffs ψ :=
  ⟨phiAG ψ a, SubmoduleLinear.isMorphG_phiAG ψ hs a, by
    exact Invariant.phiAG_zero ψ a⟩

/-- Common denominators in `A`: with maximal orders, finitely many elements of the `E_λ` become
endomorphism differentials after multiplication by one `a(θ)`, `a ∈ A ∖ {0}`. -/
theorem exists_A_denom (hmax : HasMaxOrders G) {ι : Type*} [Fintype ι] (lam : ι → Fin G.cd.ℓ)
    (z : ι → Kb) (hz : ∀ t, z t ∈ G.E (lam t)) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ t, polyToK (Fq := Fq) (Kb := Kb) a * z t ∈
      endDiffs (G.cd.ψ (lam t)) := by
  classical
  let _ : Algebra (Polynomial Fq) Kb := (polyToK (Fq := Fq) (Kb := Kb)).toAlgebra
  have : IsScalarTower (Polynomial Fq) (RatFunc Fq) Kb :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hone : ∀ t, ∃ y : Polynomial Fq, y ≠ 0 ∧ polyToK (Fq := Fq) (Kb := Kb) y * z t ∈
      endDiffs (G.cd.ψ (lam t)) := by
    intro t
    have halg : IsAlgebraic (Polynomial Fq) (z t) :=
      (IsFractionRing.isAlgebraic_iff (Polynomial Fq) (RatFunc Fq) Kb).2
        (Algebra.IsAlgebraic.isAlgebraic (z t))
    obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
    refine ⟨y, hy0, hmax (lam t) _ ?_ ?_⟩
    · refine (G.E (lam t)).mul_mem ?_ (hz t)
      exact (G.E (lam t)).algebraMap_mem _
    · rw [Algebra.smul_def] at hy
      exact hy
  choose y hy0 hy using hone
  refine ⟨∏ t, y t, Finset.prod_ne_zero_iff.2 fun t _ => hy0 t, fun t => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t), map_mul, mul_comm (polyToK (y t)),
    mul_assoc]
  exact endDiffs_mul (polyToK_mem_endDiffs _ (G.cd.ψ_s _) _) (hy t)

end Diffs


/-! ## 5. A basis of `L` in reduced echelon form -/

section Pivots

open SpecialGeneric

variable {G : ProdModule Fq Kb} (R : G.RelSys)

theorem mem_Jset_iff {lam : Fin G.cd.ℓ} (i : G.Idx lam) : i.1 ∈ Jset R ↔ i ∉ piv R lam := by
  obtain ⟨i, hi⟩ := i
  subst hi
  simp [Jset]

set_option synthInstance.maxHeartbeats 200000 in
/-- A relation of `R_λ` vanishing on the pivots is zero. -/
theorem rel_eq_zero_of_piv {lam : Fin G.cd.ℓ} {c : G.Idx lam → G.E lam} (hc : c ∈ R.R lam)
    (h0 : ∀ i ∈ piv R lam, c i = 0) : c = 0 := by
  classical
  let P := piv R lam
  let res : R.R lam →ₗ[G.E lam] (P → G.E lam) :=
    (LinearMap.pi fun i : P => LinearMap.proj (R := G.E lam) (φ := fun _ => G.E lam) i.1) ∘ₗ
      (R.R lam).subtype
  have hres : ∀ x : R.R lam, ∀ i : P, res x i = (x : G.Idx lam → G.E lam) i := fun _ _ => rfl
  have hsurj : Function.Surjective res := by
    intro v
    choose cc hcc hcc1 hcc0 using fun i : P => piv_rel R lam i.1 i.2
    refine ⟨⟨∑ i, v i • cc i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hcc i)⟩, ?_⟩
    funext i'
    rw [hres]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i']
    · rw [hcc1, mul_one]
    · intro i _ hne
      rw [hcc0 i i'.1 i'.2 (fun h => hne (Subtype.ext h).symm), mul_zero]
    · simp
  have hinj : Function.Injective res := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_piv]
  have : res ⟨c, hc⟩ = 0 := by
    funext i
    rw [hres]
    exact h0 i.1 i.2
  have h := hinj (this.trans (map_zero res).symm)
  exact congrArg Subtype.val h

/-- The free coordinates, enumerated. -/
def emb : Fin R.dim → Fin G.n := fun k => (Jset R).orderEmbOfFin (card_Jset R) k

theorem emb_mem (k : Fin R.dim) : emb R k ∈ Jset R := Finset.orderEmbOfFin_mem _ _ k

theorem emb_injective : Function.Injective (emb R) :=
  ((Jset R).orderEmbOfFin (card_Jset R)).injective

theorem exists_emb {j : Fin G.n} (hj : j ∈ Jset R) : ∃ k, emb R k = j := by
  have h : j ∈ Set.range ((Jset R).orderEmbOfFin (card_Jset R)) := by
    rw [Finset.range_orderEmbOfFin]; exact hj
  exact h

open Classical in
/-- The pivot relation `c^i` of a pivot `i` (`c^i_i = 1`, zero on the other pivots). -/
def prel (lam : Fin G.cd.ℓ) (i : G.Idx lam) : G.Idx lam → G.E lam :=
  if h : i ∈ piv R lam then (piv_rel R lam i h).choose else 0

theorem prel_spec {lam : Fin G.cd.ℓ} {i : G.Idx lam} (h : i ∈ piv R lam) :
    prel R lam i ∈ R.R lam ∧ prel R lam i i = 1 ∧
      ∀ i' ∈ piv R lam, i' ≠ i → prel R lam i i' = 0 := by
  rw [prel, dif_pos h]
  exact (piv_rel R lam i h).choose_spec

open Classical in
/-- The coordinates `x^k_j = β_j^{-1} u^k_j` of the `k`-th basis vector of `S_L`, where `u^k ∈ L`
has `u^k_{e(k)} = 1`, `u^k = 0` on the other free coordinates and `u^k_i = -c^i_{e(k)}` on the
pivots `i` of the class of `e(k)`. -/
def xco (k : Fin R.dim) (j : Fin G.n) : Kb :=
  if j = emb R k then (G.β j)⁻¹
  else if j ∈ Jset R then 0
  else if h : G.cd.cls (emb R k) = G.cd.cls j then
    -(G.β j)⁻¹ * (prel R (G.cd.cls j) ⟨j, rfl⟩ ⟨emb R k, h⟩ : Kb)
  else 0

theorem xco_idx (k : Fin R.dim) {lam : Fin G.cd.ℓ} (i : G.Idx lam)
    (h : G.cd.cls (emb R k) = lam) :
    xco R k i.1 = if i.1 = emb R k then (G.β i.1)⁻¹ else if i.1 ∈ Jset R then 0 else
      -(G.β i.1)⁻¹ * (prel R lam i ⟨emb R k, h⟩ : Kb) := by
  obtain ⟨i, hi⟩ := i
  subst hi
  simp only [xco, dif_pos h]

theorem xco_eq_zero_of_cls_ne (k : Fin R.dim) {j : Fin G.n}
    (h : G.cd.cls (emb R k) ≠ G.cd.cls j) : xco R k j = 0 := by
  have hj : j ≠ emb R k := by rintro rfl; exact h rfl
  simp [xco, hj, h]

theorem xco_emb (k k' : Fin R.dim) :
    xco R k' (emb R k) = if k' = k then (G.β (emb R k))⁻¹ else 0 := by
  by_cases hk : k' = k
  · subst hk; simp [xco]
  · have : emb R k ≠ emb R k' := fun h => hk (emb_injective R h).symm
    simp [xco, this, hk, emb_mem R k]

theorem xco_emb_self (k : Fin R.dim) : xco R k (emb R k) = (G.β (emb R k))⁻¹ := by
  simp [xco]

theorem xco_mem (hG : IsNormalized G) (k : Fin R.dim) (j : Fin G.n) :
    xco R k j ∈ G.E (G.cd.cls j) := by
  have hβ : G.β j ∈ G.E (G.cd.cls j) :=
    endDiffs_subset_endField _ (beta_mem_endDiffs G hG j)
  unfold xco
  split_ifs with h1 h2 h3
  · exact inv_mem hβ
  · exact zero_mem _
  · exact mul_mem (neg_mem (inv_mem hβ)) (SetLike.coe_mem _)
  · exact zero_mem _

/-- `u^k ∈ L`: every relation of `R` annihilates `(β_j x^k_j)_j`. -/
theorem xco_sat (k : Fin R.dim) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (hc : c ∈ R.R lam) :
    ∑ i : G.Idx lam, (c i : Kb) * (G.β i.1 * xco R k i.1) = 0 := by
  classical
  by_cases hlam : G.cd.cls (emb R k) = lam
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [xco_eq_zero_of_cls_ne R k (fun h => hlam (h.trans i.2)), mul_zero, mul_zero]
  let ek : G.Idx lam := ⟨emb R k, hlam⟩
  have hek1 : ek.1 = emb R k := rfl
  have hβ : ∀ i : Fin G.n, G.β i ≠ 0 := fun i => G.β_ne_zero i
  -- the relation `c' = c - ∑_{p pivot} c_p c^p` vanishes
  let c' : G.Idx lam → G.E lam := c - ∑ p ∈ piv R lam, c p • prel R lam p
  have hc' : c' ∈ R.R lam :=
    Submodule.sub_mem _ hc (Submodule.sum_mem _ fun p hp =>
      Submodule.smul_mem _ _ (prel_spec R hp).1)
  have hc'0 : c' = 0 := by
    refine rel_eq_zero_of_piv R hc' fun i hi => ?_
    simp only [c', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [(prel_spec R hi).2.1, mul_one, sub_self]
    · intro p hp hne
      rw [(prel_spec R hp).2.2 i hi (Ne.symm hne), mul_zero]
    · intro h; exact absurd hi h
  have hek : c ek = ∑ p ∈ piv R lam, c p * prel R lam p ek := by
    have h := congrFun hc'0 ek
    simp only [c', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      sub_eq_zero] at h
    exact h
  have hek_np : ek ∉ piv R lam := by
    intro h
    exact (mem_Jset_iff R ek).1 (hek1 ▸ emb_mem R k) h
  -- evaluate the sum
  have hterm : ∀ i : G.Idx lam, (c i : Kb) * (G.β i.1 * xco R k i.1) =
      (if i = ek then (c ek : Kb) else 0) -
        (if i ∈ piv R lam then (c i : Kb) * (prel R lam i ek : Kb) else 0) := by
    intro i
    rw [xco_idx R k i hlam]
    by_cases hi : i = ek
    · subst hi
      simp [hek_np, hek1, mul_inv_cancel₀ (hβ _)]
    · have hi' : i.1 ≠ emb R k := fun h => hi (Subtype.ext (h.trans hek1.symm))
      by_cases hp : i ∈ piv R lam
      · have hJ : i.1 ∉ Jset R := fun h => (mem_Jset_iff R i).1 h hp
        simp only [hi', hJ, if_false, hi, hp, if_true]
        rw [← mul_assoc (G.β i.1), mul_neg, mul_inv_cancel₀ (hβ _)]
        ring
      · have hJ : i.1 ∈ Jset R := by
          by_contra hJ
          exact hp (mem_piv_of_not_mem_Jset R i hJ)
        simp [hi', hJ, hi, hp]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, hek]
  rw [sub_eq_zero]
  push_cast
  rfl

end Pivots


/-! ## 6. The image of `f_N` lies in `H_L` (formal criterion) -/

section Formal

variable {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem isMorphG_zero_any (φ ψ : DrinfeldData Fq Kb) (hφ : φ.s = 1) (hψ : ψ.s = 1) :
    IsMorphG φ ψ (0 : ℕ → Kb) := by
  refine ⟨hφ, hψ, ⟨0, fun _ _ => rfl⟩, ?_⟩
  funext n
  simp [addCompG, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

set_option maxHeartbeats 400000 in
/-- **Formal criterion.** If the differentials `ι(N)` of a matrix of morphisms
`N_{jk} : φ'_k → φ_j` have columns `x^k` with `ν(x^k) ∈ L`, then `f_N` maps into `H_L`:
`e_G(ι(N) X) = f_N(e_{G'}(X))` formally (`apE_addSubst_morph`), and `formal_criterion` applies
to `x = ι(N) X` over `C⟦X⟧`; a polynomial vanishing at the generic point `e_{G'}(X)` is zero. -/
theorem range_subset_of_sat (G : ProdModule Fq Kb) (hG : IsNormalized G) (R : G.RelSys)
    {GH : ProdModule Fq Kb} (M : Fin G.n → Fin GH.n → ℕ → Kb) (B : ℕ)
    (hB : ∀ j k l, B < l → M j k l = 0) (hM : ∀ j k, IsMorphG (GH.φ k) (G.φ j) (M j k))
    (hsat : ∀ (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam), c ∈ R.R lam → ∀ k,
      ∑ i : G.Idx lam, (c i : Kb) * (G.β i.1 * M i.1 k 0) = 0) :
    Set.range (polyMap (endoPoly GH G M B) C) ⊆ R.specialSet C := by
  classical
  let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have : CharP C (ringChar Fq) := Infra.charP_of_algebra (Fq := Fq) Kb C
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  rintro _ ⟨w, rfl⟩
  set g := endoPoly GH G M B
  let X : Fin GH.n → MvPowerSeries (Fin GH.n) C := fun k => MvPowerSeries.X k
  let z : Fin GH.n → MvPowerSeries (Fin GH.n) C := fun k => GH.expSubst C k (X k)
  let x : Fin G.n → MvPowerSeries (Fin GH.n) C := fun j =>
    ∑ k, MvPowerSeries.C (algebraMap Kb C (M j k 0)) * X k
  have hX0 : ∀ k, MvPowerSeries.constantCoeff (X k) = 0 := fun k => by simp [X]
  have hx0 : ∀ j, MvPowerSeries.constantCoeff (x j) = 0 := fun j => by simp [x, X, map_sum]
  -- (a) `f_N(e_{G'}(X)) = e_G(ι(N) X)`
  have hgz : ∀ j, MvPolynomial.aeval z (AdmissibleProof.mapC GH (C := C) g j) =
      G.expSubst C j (x j) := by
    intro j
    have h1 : MvPolynomial.aeval z (AdmissibleProof.mapC GH (C := C) g j) =
        ∑ k, FormalCriterion.apE C (MvPowerSeries (Fin GH.n) C) (Fintype.card Fq) (M j k) B
          (z k) := by
      simp [AdmissibleProof.mapC, g, endoPoly, FormalCriterion.apE, map_sum,
        MvPowerSeries.algebraMap_apply]
    rw [h1, FormalCriterion.expSubst_eq, DenisAxSchanuel.addSubst_sum_arg]
    refine Finset.sum_congr rfl fun k _ => ?_
    change FormalCriterion.apE C _ _ (M j k) B (GH.expSubst C k (X k)) = _
    rw [FormalCriterion.expSubst_eq]
    exact FormalCriterion.apE_addSubst_morph (hM j k) (hB j k) (hX0 k)
  -- (b) `ν(ι(N) X) ∈ L`
  have hsatx : R.Sat x := by
    rw [RelSys.Sat, FormalCriterion.mem_subspace_iff]
    intro lam c hc
    rw [FormalCriterion.form_apply]
    have hterm : ∀ i : G.Idx lam, algebraMap Kb (MvPowerSeries (Fin GH.n) C) (c i : Kb) *
        G.nu x i.1 = ∑ k, MvPowerSeries.C (algebraMap Kb C ((c i : Kb) * (G.β i.1 * M i.1 k 0))) *
          X k := by
      intro i
      simp only [ProdModule.nu, hG.1 i.1, pow_one, x, Finset.mul_sum, MvPowerSeries.algebraMap_apply,
        map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← map_sum, hsat lam c hc k, map_zero, map_zero, zero_mul]
  -- (c) `f(e_G(ι(N) X)) = 0` for `f ∈ I(H_L)`
  have hbot : (⊥ : Ideal (MvPowerSeries (Fin GH.n) C)).IsPrime := Ideal.isPrime_bot
  have hcrit := (formal_criterion_proof G R (⊥ : Ideal (MvPowerSeries (Fin GH.n) C)) x hx0).2
    (SpecialGeneric.sat_map R (Ideal.Quotient.mk _)
      (fun k => Ideal.Quotient.mk_algebraMap _ _ k) hsatx)
  -- (d) the generic point `e_{G'}(X)` is algebraically independent
  have hinj : Function.Injective (MvPolynomial.aeval (R := C) z) := by
    have h := aeval_addSubst_lin_injective (K := C) (ringChar Fq) (J := Fin GH.n) (d := GH.n)
      (fun k j => if k = j then 1 else 0) (fun j k => if j = k then 1 else 0) (by
        intro k k'
        simp [Finset.sum_ite_eq, eq_comm])
      (Fintype.card Fq) hQ (fun k => FormalCriterion.eC (C := C) (GH.φ k))
      (fun k => by simp [FormalCriterion.eC, DenisAxSchanuel.expCoeff_zero]) (fun _ => 0)
    convert h using 3 with k
    funext k
    simp only [z, X, FormalCriterion.expSubst_eq, pow_zero, pow_one]
    congr 1
    simp [apply_ite MvPowerSeries.C, ite_mul, Finset.sum_ite_eq]
  rw [RelSys.specialSet, MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  have hF : MvPolynomial.aeval (AdmissibleProof.mapC GH (C := C) g) f = 0 := by
    apply hinj
    rw [map_zero, MvPolynomial.comp_aeval_apply]
    have h := hcrit f hf
    rw [FormalCriterion.eval₂_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot] at h
    rw [show (fun i => (MvPolynomial.aeval z) (AdmissibleProof.mapC GH (C := C) g i)) =
      fun i => G.expSubst C i (x i) from funext hgz]
    exact h
  have := congrArg (MvPolynomial.eval w) hF
  rw [WeakZilberPink.eval_aeval_polyMap, map_zero, ← AdmissibleProof.polyMap_eq] at this
  exact this

end Formal

/-! ## 7. The construction -/

section Construction

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem exists_bound {ι : Type*} [Fintype ι] (f : ι → ℕ → Kb) (hf : ∀ t, ∃ N, ∀ l, N < l → f t l = 0) :
    ∃ B, ∀ t l, B < l → f t l = 0 := by
  classical
  choose N hN using hf
  exact ⟨Finset.univ.sup N, fun t l hl =>
    hN t l (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ t)) hl)⟩

/-- **`param_construction`** (the parametrization `g = f_N : G'_H → H_L` with `ρ ∘ g = Φ_a`). -/
theorem param_construction_proof (hG : IsNormalized G) (hmax : HasMaxOrders G) (R : G.RelSys) :
    ∃ (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb)
      (ρ : Fin GH.n → MvPolynomial (Fin G.n) Kb) (a : Polynomial Fq),
      IsNormalized GH ∧ HasMaxOrders GH ∧ GH.n = R.dim ∧ (∀ j, ∃ lam, GH.φ j = G.cd.ψ lam) ∧
      IsALinear GH G C g ∧ IsALinear G GH C ρ ∧ a ≠ 0 ∧
      (∀ w, polyMap ρ C (polyMap g C w) = GH.Phi C a w) ∧
      Set.range (polyMap g C) = R.specialSet C := by
  classical
  set e := emb R
  set GH := subProd G e
  have hφψ : ∀ j, G.φ j = G.cd.ψ (G.cd.cls j) := hG.2
  have hGHφ : ∀ k, GH.φ k = G.cd.ψ (G.cd.cls (e k)) := fun k => hφψ (e k)
  -- the common denominator `a`
  obtain ⟨a, ha0, hden⟩ := exists_A_denom G hmax (ι := Fin R.dim × Fin G.n)
    (fun p => G.cd.cls p.2) (fun p => xco R p.1 p.2) (fun p => xco_mem R hG p.1 p.2)
  choose n hn hn0 using fun (k : Fin R.dim) (j : Fin G.n) => hden (k, j)
  choose Bk hBk hBk0 using fun k : Fin R.dim => beta_mem_endDiffs G hG (e k)
  set aK := polyToK (Fq := Fq) (Kb := Kb) a
  -- zero entries
  have hn_zero : ∀ k j, G.cd.cls (e k) ≠ G.cd.cls j → n k j = 0 := by
    intro k j h
    funext l
    refine morph_eq_zero_of_diff _ (hn k j) ?_ l
    rw [hn0, xco_eq_zero_of_cls_ne R k h, mul_zero]
  have hn_emb : ∀ k k', k' ≠ k → n k' (e k) = 0 := by
    intro k k' hk
    funext l
    refine morph_eq_zero_of_diff _ (hn k' (e k)) ?_ l
    rw [hn0]
    change aK * xco R k' (emb R k) = 0
    rw [xco_emb, if_neg hk, mul_zero]
  -- the maps
  obtain ⟨B₁, hB₁⟩ := exists_bound (ι := Fin G.n × Fin R.dim) (fun p => n p.2 p.1)
    (fun p => (hn p.2 p.1).2.2.1)
  obtain ⟨B₂, hB₂⟩ := exists_bound (ι := Fin R.dim × Fin G.n)
    (fun p => if p.2 = e p.1 then Bk p.1 else 0) (fun p => by
      by_cases h : p.2 = e p.1
      · simp only [h, if_true]; exact (hBk p.1).2.2.1
      · exact ⟨0, fun l _ => by simp [h]⟩)
  let M : Fin G.n → Fin GH.n → ℕ → Kb := fun j k => n k j
  let M' : Fin GH.n → Fin G.n → ℕ → Kb := fun k j => if j = e k then Bk k else 0
  have hMB : ∀ j k l, B₁ < l → M j k l = 0 := fun j k l hl => hB₁ (j, k) l hl
  have hM'B : ∀ k j l, B₂ < l → M' k j l = 0 := fun k j l hl => hB₂ (k, j) l hl
  have hMmorph : ∀ j k, IsMorphG (GH.φ k) (G.φ j) (M j k) := by
    intro j k
    by_cases h : G.cd.cls (e k) = G.cd.cls j
    · change IsMorphG (GH.φ k) (G.φ j) (n k j)
      rw [hGHφ k, hφψ j, h]
      exact hn k j
    · change IsMorphG (GH.φ k) (G.φ j) (n k j)
      rw [hn_zero k j h]
      exact isMorphG_zero_any _ _ (GH.s_eq k) (G.s_eq j)
  have hinv : ∀ w, polyMap (endoPoly G GH M' B₂) C (polyMap (endoPoly GH G M B₁) C w) =
      GH.Phi C a w := by
    intro w
    funext k
    rw [polyMap_endoPoly hM'B]
    rw [Finset.sum_eq_single (e k)]
    · change evalAdd _ (if e k = e k then Bk k else 0) _ = evalAdd _ (phiAG (GH.φ k) a) (w k)
      rw [if_pos rfl, polyMap_endoPoly hMB, Finset.sum_eq_single k]
      · let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
        obtain ⟨N₁, hN₁⟩ := (hBk k).2.2.1
        obtain ⟨N₂, hN₂⟩ := (hn k (e k)).2.2.1
        change evalAdd _ (Bk k) (evalAdd _ (n k (e k)) (w k)) = _
        rw [← evalAdd_addCompG_K (Ω := C) hN₁ hN₂]
        congr 1
        rw [hGHφ k]
        refine morph_eq_of_diff _ (isMorphG_comp_any (hn k (e k)) (hBk k))
          (SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s _) a) ?_
        rw [addCompG_zero_apply, show Bk k 0 = G.β (e k) from hBk0 k,
          show n k (e k) 0 = aK * xco R k (emb R k) from hn0 k (e k)]
        refine Eq.trans ?_ (Invariant.phiAG_zero _ a).symm
        change G.β (e k) * (aK * xco R k (emb R k)) = aK
        erw [xco_emb_self R k]
        rw [mul_comm aK, ← mul_assoc, mul_inv_cancel₀ (G.β_ne_zero _), one_mul]
      · intro k' _ hk'
        change evalAdd _ (n k' (e k)) _ = 0
        rw [hn_emb k k' hk']
        simp [evalAdd]
      · simp
    · intro j _ hj
      change evalAdd _ (if j = e k then Bk k else 0) _ = 0
      rw [if_neg hj]
      simp [evalAdd]
    · simp
  refine ⟨GH, endoPoly GH G M B₁, endoPoly G GH M' B₂, a, subProd_isNormalized G e hG,
    subProd_hasMaxOrders G e hmax, rfl, subProd_factor G e hG, ?_, ?_, ha0, hinv, ?_⟩
  · refine isALinear_endoPoly hMB fun j k => ?_
    by_cases h : G.cd.cls (e k) = G.cd.cls j
    · refine Or.inr ⟨(hGHφ k).trans (by rw [h, hφψ j]), ?_⟩
      change IsMorphG (GH.φ k) (GH.φ k) (n k j)
      rw [hGHφ k, h]
      exact hn k j
    · exact Or.inl (hn_zero k j h)
  · refine isALinear_endoPoly hM'B fun k j => ?_
    by_cases h : j = e k
    · subst h
      refine Or.inr ⟨rfl, ?_⟩
      change IsMorphG (G.φ (e k)) (G.φ (e k)) (if e k = e k then Bk k else 0)
      rw [if_pos rfl, hφψ (e k)]
      exact hBk k
    · exact Or.inl (by simp [M', h])
  · exact range_eq_of_subset G ha0 hinv R rfl (range_subset_of_sat G hG R M B₁ hMB hMmorph
      fun lam c hc k => by
        have h := xco_sat R k lam c hc
        rw [← mul_zero aK, ← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (c i : Kb) * (G.β i.1 * n k i.1 0) = _
        rw [show n k i.1 0 = aK * xco R k i.1 from hn0 k i.1]
        ring)

end Construction

end ParamConstr

open ParamProof

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **`lem:param` (parametrization)**, the frozen `param`, from the frozen `normalized_map`
(hypothesis `hmap`, task ZL-3). `param_proof` below instantiates it with `normalized_map_proof`. -/
theorem param_of_normalizedMap (hmap : NormalizedMapHyp.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (t : Fin G.n → C) (ht : IsTorsion G C t) (R : G.RelSys) :
    ∃ (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb),
      IsNormalized GH ∧ HasMaxOrders GH ∧ GH.n = R.dim ∧ (∀ j, ∃ lam, GH.φ j = G.cd.ψ lam) ∧
      IsALinear GH G C g ∧ {w : Fin GH.n → C | polyMap g C w = 0}.Finite ∧
      Set.range (polyMap g C) = R.specialSet C ∧
      (∀ S, IsSpecialVar GH C S → IsSpecialVar G C (polyMap g C '' S)) ∧
      (∀ (S : Set (Fin G.n → C)) (Z : Set (Fin GH.n → C)), IsSpecialVar G C S →
        S ⊆ R.specialSet C → IsComponentOf Z (polyMap g C ⁻¹' S) → IsSpecialVar GH C Z) ∧
      (∀ W : Set (Fin GH.n → C), IsIrred W → varDim (polyMap g C '' W) = varDim W ∧
        specialDim G C (polyMap g C '' W) = specialDim GH C W ∧
        G.closureDim C (polyMap g C '' W) = GH.closureDim C W) ∧
      ∀ Y : Set (Fin G.n → C), IsIrred Y →
        IsSpecialClosure G C (transl t (R.specialSet C)) Y →
        ∃ Y' : Set (Fin GH.n → C), IsComponentOf Y' (polyMap g C ⁻¹' transl (-t) Y) ∧
          polyMap g C '' Y' = transl (-t) Y ∧ IsSpecialClosure GH C Set.univ Y' ∧
          optimalSet G C Y ⊆ (fun W' => transl t (polyMap g C '' W')) '' optimalSet GH C Y' ∧
          optimalPoints G C Y ⊆ (fun w => t + polyMap g C w) '' optimalPoints GH C Y' := by
  obtain ⟨GH, g, ρ, a, hGH, hGHmax, hn, hfac, hlin, hρ, ha, hinv, hrange⟩ :=
    ParamConstr.param_construction_proof G (C := C) hG hmax R
  obtain ⟨h1, h2, h3, h4⟩ :=
    param_from_data G hmap hP hT hG t ht R GH g ρ a hGH hlin hρ ha hinv hrange
  exact ⟨GH, g, hGH, hGHmax, hn, hfac, hlin, finite_ker_of_leftInv G ha hlin hρ hinv, hrange,
    h1, h2, h3, h4⟩

/-- **`lem:param` (parametrization)**, the frozen `param`: `param_of_normalizedMap` with the
proved `normalized_map_proof` (task ZL-3). -/
theorem param_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (t : Fin G.n → C) (ht : IsTorsion G C t) (R : G.RelSys) :
    ∃ (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb),
      IsNormalized GH ∧ HasMaxOrders GH ∧ GH.n = R.dim ∧ (∀ j, ∃ lam, GH.φ j = G.cd.ψ lam) ∧
      IsALinear GH G C g ∧ {w : Fin GH.n → C | polyMap g C w = 0}.Finite ∧
      Set.range (polyMap g C) = R.specialSet C ∧
      (∀ S, IsSpecialVar GH C S → IsSpecialVar G C (polyMap g C '' S)) ∧
      (∀ (S : Set (Fin G.n → C)) (Z : Set (Fin GH.n → C)), IsSpecialVar G C S →
        S ⊆ R.specialSet C → IsComponentOf Z (polyMap g C ⁻¹' S) → IsSpecialVar GH C Z) ∧
      (∀ W : Set (Fin GH.n → C), IsIrred W → varDim (polyMap g C '' W) = varDim W ∧
        specialDim G C (polyMap g C '' W) = specialDim GH C W ∧
        G.closureDim C (polyMap g C '' W) = GH.closureDim C W) ∧
      ∀ Y : Set (Fin G.n → C), IsIrred Y →
        IsSpecialClosure G C (transl t (R.specialSet C)) Y →
        ∃ Y' : Set (Fin GH.n → C), IsComponentOf Y' (polyMap g C ⁻¹' transl (-t) Y) ∧
          polyMap g C '' Y' = transl (-t) Y ∧ IsSpecialClosure GH C Set.univ Y' ∧
          optimalSet G C Y ⊆ (fun W' => transl t (polyMap g C '' W')) '' optimalSet GH C Y' ∧
          optimalPoints G C Y ⊆ (fun w => t + polyMap g C w) '' optimalPoints GH C Y' :=
  param_of_normalizedMap G (fun _ _ _ _ hP' hT' G₁ G₂ h₁ h₂ P hlin hsurj =>
    normalized_map_proof hP' hT' G₁ G₂ h₁ h₂ P hlin hsurj) hP hT hG hmax t ht R

end

end ZilberPinkLowDim
