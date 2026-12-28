module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 7: enlarging the good field (`thm:rigid`, "Enlarge `K` so that `𝒜` is defined over `K`")

* `conjSet_finite`: a point of `k̄^σ` (`σ` finite) has finitely many conjugates over `K`.
* `conjSet_mono`: conjugates over a larger field are conjugates over `K`.
* `ncard_conjSet_le_mul`: `#conj_K(x) ≤ [K' : k] · #conj_{K'}(x)` for `K ≤ K'`, `K'/k` finite.
* `exists_goodField_gens_proof`: a good field `K' ⊇ K` containing the coefficients of generators
  `g_j` of the ideal of a closed `𝒜`, with `[K'(x):K']_sep ≤ [K(x):K]_sep ≤ e [K'(x):K']_sep`.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem conjSet_finite (K : IntermediateField (RatFunc Fq) Kb) {σ : Type} [Finite σ]
    (x : σ → Kb) : (conjSet K x).Finite := by
  classical
  have hint : ∀ i, IsIntegral K (x i) := fun i =>
    (Algebra.IsIntegral.isIntegral (R := RatFunc Fq) (x i)).tower_top
  refine (Set.Finite.pi (t := fun i => (minpoly K (x i)).rootSet Kb)
    fun i => Polynomial.rootSet_finite _ _).subset ?_
  rintro _ ⟨τ, rfl⟩ i -
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero (hint i), ?_⟩
  have h := minpoly.aeval K (x i)
  have : Polynomial.aeval (τ (x i)) (minpoly K (x i)) =
      τ (Polynomial.aeval (x i) (minpoly K (x i))) :=
    Polynomial.aeval_algHom_apply (τ : Kb →ₐ[K] Kb) (x i) _
  rw [this, h, map_zero]

/-- An automorphism over `K'` is an automorphism over `K ≤ K'`. -/
def autRestrict {K K' : IntermediateField (RatFunc Fq) Kb} (hle : K ≤ K') (τ : Kb ≃ₐ[K'] Kb) :
    Kb ≃ₐ[K] Kb :=
  { τ.toRingEquiv with commutes' := fun r => τ.commutes ⟨r, hle r.2⟩ }

theorem conjSet_mono {K K' : IntermediateField (RatFunc Fq) Kb} (hle : K ≤ K') {σ : Type}
    (x : σ → Kb) : conjSet K' x ⊆ conjSet K x := by
  rintro _ ⟨τ, rfl⟩
  exact ⟨autRestrict hle τ, rfl⟩

/-- The restriction of a `K`-automorphism to a `k`-embedding of `K'`. -/
def autRes (K K' : IntermediateField (RatFunc Fq) Kb) (τ : Kb ≃ₐ[K] Kb) :
    K' →ₐ[RatFunc Fq] Kb where
  toFun y := τ y
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by
    change τ (algebraMap (RatFunc Fq) Kb r) = algebraMap (RatFunc Fq) Kb r
    exact τ.commutes ⟨_, K.algebraMap_mem r⟩

theorem ncard_conjSet_le_mul {K K' : IntermediateField (RatFunc Fq) Kb} (hle : K ≤ K')
    [FiniteDimensional (RatFunc Fq) K'] {σ : Type} [Finite σ] (x : σ → Kb) :
    (conjSet K x).ncard ≤ Module.finrank (RatFunc Fq) K' * (conjSet K' x).ncard := by
  classical
  have hcardne : Nat.card (K' →ₐ[RatFunc Fq] Kb) ≠ 0 := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed (RatFunc Fq) K' Kb]
    exact NeZero.ne _
  have : Finite (K' →ₐ[RatFunc Fq] Kb) := Nat.finite_of_card_ne_zero hcardne
  set S := Set.range (autRes K K')
  have hSfin : S.Finite := Set.finite_univ.subset (Set.subset_univ _)
  have hScard : S.ncard ≤ Module.finrank (RatFunc Fq) K' := by
    calc S.ncard ≤ Nat.card (K' →ₐ[RatFunc Fq] Kb) := by
          rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _)
      _ = Field.finSepDegree (RatFunc Fq) K' :=
          (Field.finSepDegree_eq_of_isAlgClosed (RatFunc Fq) K' Kb).symm
      _ ≤ _ := Field.finSepDegree_le_finrank (RatFunc Fq) K'
  -- a chosen automorphism for every restriction
  have hch : ∀ φ ∈ S, ∃ τ : Kb ≃ₐ[K] Kb, autRes K K' τ = φ := fun φ hφ => hφ
  choose! τf hτf using hch
  have hsub : conjSet K x ⊆ (fun p : (K' →ₐ[RatFunc Fq] Kb) × (σ → Kb) =>
      fun i => τf p.1 (p.2 i)) '' (S ×ˢ conjSet K' x) := by
    rintro _ ⟨τ, rfl⟩
    set φ := autRes K K' τ
    have hφ : φ ∈ S := ⟨τ, rfl⟩
    have hfix : ∀ y ∈ K', (τf φ).symm (τ y) = y := fun y hy => by
      have := congrArg (fun f : K' →ₐ[RatFunc Fq] Kb => f ⟨y, hy⟩) (hτf φ hφ)
      change τf φ y = τ y at this
      rw [← this, AlgEquiv.symm_apply_apply]
    let σ' : Kb ≃ₐ[K'] Kb :=
      { (τ.trans (τf φ).symm).toRingEquiv with
        commutes' := fun r => by
          change (τf φ).symm (τ (r : Kb)) = r
          exact hfix r r.2 }
    refine ⟨(φ, fun i => σ' (x i)), ⟨hφ, σ', rfl⟩, funext fun i => ?_⟩
    change τf φ ((τf φ).symm (τ (x i))) = τ (x i)
    exact AlgEquiv.apply_symm_apply _ _
  have hTfin := conjSet_finite K' x
  calc (conjSet K x).ncard
      ≤ ((fun p : (K' →ₐ[RatFunc Fq] Kb) × (σ → Kb) => fun i => τf p.1 (p.2 i)) ''
          (S ×ˢ conjSet K' x)).ncard :=
        Set.ncard_le_ncard hsub ((hSfin.prod hTfin).image _)
    _ ≤ (S ×ˢ conjSet K' x).ncard := Set.ncard_image_le (hSfin.prod hTfin)
    _ = S.ncard * (conjSet K' x).ncard := Set.ncard_prod
    _ ≤ _ := Nat.mul_le_mul_right _ hScard

/-- **Enlarging `K`** ("Enlarge `K` so that `𝒜` is defined over `K`, which changes `c`"). -/
theorem exists_goodField_gens_proof (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (V : Set (Fin G.n → Kb)) (hVK : IsDefinedOver K V)
    (A : Set (Fin G.n → Kb)) (hA : IsZarClosed A) :
    ∃ (K' : IntermediateField (RatFunc Fq) Kb) (l : ℕ) (g : Fin l → MvPolynomial (Fin G.n) Kb)
      (e : ℕ), IsGoodField G K' ∧ IsDefinedOver K' V ∧ (∀ j m, (g j).coeff m ∈ K') ∧
      A = MvPolynomial.zeroLocus Kb (Ideal.span (Set.range g)) ∧ 1 ≤ e ∧
      ∀ x : Fin G.n → Kb, sepDeg K' x ≤ sepDeg K x ∧ sepDeg K x ≤ e * sepDeg K' x := by
  classical
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  let g : Fin s.card → MvPolynomial (Fin G.n) Kb := fun j => (s.equivFin.symm j : _)
  have hrange : Set.range g = (s : Set (MvPolynomial (Fin G.n) Kb)) := by
    ext p
    constructor
    · rintro ⟨j, rfl⟩
      exact (s.equivFin.symm j).2
    · intro hp
      exact ⟨s.equivFin ⟨p, hp⟩, by simp [g]⟩
  set Cf : Set Kb := ⋃ p ∈ s, (p.coeffs : Set Kb)
  have hCf : Cf.Finite := s.finite_toSet.biUnion fun p _ => p.coeffs.finite_toSet
  have : Finite Cf := hCf.to_subtype
  have : FiniteDimensional (RatFunc Fq) K := hK.1
  have : FiniteDimensional (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) Cf) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  set K' := K ⊔ IntermediateField.adjoin (RatFunc Fq) Cf
  have hle : K ≤ K' := le_sup_left
  have hK'fd : FiniteDimensional (RatFunc Fq) K' := inferInstance
  refine ⟨K', s.card, g, Module.finrank (RatFunc Fq) K',
    ⟨hK'fd, fun lam j => hle (hK.2.1 lam j), fun lam b hb j => hle (hK.2.2 lam b hb j)⟩, ?_, ?_,
    by rw [hrange]; change _ = MvPolynomial.zeroLocus Kb (Submodule.span _ _); rw [hs],
    Module.finrank_pos, fun x => ?_⟩
  · obtain ⟨S, hS, hV⟩ := hVK
    exact ⟨S, fun f hf m => hle (hS f hf m), hV⟩
  · intro j m
    by_cases h0 : (g j).coeff m = 0
    · rw [h0]; exact zero_mem K'
    · refine le_sup_right (a := K) (IntermediateField.subset_adjoin (RatFunc Fq) Cf ?_)
      refine Set.mem_biUnion (s.equivFin.symm j).2 ?_
      rw [Finset.mem_coe, MvPolynomial.mem_coeffs_iff]
      exact ⟨m, MvPolynomial.mem_support_iff.mpr h0, rfl⟩
  · rw [← ncard_conjSet K' x, ← ncard_conjSet K x]
    exact ⟨Set.ncard_le_ncard (conjSet_mono hle x) (conjSet_finite K x),
      ncard_conjSet_le_mul hle x⟩

end

end ZilberPinkLowDim.Rigid
