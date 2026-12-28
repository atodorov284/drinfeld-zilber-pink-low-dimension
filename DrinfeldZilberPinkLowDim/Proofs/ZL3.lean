module

public import DrinfeldZilberPinkLowDim.Proofs.ZL2
public import DrinfeldZilberPinkLowDim.Infra.AddImageClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-3: `lem:normalized`(d)

`normalized_map_proof` has the type of the frozen statement `ZilberPinkLowDim.normalized_map`.
Let `f = polyMap P : G₁ → G₂` be an `A`-linear homomorphism between normalized products.

* Preimages (`preimage_component_special`, proved): for `S' = t' + H'` special, `M = f⁻¹(H')` is a
  closed `Φ_T`-stable subgroup (`H'` is `Φ_T`-stable on a normalized product) and `f⁻¹(S') = z + M`
  for any `z` in it. A component is `z + M^0` (`Infra/AlgGroup.lean`), `M^0` is special and `M/M^0`
  is killed by some `e ≠ 0` (`normalized_closed_subgroup_proof`). If `Φ_a(t') = 0`, then
  `Φ_{ea}(z) ∈ M^0`, and divisibility of `M^0` gives a torsion point `z - w` in `z + M^0`.
  (Surjectivity of `f` is not needed here.)
* Images (`image_special`): `f(t + H_R) = f(t) + f(H_R)`, `f(t)` is torsion, and `f(H_R)` is an
  irreducible subgroup, stable under `Φ_T`; once it is closed it is special by `prop:W2`
  (`submodule_special_proof`).

`isZarClosed_image_algSubgroup`: the image of an algebraic subgroup under an additive polynomial
map is Zariski closed (Borel, *Linear algebraic groups*, Cor. 1.4(a)), proved from Chevalley's
theorem in `Infra/AddImageClosed.lean`. No `sorry`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial
open ZilberPinkLowDim.Infra.AlgGroup

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace ZL3

variable {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem polyMap_eq {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) Kb) :
    polyMap P C = WeakZilberPink.polyMap (fun i => MvPolynomial.map (algebraMap Kb C) (P i)) := by
  funext x i
  simp only [polyMap, WeakZilberPink.polyMap, MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-- The image of an algebraic subgroup under an additive polynomial map `C^n → C^m` is Zariski
closed (Chevalley, `Infra.isZarClosed_image_of_addSubgroup`). -/
theorem isZarClosed_image_algSubgroup {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) Kb)
    (hadd : ∀ x y : Fin n → C, polyMap P C (x + y) = polyMap P C x + polyMap P C y)
    (H : Set (Fin n → C)) (hH : IsAlgSubgroup H) : IsZarClosed (polyMap P C '' H) := by
  have h0 : polyMap P C 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  have hsubP : ∀ x y, polyMap P C (x - y) = polyMap P C x - polyMap P C y := by
    intro x y
    have h := hadd (x - y) y
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  rw [polyMap_eq] at h0 hsubP ⊢
  refine Infra.isZarClosed_image_of_addSubgroup _ hH.closed ⟨0, hH.zero_mem, h0⟩ ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine ⟨x - y, ?_, hsubP x y⟩
  rw [sub_eq_add_neg]
  exact hH.add_mem _ hx _ (hH.neg_mem _ hy)

section Add

variable {m n : ℕ} {P : Fin m → MvPolynomial (Fin n) Kb}
  (hadd : ∀ x y : Fin n → C, polyMap P C (x + y) = polyMap P C x + polyMap P C y)
include hadd

theorem polyMap_zero : polyMap P C 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  simpa using h

theorem polyMap_sub (x y : Fin n → C) : polyMap P C (x - y) = polyMap P C x - polyMap P C y := by
  have h := hadd (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem polyMap_neg (x : Fin n → C) : polyMap P C (-x) = -polyMap P C x := by
  have h := polyMap_sub hadd 0 x
  rwa [zero_sub, polyMap_zero hadd, zero_sub] at h

end Add

variable (G₁ G₂ : ProdModule Fq Kb)

/-- Preimage components of special subvarieties are special. -/
theorem preimage_component_special (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (h₁ : IsNormalized G₁) (h₂ : IsNormalized G₂) (P : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb)
    (hlin : IsALinear G₁ G₂ C P) (S' : Set (Fin G₂.n → C)) (Z : Set (Fin G₁.n → C))
    (hS' : IsSpecialVar G₂ C S') (hZ : IsComponentOf Z (polyMap P C ⁻¹' S')) :
    IsSpecialVar G₁ C Z := by
  classical
  obtain ⟨t', R', ht', rfl⟩ := hS'
  have hadd := hlin.1
  have hH'sub := ZL2.isSubModule_specialSet G₂ (C := C) h₂ R'
  have hH' := hH'sub.1.1
  obtain ⟨M, hMdef⟩ : ∃ M : Set (Fin G₁.n → C), M = polyMap P C ⁻¹' R'.specialSet C :=
    ⟨_, rfl⟩
  have hmemM : ∀ x, x ∈ M ↔ polyMap P C x ∈ R'.specialSet C := fun x => by rw [hMdef]; rfl
  have hM : IsAlgSubgroup M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hMdef, polyMap_eq]
      exact ZL2.isZarClosed_preimage_polyMap _ hH'.closed
    · rw [hmemM, polyMap_zero hadd]; exact hH'.zero_mem
    · intro x hx y hy
      rw [hmemM] at hx hy ⊢
      rw [hadd]; exact hH'.add_mem _ hx _ hy
    · intro x hx
      rw [hmemM] at hx ⊢
      rw [polyMap_neg hadd]; exact hH'.neg_mem _ hx
  have hTM : ∀ y ∈ M, G₁.Phi C Polynomial.X y ∈ M := by
    intro y hy
    rw [hmemM] at hy ⊢
    rw [hlin.2]; exact hH'sub.2 _ hy
  obtain ⟨z, hz⟩ := DimCoset.nonempty_of_irred hZ.1
  have hz' : polyMap P C z - t' ∈ R'.specialSet C := by
    have := hZ.2.1 hz
    rwa [Set.mem_preimage, mem_transl_iff] at this
  have hpre : polyMap P C ⁻¹' transl t' (R'.specialSet C) = transl z M := by
    ext x
    rw [Set.mem_preimage, mem_transl_iff, mem_transl_iff, hmemM, polyMap_sub hadd]
    constructor
    · intro hx
      have := hH'.add_mem _ hx _ (hH'.neg_mem _ hz')
      have e : polyMap P C x - t' + -(polyMap P C z - t') = polyMap P C x - polyMap P C z := by
        abel
      rwa [e] at this
    · intro hx
      have := hH'.add_mem _ hx _ hz'
      have e : polyMap P C x - polyMap P C z + (polyMap P C z - t') = polyMap P C x - t' := by
        abel
      rwa [e] at this
  rw [hpre] at hZ
  have hZeq := component_transl_eq hM hZ hz
  obtain ⟨⟨R₀, hR₀⟩, e, he, hke⟩ := normalized_closed_subgroup_proof G₁ hP hT h₁ M hM hTM
  obtain ⟨a, ha0, hat⟩ := ht'
  have haz : G₁.Phi C a z ∈ M := by
    rw [hmemM, hlin.2]
    have h2 := ZL1.phi_mapsTo_of_phiT G₂ _ hH'sub.1 hH'sub.2 a _ hz'
    rwa [ZilberPink.Infra.Phi_sub', hat, sub_zero] at h2
  have hc := idComp_isConnAlgSubgroup hM
  have hsubM0 : G₁.IsSubModule C (idComp M) := ⟨hc, ZL2.idComp_phiT G₁ hM hTM⟩
  have hea : e * a ≠ 0 := mul_ne_zero he ha0
  have hmem : G₁.Phi C (e * a) z ∈ idComp M := by
    rw [ZilberPink.Infra.Phi_mul']; exact hke _ haz
  rw [← normalized_divisible_proof G₁ h₁ (idComp M) hsubM0 (e * a) hea] at hmem
  obtain ⟨w, hw, hwz⟩ := hmem
  refine ⟨z - w, R₀, ⟨e * a, hea, ?_⟩, ?_⟩
  · rw [ZilberPink.Infra.Phi_sub', hwz, sub_self]
  · rw [hZeq, ← hR₀]
    symm
    apply transl_eq_of_mem hc.1
    rw [mem_transl_iff]
    have := hc.1.neg_mem _ hw
    simpa using this

/-- Images of special subvarieties are special. -/
theorem image_special (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (h₁ : IsNormalized G₁)
    (P : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb) (hlin : IsALinear G₁ G₂ C P)
    (S : Set (Fin G₁.n → C)) (hS : IsSpecialVar G₁ C S) :
    IsSpecialVar G₂ C (polyMap P C '' S) := by
  classical
  obtain ⟨t, R, ht, rfl⟩ := hS
  have hadd := hlin.1
  have hHsub := ZL2.isSubModule_specialSet G₁ (C := C) h₁ R
  have hH := hHsub.1.1
  set Y := polyMap P C '' R.specialSet C with hYdef
  have hY : IsAlgSubgroup Y := by
    refine ⟨isZarClosed_image_algSubgroup P hadd _ hH, ⟨0, hH.zero_mem, polyMap_zero hadd⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨x + y, hH.add_mem _ hx _ hy, hadd x y⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, hH.neg_mem _ hx, polyMap_neg hadd x⟩
  have hYprime : (vanishingIdeal C Y).IsPrime := by
    rw [hYdef, polyMap_eq]
    exact DimCoset.isPrime_image_polyMap _ hHsub.1.2
  have hYT : ∀ y ∈ Y, G₂.Phi C Polynomial.X y ∈ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hHsub.2 _ hx, hlin.2 _ _⟩
  have hX : 0 < (Polynomial.X : Polynomial Fq).natDegree := by
    rw [Polynomial.natDegree_X]; exact one_pos
  obtain ⟨R₂, hR₂⟩ := (submodule_special_proof G₂ hP hT Polynomial.X hX Y ⟨hY, hYprime⟩ hYT).2
  obtain ⟨a, ha0, hat⟩ := ht
  refine ⟨polyMap P C t, R₂, ⟨a, ha0, ?_⟩, ?_⟩
  · rw [← hlin.2, hat, polyMap_zero hadd]
  · rw [← hR₂]
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨polyMap P C h, ⟨h, hh, rfl⟩, (hadd t h).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨t + h, ⟨h, hh, rfl⟩, hadd t h⟩

end ZL3

/-- **`lem:normalized`(d)**, the frozen `normalized_map`. -/
theorem normalized_map_proof {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G₁ G₂ : ProdModule Fq Kb)
    (h₁ : IsNormalized G₁) (h₂ : IsNormalized G₂) (P : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb)
    (hlin : IsALinear G₁ G₂ C P) (hsurj : Function.Surjective (polyMap P C)) :
    (∀ S : Set (Fin G₁.n → C), IsSpecialVar G₁ C S → IsSpecialVar G₂ C (polyMap P C '' S)) ∧
      ∀ (S' : Set (Fin G₂.n → C)) (Z : Set (Fin G₁.n → C)), IsSpecialVar G₂ C S' →
        IsComponentOf Z (polyMap P C ⁻¹' S') → IsSpecialVar G₁ C Z :=
  ⟨fun S hS => ZL3.image_special G₁ G₂ hP hT h₁ P hlin S hS,
    fun S' Z hS' hZ => ZL3.preimage_component_special G₁ G₂ hP hT h₁ h₂ P hlin S' Z hS' hZ⟩

end

end ZilberPinkLowDim
