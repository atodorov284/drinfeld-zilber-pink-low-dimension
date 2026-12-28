module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.FormalASProof

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Base change of `G` from `k̄` to an algebraically closed `C ⊇ k̄` (task I2)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 0, task I2.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Lemma `lem:separable`
(last assertion) and §`ssec:norm`.

The base change of Drinfeld data, normalization data and class data, and the last assertion of
`lem:separable` (morphisms over `C` between base changes have coefficients in `k̄`), are proved by
`opus-wzl-C` in `WeakZilberPink/FormalASProof.lean`: `isMorphG_mapAlgHom`, `isMorphG_of_mapAlgHom`,
`isMorphG_descend`, `endField_mapAlgHom`, `finInsepDegree_endField_mapAlgHom`,
`ProdModule.famC`, `ProdModule.normC`, `ProdModule.cdC`, `expObs_famC`. This file reuses them and
adds what is still missing:

* `ratFuncAlgebraOfKb`, `isScalarTower_ratFuncAlgebraOfKb`: the `k`-algebra structure on `C`
  induced by `[Algebra Kb C]` (the frozen statements only carry `[Algebra Kb C]`).
* `isMorphG_mapAlgHom_iff_exists`: morphisms `φ_C → ψ_C` are exactly base changes of morphisms.
* `endFieldEquivBC`, `isSeparable_endField_mapAlgHom_iff`: `E_φ ≅ E_{φ_C}` over `k`.
* `ProdModule.bc`: `G_C` as a `ProdModule Fq C` (bundling `famC`, `normC`, `cdC`), with
  `n`, `φ`, `m`, `β`, `ℓ`, `cls`, `ψ`, `E_λ` (`bcE`) compatibilities, and the compatibility of the
  formal exponential: `expCoeffC_bc`, `expSeries_bc`, `expSubst_bc` (formal substitution
  `addSubst`), `xS_bc`, `eS_bc`, `graphL_bc`, `nu_bc`, `form_bc`.
-/

namespace WeakZilberPink

open DenisAxSchanuel

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ## 0. The induced `k`-algebra structure on `C` -/

section Induced

variable (Fq) (Kb : Type*) [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (C : Type*) [Field C] [Algebra Kb C]

/-- The `k`-algebra structure on `C` induced by `k → Kb → C`. Use it as
`letI := ratFuncAlgebraOfKb Fq Kb C` when only `[Algebra Kb C]` is available. -/
abbrev ratFuncAlgebraOfKb : Algebra (RatFunc Fq) C :=
  Algebra.compHom C (algebraMap (RatFunc Fq) Kb)

theorem isScalarTower_ratFuncAlgebraOfKb :
    @IsScalarTower (RatFunc Fq) Kb C _ _ (ratFuncAlgebraOfKb Fq Kb C).toSMul := by
  let _ := ratFuncAlgebraOfKb Fq Kb C
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

end Induced

/-! ## 1. Morphisms and endomorphism fields -/

section Morph

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable {C : Type*} [Field C] [IsAlgClosed C] [Algebra Kb C] [Algebra (RatFunc Fq) C]
  [IsScalarTower (RatFunc Fq) Kb C]

/-- **`lem:separable`, last assertion, as an equivalence.** Morphisms `φ_C → ψ_C` over `C` are
exactly the base changes of morphisms `φ → ψ` over `k̄`. -/
theorem isMorphG_mapAlgHom_iff_exists {φ ψ : DrinfeldData Fq Kb} {b : ℕ → C} :
    IsMorphG (φ.mapAlgHom (fKb C)) (ψ.mapAlgHom (fKb C)) b ↔
      ∃ b' : ℕ → Kb, b = (fun i => algebraMap Kb C (b' i)) ∧ IsMorphG φ ψ b' := by
  refine ⟨isMorphG_descend, ?_⟩
  rintro ⟨b', rfl, hb'⟩
  exact isMorphG_mapAlgHom (fKb C) hb'

/-- `E_φ ≅ E_{φ_C}` as `k`-algebras (via `Kb → C`). -/
def endFieldEquivBC (φ : DrinfeldData Fq Kb) :
    endField φ ≃ₐ[RatFunc Fq] endField (φ.mapAlgHom (fKb (Fq := Fq) C)) :=
  ((endField φ).equivMap (fKb (Fq := Fq) C)).trans
    (IntermediateField.equivOfEq (endField_mapAlgHom φ).symm)

@[simp] theorem endFieldEquivBC_apply (φ : DrinfeldData Fq Kb) (x : endField φ) :
    ((endFieldEquivBC (C := C) φ x : endField (φ.mapAlgHom (fKb C))) : C) =
      algebraMap Kb C x := rfl

theorem isSeparable_endField_mapAlgHom_iff (φ : DrinfeldData Fq Kb) :
    Algebra.IsSeparable (RatFunc Fq) (endField (φ.mapAlgHom (fKb (Fq := Fq) C))) ↔
      Algebra.IsSeparable (RatFunc Fq) (endField φ) :=
  ⟨fun _ => Algebra.IsSeparable.of_algHom _ _ (endFieldEquivBC (C := C) φ).toAlgHom,
   fun _ => Algebra.IsSeparable.of_algHom _ _ (endFieldEquivBC (C := C) φ).symm.toAlgHom⟩

end Morph

/-! ## 2. `G_C` as a `ProdModule` -/

section Data

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable (C : Type*) [Field C] [IsAlgClosed C] [Algebra Kb C] [Algebra (RatFunc Fq) C]
  [IsScalarTower (RatFunc Fq) Kb C]

/-- Base change `G_C` of `G = φ_1 × ⋯ × φ_n` with its normalization and class data, bundling
`ProdModule.famC`, `ProdModule.normC` and `ProdModule.cdC`. -/
def ProdModule.bc (G : ProdModule Fq Kb) : ProdModule Fq C where
  n := G.n
  φ := (G.famC C).φ
  s_eq := G.s_eq
  N := G.normC C
  cd := G.cdC C

variable {C}

namespace ProdModule

variable (G : ProdModule Fq Kb)

@[simp] theorem bc_n : (G.bc C).n = G.n := rfl
theorem bc_φ (i : Fin G.n) : (G.bc C).φ i = (G.φ i).mapAlgHom (fKb C) := rfl
@[simp] theorem bc_m (i : Fin G.n) : (G.bc C).m i = G.m i := rfl
theorem bc_β (i : Fin G.n) : (G.bc C).β i = algebraMap Kb C (G.β i) := rfl
@[simp] theorem bc_ℓ : (G.bc C).cd.ℓ = G.cd.ℓ := rfl
@[simp] theorem bc_cls (i : Fin G.n) : (G.bc C).cd.cls i = G.cd.cls i := rfl
theorem bc_ψ (lam : Fin G.cd.ℓ) : (G.bc C).cd.ψ lam = (G.cd.ψ lam).mapAlgHom (fKb C) := rfl
theorem prodFamily_bc : prodFamily (G.bc C).φ = G.famC C := rfl

/-- `E_λ(G) ≅ E_λ(G_C)`. -/
def bcE (lam : Fin G.cd.ℓ) : G.E lam ≃ₐ[RatFunc Fq] (G.bc C).E lam :=
  endFieldEquivBC (G.cd.ψ lam)

theorem bcE_apply (lam : Fin G.cd.ℓ) (x : G.E lam) :
    ((G.bcE (C := C) lam x : (G.bc C).E lam) : C) = algebraMap Kb C x := rfl

/-- The exponential coefficients of `G_C` (viewed in `C`) are those of `G` pushed to `C`. -/
theorem expCoeffC_bc (i : Fin G.n) : (G.bc C).expCoeffC C i = G.expCoeffC C i := by
  funext j
  simp only [expCoeffC, Algebra.algebraMap_self, RingHom.id_apply]
  exact DrinfeldData.expCoeff_mapAlgHom _ _ j

theorem expCoeff_bc (i : Fin G.n) (j : ℕ) : ((G.bc C).φ i).expCoeff j = G.expCoeffC C i j :=
  DrinfeldData.expCoeff_mapAlgHom _ _ j

theorem expSeries_bc (i : Fin G.n) : (G.bc C).expSeries C i = G.expSeries C i := by
  unfold expSeries
  rw [expCoeffC_bc]
  rfl

/-- Formal substitution (`addSubst`) into `e_{φ_{i,C}}` is substitution into `e_{φ_i}`. -/
theorem expSubst_bc {σ : Type*} (i : Fin G.n) (f : MvPowerSeries σ C) :
    (G.bc C).expSubst C i f = G.expSubst C i f := by
  unfold expSubst
  rw [expCoeffC_bc]
  rfl

theorem xS_bc (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : (G.bc C).xS C 𝔭 = G.xS C 𝔭 := rfl

/-- `e_{G_C}(x) = e_G(x)` for formal families over `C`. -/
theorem eS_bc (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : (G.bc C).eS C 𝔭 = G.eS C 𝔭 := by
  funext i
  exact congrArg (Ideal.Quotient.mk 𝔭) (G.expSeries_bc (C := C) i)

theorem graphL_bc (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) :
    (G.bc C).graphL C 𝔭 = G.graphL C 𝔭 := by
  unfold graphL
  rw [eS_bc]
  rfl

/-- `ν` of `G_C` on a `C`-algebra is `ν` of `G`. -/
theorem nu_bc {A : Type*} [CommRing A] [Algebra C A] [Algebra Kb A] [IsScalarTower Kb C A]
    (x : Fin G.n → A) : (G.bc C).nu x = G.nu x := by
  funext i
  show algebraMap C A (algebraMap Kb C (G.β i)) * x i ^ G.m i = _
  rw [← IsScalarTower.algebraMap_apply]
  rfl

/-- The linear forms `ℓ_c` of `G_C` (for `c` pushed along `E_λ → E_λ(G_C)`) are those of `G`. -/
theorem form_bc {A : Type*} [CommRing A] [Algebra C A] [Algebra Kb A] [IsScalarTower Kb C A]
    (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    (G.bc C).form A lam (fun i => G.bcE (C := C) lam (c i)) = G.form A lam c := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bcE_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end ProdModule

end Data

end

end WeakZilberPink
