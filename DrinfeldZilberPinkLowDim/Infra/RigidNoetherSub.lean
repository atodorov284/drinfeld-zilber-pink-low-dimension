module

public import DrinfeldZilberPinkLowDim.Infra.RigidNoether
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.Module.LinearMap.FiniteRank
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.NullFamily
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.NormCoeff
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Coefficients
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Subst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.Restricted
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Topology.Order.OrderClosed
import all TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Distinguished

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Noether normalisation with polynomial coordinates over a subfield

`Rigid.exists_finite_injective_polyIn`: the Noether normalisation `Rigid.exists_finite_injective_poly`
(BGR §6.1.2, through renamings and the triangular automorphisms `X_i ↦ X_i ± Y^{α_i}`) can be
chosen so that the coordinates `ι(Y_j)` are polynomials whose coefficients lie in any prescribed
subfield `L` of the ground field: the renamings and triangular automorphisms only involve the
coefficients `0` and `±1`. The proof is the induction of `Rigid.exists_finite_injective_poly`
with the predicate `IsPolyEltIn L` in place of `IsPolyElt`.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel ZilberPinkLowDim _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries

noncomputable section

section PolyEltIn

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem coeff_mul_mem_sub {σ : Type*} (F : Subfield K) {f g : MvPowerSeries σ K}
    (hf : ∀ e, coeff e f ∈ F) (hg : ∀ e, coeff e g ∈ F) :
    ∀ e, coeff e (f * g) ∈ F := fun e => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact F.sum_mem fun p _ => F.mul_mem (hf _) (hg _)

theorem coeff_one_mem_sub {σ : Type*} (F : Subfield K) :
    ∀ e, coeff e (1 : MvPowerSeries σ K) ∈ F := fun e => by
  classical
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact F.one_mem
  · exact F.zero_mem

theorem coeff_pow_mem_sub {σ : Type*} (F : Subfield K) {f : MvPowerSeries σ K}
    (hf : ∀ e, coeff e f ∈ F) (n : ℕ) : ∀ e, coeff e (f ^ n) ∈ F := by
  induction n with
  | zero => rw [pow_zero]; exact coeff_one_mem_sub F
  | succ n ih => rw [pow_succ]; exact coeff_mul_mem_sub F ih hf

theorem coeff_prod_mem_sub {σ ι : Type*} (F : Subfield K) (s : Finset ι)
    (f : ι → MvPowerSeries σ K) (hf : ∀ i ∈ s, ∀ e, coeff e (f i) ∈ F) :
    ∀ e, coeff e (∏ i ∈ s, f i) ∈ F := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact coeff_one_mem_sub F
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_mem_sub F (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem coeff_sum_mem_sub {σ ι : Type*} (F : Subfield K) (s : Finset ι)
    (f : ι → MvPowerSeries σ K) (hf : ∀ i ∈ s, ∀ e, coeff e (f i) ∈ F) :
    ∀ e, coeff e (∑ i ∈ s, f i) ∈ F := fun e => by
  rw [map_sum]
  exact F.sum_mem fun i hi => hf i hi e

theorem coeff_C_mem_sub {σ : Type*} (F : Subfield K) {a : K} (ha : a ∈ F) :
    ∀ e, coeff e (C a : MvPowerSeries σ K) ∈ F := fun e => by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact ha
  · exact F.zero_mem

theorem coeff_X_mem_sub {σ : Type*} (F : Subfield K) (i : σ) :
    ∀ e, coeff e (X i : MvPowerSeries σ K) ∈ F := fun e => by
  classical
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact F.one_mem
  · exact F.zero_mem

/-- An element of a Tate algebra is a polynomial with coefficients in the subfield `L`. -/
def IsPolyEltIn (L : Subfield K) {σ : Type*} {r : σ → ℝ} (f : IsRestricted.subring (R := K) r) :
    Prop :=
  IsPolyElt f ∧ ∀ e, coeff e (f : MvPowerSeries σ K) ∈ L

theorem isPolyEltIn_tX (L : Subfield K) {σ : Type*} (r : σ → ℝ) (i : σ) :
    IsPolyEltIn L (tX (K := K) r i) :=
  ⟨isPolyElt_tX r i, coeff_X_mem_sub L i⟩

/-- Coefficients of `aeval Q P` for polynomials over `L`. -/
theorem coeff_aeval_mem {σ τ : Type*} (L : Subfield K) (Q : σ → MvPolynomial τ K)
    (hQ : ∀ i e, coeff e ((Q i : MvPolynomial τ K) : MvPowerSeries τ K) ∈ L)
    (P : MvPolynomial σ K) (hP : ∀ m, P.coeff m ∈ L) :
    ∀ e, coeff e ((MvPolynomial.aeval Q P : MvPolynomial τ K) : MvPowerSeries τ K) ∈ L := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  have hsum := map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := τ) (R := K))
    (fun d => (algebraMap K (MvPolynomial τ K)) (P.coeff d) * ∏ i ∈ d.support, Q i ^ d i) P.support
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hsum
  rw [hsum]
  refine coeff_sum_mem_sub L _ _ fun m _ => ?_
  have hprod := map_prod (MvPolynomial.coeToMvPowerSeries.ringHom (σ := τ) (R := K))
    (fun i => Q i ^ m i) m.support
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply] at hprod
  rw [MvPolynomial.coe_mul, hprod]
  refine coeff_mul_mem_sub L ?_ (coeff_prod_mem_sub L _ _ fun i _ => ?_)
  · rw [MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]
    exact coeff_C_mem_sub L (hP m)
  · rw [MvPolynomial.coe_pow]
    exact coeff_pow_mem_sub L (hQ i) _

/-- An algebra map of Tate algebras sending the variables to polynomials over `L` sends
polynomials over `L` to polynomials over `L`. -/
theorem isPolyEltIn_map (L : Subfield K) {σ τ : Type*} {r : σ → ℝ} {s : τ → ℝ}
    (ι : IsRestricted.subring (R := K) r →ₐ[K] IsRestricted.subring (R := K) s)
    (hι : ∀ i, IsPolyEltIn L (ι (tX r i))) {f : IsRestricted.subring (R := K) r}
    (hf : IsPolyEltIn L f) : IsPolyEltIn L (ι f) := by
  obtain ⟨⟨P, hP⟩, hfL⟩ := hf
  choose Q hQ using fun i => (hι i).1
  have hPL : ∀ m, P.coeff m ∈ L := fun m => by
    have := hfL m
    rwa [hP, MvPolynomial.coeff_coe] at this
  have heq : ((ι f : IsRestricted.subring (R := K) s) : MvPowerSeries τ K) =
      ((MvPolynomial.aeval Q P : MvPolynomial τ K) : MvPowerSeries τ K) := by
    rw [eq_aeval_tX f P hP, MvPolynomial.comp_aeval_apply]
    exact coe_aeval_tate _ Q hQ P
  refine ⟨⟨_, heq⟩, ?_⟩
  rw [heq]
  refine coeff_aeval_mem L Q (fun i e => ?_) P hPL
  rw [← hQ i]
  exact (hι i).2 e

theorem polyPresIn_comp (L : Subfield K) {σ τ υ : Type*} {r : σ → ℝ} {s : τ → ℝ}
    {t : υ → ℝ}
    (ι₁ : IsRestricted.subring (R := K) s →ₐ[K] IsRestricted.subring (R := K) t)
    (ι₂ : IsRestricted.subring (R := K) r →ₐ[K] IsRestricted.subring (R := K) s)
    (h₁ : ∀ i, IsPolyEltIn L (ι₁ (tX s i))) (h₂ : ∀ i, IsPolyEltIn L (ι₂ (tX r i))) (i : σ) :
    IsPolyEltIn L ((ι₁.comp ι₂) (tX r i)) :=
  isPolyEltIn_map L ι₁ h₁ (h₂ i)

theorem polyPresIn_renameAlgEquiv (L : Subfield K) {σ τ : Type*} (e : σ ≃ τ) (c : τ → ℝ) (i : σ) :
    IsPolyEltIn L ((IsRestricted.renameAlgEquiv (R := K) e c) (tX (c ∘ e) i)) := by
  refine ⟨polyPres_renameAlgEquiv e c i, ?_⟩
  have : (((IsRestricted.renameAlgEquiv (R := K) e c) (tX (c ∘ e) i) :
      IsRestricted.subring (R := K) c) : MvPowerSeries τ K) = X (e i) := by
    obtain ⟨P, hP⟩ := polyPres_renameAlgEquiv (K := K) e c i
    simp [tX]
  rw [this]
  exact coeff_X_mem_sub L (e i)

end PolyEltIn

section Noether

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "Tate " σ:max => IsRestricted.subring (R := K) (fun _ : σ ↦ 1)

theorem isPolyEltIn_restrictedTriangularEquiv_symm (L : Subfield K) {σ : Type*} [Finite σ]
    (α : σ → ℕ) (hα : ∀ i, α i ≠ 0) (x : Option σ) :
    IsPolyEltIn L ((restrictedTriangularEquiv (R := K) α hα).symm (tX _ x)) := by
  refine ⟨isPolyElt_restrictedTriangularEquiv_symm α hα x, ?_⟩
  have h : (((restrictedTriangularEquiv (R := K) α hα).symm (tX _ x) : Tate (Option σ)) :
      MvPowerSeries (Option σ) K) =
      ((triangularFamily α (-1) x : MvPolynomial (Option σ) K) : MvPowerSeries (Option σ) K) := by
    rw [restrictedTriangularEquiv, coe_restrictedSubstEquiv_symm]
    exact subst_X (hasSubst_coe (constantCoeff_triangularFamily hα (-1))) x
  rw [h]
  cases x with
  | none =>
    simp only [triangularFamily, Option.elim, MvPolynomial.coe_X]
    exact coeff_X_mem_sub L none
  | some i =>
    simp only [triangularFamily, Option.elim, MvPolynomial.coe_add, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_pow]
    intro e
    rw [map_add]
    exact L.add_mem (coeff_X_mem_sub L _ e) (coeff_mul_mem_sub L
      (coeff_C_mem_sub L (L.neg_mem L.one_mem)) (coeff_pow_mem_sub L (coeff_X_mem_sub L none) _) e)

theorem exists_finite_map_of_not_injective_polyIn (L : Subfield K) {σ : Type*} [Finite σ]
    {A : Type*} [CommRing A] [Algebra K A] (π : Tate (Option σ) →ₐ[K] A)
    (hπ : Function.Surjective π) (hne : ¬ Function.Injective π) :
    ∃ ι : Tate σ →ₐ[K] Tate (Option σ), (∀ i, IsPolyEltIn L (ι (tX _ i))) ∧
      (π.comp ι).Finite := by
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt (RingHom.injective_iff_ker_eq_bot (f := π.toRingHom)).mpr hne)
  obtain ⟨α, hα, s, hd, hu⟩ :=
    MvPowerSeries.exists_restrictedTriangularEquiv_isDistinguished_isUnit f hf0
  let e := MvPowerSeries.restrictedTriangularEquiv (R := K) α hα
  let R := Tate σ
  let S := PowerSeries.IsRestricted.subring (R := R) 1
  let Φ : Tate (Option σ) ≃ₐ[K] S := e.trans restrictedOptionEquiv
  let ψ := π.comp Φ.symm.toAlgHom
  let I : Ideal S := Ideal.span {Φ f}
  have hI : I ≤ RingHom.ker ψ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr (by simpa [ψ] using (RingHom.mem_ker.mp hf))
  let q : S ⧸ I →ₐ[K] A := Ideal.Quotient.liftₐ I ψ (fun a ha ↦ RingHom.mem_ker.mp (hI ha))
  have hqmk (x : S) : q (Ideal.Quotient.mk I x) = ψ x :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I ψ
      (fun a ha ↦ RingHom.mem_ker.mp (hI ha))) x
  have hq : Function.Surjective q := by
    intro a
    obtain ⟨g, rfl⟩ := hπ a
    exact ⟨Ideal.Quotient.mk I (Φ g), (hqmk _).trans (by simp [ψ])⟩
  have : Module.Finite R (S ⧸ I) :=
    (PowerSeries.isMulDistinguished_iff_isUnit.mpr ⟨hd, hu⟩).finite_quotient zero_lt_one
  let ι : R →ₐ[K] Tate (Option σ) := Φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom K R S)
  refine ⟨ι, fun i ↦ ?_, ?_⟩
  · have hopt : (restrictedOptionEquiv (σ := σ) (R := K) (c := fun _ => 1)).symm
        (algebraMap R S (tX _ i)) = tX _ (some i) := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [PowerSeries.coe_algebraMap_isRestrictedSubring]
      exact (coe_restrictedOptionEquiv_X_some (c := fun _ => (1 : ℝ)) i).symm
    have : ι (tX _ i) = e.symm (tX _ (some i)) := by
      change Φ.symm (algebraMap R S (tX _ i)) = _
      rw [AlgEquiv.symm_trans_apply, hopt]
    rw [this]
    exact isPolyEltIn_restrictedTriangularEquiv_symm L α hα (some i)
  have hcoeff : (algebraMap R (S ⧸ I)).Finite := by
    rw [RingHom.finite_algebraMap]
    infer_instance
  have hfin := (RingHom.Finite.of_surjective q.toRingHom hq).comp hcoeff
  have hcomp : q.toRingHom.comp (algebraMap R (S ⧸ I)) = (π.comp ι).toRingHom := by
    ext x
    rw [RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap]
    exact (hqmk _).trans (by simp [ψ, ι])
  exact (congrArg RingHom.Finite hcomp).mp hfin

omit [CompleteSpace K] in
theorem exists_finite_injective_of_bijective_polyIn (L : Subfield K) {σ : Type*} [Finite σ]
    {A : Type*} [CommRing A] [Algebra K A] (π : Tate σ →ₐ[K] A)
    (hπ : Function.Bijective π) :
    ∃ (n : ℕ) (ι : Tate (Fin n) →ₐ[K] Tate σ), (∀ i, IsPolyEltIn L (ι (tX _ i))) ∧
      Function.Injective (π.comp ι) ∧ (π.comp ι).Finite := by
  let := Fintype.ofFinite σ
  let r : Tate (Fin (Fintype.card σ)) ≃ₐ[K] Tate σ :=
    IsRestricted.renameAlgEquiv (Fintype.equivFin σ).symm fun _ ↦ 1
  exact ⟨_, r.toAlgHom, fun i => polyPresIn_renameAlgEquiv L (Fintype.equivFin σ).symm _ i,
    hπ.1.comp r.injective, AlgHom.Finite.of_surjective _ (hπ.2.comp r.surjective)⟩

/-- **Noether normalisation with polynomial coordinates over a subfield `L`.** -/
theorem exists_finite_injective_polyIn (L : Subfield K) {σ : Type v} [Finite σ]
    {A : Type w} [CommRing A] [Algebra K A] [Nontrivial A]
    (π : Tate σ →ₐ[K] A) (hπ : Function.Surjective π) :
    ∃ (n : ℕ) (ι : Tate (Fin n) →ₐ[K] Tate σ), (∀ i, IsPolyEltIn L (ι (tX _ i))) ∧
      Function.Injective (π.comp ι) ∧ (π.comp ι).Finite := by
  suffices H : ∀ (B : Type w) [CommRing B] [Algebra K B] [Nontrivial B]
      (π : Tate σ →ₐ[K] B), Function.Surjective π →
      ∃ (n : ℕ) (ι : Tate (Fin n) →ₐ[K] Tate σ), (∀ i, IsPolyEltIn L (ι (tX _ i))) ∧
        Function.Injective (π.comp ι) ∧ (π.comp ι).Finite by
    exact H A π hπ
  refine Finite.induction_empty_option
    (P := fun σ ↦ ∀ (A : Type w) [CommRing A] [Algebra K A] [Nontrivial A]
      (π : Tate σ →ₐ[K] A), Function.Surjective π →
      ∃ (n : ℕ) (ι : Tate (Fin n) →ₐ[K] Tate σ), (∀ i, IsPolyEltIn L (ι (tX _ i))) ∧
        Function.Injective (π.comp ι) ∧ (π.comp ι).Finite)
    (fun {α β} e ih A _ _ _ π hπ ↦ ?_) (fun A _ _ _ π hπ ↦ ?_)
    (fun ih A _ _ _ π hπ ↦ ?_) σ
  · let r : Tate α ≃ₐ[K] Tate β := IsRestricted.renameAlgEquiv e fun _ ↦ 1
    obtain ⟨n, ι, hι, hg, hgf⟩ := ih A (π.comp r.toAlgHom) (hπ.comp r.surjective)
    exact ⟨n, r.toAlgHom.comp ι,
      fun i => isPolyEltIn_map L r.toAlgHom (fun j => polyPresIn_renameAlgEquiv L e _ j) (hι i),
      hg, hgf⟩
  · apply exists_finite_injective_of_bijective_polyIn L π ⟨?_, hπ⟩
    intro a b hab
    obtain ⟨x, rfl⟩ := algebraMap_isRestrictedSubring_surjective (R := K) a
    obtain ⟨y, rfl⟩ := algebraMap_isRestrictedSubring_surjective (R := K) b
    rw [π.commutes, π.commutes] at hab
    rw [(FaithfulSMul.algebraMap_injective K A) hab]
  · by_cases h : Function.Injective π
    · exact exists_finite_injective_of_bijective_polyIn L π ⟨h, hπ⟩
    · obtain ⟨ι₁, hι₁, hγ⟩ := exists_finite_map_of_not_injective_polyIn L π hπ h
      let γ := π.comp ι₁
      obtain ⟨n, ι₂, hι₂, hg, hgf⟩ :=
        ih γ.range γ.rangeRestrict γ.rangeRestrict_surjective
      have hval : γ.range.val.Finite := by
        apply AlgHom.Finite.of_comp_finite (f := γ.rangeRestrict)
        rw [AlgHom.val_comp_rangeRestrict]
        exact hγ
      have hcomp : π.comp (ι₁.comp ι₂) = γ.range.val.comp (γ.rangeRestrict.comp ι₂) := by
        rw [← AlgHom.comp_assoc _ γ.rangeRestrict, AlgHom.val_comp_rangeRestrict, AlgHom.comp_assoc]
      refine ⟨n, ι₁.comp ι₂, fun i => isPolyEltIn_map L ι₁ hι₁ (hι₂ i), ?_, ?_⟩
      · rw [hcomp]
        exact Subtype.val_injective.comp hg
      · rw [hcomp]
        exact hval.comp hgf

end Noether

end

end ZilberPinkLowDim.Rigid
