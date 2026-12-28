module

public import DrinfeldZilberPinkLowDim.Infra.AlgGroup
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Bezout
public import Mathlib.LinearAlgebra.Charpoly.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Exponent of the component group of an algebraic subgroup cut out in low degree

Infrastructure for task ZL-14 (`kerRows_exponent_of_degree`, `ZilberPinkLowDim.Proofs.Galois`).

* `exists_annihilator_of_finite`: a finite `𝔽_q[T]`-module `M` is killed by a nonzero `e` with
  `q^{deg e} ≤ |M|` (Cayley-Hamilton for the `𝔽_q`-linear map `T`, whose characteristic polynomial
  has degree `dim_{𝔽_q} M`).
* `isIrred_iff_isIrredOver`, `isComponentOf_iff_mem_components`: the irreducibility and component
  predicates of `WeakZilberPink` agree with those of `DenisAxSchanuel.Var`.
* `natCard_components_le_pow`: a closed set cut out by polynomials of degree `≤ D` (`D ≥ 1`) in
  `Ω^m` has at most `D^m` irreducible components (Heintz's Bezout inequality `deg_le_pow` with
  `ncard_components_le`).
-/

namespace ZilberPinkLowDim.Infra.KerComponents

open MvPolynomial Polynomial

section Annihilator

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **A finite `𝔽_q[T]`-module of order `m` is killed by some `e ≠ 0` with `q^{deg e} ≤ m`.** -/
theorem exists_annihilator_of_finite (M : Type*) [AddCommGroup M] [Module (Polynomial Fq) M]
    [Finite M] :
    ∃ e : Polynomial Fq, e ≠ 0 ∧ Fintype.card Fq ^ e.natDegree ≤ Nat.card M ∧
      ∀ x : M, e • x = 0 := by
  let _ : Module Fq M := Module.compHom M (Polynomial.C : Fq →+* Polynomial Fq)
  have hCs : ∀ (c : Fq) (x : M), c • x = (Polynomial.C c) • x := fun _ _ => rfl
  let L : M →ₗ[Fq] M :=
    { toFun := fun x => (Polynomial.X : Polynomial Fq) • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, hCs, smul_smul, mul_comm] }
  have hfin : Module.Finite Fq M := Module.Finite.of_finite
  have key : ∀ (p : Polynomial Fq) (x : M), (Polynomial.aeval L p) x = p • x := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      intro x
      rw [Polynomial.aeval_C, Module.algebraMap_end_apply, hCs]
    | add p p' hp hp' =>
      intro x
      rw [map_add, LinearMap.add_apply, hp, hp', add_smul]
    | monomial n a ih =>
      intro x
      rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, Polynomial.aeval_X, ih]
      exact (mul_smul _ _ x).symm
  refine ⟨L.charpoly, L.charpoly_monic.ne_zero, ?_, fun x => ?_⟩
  · rw [LinearMap.charpoly_natDegree, Module.natCard_eq_pow_finrank (K := Fq),
      Nat.card_eq_fintype_card]
  · rw [← key, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]

end Annihilator

section Components

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {m : ℕ}

open WeakZilberPink DenisAxSchanuel.Var

theorem isZarClosed_iff_isClosedOver (X : Set (Fin m → Ω)) :
    IsZarClosed X ↔ IsClosedOver Ω Ω X := Iff.rfl

theorem isIrred_iff_isIrredOver (X : Set (Fin m → Ω)) : IsIrred X ↔ IsIrredOver Ω Ω X := by
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨hc, ?_, hp⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    apply hp.ne_top
    rw [Ideal.eq_top_iff_one]
    intro x hx
    exact absurd hx (Set.notMem_empty x)
  · rintro ⟨hc, -, hp⟩
    exact ⟨hc, hp⟩

theorem isComponentOf_iff_mem_components (W Y : Set (Fin m → Ω)) :
    IsComponentOf W Y ↔ W ∈ components Y := by
  constructor
  · rintro ⟨hW, hWY, hmax⟩
    exact ⟨hWY, (isIrred_iff_isIrredOver W).1 hW, fun C' h1 h2 h3 =>
      hmax C' ((isIrred_iff_isIrredOver C').2 h3) h1 h2⟩
  · rintro ⟨hWY, hW, hmax⟩
    exact ⟨(isIrred_iff_isIrredOver W).2 hW, hWY, fun X' h1 h2 h3 =>
      hmax X' h2 h3 ((isIrred_iff_isIrredOver X').1 h1)⟩

/-- **Heintz's Bezout inequality, component count**: a closed set cut out by polynomials of degree
at most `D ≥ 1` has at most `D^m` components. -/
theorem natCard_components_le_pow {Z : Set (Fin m → Ω)} {D : ℕ} (hD : 1 ≤ D)
    (S : Set (MvPolynomial (Fin m) Ω)) (hS : ∀ f ∈ S, f.totalDegree ≤ D)
    (hZ : Z = zeroLocus Ω (Ideal.span S)) :
    Nat.card {W : Set (Fin m → Ω) // IsComponentOf W Z} ≤ D ^ m := by
  have hZc : IsClosedOver Ω Ω Z := ⟨Ideal.span S, hZ⟩
  have h1 := (ncard_components_le hZc).1
  have h2 := deg_le_pow hD S hS hZ
  have h3 : ((components Z).ncard : ℕ∞) ≤ ((D ^ m : ℕ) : ℕ∞) := h1.trans h2
  have h4 : (components Z).ncard ≤ D ^ m := by exact_mod_cast h3
  have hset : {W : Set (Fin m → Ω) | IsComponentOf W Z} = components Z := by
    ext W
    exact isComponentOf_iff_mem_components W Z
  rw [← Nat.card_coe_set_eq] at h4
  calc Nat.card {W : Set (Fin m → Ω) // IsComponentOf W Z}
      = Nat.card ({W : Set (Fin m → Ω) | IsComponentOf W Z} : Set _) := rfl
    _ = Nat.card (components Z) := by rw [hset]
    _ ≤ D ^ m := h4

end Components

end ZilberPinkLowDim.Infra.KerComponents
