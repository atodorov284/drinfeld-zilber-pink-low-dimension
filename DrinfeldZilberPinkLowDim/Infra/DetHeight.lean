module

public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The ultrametric height bound for determinants

`h(det X) ≤ ∑_{i,j} h(X_{ij})` for a square matrix `X` over an algebraic extension of a function
field, with no dependence on the size of `X` (no `r!` from the Leibniz formula). The proof is
local: at a nonarchimedean place `v`,
`|det X|_v ≤ max_σ ∏_i |X_{σ i, i}|_v ≤ ∏_{i,j} max(|X_{ij}|_v, 1)`, and the local-to-global
lemma `logHeight₁_le_sum_of_forall` sums this over the places of a finite extension containing
the entries.

* `logHeight₁_det_le`: over a field all of whose admissible absolute values are nonarchimedean.
* `absLogHeight_det_le`: for the absolute height on an algebraic extension `Kb` of `F`.

Author: `opus-zpl-s9v` (2026-12-26).
-/

namespace ZilberPinkLowDim.Infra.DetHeight

open ZilberPink.Infra.FFHeight Height AdmissibleAbsValues TauCeti

noncomputable section

section Field

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

omit [AdmissibleAbsValues K] in
/-- Local bound at a nonarchimedean absolute value:
`max(|det X|_v, 1) ≤ ∏_{i,j} max(|X_{ij}|_v, 1)`. -/
theorem local_det_le {r : ℕ} (v : AbsoluteValue K ℝ) (hna : IsNonarchimedean v)
    (X : Matrix (Fin r) (Fin r) K) :
    max (v X.det) 1 ≤ ∏ ij ∈ (Finset.univ : Finset (Fin r × Fin r)), max (v (X ij.1 ij.2)) 1 := by
  classical
  have hP1 : 1 ≤ ∏ ij ∈ (Finset.univ : Finset (Fin r × Fin r)), max (v (X ij.1 ij.2)) 1 :=
    Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  refine max_le ?_ hP1
  rw [Matrix.det_apply]
  refine (hna.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ => ?_)
  have hsm : v (Equiv.Perm.sign σ • ∏ i, X (σ i) i) = v (∏ i, X (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · rw [one_smul]
    · rw [Units.neg_smul, one_smul, map_neg_eq_map]
  rw [hsm, map_prod, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => ?_
  exact Finset.le_prod_max_one (Finset.mem_univ (σ i)) fun j => v (X j i)

/-- `h(det X) ≤ ∑_{i,j} h(X_{ij})` in a field with only nonarchimedean places. -/
theorem logHeight₁_det_le (hK : archAbsVal (K := K) = 0) {r : ℕ} (X : Matrix (Fin r) (Fin r) K) :
    logHeight₁ X.det ≤ ∑ i, ∑ j, logHeight₁ (X i j) := by
  classical
  have key := logHeight₁_le_sum_of_forall hK (Finset.univ : Finset (Fin r × Fin r)) (fun _ => 1)
    (fun ij => X ij.1 ij.2) X.det fun v hv => by
      simp only [pow_one]
      exact local_det_le v (isNonarchimedean v hv) X
  simp only [Nat.cast_one, one_mul] at key
  rwa [Fintype.sum_prod_type] at key

end Field

section Absolute

variable {k F Kb : Type*} [Field k] [Field F] [Field Kb] [Algebra k F] [Algebra k Kb]
  [Algebra F Kb] [IsScalarTower k F Kb] (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)
  [Algebra.IsAlgebraic F Kb]

/-- **Ultrametric determinant bound** for the absolute height:
`h(det X) ≤ ∑_{i,j} h(X_{ij})`, independently of the size of `X`. -/
theorem absLogHeight_det_le {r : ℕ} (X : Matrix (Fin r) (Fin r) Kb) :
    absLogHeight hF c hc X.det ≤ ∑ i, ∑ j, absLogHeight hF c hc (X i j) := by
  classical
  set E : IntermediateField F Kb :=
    IntermediateField.adjoin F (Set.range fun ij : Fin r × Fin r => X ij.1 ij.2) with hE
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have hmem : ∀ i j, X i j ∈ E := fun i j =>
    IntermediateField.subset_adjoin F _ ⟨(i, j), rfl⟩
  let X' : Matrix (Fin r) (Fin r) E := fun i j => ⟨X i j, hmem i j⟩
  have hX : X = X'.map E.val := by ext i j; rfl
  have hdet : X.det = ((X'.det : E) : Kb) := by
    rw [hX]; exact (RingHom.map_det (E.val : E →+* Kb) X').symm
  have hpos : (0 : ℝ) < Module.finrank F E := by exact_mod_cast Module.finrank_pos
  rw [hdet, absLogHeight_eq hF c hc E]
  have e3 : ∀ i j, absLogHeight hF c hc (X i j) =
      ffLogHeight (hF.finite_extension (E := E)) c hc (X' i j) / Module.finrank F E :=
    fun i j => absLogHeight_eq hF c hc E (X' i j)
  simp_rw [e3, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact @logHeight₁_det_le E _ (admissibleAbsValues (hF.finite_extension (E := E)) c hc)
    (archAbsVal_admissibleAbsValues _ c hc) r X'

end Absolute

end

end ZilberPinkLowDim.Infra.DetHeight
