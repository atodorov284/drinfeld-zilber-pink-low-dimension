module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Inseparable degrees under a separable-plus-finite base extension (infrastructure for ZL-13)

Used for `exists_defField` in the proof of Corollary `cor:insep` of
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`.

For `K ⊆ Ω`, a finite extension `L / K` inside `Ω`, elements `t_i` separable over `K`,
`K_s = K(t)` and `F = K_s(L)`: `[K(x) : K]_insep ≤ [L : K] · [F(x) : F]_insep` for every point
`x` algebraic over `K`. Indeed `[K(x) : K]_i ≤ [F(x) : K]_i = [K_s : K]_i [F : K_s]_i [F(x) : F]_i`,
`[K_s : K]_i = 1` and `[F : K_s]_i ≤ [F : K_s] ≤ [L : K]`.
-/

namespace ZilberPinkLowDim.InsepTower

open IntermediateField

noncomputable section

/-- Monotonicity of `[E : K]_insep` in `E` for finite extensions. -/
theorem finInsepDegree_mono {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E₁ E₂ : IntermediateField K Ω} (h : E₁ ≤ E₂) [FiniteDimensional K E₂] :
    Field.finInsepDegree K E₁ ≤ Field.finInsepDegree K E₂ := by
  letI : Algebra E₁ E₂ := (IntermediateField.inclusion h).toAlgebra
  haveI : IsScalarTower K E₁ E₂ := IsScalarTower.of_algebraMap_eq' rfl
  haveI : FiniteDimensional K E₁ := Module.Finite.of_injective (IsScalarTower.toAlgHom K E₁ E₂).toLinearMap (RingHom.injective _)
  haveI : FiniteDimensional E₁ E₂ := Module.Finite.of_restrictScalars_finite K E₁ E₂
  rw [← Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K E₁ E₂]
  refine Nat.le_mul_of_pos_right _ ?_
  have := Field.finSepDegree_mul_finInsepDegree E₁ E₂
  rcases Nat.eq_zero_or_pos (Field.finInsepDegree E₁ E₂) with h0 | h0
  · rw [h0, mul_zero] at this
    exact absurd this.symm Module.finrank_pos.ne'
  · exact h0

/-- `[E : K]_insep ≤ [E : K]`. -/
theorem finInsepDegree_le_finrank (K E : Type*) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] : Field.finInsepDegree K E ≤ Module.finrank K E := by
  rw [← Field.finSepDegree_mul_finInsepDegree K E]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))

set_option maxHeartbeats 1000000 in
/-- **`[K(x) : K]_insep ≤ [L : K] · [F(x) : F]_insep`** for `F = K(t)(L)` with `t` separable over
`K`, `L / K` finite, and `x` algebraic. -/
theorem insep_le_mul {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (L : IntermediateField K Ω) [FiniteDimensional K L] {m : ℕ} (t : Fin m → Ω)
    (ht : ∀ i, IsSeparable K (t i)) {σ : Type*} [Finite σ] (x : σ → Ω) :
    Field.finInsepDegree K (adjoin K (Set.range x)) ≤ Module.finrank K L *
      Field.finInsepDegree (adjoin (adjoin K (Set.range t)) (L : Set Ω))
        (adjoin (adjoin (adjoin K (Set.range t)) (L : Set Ω)) (Set.range x)) := by
  classical
  set Ks := adjoin K (Set.range t)
  set F := adjoin Ks (L : Set Ω)
  set B := adjoin F (Set.range x)
  haveI : Algebra.IsSeparable K Ks := (isSeparable_adjoin_iff_isSeparable K _).2 (by
    rintro _ ⟨i, rfl⟩; exact ht i)
  haveI : FiniteDimensional K Ks := IntermediateField.finiteDimensional_adjoin fun _ _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) _).isIntegral
  haveI : Algebra.IsAlgebraic Ks Ω := Algebra.IsAlgebraic.tower_top (K := K) Ks
  have hrank : Module.rank Ks F ≤ Module.rank K L :=
    IntermediateField.adjoin_rank_le_of_isAlgebraic_right Ks L
  haveI : Module.Free Ks F := Module.Free.of_divisionRing _ _
  haveI : Module.Free K L := Module.Free.of_divisionRing _ _
  haveI : FiniteDimensional Ks F := Module.rank_lt_aleph0_iff.1
    (lt_of_le_of_lt hrank (Module.rank_lt_aleph0_iff.2 inferInstance))
  have hfin : Module.finrank Ks F ≤ Module.finrank K L :=
    Cardinal.toNat_le_toNat hrank (Module.rank_lt_aleph0 K L)
  haveI : IsScalarTower K F Ω := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.tower_top (K := K) F
  haveI : FiniteDimensional F B := IntermediateField.finiteDimensional_adjoin fun _ _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := F) _).isIntegral
  haveI : IsScalarTower K Ks B := IsScalarTower.of_algebraMap_eq' rfl
  have h1 := Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic K Ks B
  have h2 := Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic Ks F B
  have hKs : Field.finInsepDegree K Ks = 1 :=
    (isSeparable_iff_finInsepDegree_eq_one K Ks).1 inferInstance
  have hF : Field.finInsepDegree Ks F ≤ Module.finrank K L :=
    (finInsepDegree_le_finrank Ks F).trans hfin
  haveI : FiniteDimensional K F := Module.Finite.trans Ks F
  haveI : FiniteDimensional K B := Module.Finite.trans F B
  haveI : FiniteDimensional K (B.restrictScalars K) := inferInstanceAs (FiniteDimensional K B)
  have hAB : adjoin K (Set.range x) ≤ B.restrictScalars K := by
    rw [adjoin_le_iff]
    exact fun _ hy => subset_adjoin F _ hy
  have hA := finInsepDegree_mono hAB
  have hB : Field.finInsepDegree K (B.restrictScalars K) = Field.finInsepDegree K B := rfl
  rw [hB, ← h1, hKs, one_mul, ← h2] at hA
  calc _ ≤ _ := hA
    _ ≤ _ := Nat.mul_le_mul_right _ hF

end

end ZilberPinkLowDim.InsepTower
