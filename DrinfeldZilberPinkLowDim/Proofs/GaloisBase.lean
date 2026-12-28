module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCKummer
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC
public import DrinfeldZilberPinkLowDim.Proofs.ZL2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Task ZL-14: shared base of the Galois chain

Lemmas used by both `ZilberPinkLowDim.Proofs.Galois` and `ZilberPinkLowDim.Proofs.GaloisShort`
(moved out of `Galois.lean` so that `Galois.lean` can import `galois_short_relations_proof`):

* `evalAdd_comm_phiAG_self`: endomorphisms of a Drinfeld module commute with every `ψ_a`;
* `rowMap_mem_adjoin`: `f_b(y) ∈ K(y)` for a row `b`;
* `one_le_fullDeg`: `[K(x) : K] ≥ 1`;
* `degK_le_of_mem_adjoin`: `[k(z) : k] ≤ [K : k] [K(y) : K]` for `z ∈ K(y)`;
* `galois_lehmer_rowMap`: the Lehmer bound `ĥ(f_b(y)) ≥ c [K(y) : K]^{-κ}` from
  `H_BosserGalateau`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section GaloisBase

variable (G : ProdModule Fq Kb)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Endomorphisms of a Drinfeld module commute with every `ψ_a`. -/
theorem evalAdd_comm_phiAG_self (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) {b : ℕ → Kb}
    (hb : IsMorphG ψ ψ b) (a : Polynomial Fq) (z : Kb) :
    evalAdd (Fintype.card Fq) b (evalAdd (Fintype.card Fq) (phiAG ψ a) z) =
      evalAdd (Fintype.card Fq) (phiAG ψ a) (evalAdd (Fintype.card Fq) b z) := by
  have ha := SubmoduleLinear.isMorphG_phiAG ψ hs a
  obtain ⟨A, hA⟩ := hb.2.2.1
  obtain ⟨B, hB⟩ := ha.2.2.1
  rw [← evalAdd_addCompG_K hA hB z, ← evalAdd_addCompG_K hB hA z, isMorphG_endo_comm hb ha]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `f_b(y) ∈ K(y)` for a row `b` of a good field `K` (the coefficients of the endomorphisms
`b_j` lie in `K`). -/
theorem rowMap_mem_adjoin (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (lam : Fin G.cd.ℓ) (b : G.Idx lam → ℕ → Kb) (hb : IsRow G lam b) (y : Fin G.n → Kb) :
    rowMap G b y ∈ IntermediateField.adjoin K (Set.range y) := by
  classical
  unfold rowMap
  refine IntermediateField.sum_mem _ fun j _ => ?_
  unfold evalAdd
  set f : ℕ → Kb := fun i => algebraMap Kb Kb (b j i) * y j.1 ^ (Fintype.card Fq ^ i)
  have hf : ∀ i, f i ∈ IntermediateField.adjoin K (Set.range y) := by
    intro i
    have hbK : b j i ∈ K := hK.2.2 lam (b j) (hb j) i
    have h1 : b j i ∈ IntermediateField.adjoin K (Set.range y) :=
      IntermediateField.algebraMap_mem _ (⟨b j i, hbK⟩ : K)
    have h2 : y j.1 ∈ IntermediateField.adjoin K (Set.range y) :=
      IntermediateField.subset_adjoin _ _ ⟨j.1, rfl⟩
    simp only [f, Algebra.algebraMap_self, RingHom.id_apply]
    exact IntermediateField.mul_mem _ h1 (pow_mem h2 _)
  by_cases hs : (Function.support f).Finite
  · rw [finsum_eq_sum f hs]
    exact IntermediateField.sum_mem _ fun i _ => hf i
  · rw [finsum_of_infinite_support hs]
    exact IntermediateField.zero_mem _

omit [IsAlgClosed Kb] in
/-- `[K(x) : K] ≥ 1` (`x` is algebraic over `k`, so `K(x)/K` is finite). -/
theorem one_le_fullDeg (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} [Finite σ]
    (x : σ → Kb) : 1 ≤ fullDeg K x := by
  have hint : ∀ z ∈ Set.range x, IsIntegral K z := fun z _ =>
    (Algebra.IsIntegral.isIntegral (R := RatFunc Fq) z).tower_top
  have : Finite (Set.range x) := Set.finite_range x
  have := IntermediateField.finiteDimensional_adjoin hint
  exact Module.finrank_pos

omit [IsAlgClosed Kb] in
/-- `[k(z) : k] ≤ [K : k] [K(y) : K]` for `z ∈ K(y)` (used with `z = f_b(y)`, `rowMap_mem_adjoin`, in
the short relations step: `f_b(y)` has degree `≤ [K : k] D` over `k`). -/
theorem degK_le_of_mem_adjoin (K : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) K] {σ : Type*} [Finite σ] (y : σ → Kb) (z : Kb)
    (hz : z ∈ IntermediateField.adjoin K (Set.range y)) :
    degK (Fq := Fq) z ≤ Module.finrank (RatFunc Fq) K * fullDeg K y := by
  set L := IntermediateField.adjoin K (Set.range y)
  have hint : ∀ w ∈ Set.range y, IsIntegral K w := fun w _ =>
    (Algebra.IsIntegral.isIntegral (R := RatFunc Fq) w).tower_top
  have : Finite (Set.range y) := Set.finite_range y
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hint
  have : FiniteDimensional (RatFunc Fq) L := Module.Finite.trans K L
  have hmul : Module.finrank (RatFunc Fq) K * Module.finrank K L =
      Module.finrank (RatFunc Fq) L := Module.finrank_mul_finrank (RatFunc Fq) K L
  have hle : IntermediateField.adjoin (RatFunc Fq) {z} ≤ L.restrictScalars (RatFunc Fq) := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact hz
  have : FiniteDimensional (RatFunc Fq) (L.restrictScalars (RatFunc Fq)) := by
    exact this
  have h2 := IntermediateField.finrank_le_of_le_right hle
  unfold degK fullDeg
  rw [hmul]
  exact h2

/-- **Lehmer bound for `f_b(y)`** (the input of `galois_short_relations`): by `H_BosserGalateau`
and `degK (f_b y) ≤ [K : k] [K(y) : K]`, every row `b` with `f_b(y)` non-torsion has
`ĥ(f_b(y)) ≥ c [K(y) : K]^{-κ}`. -/
theorem galois_lehmer_rowMap (hBG : H_BosserGalateau Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (lam : Fin G.cd.ℓ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (y : Fin G.n → Kb) (b : G.Idx lam → ℕ → Kb), IsRow G lam b →
      ¬ IsTorsionPt (C := Kb) (G.cd.ψ lam) (rowMap G b y) →
        c * (fullDeg K y : ℝ) ^ (-κ) ≤
          ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (rowMap G b y) := by
  obtain ⟨c, κ, hc, hκ, hL⟩ := hBG (G.cd.ψ lam) (G.cd.ψ_s lam)
  have : FiniteDimensional (RatFunc Fq) K := hK.1
  set M : ℕ := Module.finrank (RatFunc Fq) K with hM
  have hM1 : 0 < M := Module.finrank_pos
  refine ⟨c * (M : ℝ) ^ (-κ), κ, by positivity, hκ, ?_⟩
  intro y b hb hnt
  set z := rowMap G b y with hz
  have hdeg : degK (Fq := Fq) z ≤ M * fullDeg K y :=
    degK_le_of_mem_adjoin K y z (rowMap_mem_adjoin G K hK lam b hb y)
  have hz1 : 0 < degK (Fq := Fq) z := by
    have : FiniteDimensional (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) {z}) :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral (R := RatFunc Fq) z)
    exact Module.finrank_pos
  have hD1 : 0 < fullDeg K y := one_le_fullDeg K y
  have h1 : ((M : ℝ) * (fullDeg K y : ℝ)) ^ (-κ) ≤ (degK (Fq := Fq) z : ℝ) ^ (-κ) :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hz1) (by exact_mod_cast hdeg) (by linarith)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] at h1
  calc c * (M : ℝ) ^ (-κ) * (fullDeg K y : ℝ) ^ (-κ)
      = c * ((M : ℝ) ^ (-κ) * (fullDeg K y : ℝ) ^ (-κ)) := by ring
    _ ≤ c * (degK (Fq := Fq) z : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_left h1 hc.le
    _ ≤ _ := hL z hnt

end GaloisBase

end

end ZilberPinkLowDim
