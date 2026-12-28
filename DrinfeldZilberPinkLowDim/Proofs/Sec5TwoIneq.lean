module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneqB
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Unified.Varieties.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `lem:twoineq`

Task ZL-19, label `lem:twoineq` of `ZilberPinkLowDim.Sec5Draft` (frozen 2026-12-26). The two parts
are stated separately and `twoineq_proof` combines them. `twoineq_a` is proved (no `sorry`,
`opus-zpl-s5m`); `twoineq_b` is proved in `Sec5TwoIneqB` (`opus-zpl-s5n`).

## Proof route (manuscript, `lem:twoineq`)

(a) Both sides are continuous in `(C, Ψ)`, so reduce to rows over the `E_λ` and, by the
homogeneity `δ_X((c_j m_j)_j) = ∏ |c_j|^{r_λ(j)} δ_X(𝐦)` (`lem:polar`, fourth claim), to rows over
`B_λ`. If `f_Ψ|_X` is not generically finite both sides vanish. Otherwise put `X' = closure f_Ψ(X)`,
`μ = deg(X → X')`; then `Δ_X(CΨ) = μ Δ_{X'}(C)` and `Δ_X(ϖΨ) = μ Δ_{X'}(ϖ)`. On a graph model of
`X'`, `P_c ≤ ∑_i |c_i|^{r_λ} P_{e_i}` (pole orders), and expanding `∏_j P_{c_j}` with `P_{e_i}^2 = 0`
leaves at most `binom(s,d) d!` injective index maps.

(b) `f_{M'B} = f_{M'} ∘ f_B` for integral `M'`, field degrees multiply in the tower
`k̄(X) / k̄(X_B) / k̄(f_{M'})`, and both sides are continuous in `Ψ'`.

## Formalized route for (a)

No graph model and no `X' = closure f_Ψ(X)`: the divisor inequality `P_c ≤ ∑_a |c_a|^r P_{e_a}`
and the expansion with `P_{e_a}^2 = 0` are replaced by their field-degree forms on `X` itself.
For integral `C, Ψ`, `f_{(CΨ)_j} = ∑_a ψ_{C_{ja}} ∘ f_{Ψ_a}` (`rowPolyB_sumT`,
`toFun_rowPolyB_endSmul`), `GenDegMultilin.genDeg_sum_le` expands `Δ_X(CΨ)` over index maps `σ`,
a term with two equal rows vanishes (`genDeg_eq_zero_of_toFun_eq`), and an injective term is
`∏_j deg ψ_{C_{jσ(j)}} · Δ_X(Ψ_σ) ≤ ∏_j |C_{jσ(j)}|^r Δ_X(Ψ_σ)` (`genDeg_endSmul_le`). Scaling
(`deltaE_mul_le`) and density with `continuity_gen` (`deltaExt_mul_le`) give the bound over the
`E_{λ,∞}`; there are at most `s!/(s-d)! = binom(s,d) d!` injective `σ`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section


/-! ## Part (a): helpers (`opus-zpl-s5m`)

Elementary route. For integral `C, Ψ`, `f_{(CΨ)_j} = ∑_a ψ_{C_{ja}} ∘ f_{Ψ_a}`; the multilinear
expansion `GenDegMultilin.genDeg_sum_le` (the field-degree form of `P_c ≤ ∑_a |c_a|^r P_{e_a}`)
reduces `Δ_X(CΨ)` to the terms `Δ_X(ψ_{C_{jσ(j)}} ∘ f_{Ψ_{σ(j)}})_j`. A term vanishes if two rows
`σ(j) = σ(j')` coincide (`P_{e_a}^2 = 0`), and otherwise equals
`∏_j deg ψ_{C_{jσ(j)}} · Δ_X(Ψ_σ) ≤ ∏_j |C_{jσ(j)}|^r Δ_X(Ψ_σ)` (`PolarScaling.genDeg_aeval`). -/

section TwoIneqA

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem zero_mem_endDiffsT (lam : Fin G.cd.ℓ) : (0 : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  ⟨0, isMorphG_zero_self _ (G.cd.ψ_s lam), rfl⟩

theorem endoOf_zeroT (lam : Fin G.cd.ℓ) : endoOf G lam 0 = 0 :=
  funext fun e => morph_eq_zero_of_diff _
    (Sec5PolarProof.endoOf_spec G lam (zero_mem_endDiffsT G lam)).1
    (Sec5PolarProof.endoOf_spec G lam (zero_mem_endDiffsT G lam)).2 e

theorem rowPolyB_zeroT {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ} :
    rowPolyB G β (fun _ : BIdx G β lam => (0 : Kb)) = 0 := by
  unfold rowPolyB
  simp [endoOf_zeroT]

theorem sum_mem_endDiffsT (lam : Fin G.cd.ℓ) {κ : Type*} (s : Finset κ) (w : κ → Kb)
    (hw : ∀ a, w a ∈ endDiffs (G.cd.ψ lam)) : ∑ a ∈ s, w a ∈ endDiffs (G.cd.ψ lam) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_mem_endDiffsT G lam
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact endDiffs_add' (hw a) ih

theorem rowPolyB_sumT {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ} {κ : Type*}
    (s : Finset κ) (w : κ → BIdx G β lam → Kb) (hw : ∀ a i, w a i ∈ endDiffs (G.cd.ψ lam)) :
    rowPolyB G β (fun i => ∑ a ∈ s, w a i) = ∑ a ∈ s, rowPolyB G β (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact rowPolyB_zeroT G β
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact Sec5PolarProof.rowPolyB_add G β (w a) (fun i => ∑ b ∈ s, w b i) (hw a)
      (fun i => sum_mem_endDiffsT G lam s _ fun b => hw b i)

/-- The additive polynomial `∑_{e ≤ A} b_e X^{q^e}` of `ψ_{λ,x}`, `b = endoOf x`. -/
def endoPoly (lam : Fin G.cd.ℓ) (x : Kb) (A : ℕ) : Polynomial Kb :=
  ∑ e ∈ Finset.range (A + 1),
    Polynomial.C (endoOf G lam x e) * Polynomial.X ^ (Fintype.card Fq ^ e)

theorem aeval_endoPoly {Ω : Type*} [Field Ω] [Algebra Kb Ω] (lam : Fin G.cd.ℓ) {x : Kb} {A : ℕ}
    (hA : ∀ e, A < e → endoOf G lam x e = 0) (t : Ω) :
    Polynomial.aeval t (endoPoly G lam x A) = evalAdd (Fintype.card Fq) (endoOf G lam x) t := by
  rw [DenisAxSchanuel.evalAdd_eq_sum hA]
  unfold endoPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

/-- `q^{deg_τ ψ_x} ≤ |x|^r`, with `deg_τ ψ_x = sup {e : b_e ≠ 0}`. -/
theorem pow_sSup_le_absE (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hx0 : x ≠ 0) :
    (Fintype.card Fq : ℝ) ^ sSup {e : ℕ | endoOf G lam x e ≠ 0} ≤
      absE (G.E lam) x ^ (G.cd.ψ lam).r := by
  obtain ⟨hmor, h0⟩ := Sec5PolarProof.endoOf_spec G lam hx
  set S := {e : ℕ | endoOf G lam x e ≠ 0} with hS
  have hne : S.Nonempty := ⟨0, by simp [S, h0, hx0]⟩
  obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam hx
  have hbdd : BddAbove S := ⟨A, fun e he => by
    by_contra h
    exact he (hA e (by omega))⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  have htop : ∀ i, sSup S < i → endoOf G lam x i = 0 := fun i hi => by
    by_contra h
    have := le_csSup hbdd (show i ∈ S from h)
    omega
  have h1 := Infra.EndoHeight.card_pow_le_absE_pow (G.cd.ψ lam) hmor htop hmem
  rwa [h0] at h1

theorem natDegree_endoPoly_le (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hx0 : x ≠ 0) (A : ℕ) :
    ((endoPoly G lam x A).natDegree : ℝ) ≤ absE (G.E lam) x ^ (G.cd.ψ lam).r := by
  obtain ⟨B, hB⟩ := PolarScaling.endoOf_finite G lam hx
  have hbdd : BddAbove {e : ℕ | endoOf G lam x e ≠ 0} := ⟨B, fun e he => by
    by_contra h
    exact he (hB e (by omega))⟩
  have h1 : (endoPoly G lam x A).natDegree ≤
      Fintype.card Fq ^ sSup {e : ℕ | endoOf G lam x e ≠ 0} := by
    unfold endoPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ => ?_
    by_cases he : endoOf G lam x e = 0
    · rw [he, map_zero, zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      exact Nat.pow_le_pow_right Fintype.card_pos (le_csSup hbdd he)
  exact (Nat.cast_le.mpr h1).trans (by exact_mod_cast pow_sSup_le_absE G lam hx hx0)

theorem natDegree_endoPoly_pos (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hx0 : x ≠ 0) (A : ℕ) : 0 < (endoPoly G lam x A).natDegree := by
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hcoeff : (endoPoly G lam x A).coeff 1 = x := by
    unfold endoPoly
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul_X_pow, pow_zero, if_pos rfl]
      exact (Sec5PolarProof.endoOf_spec G lam hx).2
    · intro e _ he
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h
      have : 1 < Fintype.card Fq ^ e := Nat.one_lt_pow he hq
      omega
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos A)) h
  have : (endoPoly G lam x A).coeff 1 ≠ 0 := by rw [hcoeff]; exact hx0
  exact lt_of_lt_of_le one_pos (Polynomial.le_natDegree_of_ne_zero this)

/-- `f_{x b} = ψ_x ∘ f_b` in `k̄(X)` for `x ∈ R_λ` and an integral row `b`. -/
theorem toFun_rowPolyB_endSmul {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ}
    (b : BIdx G β lam → Kb) (hb : ∀ i, b i ∈ endDiffs (G.cd.ψ lam)) {x : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) {A : ℕ} (hA : ∀ e, A < e → endoOf G lam x e = 0) :
    toFun X (rowPolyB G β (fun i => x * b i)) =
      Polynomial.aeval (toFun X (rowPolyB G β b)) (endoPoly G lam x A) := by
  have hfin := fun i => PolarScaling.endoOf_finite G lam (hb i)
  have hxb : ∀ i, x * b i ∈ endDiffs (G.cd.ψ lam) := fun i => (endoOf_mul G lam hx (hb i)).1
  rw [PolarScaling.toFun_rowPolyB_eq G X β b hfin,
    PolarScaling.toFun_rowPolyB_eq G X β _ (fun i => PolarScaling.endoOf_finite G lam (hxb i)),
    aeval_endoPoly G lam hA]
  haveI : CharP (funField X) (ringChar Fq) :=
    ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb (funField X)
  let F : funField X →+ funField X :=
    { toFun := evalAdd (Fintype.card Fq) (endoOf G lam x)
      map_zero' := by
        have h := ZilberPink.Infra.evalAdd_add_of_supp (Fq := Fq) (Ω := funField X) hA 0 0
        rw [add_zero] at h
        exact left_eq_add.1 h
      map_add' := ZilberPink.Infra.evalAdd_add_of_supp (Fq := Fq) (Ω := funField X) hA }
  change _ = F _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(endoOf_mul G lam hx (hb i)).2]
  exact PointClosureProof.evalAdd_addCompG' ⟨A, hA⟩ (hfin i) _

/-- `Δ_X(ψ_{x_j} ∘ f_{b_j})_j ≤ ∏_j |x_j|^{r} Δ_X(f_{b_j})_j` for `x_j ∈ R_λ` and integral rows. -/
theorem genDeg_endSmul_le {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb))
    (hX : IsIrred X) {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) (x : ι → Kb) (b : ∀ j, BIdx G β (blk j) → Kb)
    (hx : ∀ j, x j ∈ endDiffs (G.cd.ψ (blk j))) (hb : ∀ j i, b j i ∈ endDiffs (G.cd.ψ (blk j))) :
    (genDeg X (fun j => rowPolyB G β (fun i => x j * b j i)) : ℝ) ≤
      (∏ j, absE (G.E (blk j)) (x j) ^ (G.cd.ψ (blk j)).r) *
        genDeg X (fun j => rowPolyB G β (b j)) := by
  have hR0 : 0 ≤ (∏ j, absE (G.E (blk j)) (x j) ^ (G.cd.ψ (blk j)).r) *
      (genDeg X (fun j => rowPolyB G β (b j)) : ℝ) :=
    mul_nonneg (Finset.prod_nonneg fun j _ => pow_nonneg (absE_nonneg _ _) _) (Nat.cast_nonneg _)
  by_cases h0 : ∃ j, x j = 0
  · obtain ⟨j, hj⟩ := h0
    have hz : (fun j' => rowPolyB G β (fun i => x j' * b j' i)) =
        Function.update (fun j' => rowPolyB G β (fun i => x j' * b j' i)) j 0 := by
      refine (Function.update_eq_self_iff.mpr ?_).symm
      simp only [hj, zero_mul]
      exact (rowPolyB_zeroT G β).symm
    rw [hz, GenDegMultilin.genDeg_update_zero X hX hι, Nat.cast_zero]
    exact hR0
  push_neg at h0
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  choose A hA using fun j => PolarScaling.endoOf_finite G (blk j) (hx j)
  set e := Fintype.equivFinOfCardEq hι
  have key := PolarScaling.genDeg_aeval X hX (fun k => rowPolyB G β (b (e.symm k)))
    (fun k => rowPolyB G β (fun i => x (e.symm k) * b (e.symm k) i))
    (fun k => endoPoly G (blk (e.symm k)) (x (e.symm k)) (A (e.symm k)))
    (fun k => natDegree_endoPoly_pos G _ (hx _) (h0 _) _)
    (fun k => toFun_rowPolyB_endSmul G X β _ (hb _) (hx _) (hA _))
  rw [← GenDegMultilin.genDeg_reindex X e.symm (fun j => rowPolyB G β (fun i => x j * b j i)), key,
    GenDegMultilin.genDeg_reindex X e.symm (fun j => rowPolyB G β (b j)), Nat.cast_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Nat.cast_prod, ← e.symm.prod_comp (fun j => absE (G.E (blk j)) (x j) ^ (G.cd.ψ (blk j)).r)]
  exact Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _)
    fun k _ => natDegree_endoPoly_le G _ (hx _) (h0 _) _

/-- Injectivity of `j ↦ (λ(j), σ(j))`: the rows `σ(j)` of `Ψ` are pairwise distinct. -/
def RowInj {ι : Type} {S : Fin G.cd.ℓ → ℕ} (blk : ι → Fin G.cd.ℓ)
    (σ : ∀ j, Fin (S (blk j))) : Prop :=
  Function.Injective fun j => (⟨blk j, σ j⟩ : Σ lam, Fin (S lam))

open Classical in
/-- **Integral case of `lem:twoineq`(a)**:
`Δ_X(CΨ) ≤ ∑_{σ injective} ∏_j |C_{jσ(j)}|^{r} Δ_X(Ψ_σ)`. -/
theorem normDeg_mul_le {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    {S : Fin G.cd.ℓ → ℕ} (CI : ∀ j, Fin (S (blk j)) → Kb)
    (ΨI : ∀ lam, Fin (S lam) → BIdx G β lam → Kb)
    (hC : ∀ j a, CI j a ∈ endDiffs (G.cd.ψ (blk j)))
    (hΨ : ∀ lam a i, ΨI lam a i ∈ endDiffs (G.cd.ψ lam)) :
    (normDeg G β X blk (fun j i => ∑ a, CI j a * ΨI (blk j) a i) : ℝ) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : (∀ j, Fin (S (blk j))) => RowInj G blk σ),
        (∏ j, absE (G.E (blk j)) (CI j (σ j)) ^ (G.cd.ψ (blk j)).r) *
          normDeg G β X blk (fun j i => ΨI (blk j) (σ j) i) := by
  unfold normDeg
  have hrow : (fun j => rowPolyB G β (fun i => ∑ a, CI j a * ΨI (blk j) a i)) =
      fun j => ∑ a, rowPolyB G β (fun i => CI j a * ΨI (blk j) a i) :=
    funext fun j => rowPolyB_sumT G β Finset.univ _
      (fun a i => (endoOf_mul G _ (hC j a) (hΨ _ a i)).1)
  rw [hrow]
  have h1 := GenDegMultilin.genDeg_sum_le X hX hι
    (fun j a => rowPolyB G β (fun i => CI j a * ΨI (blk j) a i))
  refine (Nat.cast_le.mpr h1).trans ?_
  rw [Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : (∀ j, Fin (S (blk j))) => RowInj G blk σ)]
  have hnon : ∑ σ ∈ Finset.univ.filter (fun σ : (∀ j, Fin (S (blk j))) => ¬ RowInj G blk σ),
      (genDeg X (fun j => rowPolyB G β (fun i => CI j (σ j) * ΨI (blk j) (σ j) i)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hσ' := (Finset.mem_filter.mp hσ).2
    obtain ⟨j, j', hjj, hne⟩ := Function.not_injective_iff.mp hσ'
    set B : (Σ lam, Fin (S lam)) → MvPolynomial (Fin N) Kb :=
      fun r => rowPolyB G β (fun i : BIdx G β r.1 => ΨI r.1 r.2 i)
    have hzero : genDeg X (fun j => rowPolyB G β (fun i => ΨI (blk j) (σ j) i)) = 0 :=
      GenDegMultilin.genDeg_eq_zero_of_toFun_eq X hX hι
        (fun j => B ⟨blk j, σ j⟩) hne (by intro _; exact congrArg (toFun X) (congrArg B hjj))
    have := genDeg_endSmul_le G β X hX hι blk (fun j => CI j (σ j))
      (fun j i => ΨI (blk j) (σ j) i) (fun j => hC j _) (fun j i => hΨ _ _ i)
    rw [hzero, Nat.cast_zero, mul_zero] at this
    exact le_antisymm this (Nat.cast_nonneg _)
  rw [hnon, add_zero]
  exact Finset.sum_le_sum fun σ _ => genDeg_endSmul_le G β X hX hι blk (fun j => CI j (σ j))
    (fun j i => ΨI (blk j) (σ j) i) (fun j => hC j _) (fun j i => hΨ _ _ i)

/-- A clearing of a finite family of elements of `E_λ`. -/
theorem exists_clearing_vec (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) {κ : Type*} [Fintype κ]
    (x : κ → G.E lam) :
    ∃ c : Polynomial Fq, c ≠ 0 ∧ ∀ k, polyToK c * (x k : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel _ (G.cd.ψ_s _)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨c, hc0, hc⟩ := exists_integral_multiples (Polynomial Fq) (RatFunc Fq)
    (Finset.univ.image x)
  refine ⟨c, hc0, fun k => ?_⟩
  have hint := (isIntegral_iff_elem _ (algebraMap (Polynomial Fq) (G.E lam) c * x k)).mp (by
    rw [← Algebra.smul_def]; exact hc _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  exact hmax lam _ (algebraMap (Polynomial Fq) (G.E lam) c * x k).2 hint

/-- A single clearing of all entries of a blockwise matrix over the `E_λ`. -/
theorem exists_clearing_mat (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    {S : Fin G.cd.ℓ → ℕ} (ΨE : ∀ lam, Fin (S lam) → BIdx G β lam → G.E lam) :
    ∃ α : Polynomial Fq, α ≠ 0 ∧
      ∀ lam a i, polyToK α * (ΨE lam a i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  classical
  choose c hc0 hc using fun lam => exists_clearing_vec G hmax lam
    (fun p : Fin (S lam) × BIdx G β lam => ΨE lam p.1 p.2)
  refine ⟨∏ lam, c lam, Finset.prod_ne_zero_iff.mpr fun lam _ => hc0 lam, fun lam a i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ lam), mul_comm (c lam), map_mul,
    mul_assoc]
  exact (endoOf_polySmul G lam _ (hc lam (a, i))).1

theorem absApow_mul (lam : Fin G.cd.ℓ) {a b : Polynomial Fq} (ha : a ≠ 0) (hb : b ≠ 0) :
    absApow G lam (a * b) = absApow G lam a * absApow G lam b := by
  unfold absApow
  rw [Polynomial.natDegree_mul ha hb, mul_add, pow_add]

open Classical in
/-- **`lem:twoineq`(a) for rows over the `E_λ`**, before taking the maximum over `σ`:
`δ_X(CΨ) ≤ ∑_{σ injective} ∏_j |C_{jσ(j)}|^{r} δ_X(Ψ_σ)`. -/
theorem deltaE_mul_le (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) {S : Fin G.cd.ℓ → ℕ}
    (CE : ∀ j, Fin (S (blk j)) → G.E (blk j)) (ΨE : ∀ lam, Fin (S lam) → BIdx G β lam → G.E lam) :
    deltaE G β X blk (fun j i => ∑ a, CE j a * ΨE (blk j) a i) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : (∀ j, Fin (S (blk j))) => RowInj G blk σ),
        (∏ j, absEAbv G (blk j) (CE j (σ j)) ^ (G.cd.ψ (blk j)).r) *
          deltaE G β X blk (fun j i => ΨE (blk j) (σ j) i) := by
  choose c hc0 hc using fun j => exists_clearing_vec G hmax (blk j) (CE j)
  obtain ⟨α, hα0, hα⟩ := exists_clearing_mat G hmax β ΨE
  set CI : ∀ j, Fin (S (blk j)) → Kb := fun j a => polyToK (c j) * (CE j a : Kb) with hCI
  set ΨI : ∀ lam, Fin (S lam) → BIdx G β lam → Kb :=
    fun lam a i => polyToK α * (ΨE lam a i : Kb) with hΨI
  have hrows : ∀ j i, polyToK (α * c j) *
      (((∑ a, CE j a * ΨE (blk j) a i : G.E (blk j))) : Kb) = ∑ a, CI j a * ΨI (blk j) a i := by
    intro j i
    rw [IntermediateField.coe_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hCI, hΨI, IntermediateField.coe_mul, map_mul]
    ring
  have hclr : IsClearing G β blk (fun j i => ∑ a, CE j a * ΨE (blk j) a i) fun j => α * c j :=
    fun j => ⟨mul_ne_zero hα0 (hc0 j), fun i => by
      rw [hrows]
      exact sum_mem_endDiffsT G _ _ _ fun a =>
        (endoOf_mul G _ (hc j a) (hα (blk j) a i)).1⟩
  rw [deltaE_eq_of_clearing G β X hX hι blk _ _ hclr]
  have hnum : normDeg G β X blk (fun j i => polyToK (α * c j) *
      (((∑ a, CE j a * ΨE (blk j) a i : G.E (blk j))) : Kb)) =
      normDeg G β X blk (fun j i => ∑ a, CI j a * ΨI (blk j) a i) := by
    unfold normDeg
    congr 1
    funext j
    congr 1
    funext i
    exact hrows j i
  rw [hnum]
  have hmain := normDeg_mul_le G β X hX hι blk CI ΨI hc (fun lam a i => hα lam a i)
  -- each `σ`-term
  set Pα : ℝ := ∏ _j : ι, absApow G (blk _j) α with hPα
  have hσ : ∀ σ : (∀ j, Fin (S (blk j))),
      (∏ j, absE (G.E (blk j)) (CI j (σ j)) ^ (G.cd.ψ (blk j)).r) *
        (normDeg G β X blk (fun j i => ΨI (blk j) (σ j) i) : ℝ) =
      (∏ j, absApow G (blk j) (c j)) * Pα *
        ((∏ j, absEAbv G (blk j) (CE j (σ j)) ^ (G.cd.ψ (blk j)).r) *
          deltaE G β X blk (fun j i => ΨE (blk j) (σ j) i)) := by
    intro σ
    have hclrσ : IsClearing G β blk (fun j i => ΨE (blk j) (σ j) i) fun _ => α :=
      fun j => ⟨hα0, fun i => hα _ _ i⟩
    rw [deltaE_eq_of_clearing G β X hX hι blk _ _ hclrσ]
    have hP : 0 < ∏ _j : ι, absApow G (blk _j) α := absApow_prod_pos G blk fun _ => α
    have habs : ∀ j, absE (G.E (blk j)) (CI j (σ j)) ^ (G.cd.ψ (blk j)).r =
        absApow G (blk j) (c j) * absEAbv G (blk j) (CE j (σ j)) ^ (G.cd.ψ (blk j)).r := by
      intro j
      rw [hCI]
      dsimp only
      rw [absE_polyToK_mul G (blk j) (hc0 j), mul_pow]
      congr 1
      unfold absApow
      rw [← pow_mul, mul_comm]
    simp only [habs, Finset.prod_mul_distrib]
    rw [← hPα] at hP ⊢
    field_simp
    rfl
  have hden : ∏ j, absApow G (blk j) (α * c j) = Pα * ∏ j, absApow G (blk j) (c j) := by
    rw [hPα, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => absApow_mul G _ hα0 (hc0 j)
  have hPα0 : 0 < Pα := absApow_prod_pos G blk fun _ => α
  have hPc0 : 0 < ∏ j, absApow G (blk j) (c j) := absApow_prod_pos G blk c
  rw [hden, div_le_iff₀ (mul_pos hPα0 hPc0)]
  refine hmain.trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hσ σ]
  ring

theorem denseRange_coeE (lam : Fin G.cd.ℓ) : DenseRange (coeE G (lam := lam)) := by
  refine Metric.denseRange_iff.mpr fun z r hr => ?_
  obtain ⟨e, he⟩ := exists_coeE_near G z hr
  exact ⟨e, by rw [dist_eq_norm]; exact he⟩

theorem deltaE_nonneg {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {ι : Type}
    [Fintype ι] (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) :
    0 ≤ deltaE G β X blk m := by
  unfold deltaE
  exact div_nonneg (Nat.cast_nonneg _) (absApow_prod_pos G blk _).le

theorem deltaExt_nonneg (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    {ι : Type} [Fintype ι] (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m : ∀ j, BIdx G β (blk j) → Einf G (blk j)) : 0 ≤ deltaExt G β X blk m := by
  obtain ⟨-, hcont, hext, -⟩ := continuity_gen G hG hmax β X hX hd hι blk
  refine (denseRange_coeRowsB G β blk).induction_on (p := fun m => 0 ≤ deltaExt G β X blk m) m
    (isClosed_le continuous_const hcont) fun m => ?_
  rw [hext]
  exact deltaE_nonneg G β X blk m

/-- The rows `{(λ(j), σ(j))}` of `Ψ` chosen by `σ`. -/
def rowSet {ι : Type} [Fintype ι] {S : Fin G.cd.ℓ → ℕ} (blk : ι → Fin G.cd.ℓ)
    (σ : ∀ j, Fin (S (blk j))) : Finset (Σ lam, Fin (S lam)) :=
  Finset.univ.image fun j => (⟨blk j, σ j⟩ : Σ lam, Fin (S lam))

theorem card_rowSet {ι : Type} [Fintype ι] {S : Fin G.cd.ℓ → ℕ} (blk : ι → Fin G.cd.ℓ)
    (σ : ∀ j, Fin (S (blk j))) (hσ : RowInj G blk σ) :
    (rowSet G blk σ).card = Fintype.card ι := by
  classical
  unfold rowSet
  rw [Finset.card_image_of_injective _ hσ, Finset.card_univ]

/-- `ι ≃ rowSet σ` for injective `σ`. -/
noncomputable def rowSetEquiv {ι : Type} [Fintype ι] {S : Fin G.cd.ℓ → ℕ} (blk : ι → Fin G.cd.ℓ)
    (σ : ∀ j, Fin (S (blk j))) (hσ : RowInj G blk σ) : ι ≃ rowSet G blk σ :=
  Equiv.ofBijective (fun j => ⟨⟨blk j, σ j⟩, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    ⟨fun j j' h => hσ (congrArg Subtype.val h), fun ⟨r, hr⟩ => by
      classical
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨j, rfl⟩⟩

/-- `δ_X(Ψ_σ)` computed with the index set `rowSet σ` (as in `deltaS`). -/
theorem deltaE_rowSet (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (X : Set (Fin N → Kb)) (hX : IsIrred X) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ) {S : Fin G.cd.ℓ → ℕ}
    (ΨE : ∀ lam, Fin (S lam) → BIdx G β lam → G.E lam) (σ : ∀ j, Fin (S (blk j)))
    (hσ : RowInj G blk σ) :
    deltaE G β X blk (fun j i => ΨE (blk j) (σ j) i) =
      deltaE G β X (ι := rowSet G blk σ) (fun r => r.1.1) (fun r i => ΨE r.1.1 r.1.2 i) := by
  obtain ⟨α, hα0, hα⟩ := exists_clearing_mat G hmax β ΨE
  have hcard : Fintype.card (rowSet G blk σ) = vdim X := by
    rw [Fintype.card_coe, card_rowSet G blk σ hσ, hι]
  rw [deltaE_eq_of_clearing G β X hX hι blk _ (fun _ => α) (fun j => ⟨hα0, fun i => hα _ _ i⟩),
    deltaE_eq_of_clearing G β X hX hcard (fun r => r.1.1) _ (fun _ => α)
      (fun r => ⟨hα0, fun i => hα _ _ i⟩)]
  set e := rowSetEquiv G blk σ hσ
  congr 1
  · unfold normDeg
    rw [← GenDegMultilin.genDeg_reindex X e]
    congr 2
  · rw [← e.prod_comp]
    exact Finset.prod_congr rfl fun j _ => rfl

open Classical in
/-- `lem:twoineq`(a) over the `E_{λ,∞}`, before taking the maximum over `σ`. -/
theorem deltaExt_mul_le (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X)
    (blk : ι → Fin G.cd.ℓ) {S : Fin G.cd.ℓ → ℕ} (C : ∀ j, Fin (S (blk j)) → Einf G (blk j))
    (Ψ : BMat G β S) :
    deltaExt G β X blk (mulRows G C Ψ) ≤
      ∑ σ : {σ : (∀ j, Fin (S (blk j))) // RowInj G blk σ},
        (∏ j, ‖C j (σ.1 j)‖ ^ (G.cd.ψ (blk j)).r) *
          deltaExt G β X (ι := rowSet G blk σ.1) (fun r => r.1.1) (fun r i => Ψ r.1.1 r.1.2 i) := by
  obtain ⟨-, hcont, hext, -⟩ := continuity_gen G hG hmax β X hX hd hι blk
  have hcontσ : ∀ σ : (∀ j, Fin (S (blk j))), RowInj G blk σ →
      Continuous fun Ψ : BMat G β S =>
        deltaExt G β X (ι := rowSet G blk σ) (fun r => r.1.1) (fun r i => Ψ r.1.1 r.1.2 i) := by
    intro σ hσ
    have hcard : Fintype.card (rowSet G blk σ) = vdim X := by
      rw [Fintype.card_coe, card_rowSet G blk σ hσ, hι]
    obtain ⟨-, hc, -, -⟩ := continuity_gen G hG hmax β X hX hd hcard (fun r => r.1.1)
    exact hc.comp (continuous_pi fun r => continuous_pi fun i =>
      (continuous_apply i).comp ((continuous_apply r.1.2).comp (continuous_apply r.1.1)))
  let e : ((∀ j, Fin (S (blk j)) → G.E (blk j)) × (∀ lam, Fin (S lam) → BIdx G β lam → G.E lam)) →
      ((∀ j, Fin (S (blk j)) → Einf G (blk j)) × BMat G β S) :=
    fun p => (fun j a => coeE G (p.1 j a), fun lam a i => coeE G (p.2 lam a i))
  have hdense : DenseRange e :=
    (DenseRange.piMap fun j => DenseRange.piMap fun a => denseRange_coeE G _).prodMap
      (DenseRange.piMap fun lam => DenseRange.piMap fun a => DenseRange.piMap fun i =>
        denseRange_coeE G _)
  refine hdense.induction_on (p := fun p => deltaExt G β X blk (mulRows G p.1 p.2) ≤
      ∑ σ : {σ : (∀ j, Fin (S (blk j))) // RowInj G blk σ},
        (∏ j, ‖p.1 j (σ.1 j)‖ ^ (G.cd.ψ (blk j)).r) *
          deltaExt G β X (ι := rowSet G blk σ.1) (fun r => r.1.1)
            (fun r i => p.2 r.1.1 r.1.2 i)) (C, Ψ) ?_ ?_
  · refine isClosed_le ?_ ?_
    · refine hcont.comp (continuous_pi fun j => continuous_pi fun i =>
        continuous_finsetSum _ fun a _ => ?_)
      have h1 : Continuous fun p : (∀ j, Fin (S (blk j)) → Einf G (blk j)) × BMat G β S =>
          p.1 j a := (continuous_apply a).comp ((continuous_apply j).comp continuous_fst)
      have h2 : Continuous fun p : (∀ j, Fin (S (blk j)) → Einf G (blk j)) × BMat G β S =>
          p.2 (blk j) a i := (continuous_apply i).comp ((continuous_apply a).comp
            ((continuous_apply (blk j)).comp continuous_snd))
      exact h1.mul h2
    · refine continuous_finsetSum _ fun σ _ => ?_
      refine (continuous_finsetProd _ fun j _ => ?_).mul ?_
      · exact (((continuous_apply (σ.1 j)).comp ((continuous_apply j).comp
          continuous_fst)).norm).pow _
      · exact (hcontσ σ.1 σ.2).comp continuous_snd
  · rintro ⟨CE, ΨE⟩
    have hmul : mulRows G (e (CE, ΨE)).1 (e (CE, ΨE)).2 =
        coeRows G β blk (fun j i => ∑ a, CE j a * ΨE (blk j) a i) := by
      funext j i
      simp only [mulRows, coeRows, e]
      change _ = coeEHom G (blk j) _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul]
      rfl
    rw [hmul, hext]
    refine (deltaE_mul_le G hmax β X hX hι blk CE ΨE).trans (le_of_eq ?_)
    rw [Finset.sum_subtype (p := fun σ : (∀ j, Fin (S (blk j))) => RowInj G blk σ) _
      (fun σ => by simp)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hσ' := σ.2
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp only [e]
      rw [norm_coeE]
      rfl
    · have hcard : Fintype.card (rowSet G blk σ.1) = vdim X := by
        rw [Fintype.card_coe, card_rowSet G blk σ.1 hσ', hι]
      obtain ⟨-, -, hextσ, -⟩ := continuity_gen G hG hmax β X hX hd hcard (fun r => r.1.1)
      rw [deltaE_rowSet G hmax β X hX hι blk ΨE σ.1 hσ']
      exact (hextσ _).symm

end TwoIneqA

/-- **`lem:twoineq`(a)**. -/
theorem twoineq_a {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (_hG : IsNormalized G) (_hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (_hX : IsIrred X) (_hd : 1 ≤ vdim X) :
    ∀ (s : ℕ) (S : Fin G.cd.ℓ → ℕ), IsSplit G β s S → vdim X ≤ s →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (C : ∀ j, Fin (S (blk j)) → Einf G (blk j)) (Ψ : BMat G β S),
        deltaExt G β X blk (mulRows G C Ψ) ≤
          (s.choose (vdim X) * (vdim X).factorial : ℝ) *
            (∏ j, rowNorm G (C j) ^ (G.cd.ψ (blk j)).r) * deltaS G β X (vdim X) Ψ := by
  intro s S hS _hds ι _ hι blk C Ψ
  classical
  have pre := deltaExt_mul_le G _hG _hmax β X _hX _hd hι blk C Ψ
  set B : ℝ := (∏ j, rowNorm G (C j) ^ (G.cd.ψ (blk j)).r) * deltaS G β X (vdim X) Ψ with hB
  have hrow0 : ∀ j, 0 ≤ rowNorm G (C j) := fun j => Real.iSup_nonneg fun a => norm_nonneg _
  have hJnonneg : ∀ J : {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim X},
      0 ≤ deltaExt G β X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2) := fun J =>
    deltaExt_nonneg G _hG _hmax β X _hX _hd (by rw [Fintype.card_coe, J.2]) _ _
  have hS0 : 0 ≤ deltaS G β X (vdim X) Ψ := Real.iSup_nonneg hJnonneg
  have hP0 : 0 ≤ ∏ j, rowNorm G (C j) ^ (G.cd.ψ (blk j)).r :=
    Finset.prod_nonneg fun j _ => pow_nonneg (hrow0 j) _
  have hterm : ∀ σ : {σ : (∀ j, Fin (S (blk j))) // RowInj G blk σ},
      (∏ j, ‖C j (σ.1 j)‖ ^ (G.cd.ψ (blk j)).r) *
        deltaExt G β X (ι := rowSet G blk σ.1) (fun r => r.1.1) (fun r i => Ψ r.1.1 r.1.2 i) ≤
        B := by
    intro σ
    have hcard : (rowSet G blk σ.1).card = vdim X := by rw [card_rowSet G blk σ.1 σ.2, hι]
    have hle : deltaExt G β X (ι := rowSet G blk σ.1) (fun r => r.1.1)
        (fun r i => Ψ r.1.1 r.1.2 i) ≤ deltaS G β X (vdim X) Ψ := by
      unfold deltaS
      exact le_ciSup (f := fun J : {J : Finset (Σ lam, Fin (S lam)) // J.card = vdim X} =>
        deltaExt G β X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2))
        (Set.finite_range _).bddAbove ⟨rowSet G blk σ.1, hcard⟩
    refine mul_le_mul (Finset.prod_le_prod₀ (fun j _ => pow_nonneg (norm_nonneg _) _)
      fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _) hle (hJnonneg ⟨_, hcard⟩) hP0
    exact le_ciSup (f := fun a => ‖C j a‖) (Set.finite_range _).bddAbove (σ.1 j)
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ B fun σ _ => hterm σ
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : Fintype.card {σ : (∀ j, Fin (S (blk j))) // RowInj G blk σ} ≤
      s.choose (vdim X) * (vdim X).factorial := by
    let f : {σ : (∀ j, Fin (S (blk j))) // RowInj G blk σ} → (ι ↪ Σ lam, Fin (S lam)) :=
      fun σ => ⟨fun j => ⟨blk j, σ.1 j⟩, σ.2⟩
    have hf : Function.Injective f := by
      intro σ σ' h
      refine Subtype.ext (funext fun j => ?_)
      have : (⟨blk j, σ.1 j⟩ : Σ lam, Fin (S lam)) = ⟨blk j, σ'.1 j⟩ :=
        congrArg (fun g : ι ↪ Σ lam, Fin (S lam) => g j) h
      exact eq_of_heq (Sigma.mk.inj this).2
    refine (Fintype.card_le_of_injective f hf).trans (le_of_eq ?_)
    rw [Fintype.card_embedding_eq, Fintype.card_sigma, hι]
    simp only [Fintype.card_fin]
    rw [hS.1, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hB0 : 0 ≤ B := mul_nonneg hP0 hS0
  calc deltaExt G β X blk (mulRows G C Ψ) ≤ _ := pre
    _ ≤ (Fintype.card {σ : (∀ j, Fin (S (blk j))) // RowInj G blk σ} : ℝ) * B := hsum
    _ ≤ ((s.choose (vdim X) * (vdim X).factorial : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
    _ = _ := by rw [hB]; push_cast; ring

/-- **`lem:twoineq`(b)** (proved in `Sec5TwoIneqB`). -/
theorem twoineq_b {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (_hG : IsNormalized G) (_hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (_hX : IsIrred X) (_hd : 1 ≤ vdim X) :
    ∀ {N' : ℕ} (β' : Fin N' → Fin G.cd.ℓ) (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')),
      (∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i'))) →
      0 < genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (Ψ' : ∀ j, BIdx G β' (blk j) → Einf G (blk j)),
        deltaExt G β X blk (composeRows G B Ψ') =
          (genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) : ℝ) *
            deltaExt G β' (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb
              (polyMap (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) Kb '' X))) blk Ψ' :=
  TwoIneqB.twoineq_b_proof G _hG _hmax β X _hX _hd

/-- **`lem:twoineq`** with the hypotheses (and binder order) of the frozen statement. -/
theorem twoineq_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X) :
    (∀ (s : ℕ) (S : Fin G.cd.ℓ → ℕ), IsSplit G β s S → vdim X ≤ s →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (C : ∀ j, Fin (S (blk j)) → Einf G (blk j)) (Ψ : BMat G β S),
        deltaExt G β X blk (mulRows G C Ψ) ≤
          (s.choose (vdim X) * (vdim X).factorial : ℝ) *
            (∏ j, rowNorm G (C j) ^ (G.cd.ψ (blk j)).r) * deltaS G β X (vdim X) Ψ) ∧
    (∀ {N' : ℕ} (β' : Fin N' → Fin G.cd.ℓ) (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')),
      (∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i'))) →
      0 < genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (Ψ' : ∀ j, BIdx G β' (blk j) → Einf G (blk j)),
        deltaExt G β X blk (composeRows G B Ψ') =
          (genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) : ℝ) *
            deltaExt G β' (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb
              (polyMap (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) Kb '' X))) blk Ψ') :=
  ⟨twoineq_a G hG hmax β X hX hd, twoineq_b G hG hmax β X hX hd⟩

end

end ZilberPinkLowDim.Sec5
