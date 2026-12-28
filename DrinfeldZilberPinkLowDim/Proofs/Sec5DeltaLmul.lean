module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneqB

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `δ_X` under row operations (task ZL-19, `opus-zpl-f5c`)

Helpers for `HahnEps.deltaExt_lmul` (`δ_X(RΨ) = ∏_λ |det R_λ|^{r_λ} δ_X(Ψ)`).

1. *`τ`-degrees.* For `0 ≠ γ ∈ R_λ` the endomorphism `ψ_γ` has `τ`-degree `e` with
   `q^e = |γ|^{r_λ}` (`pow_top_eq`). The upper bound is `EndoHeight.card_pow_le_absE_pow`; for the
   lower bound pick `0 ≠ a ∈ A` with `γ' = a/γ ∈ R_λ`: `τ`-degrees add under composition, and
   `ψ_γ ψ_{γ'} = ψ_a` has degree `r deg a`, while `|γ| |γ'| = q^{deg a}`.
2. *Field degrees.* Replacing one function `f_j` by `P(f_j) + u` with `u ∈ k̄(f_k : k ≠ j)`
   multiplies `[k̄(X) : k̄(f)]` by `deg P` (`genDeg_update`).
3. *Rows.* `f_{γ x} = ψ_γ(f_x)` in `k̄(X)` for `γ ∈ R_λ` (`toFun_rowPolyB_endo`), hence
   `δ_X` of the rows with row `j` replaced by `d m_j` is `|d|^r δ_X(m)` (`deltaE_scale`) and with row
   `j` replaced by `m_j + c m_{j'}` (`j' ≠ j` in the same block) is `δ_X(m)` (`deltaE_transvec`).
-/

universe v w

namespace ZilberPinkLowDim.Sec5.DeltaLmul

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 IntermediateField Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [IsAlgClosed Kb]
  [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-! ### 1. `τ`-degrees -/

/-- `e` is the top degree of `b`. -/
def IsTop (b : ℕ → Kb) (e : ℕ) : Prop := b e ≠ 0 ∧ ∀ i, e < i → b i = 0

theorem exists_top {b : ℕ → Kb} (hfin : ∃ A, ∀ i, A < i → b i = 0) (h0 : b 0 ≠ 0) :
    ∃ e, IsTop b e := by
  classical
  obtain ⟨A, hA⟩ := hfin
  refine ⟨Nat.findGreatest (fun i => b i ≠ 0) A,
    Nat.findGreatest_spec (P := fun i => b i ≠ 0) (Nat.zero_le A) h0, fun i hi => ?_⟩
  by_cases hiA : i ≤ A
  · by_contra h
    exact Nat.findGreatest_is_greatest hi hiA h
  · exact hA i (by omega)

theorem IsTop.unique {b : ℕ → Kb} {e e' : ℕ} (h : IsTop b e) (h' : IsTop b e') : e = e' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.1 (h.2 _ hlt)
  · exact h.1 (h'.2 _ hlt)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem isTop_addCompG {a b : ℕ → Kb} {ea eb : ℕ} (ha : IsTop a ea) (hb : IsTop b eb) :
    IsTop (addCompG (Fintype.card Fq) a b) (ea + eb) := by
  constructor
  · unfold addCompG
    rw [Finset.sum_eq_single ea]
    · rw [Nat.add_sub_cancel_left]
      exact mul_ne_zero ha.1 (pow_ne_zero _ hb.1)
    · intro i _ hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rw [hb.2 (ea + eb - i) (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero),
          mul_zero]
      · rw [ha.2 i hlt, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro n hn
    unfold addCompG
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hia : ea < i
    · rw [ha.2 i hia, zero_mul]
    · rw [hb.2 (n - i) (by omega), zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem polyToK_ne_zero {a : Polynomial Fq} (ha : a ≠ 0) : polyToK (Kb := Kb) a ≠ 0 := by
  intro h
  apply ha
  have h1 : algebraMap (Polynomial Fq) (RatFunc Fq) a = 0 :=
    (map_eq_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).mp h
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mp h1

/-- `R_λ` is closed under products and `ψ_{xy} = ψ_x ψ_y`. -/
theorem endDiffs_mul (lam : Fin G.cd.ℓ) {x y : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hy : y ∈ endDiffs (G.cd.ψ lam)) :
    x * y ∈ endDiffs (G.cd.ψ lam) ∧
      endoOf G lam (x * y) = addCompG (Fintype.card Fq) (endoOf G lam x) (endoOf G lam y) := by
  have hx' := Sec5PolarProof.endoOf_spec G lam hx
  have hy' := Sec5PolarProof.endoOf_spec G lam hy
  have hc := isMorphG_comp_any hy'.1 hx'.1
  have h0 : addCompG (Fintype.card Fq) (endoOf G lam x) (endoOf G lam y) 0 = x * y := by
    rw [addCompG_zero_apply, hx'.2, hy'.2]
  have hmem : x * y ∈ endDiffs (G.cd.ψ lam) := ⟨_, hc, h0⟩
  refine ⟨hmem, ?_⟩
  have hs := Sec5PolarProof.endoOf_spec G lam hmem
  exact Sec5PolarProof.endo_eq_of_diff' hs.1 hc (by rw [hs.2, h0])

theorem polyToK_mem (lam : Fin G.cd.ℓ) (a : Polynomial Fq) :
    polyToK a ∈ endDiffs (G.cd.ψ lam) ∧
      endoOf G lam (polyToK a) = Invariant.phiAG (G.cd.ψ lam) a := by
  have hm : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (Invariant.phiAG (G.cd.ψ lam) a) :=
    SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) (G.cd.ψ_s lam) a
  have h0 : Invariant.phiAG (G.cd.ψ lam) a 0 = polyToK a := by
    rw [Invariant.phiAG_zero]; rfl
  have hmem : polyToK a ∈ endDiffs (G.cd.ψ lam) := ⟨_, hm, h0⟩
  refine ⟨hmem, ?_⟩
  have hs := Sec5PolarProof.endoOf_spec G lam hmem
  exact Sec5PolarProof.endo_eq_of_diff' hs.1 hm (by rw [hs.2, h0])

/-- Denominators of a single element of `E_λ` (maximal orders). -/
theorem exists_clear_elem (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.E lam) :
    ∃ b : Polynomial Fq, b ≠ 0 ∧ polyToK b * (c : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel _ (G.cd.ψ_s _)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨b, hb0, hb⟩ :=
    exists_integral_multiples (Polynomial Fq) (RatFunc Fq) ({c} : Finset (G.E lam))
  refine ⟨b, hb0, ?_⟩
  have hint := (isIntegral_iff_elem _ (algebraMap (Polynomial Fq) (G.E lam) b * c)).mp (by
    rw [← Algebra.smul_def]; exact hb _ (Finset.mem_singleton_self c))
  exact hmax lam _ (algebraMap (Polynomial Fq) (G.E lam) b * c).2 hint

/-- **`q^{deg_τ ψ_γ} = |γ|^{r_λ}`** for `0 ≠ γ ∈ R_λ`. -/
theorem pow_top_eq (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) {γ : Kb}
    (hγ : γ ∈ endDiffs (G.cd.ψ lam)) (hγ0 : γ ≠ 0) {e : ℕ} (he : IsTop (endoOf G lam γ) e) :
    (Fintype.card Fq : ℝ) ^ e = absE (G.E lam) γ ^ (G.cd.ψ lam).r := by
  have hup : ∀ {x : Kb}, x ∈ endDiffs (G.cd.ψ lam) → ∀ {e : ℕ}, IsTop (endoOf G lam x) e →
      (Fintype.card Fq : ℝ) ^ e ≤ absE (G.E lam) x ^ (G.cd.ψ lam).r := by
    intro x hx e he
    have hx' := Sec5PolarProof.endoOf_spec G lam hx
    have := Infra.EndoHeight.card_pow_le_absE_pow (G.cd.ψ lam) hx'.1 he.2 he.1
    rwa [hx'.2] at this
  set γE : G.E lam := ⟨γ, IntermediateField.subset_adjoin _ _ hγ⟩ with hγE
  have hγE0 : γE ≠ 0 := fun h => hγ0 (congrArg Subtype.val h)
  obtain ⟨a, ha0, ha⟩ := exists_clear_elem G hmax lam γE⁻¹
  set γ' : Kb := polyToK a * ((γE⁻¹ : G.E lam) : Kb) with hγ'
  have hinv : γ * ((γE⁻¹ : G.E lam) : Kb) = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel₀ hγE0)
    simpa [hγE] using this
  have hprod : γ * γ' = polyToK a := by
    calc γ * γ' = polyToK a * (γ * ((γE⁻¹ : G.E lam) : Kb)) := by rw [hγ']; ring
      _ = polyToK a := by rw [hinv, mul_one]
  have hγ'0 : γ' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    exact polyToK_ne_zero ha0 hprod.symm
  have hs' := Sec5PolarProof.endoOf_spec G lam ha
  obtain ⟨e', he'⟩ := exists_top (PolarScaling.endoOf_finite G lam ha)
    (by rw [hs'.2]; exact hγ'0)
  obtain ⟨-, hcomp⟩ := endDiffs_mul G lam hγ ha
  rw [hprod, (polyToK_mem G lam a).2] at hcomp
  have htopA : IsTop (Invariant.phiAG (G.cd.ψ lam) a) (a.natDegree * (G.cd.ψ lam).r) :=
    ⟨Invariant.phiAG_top _ ha0, fun i hi => Invariant.phiAG_eq_zero_of_lt _ a hi⟩
  have hsum : e + e' = a.natDegree * (G.cd.ψ lam).r :=
    (isTop_addCompG he he').unique (by rw [← hcomp]; exact htopA)
  have h1 := hup hγ he
  have h2 := hup ha he'
  have hq0 : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hX : absE (G.E lam) γ = absEAbv G lam γE := rfl
  have hX0 : 0 < absE (G.E lam) γ := by
    rw [hX]; exact (absEAbv G lam).pos hγE0
  have hY : absE (G.E lam) γ' = (Fintype.card Fq : ℝ) ^ a.natDegree / absE (G.E lam) γ := by
    rw [hγ', absE_polyToK_mul G lam ha0, map_inv₀, hX, div_eq_mul_inv]
  rw [hY] at h2
  set U := absE (G.E lam) γ with hU
  set Q := (Fintype.card Fq : ℝ) ^ a.natDegree with hQ
  have hprodR : (Fintype.card Fq : ℝ) ^ e * (Fintype.card Fq : ℝ) ^ e' =
      U ^ (G.cd.ψ lam).r * (Q / U) ^ (G.cd.ψ lam).r := by
    rw [← pow_add, hsum, ← mul_pow, mul_div_cancel₀ _ hX0.ne', hQ, ← pow_mul]
  have hA : 0 < (Fintype.card Fq : ℝ) ^ e := pow_pos hq0 _
  have hB : 0 < (Fintype.card Fq : ℝ) ^ e' := pow_pos hq0 _
  have hV : 0 < (Q / U) ^ (G.cd.ψ lam).r := pow_pos (div_pos (pow_pos hq0 _) hX0) _
  by_contra hne
  have hlt : (Fintype.card Fq : ℝ) ^ e < U ^ (G.cd.ψ lam).r := lt_of_le_of_ne h1 hne
  have : (Fintype.card Fq : ℝ) ^ e * (Fintype.card Fq : ℝ) ^ e' <
      U ^ (G.cd.ψ lam).r * (Q / U) ^ (G.cd.ψ lam).r :=
    calc _ ≤ (Fintype.card Fq : ℝ) ^ e * (Q / U) ^ (G.cd.ψ lam).r :=
          mul_le_mul_of_nonneg_left h2 hA.le
      _ < _ := mul_lt_mul_of_pos_right hlt hV
  linarith

/-! ### 2. The polynomial of an endomorphism -/

/-- `ψ_γ = ∑_{e ≤ A} γ_e X^{q^e}` as a polynomial. -/
def endoPolyN (lam : Fin G.cd.ℓ) (γ : Kb) (A : ℕ) : Kb[X] :=
  ∑ e ∈ Finset.range (A + 1), C (endoOf G lam γ e) * X ^ (Fintype.card Fq ^ e)

theorem aeval_endoPolyN {Ω : Type*} [Field Ω] [Algebra Kb Ω] (lam : Fin G.cd.ℓ) (γ : Kb) {A : ℕ}
    (hA : ∀ i, A < i → endoOf G lam γ i = 0) (y : Ω) :
    aeval y (endoPolyN G lam γ A) = evalAdd (Fintype.card Fq) (endoOf G lam γ) y := by
  rw [DenisAxSchanuel.evalAdd_eq_sum (Fq := Fq) hA, endoPolyN, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]

theorem natDegree_endoPolyN (lam : Fin G.cd.ℓ) (γ : Kb) {e : ℕ}
    (he : IsTop (endoOf G lam γ) e) :
    (endoPolyN G lam γ e).natDegree = Fintype.card Fq ^ e := by
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  unfold endoPolyN
  rw [Finset.sum_range_succ]
  have h2 : (C (endoOf G lam γ e) * X ^ (Fintype.card Fq ^ e) : Kb[X]).natDegree =
      Fintype.card Fq ^ e := natDegree_C_mul_X_pow _ _ he.1
  rw [natDegree_add_eq_right_of_natDegree_lt, h2]
  rw [h2]
  have hpos : 0 < Fintype.card Fq ^ e := pow_pos (by omega) _
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := Fintype.card Fq ^ e - 1)
    fun m hm => ?_) (by omega)
  refine le_trans (natDegree_C_mul_X_pow_le _ _) ?_
  have := Nat.pow_lt_pow_right hq (Finset.mem_range.1 hm)
  omega

/-- **`f_{γ x} = ψ_γ(f_x)`** in `k̄(X)` for `γ ∈ R_λ` and a row `x` over `R_λ`. -/
theorem toFun_rowPolyB_endo {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ}
    (b : BIdx G β lam → Kb) (hb : ∀ i, b i ∈ endDiffs (G.cd.ψ lam)) {γ : Kb}
    (hγ : γ ∈ endDiffs (G.cd.ψ lam)) {A : ℕ} (hA : ∀ i, A < i → endoOf G lam γ i = 0) :
    toFun X (rowPolyB G β (fun i => γ * b i)) =
      aeval (toFun X (rowPolyB G β b)) (endoPolyN G lam γ A) := by
  have hfin := fun i => PolarScaling.endoOf_finite G lam (hb i)
  rw [PolarScaling.toFun_rowPolyB_eq G X β b hfin, PolarScaling.toFun_rowPolyB_eq G X β _
    (fun i => PolarScaling.endoOf_finite G lam (endDiffs_mul G lam hγ (hb i)).1),
    aeval_endoPolyN G lam γ hA, TwoIneqB.evalAdd_endo_sum G lam hγ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(endDiffs_mul G lam hγ (hb i)).2, PointClosureProof.evalAdd_addCompG' ⟨A, hA⟩ (hfin i)]

/-! ### 3. Field degrees -/

theorem genDeg_eq_of_adjoin {N : ℕ} (X : Set (Fin N → Kb))
    [hP : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {ι κ : Type*}
    (f : ι → MvPolynomial (Fin N) Kb) (g : κ → MvPolynomial (Fin N) Kb)
    (h : adjoin Kb (Set.range fun i => toFun X (f i)) =
      adjoin Kb (Set.range fun i => toFun X (g i))) :
    genDeg X f = genDeg X g := by
  unfold genDeg
  rw [dif_pos hP.out, dif_pos hP.out]
  exact congrArg (fun F : IntermediateField Kb (funField X) => Module.finrank F (funField X)) h

/-- **Replacing `f_j` by `P(f_j) + u`, `u ∈ k̄(f_k : k ≠ j)`, multiplies the degree by `deg P`.** -/
theorem genDeg_update {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X)
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = vdim X) (f f' : ι → MvPolynomial (Fin N) Kb) (j1 : ι)
    (hf : ∀ k, k ≠ j1 → f' k = f k) (P : Kb[X]) (hP : 0 < P.natDegree) (u : funField X)
    (hu : u ∈ adjoin Kb ((fun k => toFun X (f k)) '' {j1}ᶜ))
    (h : toFun X (f' j1) = aeval (toFun X (f j1)) P + u) :
    genDeg X f' = genDeg X f * P.natDegree := by
  set f'' : ι → MvPolynomial (Fin N) Kb := Function.update f j1 (aeval (f j1) P) with hf''
  have hP'' : toFun X (f'' j1) = aeval (toFun X (f j1)) P := by
    rw [hf'', Function.update_self, ← TwoIneqB.toFunAlg_apply, ← Polynomial.aeval_algHom_apply]
    rfl
  have hS0 : ∀ (g : ι → MvPolynomial (Fin N) Kb), (∀ k, k ≠ j1 → g k = f k) →
      adjoin Kb ((fun k => toFun X (f k)) '' {j1}ᶜ) ≤
        adjoin Kb (Set.range fun i => toFun X (g i)) := by
    intro g hg
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    exact subset_adjoin _ _ ⟨k, show toFun X (g k) = toFun X (f k) by rw [hg k hk]⟩
  have hf''k : ∀ k, k ≠ j1 → f'' k = f k := fun k hk => by
    rw [hf'', Function.update_of_ne hk]
  have h1 : genDeg X f' = genDeg X f'' := by
    apply genDeg_eq_of_adjoin
    apply le_antisymm
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨k, rfl⟩
      show toFun X (f' k) ∈ _
      by_cases hk : k = j1
      · subst hk
        rw [h]
        refine add_mem ?_ (hS0 f'' hf''k hu)
        rw [← hP'']
        exact subset_adjoin _ _ ⟨k, rfl⟩
      · exact subset_adjoin _ _ ⟨k, show toFun X (f'' k) = toFun X (f' k) by
          rw [hf''k k hk, hf k hk]⟩
    · refine adjoin_le_iff.2 ?_
      rintro _ ⟨k, rfl⟩
      show toFun X (f'' k) ∈ _
      by_cases hk : k = j1
      · subst hk
        rw [hP'', show aeval (toFun X (f k)) P = toFun X (f' k) - u by rw [h]; ring]
        refine sub_mem (subset_adjoin _ _ ⟨k, rfl⟩) (hS0 f' hf hu)
      · exact subset_adjoin _ _ ⟨k, show toFun X (f' k) = toFun X (f'' k) by
          rw [hf''k k hk, hf k hk]⟩
  rw [h1]
  set e := Fintype.equivFinOfCardEq hι
  have h2 := PolarScaling.genDeg_aeval X hX (fun k => f (e.symm k)) (fun k => f'' (e.symm k))
    (fun k => if e.symm k = j1 then P else Polynomial.X)
    (fun k => by split_ifs <;> simp [hP])
    (fun k => by
      by_cases hk : e.symm k = j1
      · simp only [hk, if_true]
        exact hP''
      · simp only [hk, if_false, aeval_X]
        rw [hf''k _ hk])
  rw [← genDeg_comp_equiv X e.symm f, ← genDeg_comp_equiv X e.symm f'', h2]
  congr 1
  rw [Finset.prod_eq_single (e j1)]
  · simp
  · intro k _ hk
    have : e.symm k ≠ j1 := fun h => hk (by rw [← h]; simp)
    simp [this]
  · simp

/-! ### 4. `δ_X` under one-row operations -/

section Rows

variable {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb))

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem absApow_mul (lam : Fin G.cd.ℓ) {a b : Polynomial Fq} (ha : a ≠ 0) (hb : b ≠ 0) :
    absApow G lam (a * b) = absApow G lam a * absApow G lam b := by
  unfold absApow
  rw [Polynomial.natDegree_mul ha hb, mul_add, pow_add]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem absApow_pos (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : 0 < absApow G lam a := by
  unfold absApow
  have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  positivity

/-- **One row replaced**, in terms of a clearing: if `f_{a_1 m'_j} = P(f_{a_j m_j}) + u` with
`u ∈ k̄(f_{a_k m_k} : k ≠ j)`, then `δ(m') |a_1|^r = δ(m) deg P |a_j|^r`. -/
theorem deltaE_update (hX : IsIrred X) {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m m' : ∀ j, BIdx G β (blk j) → G.E (blk j)) (j1 : ι) (hm : ∀ k, k ≠ j1 → m' k = m k)
    (a : ι → Polynomial Fq) (ha : IsClearing G β blk m a) (a1 : Polynomial Fq) (ha1 : a1 ≠ 0)
    (ha1' : ∀ i, polyToK a1 * (m' j1 i : Kb) ∈ endDiffs (G.cd.ψ (blk j1)))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime]
    (P : Kb[X]) (hP : 0 < P.natDegree) (u : funField X)
    (hu : u ∈ adjoin Kb ((fun k => toFun X (rowPolyB G β (fun i => polyToK (a k) * (m k i : Kb))))
      '' {j1}ᶜ))
    (hrow : toFun X (rowPolyB G β (fun i => polyToK a1 * (m' j1 i : Kb))) =
      aeval (toFun X (rowPolyB G β (fun i => polyToK (a j1) * (m j1 i : Kb)))) P + u) :
    deltaE G β X blk m' * absApow G (blk j1) a1 =
      deltaE G β X blk m * P.natDegree * absApow G (blk j1) (a j1) := by
  set a' := Function.update a j1 a1 with ha'def
  have ha' : IsClearing G β blk m' a' := by
    intro k
    by_cases hk : k = j1
    · subst hk
      rw [ha'def, Function.update_self]
      exact ⟨ha1, ha1'⟩
    · rw [ha'def, Function.update_of_ne hk, hm k hk]
      exact ha k
  rw [deltaE_eq_of_clearing G β X hX hι blk m' a' ha',
    deltaE_eq_of_clearing G β X hX hι blk m a ha]
  have hdeg : normDeg G β X blk (fun j i => polyToK (a' j) * (m' j i : Kb)) =
      normDeg G β X blk (fun j i => polyToK (a j) * (m j i : Kb)) * P.natDegree := by
    unfold normDeg
    refine genDeg_update X hX hι _ _ j1 (fun k hk => ?_) P hP u hu ?_
    · simp only [ha'def, Function.update_of_ne hk, hm k hk]
    · simp only [ha'def, Function.update_self]
      exact hrow
  rw [hdeg]
  have hprod : ∀ b : ι → Polynomial Fq, ∏ j, absApow G (blk j) (b j) =
      absApow G (blk j1) (b j1) * ∏ j ∈ Finset.univ.erase j1, absApow G (blk j) (b j) :=
    fun b => (Finset.mul_prod_erase _ _ (Finset.mem_univ j1)).symm
  have hrest : ∏ j ∈ Finset.univ.erase j1, absApow G (blk j) (a' j) =
      ∏ j ∈ Finset.univ.erase j1, absApow G (blk j) (a j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [ha'def, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod a', hprod a, hrest, ha'def, Function.update_self]
  have h1 := absApow_pos G (blk j1) a1
  have h2 := absApow_pos G (blk j1) (a j1)
  have h3 : 0 < ∏ j ∈ Finset.univ.erase j1, absApow G (blk j) (a j) :=
    Finset.prod_pos fun j _ => absApow_pos G _ _
  push_cast
  field_simp

/-- **Scaling one row by `d ∈ E_λ^×` multiplies `δ_X` by `|d|^r`.** -/
theorem deltaE_scale (hmax : HasMaxOrders G) (hX : IsIrred X) {ι : Type} [Fintype ι]
    [DecidableEq ι] (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m m' : ∀ j, BIdx G β (blk j) → G.E (blk j)) (j1 : ι) (hm : ∀ k, k ≠ j1 → m' k = m k)
    (d : G.E (blk j1)) (hd : d ≠ 0) (hm1 : ∀ i, m' j1 i = d * m j1 i) :
    deltaE G β X blk m' = absEAbv G (blk j1) d ^ (G.cd.ψ (blk j1)).r * deltaE G β X blk m := by
  classical
  haveI : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  obtain ⟨a, ha⟩ := exists_clearing G hmax β blk m
  obtain ⟨b, hb0, hb⟩ := exists_clear_elem G hmax (blk j1) d
  set γ : Kb := polyToK b * (d : Kb) with hγ
  have hd' : (d : Kb) ≠ 0 := fun h => hd (by ext; simpa using h)
  have hγ0 : γ ≠ 0 := mul_ne_zero (polyToK_ne_zero hb0) hd'
  have hs := Sec5PolarProof.endoOf_spec G (blk j1) hb
  obtain ⟨e, he⟩ := exists_top (PolarScaling.endoOf_finite G (blk j1) hb) (by rw [hs.2]; exact hγ0)
  have hx : ∀ i, polyToK (a j1) * (m j1 i : Kb) ∈ endDiffs (G.cd.ψ (blk j1)) := (ha j1).2
  have hrow_eq : (fun i => polyToK (b * a j1) * (m' j1 i : Kb)) =
      fun i => γ * (polyToK (a j1) * (m j1 i : Kb)) := by
    funext i
    rw [hm1 i, map_mul, hγ]
    push_cast
    ring
  have key := deltaE_update G β X hX hι blk m m' j1 hm a ha (b * a j1)
    (mul_ne_zero hb0 (ha j1).1)
    (fun i => by rw [congrFun hrow_eq i]; exact (endDiffs_mul G _ hb (hx i)).1)
    (endoPolyN G (blk j1) γ e)
    (by rw [natDegree_endoPolyN G _ γ he]; exact pow_pos Fintype.card_pos _) 0 (zero_mem _)
    (by rw [hrow_eq, add_zero]; exact toFun_rowPolyB_endo G X β _ hx hb he.2)
  rw [natDegree_endoPolyN G _ γ he, absApow_mul G _ hb0 (ha j1).1] at key
  have hq : ((Fintype.card Fq ^ e : ℕ) : ℝ) =
      absApow G (blk j1) b * absEAbv G (blk j1) d ^ (G.cd.ψ (blk j1)).r := by
    push_cast
    rw [pow_top_eq G hmax (blk j1) hb hγ0 he, hγ, absE_polyToK_mul G _ hb0, mul_pow]
    unfold absApow
    rw [← pow_mul, mul_comm b.natDegree]
  rw [hq] at key
  have h1 := absApow_pos G (blk j1) b
  have h2 := absApow_pos G (blk j1) (a j1)
  have h3 : (deltaE G β X blk m' - absEAbv G (blk j1) d ^ (G.cd.ψ (blk j1)).r *
      deltaE G β X blk m) * (absApow G (blk j1) b * absApow G (blk j1) (a j1)) = 0 := by
    linear_combination key
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · exact absurd h (by positivity)

/-- **Adding to one row a row `w` whose function lies in the field of the other rows leaves
`δ_X` unchanged.** -/
theorem deltaE_addRow (hmax : HasMaxOrders G) (hX : IsIrred X) {ι : Type} [Fintype ι]
    [DecidableEq ι] (hι : Fintype.card ι = vdim X) (blk : ι → Fin G.cd.ℓ)
    (m m' : ∀ j, BIdx G β (blk j) → G.E (blk j)) (j1 : ι) (hm : ∀ k, k ≠ j1 → m' k = m k)
    (w : BIdx G β (blk j1) → G.E (blk j1)) (hm1 : ∀ i, m' j1 i = m j1 i + w i)
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime]
    (hw : ∀ a : ι → Polynomial Fq, IsClearing G β blk m a →
      ∃ a2 : Polynomial Fq, a2 ≠ 0 ∧ (∀ i, polyToK a2 * (w i : Kb) ∈ endDiffs (G.cd.ψ (blk j1))) ∧
        toFun X (rowPolyB G β (fun i => polyToK a2 * (w i : Kb))) ∈
          adjoin Kb ((fun k => toFun X (rowPolyB G β (fun i => polyToK (a k) * (m k i : Kb))))
            '' {j1}ᶜ)) :
    deltaE G β X blk m' = deltaE G β X blk m := by
  classical
  obtain ⟨a, ha⟩ := exists_clearing G hmax β blk m
  obtain ⟨a2, ha20, ha2w, ha2mem⟩ := hw a ha
  set x : BIdx G β (blk j1) → Kb := fun i => polyToK (a j1) * (m j1 i : Kb) with hxdef
  set y : BIdx G β (blk j1) → Kb := fun i => polyToK a2 * (w i : Kb) with hydef
  have hx : ∀ i, x i ∈ endDiffs (G.cd.ψ (blk j1)) := (ha j1).2
  have hrow_eq : (fun i => polyToK (a j1 * a2) * (m' j1 i : Kb)) =
      (fun i => polyToK a2 * x i) + (fun i => polyToK (a j1) * y i) := by
    funext i
    simp only [Pi.add_apply, hxdef, hydef, hm1 i, map_mul]
    push_cast
    ring
  have hmemx : ∀ i, polyToK a2 * x i ∈ endDiffs (G.cd.ψ (blk j1)) :=
    fun i => (endDiffs_mul G _ (polyToK_mem G _ a2).1 (hx i)).1
  have hmemy : ∀ i, polyToK (a j1) * y i ∈ endDiffs (G.cd.ψ (blk j1)) :=
    fun i => (endDiffs_mul G _ (polyToK_mem G _ (a j1)).1 (ha2w i)).1
  have key := deltaE_update G β X hX hι blk m m' j1 hm a ha (a j1 * a2)
    (mul_ne_zero (ha j1).1 ha20)
    (fun i => by
      rw [congrFun hrow_eq i]
      exact TwoIneqB.add_mem_endDiffs G _ (hmemx i) (hmemy i))
    (Invariant.phiAPoly (G.cd.ψ (blk j1)) a2)
    (by rw [PolarScaling.natDegree_phiAPoly _ ha20]; exact pow_pos Fintype.card_pos _)
    (aeval (toFun X (rowPolyB G β y)) (Invariant.phiAPoly (G.cd.ψ (blk j1)) (a j1)))
    (PolarScaling.aeval_mem_of_mem _ ha2mem _)
    (by
      rw [hrow_eq, Sec5PolarProof.rowPolyB_add G β _ _ hmemx hmemy, ← TwoIneqB.toFunAlg_apply,
        map_add, TwoIneqB.toFunAlg_apply, TwoIneqB.toFunAlg_apply,
        PolarScaling.toFun_rowPolyB_smul G X β x hx a2,
        PolarScaling.toFun_rowPolyB_smul G X β y ha2w (a j1)])
  rw [PolarScaling.natDegree_phiAPoly _ ha20, absApow_mul G _ (ha j1).1 ha20] at key
  have hq : ((Fintype.card Fq ^ ((G.cd.ψ (blk j1)).r * a2.natDegree) : ℕ) : ℝ) =
      absApow G (blk j1) a2 := by
    unfold absApow
    push_cast
    rfl
  rw [hq] at key
  have h1 := absApow_pos G (blk j1) a2
  have h2 := absApow_pos G (blk j1) (a j1)
  have h3 : (deltaE G β X blk m' - deltaE G β X blk m) *
      (absApow G (blk j1) (a j1) * absApow G (blk j1) a2) = 0 := by
    linear_combination key
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · exact absurd h (by positivity)

end Rows

/-! ### 5. Blockwise matrices over the `E_λ` -/

section Mat

variable {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {S : Fin G.cd.ℓ → ℕ}

/-- Blockwise matrices of rows over the `E_λ`. -/
abbrev BMatE (S : Fin G.cd.ℓ → ℕ) : Type v := ∀ lam, Fin (S lam) → BIdx G β lam → G.E lam

/-- Blockwise square matrices over the `E_λ`. -/
abbrev MatsE (S : Fin G.cd.ℓ → ℕ) : Type v := ∀ lam, Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)

/-- All rows of `Ψ`. -/
def rowsE (Ψ : BMatE G β S) : ∀ j : (Σ lam, Fin (S lam)), BIdx G β j.1 → G.E j.1 :=
  fun j => Ψ j.1 j.2

/-- `RΨ`. -/
def lmulE (R : MatsE G S) (Ψ : BMatE G β S) : BMatE G β S :=
  fun lam a i => ∑ b, R lam a b * Ψ lam b i

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem lmulE_one (Ψ : BMatE G β S) : lmulE G β 1 Ψ = Ψ := by
  funext lam a i
  simp [lmulE, Matrix.one_apply]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem lmulE_mul (R R' : MatsE G S) (Ψ : BMatE G β S) :
    lmulE G β (R * R') Ψ = lmulE G β R (lmulE G β R' Ψ) := by
  funext lam a i
  simp only [lmulE, Pi.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- `∏_λ |det R_λ|^{r_λ}`. -/
def detFac (R : MatsE G S) : ℝ := ∏ lam, absEAbv G lam (R lam).det ^ (G.cd.ψ lam).r

/-- The blockwise matrices `R` with `δ(RΨ) = ∏_λ |det R_λ|^{r_λ} δ(Ψ)` for all `Ψ`. -/
def goodSub : Submonoid (MatsE G S) where
  carrier := {R | ∀ Ψ : BMatE G β S,
    deltaE G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (rowsE G β (lmulE G β R Ψ)) =
      detFac G R * deltaE G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (rowsE G β Ψ)}
  one_mem' Ψ := by
    rw [lmulE_one]
    simp [detFac]
  mul_mem' {R R'} hR hR' Ψ := by
    simp only [Set.mem_setOf_eq] at hR hR' ⊢
    rw [lmulE_mul, hR, hR']
    simp only [detFac, Pi.mul_apply, Matrix.det_mul, map_mul, mul_pow, Finset.prod_mul_distrib]
    ring

theorem card_sigma_S (hS : ∑ lam, S lam = vdim X) :
    Fintype.card (Σ lam, Fin (S lam)) = vdim X := by
  rw [Fintype.card_sigma]
  simpa using hS

theorem mem_goodSub_transvec (hmax : HasMaxOrders G) (hX : IsIrred X)
    (hS : ∑ lam, S lam = vdim X) (lam0 : Fin G.cd.ℓ) (i j : Fin (S lam0)) (hij : i ≠ j)
    (c : G.E lam0) :
    Pi.mulSingle (M := fun lam => Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) lam0
      (Matrix.transvection i j c) ∈ goodSub G β X := by
  classical
  intro Ψ
  haveI : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  have hι := card_sigma_S G X hS
  have hdet : detFac G (Pi.mulSingle (M := fun lam => Matrix (Fin (S lam)) (Fin (S lam))
      (G.E lam)) lam0 (Matrix.transvection i j c)) = 1 := by
    unfold detFac
    refine Finset.prod_eq_one fun lam _ => ?_
    by_cases h : lam = lam0
    · subst h
      rw [Pi.mulSingle_eq_same, Matrix.det_transvection_of_ne _ _ hij, map_one, one_pow]
    · rw [Pi.mulSingle_eq_of_ne h, Matrix.det_one, map_one, one_pow]
  rw [hdet, one_mul]
  refine deltaE_addRow G β X hmax hX hι _ _ _ ⟨lam0, i⟩ ?_ (fun x => c * Ψ lam0 j x) ?_ ?_
  · rintro ⟨lam, a⟩ hk
    funext x
    simp only [rowsE, lmulE]
    by_cases h : lam = lam0
    · subst h
      have ha : a ≠ i := fun h' => hk (by rw [h'])
      rw [Pi.mulSingle_eq_same]
      exact Matrix.mul_apply.symm.trans
        (Matrix.transvection_mul_apply_of_ne i j a x ha c (Ψ lam : Matrix _ _ _))
    · rw [Pi.mulSingle_eq_of_ne h]
      simp [Matrix.one_apply]
  · intro x
    simp only [rowsE, lmulE, Pi.mulSingle_eq_same]
    exact Matrix.mul_apply.symm.trans
      (Matrix.transvection_mul_apply_same i j x c (Ψ lam0 : Matrix _ _ _))
  · intro a ha
    obtain ⟨b, hb0, hb⟩ := exists_clear_elem G hmax lam0 c
    set γ : Kb := polyToK b * (c : Kb) with hγ
    set j2 : (Σ lam, Fin (S lam)) := ⟨lam0, j⟩
    have hy : ∀ x, polyToK (a j2) * (Ψ lam0 j x : Kb) ∈ endDiffs (G.cd.ψ lam0) := (ha j2).2
    have heq : (fun x => polyToK (b * a j2) * (((c * Ψ lam0 j x : G.E lam0)) : Kb)) =
        fun x => γ * (polyToK (a j2) * (Ψ lam0 j x : Kb)) := by
      funext x
      rw [map_mul, hγ]
      push_cast
      ring
    refine ⟨b * a j2, mul_ne_zero hb0 (ha j2).1, fun x => ?_, ?_⟩
    · rw [congrFun heq x]
      exact (endDiffs_mul G _ hb (hy x)).1
    · obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam0 hb
      change toFun X (rowPolyB G β (fun x => polyToK (b * a j2) *
        (((c * Ψ lam0 j x : G.E lam0)) : Kb))) ∈ _
      rw [heq, toFun_rowPolyB_endo G X β _ hy hb hA]
      have hj2 : j2 ∈ ({⟨lam0, i⟩} : Set (Σ lam, Fin (S lam)))ᶜ := by
        refine Set.mem_compl_singleton_iff.mpr fun h => hij ?_
        have h' := (Sigma.mk.inj_iff.mp h).2
        exact (eq_of_heq h').symm
      exact PolarScaling.aeval_mem_of_mem _ (subset_adjoin Kb _ (Set.mem_image_of_mem _ hj2)) _

theorem mem_goodSub_diag (hmax : HasMaxOrders G) (hX : IsIrred X)
    (hS : ∑ lam, S lam = vdim X) (lam0 : Fin G.cd.ℓ) (i : Fin (S lam0)) (d : G.E lam0)
    (hd : d ≠ 0) :
    Pi.mulSingle (M := fun lam => Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) lam0
      (Matrix.diagonal (Pi.mulSingle i d)) ∈ goodSub G β X := by
  intro Ψ
  have hι := card_sigma_S G X hS
  set R := Pi.mulSingle (M := fun lam => Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) lam0
      (Matrix.diagonal (Pi.mulSingle i d)) with hRdef
  have hdet : detFac G R = absEAbv G lam0 d ^ (G.cd.ψ lam0).r := by
    unfold detFac
    rw [Finset.prod_eq_single lam0 (fun lam _ h => by
        rw [hRdef, Pi.mulSingle_eq_of_ne h, Matrix.det_one, map_one, one_pow])
      (fun h => absurd (Finset.mem_univ lam0) h)]
    rw [hRdef, Pi.mulSingle_eq_same, Matrix.det_diagonal, Finset.prod_eq_single i
      (fun k _ hk => by rw [Pi.mulSingle_eq_of_ne hk]) (fun h => absurd (Finset.mem_univ i) h),
      Pi.mulSingle_eq_same]
  have hother : ∀ k : (Σ lam, Fin (S lam)), k ≠ ⟨lam0, i⟩ →
      rowsE G β (lmulE G β R Ψ) k = rowsE G β Ψ k := by
    rintro ⟨lam, a⟩ hk
    funext x
    simp only [rowsE, lmulE]
    by_cases h : lam = lam0
    · subst h
      have ha : a ≠ i := fun h' => hk (by rw [h'])
      rw [hRdef, Pi.mulSingle_eq_same]
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rw [Pi.mulSingle_eq_of_ne ha, one_mul]
    · rw [hRdef, Pi.mulSingle_eq_of_ne h]
      simp only [Matrix.one_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
  have hrow : ∀ x, rowsE G β (lmulE G β R Ψ) ⟨lam0, i⟩ x = d * rowsE G β Ψ ⟨lam0, i⟩ x := by
    intro x
    simp only [rowsE, lmulE]
    rw [hRdef, Pi.mulSingle_eq_same]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [Pi.mulSingle_eq_same]
  rw [hdet]
  exact deltaE_scale G β X hmax hX hι (fun j : (Σ lam, Fin (S lam)) => j.1) (rowsE G β Ψ)
    (rowsE G β (lmulE G β R Ψ)) ⟨lam0, i⟩ hother d hd hrow

theorem mulSingle_mem_goodSub (hmax : HasMaxOrders G) (hX : IsIrred X)
    (hS : ∑ lam, S lam = vdim X) (lam : Fin G.cd.ℓ)
    (M : Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) (hM : M.det ≠ 0) :
    Pi.mulSingle (M := fun lam => Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) lam M ∈
      goodSub G β X := by
  classical
  obtain ⟨L, L', D, hLD⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  set φ := MonoidHom.mulSingle (fun lam => Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) lam
  have hlist : ∀ L : List (Matrix.TransvectionStruct (Fin (S lam)) (G.E lam)),
      φ (L.map Matrix.TransvectionStruct.toMatrix).prod ∈ goodSub G β X := by
    intro L
    rw [map_list_prod, List.map_map]
    refine Submonoid.list_prod_mem _ fun x hx => ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
    exact mem_goodSub_transvec G β X hmax hX hS lam t.i t.j t.hij t.c
  have hD : ∀ k, D k ≠ 0 := by
    have := hM
    rw [hLD, Matrix.det_mul, Matrix.det_mul, Matrix.TransvectionStruct.det_toMatrix_prod, Matrix.TransvectionStruct.det_toMatrix_prod,
      Matrix.det_diagonal, one_mul, mul_one] at this
    exact fun k => (Finset.prod_ne_zero_iff.mp this) k (Finset.mem_univ k)
  have hdiagT : ∀ T : Finset (Fin (S lam)),
      φ (Matrix.diagonal fun k => if k ∈ T then D k else 1) ∈ goodSub G β X := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false]
      rw [Matrix.diagonal_one, map_one]
      exact Submonoid.one_mem _
    | insert k T hk ih =>
      have heq : (Matrix.diagonal fun k' => if k' ∈ insert k T then D k' else 1) =
          Matrix.diagonal (fun k' => if k' ∈ T then D k' else 1) *
            Matrix.diagonal (Pi.mulSingle k (D k)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext k'
        by_cases h1 : k' = k
        · subst h1
          simp [hk]
        · simp [h1, Pi.mulSingle_eq_of_ne h1]
      rw [heq, map_mul]
      exact Submonoid.mul_mem _ ih (mem_goodSub_diag G β X hmax hX hS lam k (D k) (hD k))
  have hdiag : φ (Matrix.diagonal D) ∈ goodSub G β X := by
    have := hdiagT Finset.univ
    simpa using this
  change φ M ∈ goodSub G β X
  rw [hLD, map_mul, map_mul]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hlist L) hdiag) (hlist L')

/-- **The rational core**: `δ(RΨ) = ∏_λ |det R_λ|^{r_λ} δ(Ψ)` for invertible `R` over the `E_λ`. -/
theorem mem_goodSub (hmax : HasMaxOrders G) (hX : IsIrred X) (hS : ∑ lam, S lam = vdim X)
    (R : MatsE G S) (hR : ∀ lam, (R lam).det ≠ 0) : R ∈ goodSub G β X := by
  classical
  have hT : ∀ T : Finset (Fin G.cd.ℓ),
      ((fun lam => if lam ∈ T then R lam else 1 : MatsE G S)) ∈ goodSub G β X := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      convert Submonoid.one_mem (goodSub G β X)
      funext lam
      simp
    | insert l T hl ih =>
      have heq : ((fun lam => if lam ∈ insert l T then R lam else 1 : MatsE G S)) =
          (fun lam => if lam ∈ T then R lam else 1 : MatsE G S) *
            Pi.mulSingle (M := fun lam => Matrix (Fin (S lam)) (Fin (S lam)) (G.E lam)) l
              (R l) := by
        funext lam
        simp only [Pi.mul_apply]
        by_cases h : lam = l
        · subst h
          simp [hl, Pi.mulSingle_eq_same]
        · simp [h, Pi.mulSingle_eq_of_ne h]
      rw [heq]
      exact Submonoid.mul_mem _ ih (mulSingle_mem_goodSub G β X hmax hX hS l (R l) (hR l))
  have := hT Finset.univ
  simpa using this

end Mat

/-! ### 6. The extension to the `E_{λ,∞}` (`prop:continuity`) -/

section Ext

open Filter Topology

variable {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {S : Fin G.cd.ℓ → ℕ}

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem exists_seq_coeE {lam : Fin G.cd.ℓ} (x : Einf G lam) :
    ∃ c : ℕ → G.E lam, Tendsto (fun n => coeE G (c n)) atTop (𝓝 x) := by
  have h : ∀ n : ℕ, ∃ c : G.E lam, dist (coeE G c) x < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (AbsoluteValue.Completion.denseRange_coe
      (v := absEAbv G lam)) x _ Nat.one_div_pos_of_nat
    refine ⟨WithAbs.ofAbs y, ?_⟩
    rw [dist_comm]
    simpa [coeE] using hy
  choose c hc using h
  refine ⟨c, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hc n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem norm_coeE_tInv (lam : Fin G.cd.ℓ) (k : ℕ) :
    ‖coeE G (tInvEB G lam k)‖ = (Fintype.card Fq : ℝ) ^ (-(k : ℤ)) := by
  rw [show ‖coeE G (tInvEB G lam k)‖ = absEAbv G lam (tInvEB G lam k) from
    AbsoluteValue.Completion.norm_coe _, absEAbv_tInvEB]

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem tInvEB_injective (lam : Fin G.cd.ℓ) : Function.Injective (fun k : ℕ => tInvEB G lam k) := by
  intro k k' h
  have h1 := congrArg (absEAbv G lam) h
  rw [absEAbv_tInvEB, absEAbv_tInvEB] at h1
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have := zpow_right_injective₀ (zero_lt_one.trans hq1) hq1.ne' h1
  omega

/-- **`δ_X(RΨ) = ∏_λ |det R_λ|^{r_λ} δ_X(Ψ)`** for blockwise square `R` over the `E_{λ,∞}` and
`dim X` rows: the rational core `mem_goodSub` for invertible `R` over the `E_λ`, and
`prop:continuity` along rational invertible approximations `R_n + T^{-k_n}` of `R`. -/
theorem deltaExt_lmul_proof (hG : IsNormalized G) (hmax : HasMaxOrders G) (hX : IsIrred X)
    (hS : ∑ lam, S lam = vdim X)
    (R : ∀ lam, Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam)) (Ψ : BMat G β S) :
    deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1)
        (allRows G (fun lam a i => ∑ b, R lam a b * Ψ lam b i)) =
      (∏ lam, ‖(R lam).det‖ ^ (G.cd.ψ lam).r) *
        deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G Ψ) := by
  classical
  have hι := card_sigma_S G X hS
  by_cases hd : vdim X = 0
  · have hS0 : ∀ lam, S lam = 0 := fun lam => by
      have := Finset.single_le_sum (fun l _ => Nat.zero_le (S l)) (Finset.mem_univ lam)
      omega
    haveI : IsEmpty (Σ lam, Fin (S lam)) := ⟨fun j => (Fin.cast (hS0 j.1) j.2).elim0⟩
    have hdet : ∀ lam, (R lam).det = 1 := fun lam => by
      haveI : IsEmpty (Fin (S lam)) := by rw [hS0 lam]; infer_instance
      exact Matrix.det_isEmpty
    have hrows : allRows G (fun lam a i => ∑ b, R lam a b * Ψ lam b i) = allRows G Ψ :=
      funext fun j => isEmptyElim j
    rw [hrows]
    simp [hdet]
  have hd1 : 1 ≤ vdim X := Nat.one_le_iff_ne_zero.mpr hd
  have hcg := continuity_gen G hG hmax β X hX hd1 hι (fun j : (Σ lam, Fin (S lam)) => j.1)
  have hcont := hcg.2.1
  have hext := hcg.2.2.1
  have hR : ∀ lam a b, ∃ c : ℕ → G.E lam, Tendsto (fun n => coeE G (c n)) atTop
      (𝓝 (R lam a b)) := fun lam a b => exists_seq_coeE G _
  have hΨ : ∀ lam a i, ∃ c : ℕ → G.E lam, Tendsto (fun n => coeE G (c n)) atTop
      (𝓝 (Ψ lam a i)) := fun lam a i => exists_seq_coeE G _
  choose cR hcR using hR
  choose cΨ hcΨ using hΨ
  set M : ℕ → MatsE G S := fun n lam => Matrix.of fun a b => cR lam a b n with hMdef
  have hfin : ∀ n, {k : ℕ | ∃ lam, (M n lam +
      Matrix.scalar (Fin (S lam)) (tInvEB G lam k)).det = 0}.Finite := by
    intro n
    have hU : {k : ℕ | ∃ lam, (M n lam +
        Matrix.scalar (Fin (S lam)) (tInvEB G lam k)).det = 0} = ⋃ lam, {k : ℕ | (M n lam +
        Matrix.scalar (Fin (S lam)) (tInvEB G lam k)).det = 0} := by
      ext k
      simp
    rw [hU]
    refine Set.finite_iUnion fun lam => ?_
    have hp : (-(M n lam)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    refine ((Polynomial.finite_setOf_isRoot hp).preimage
      (tInvEB_injective G lam).injOn).subset ?_
    intro k hk
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Polynomial.IsRoot.def] at hk ⊢
    rw [Matrix.eval_charpoly, sub_neg_eq_add, add_comm]
    exact hk
  have hk : ∀ n, ∃ k, n < k ∧ ∀ lam,
      (M n lam + Matrix.scalar (Fin (S lam)) (tInvEB G lam k)).det ≠ 0 := by
    intro n
    obtain ⟨k, hk1, hk2⟩ := (hfin n).infinite_compl.exists_gt n
    exact ⟨k, hk2, fun lam h => hk1 ⟨lam, h⟩⟩
  choose kf hkf hkdet using hk
  set R'' : ℕ → MatsE G S := fun n lam =>
    M n lam + Matrix.scalar (Fin (S lam)) (tInvEB G lam (kf n)) with hR''def
  set Ψn : ℕ → BMatE G β S := fun n lam a i => cΨ lam a i n with hΨndef
  set cR'' : ℕ → (∀ lam, Matrix (Fin (S lam)) (Fin (S lam)) (Einf G lam)) :=
    fun n lam a b => coeE G (R'' n lam a b) with hcR''def
  set cΨn : ℕ → BMat G β S := fun n lam a i => coeE G (Ψn n lam a i) with hcΨndef
  have heq : ∀ n, deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1)
      (allRows G (fun lam a i => ∑ b, cR'' n lam a b * cΨn n lam b i)) =
      (∏ lam, ‖(cR'' n lam).det‖ ^ (G.cd.ψ lam).r) *
        deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G (cΨn n)) := by
    intro n
    have h1 : allRows G (fun lam a i => ∑ b, cR'' n lam a b * cΨn n lam b i) =
        coeRows G β (fun j : (Σ lam, Fin (S lam)) => j.1)
          (rowsE G β (lmulE G β (R'' n) (Ψn n))) := by
      funext j i
      simp only [allRows, coeRows, rowsE, lmulE, hcR''def, hcΨndef]
      change _ = coeEHom G j.1 _
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
      rfl
    have h2 : allRows G (cΨn n) = coeRows G β (fun j : (Σ lam, Fin (S lam)) => j.1)
        (rowsE G β (Ψn n)) := rfl
    have h3 : ∀ lam, ‖(cR'' n lam).det‖ = absEAbv G lam (R'' n lam).det := by
      intro lam
      have : (cR'' n lam).det = coeEHom G lam (R'' n lam).det := by
        rw [RingHom.map_det]
        rfl
      rw [this]
      exact AbsoluteValue.Completion.norm_coe _
    rw [h1, h2, hext, hext, mem_goodSub G β X hmax hX hS (R'' n) (hkdet n) (Ψn n)]
    simp only [detFac, h3]
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have ht : ∀ lam, Tendsto (fun n => coeE G (tInvEB G lam (kf n))) atTop (𝓝 0) := by
    intro lam
    refine squeeze_zero_norm (a := fun n : ℕ => ((Fintype.card Fq : ℝ)⁻¹) ^ n) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
        (inv_lt_one_of_one_lt₀ hq1))
    rw [norm_coeE_tInv, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ hq1.le (by have := hkf n; omega)
  have hRlim : ∀ lam a b, Tendsto (fun n => cR'' n lam a b) atTop (𝓝 (R lam a b)) := by
    intro lam a b
    have hfun : (fun n => cR'' n lam a b) = fun n => coeE G (cR lam a b n) +
        (if a = b then coeE G (tInvEB G lam (kf n)) else 0) := by
      funext n
      simp only [hcR''def, hR''def, hMdef, Matrix.add_apply, Matrix.of_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply]
      change coeEHom G lam _ = _
      rw [RingHom.map_add]
      split_ifs with hab
      · rfl
      · rw [RingHom.map_zero]
        rfl
    rw [hfun]
    have h0 : Tendsto (fun n => if a = b then coeE G (tInvEB G lam (kf n)) else 0) atTop
        (𝓝 (0 : Einf G lam)) := by
      split_ifs
      · exact ht lam
      · exact tendsto_const_nhds
    simpa using (hcR lam a b).add h0
  have hrows_lim : Tendsto (fun n => allRows G (fun lam a i => ∑ b, cR'' n lam a b * cΨn n lam b i))
      atTop (𝓝 (allRows G (fun lam a i => ∑ b, R lam a b * Ψ lam b i))) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
    simp only [allRows]
    exact tendsto_finsetSum _ fun b _ => (hRlim _ _ _).mul (hcΨ _ _ _)
  have hΨlim : Tendsto (fun n => allRows G (cΨn n)) atTop (𝓝 (allRows G Ψ)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => hcΨ _ _ _
  have hdetlim : ∀ lam, Tendsto (fun n => (cR'' n lam).det) atTop (𝓝 (R lam).det) := fun lam =>
    ((continuous_id.matrix_det).tendsto _).comp
      (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hRlim lam a b)
  have hL := (hcont.tendsto _).comp hrows_lim
  have hR' : Tendsto (fun n => (∏ lam, ‖(cR'' n lam).det‖ ^ (G.cd.ψ lam).r) *
      deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G (cΨn n))) atTop
      (𝓝 ((∏ lam, ‖(R lam).det‖ ^ (G.cd.ψ lam).r) *
        deltaExt G β X (fun j : (Σ lam, Fin (S lam)) => j.1) (allRows G Ψ))) :=
    (tendsto_finsetProd _ fun lam _ => ((hdetlim lam).norm).pow _).mul
      ((hcont.tendsto _).comp hΨlim)
  exact tendsto_nhds_unique (hL.congr heq) hR'

end Ext


end

end ZilberPinkLowDim.Sec5.DeltaLmul
