module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000

/-!
# Helpers for `lem:stabilizer` (`Proofs/Sec9Stabilizer.lean`)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proof of Lemma `lem:stabilizer`.

## Generic linear algebra (any field `R`)

* `trV v`: the translation `P(X, 𝒜) ↦ P(X + v, 𝒜)` (`translV` is `trV` over `𝒦`).
* `map_trV_eq_iff`: for `W` inside the polynomials of total degree `≤ d`, `T_v W = W` iff
  `T_v W ⊆ W` (finite dimension).
* `entrySet W d`: the "entries of `W → 𝒲 → 𝒲/W`", i.e. the polynomials `f` in `v` of total degree
  `≤ d` with `f(v) = φ(T_v b)` for some `b ∈ W` and some functional `φ` vanishing on `W`.
  `stab_eq_zeroLocus`: `S_W` is the zero locus of `entrySet W d`. `entrySet_map_trV`: the entry set
  is the same for every translate `T_u W` ("because translations commute").

Author: `opus-zpl-s9r` (2026-12-26).
-/

universe u v w

namespace ZilberPinkLowDim.Sec9StabilizerAux

open MvPolynomial

noncomputable section

/-! ## Translations over a field -/

section Generic

variable {R : Type*} [Field R] {g t : ℕ}

/-- `P(X, 𝒜) ↦ P(X + v, 𝒜)`. -/
def trV (v : Fin g → R) : MvPolynomial (Fin g ⊕ Fin t) R →ₐ[R] MvPolynomial (Fin g ⊕ Fin t) R :=
  aeval (Sum.elim (fun j => X (Sum.inl j) + C (v j)) (fun k => X (Sum.inr k)))

theorem trV_zero : trV (t := t) (0 : Fin g → R) = AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  rintro (j | k) <;> simp [trV]

theorem trV_add (v v' : Fin g → R) : trV (t := t) (v + v') = (trV v).comp (trV v') := by
  apply MvPolynomial.algHom_ext
  rintro (j | k) <;> simp [trV, add_assoc]

theorem trV_apply_comm (u v : Fin g → R) (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    trV u (trV v P) = trV v (trV u P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← trV_add, ← trV_add, add_comm]

theorem trV_neg_apply (v : Fin g → R) (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    trV (-v) (trV v P) = P := by
  rw [← AlgHom.comp_apply, ← trV_add, neg_add_cancel, trV_zero, AlgHom.id_apply]

theorem trV_apply_neg (v : Fin g → R) (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    trV v (trV (-v) P) = P := by
  simpa using trV_neg_apply (-v) P

theorem trV_injective (v : Fin g → R) : Function.Injective (trV (t := t) v) :=
  Function.LeftInverse.injective (trV_neg_apply v)

theorem totalDegree_trV_le (v : Fin g → R) (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    (trV v P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [trV, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => totalDegree_pow _ _) ?_
  have h1 : ∀ i : Fin g ⊕ Fin t, (Sum.elim (fun j => X (Sum.inl j) + C (v j))
      (fun k => (X (Sum.inr k) : MvPolynomial (Fin g ⊕ Fin t) R)) i).totalDegree ≤ 1 := by
    rintro (j | k)
    · simp only [Sum.elim_inl]
      refine (totalDegree_add _ _).trans ?_
      simp [totalDegree_X, totalDegree_C]
    · simp [totalDegree_X]
  calc ∑ i ∈ m.support, m i * (Sum.elim (fun j => X (Sum.inl j) + C (v j))
        (fun k => (X (Sum.inr k) : MvPolynomial (Fin g ⊕ Fin t) R)) i).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
        simpa using Nat.mul_le_mul_left (m i) (h1 i)
    _ ≤ P.totalDegree := by
        have := le_totalDegree (Finsupp.mem_support_iff.1 hm |> fun h => (mem_support_iff.2 h))
        simpa [Finsupp.sum] using this

theorem trV_mem_restrict {d : ℕ} (v : Fin g → R) {P : MvPolynomial (Fin g ⊕ Fin t) R}
    (hP : P ∈ restrictTotalDegree (Fin g ⊕ Fin t) R d) :
    trV v P ∈ restrictTotalDegree (Fin g ⊕ Fin t) R d := by
  rw [mem_restrictTotalDegree] at hP ⊢
  exact (totalDegree_trV_le v P).trans hP

/-- For `W` of bounded degree, `T_v W = W` iff `T_v W ⊆ W`. -/
theorem map_trV_eq_iff (d : ℕ) (W : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R))
    (hW : W ≤ restrictTotalDegree (Fin g ⊕ Fin t) R d) (v : Fin g → R) :
    W.map (trV v).toLinearMap = W ↔ ∀ b ∈ W, trV v b ∈ W := by
  constructor
  · intro h b hb
    rw [← h]
    exact Submodule.mem_map_of_mem hb
  · intro h
    have hle : W.map (trV v).toLinearMap ≤ W := by
      rintro _ ⟨b, hb, rfl⟩
      exact h b hb
    have : FiniteDimensional R W :=
      Submodule.finiteDimensional_of_le hW
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    exact ((Submodule.equivMapOfInjective _ (trV_injective v) W).finrank_eq).symm

end Generic

/-! ## The entry polynomials -/

section Entry

variable {R : Type*} [Field R] {g t : ℕ}

/-- A polynomial map whose images of the variables have total degree `≤ 1` does not raise the
total degree. -/
theorem totalDegree_aeval_le_of_le_one {σ τ : Type*} (F : σ → MvPolynomial τ R)
    (hF : ∀ i, (F i).totalDegree ≤ 1) (P : MvPolynomial σ R) :
    (aeval F P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => totalDegree_pow _ _) ?_
  calc ∑ i ∈ m.support, m i * (F i).totalDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
        simpa using Nat.mul_le_mul_left (m i) (hF i)
    _ ≤ P.totalDegree := by
        have := le_totalDegree (Finsupp.mem_support_iff.1 hm |> fun h => (mem_support_iff.2 h))
        simpa [Finsupp.sum] using this

/-- The generic translate `P(X + V, 𝒜)`, with new variables `V`. -/
def trGen : MvPolynomial (Fin g ⊕ Fin t) R →ₐ[R] MvPolynomial ((Fin g ⊕ Fin t) ⊕ Fin g) R :=
  aeval (Sum.elim (fun j => X (Sum.inl (Sum.inl j)) + X (Sum.inr j)) (fun k => X (Sum.inl (Sum.inr k))))

theorem totalDegree_trGen_le (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    (trGen P).totalDegree ≤ P.totalDegree := by
  refine totalDegree_aeval_le_of_le_one _ ?_ P
  rintro (j | k)
  · simp only [Sum.elim_inl]
    refine (totalDegree_add _ _).trans ?_
    simp [totalDegree_X]
  · simp [totalDegree_X]

/-- Partial evaluation `V ↦ v`. -/
def evV (v : Fin g → R) :
    MvPolynomial ((Fin g ⊕ Fin t) ⊕ Fin g) R →ₐ[R] MvPolynomial (Fin g ⊕ Fin t) R :=
  aeval (Sum.elim X (fun j => C (v j)))

theorem evV_trGen (v : Fin g → R) (P : MvPolynomial (Fin g ⊕ Fin t) R) :
    evV v (trGen P) = trV v P := by
  rw [← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  rintro (j | k) <;> simp [trGen, evV, trV]

/-- The entry polynomial `v ↦ φ(T_v b)`. -/
def fpoly (φ : Module.Dual R (MvPolynomial (Fin g ⊕ Fin t) R)) (b : MvPolynomial (Fin g ⊕ Fin t) R) :
    MvPolynomial (Fin g) R :=
  ∑ μ ∈ (trGen b).support, C ((trGen b).coeff μ * φ (∏ i, X i ^ μ (Sum.inl i))) *
    ∏ j, X j ^ μ (Sum.inr j)

theorem totalDegree_fpoly_le (φ : Module.Dual R (MvPolynomial (Fin g ⊕ Fin t) R))
    (b : MvPolynomial (Fin g ⊕ Fin t) R) : (fpoly φ b).totalDegree ≤ b.totalDegree := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => totalDegree_pow _ _) ?_
  simp only [totalDegree_X, mul_one]
  refine le_trans ?_ (totalDegree_trGen_le b)
  refine le_trans ?_ (le_totalDegree hμ)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  exact Nat.le_add_left _ _

theorem eval_fpoly (φ : Module.Dual R (MvPolynomial (Fin g ⊕ Fin t) R))
    (b : MvPolynomial (Fin g ⊕ Fin t) R) (v : Fin g → R) :
    eval v (fpoly φ b) = φ (trV v b) := by
  classical
  rw [← evV_trGen]
  conv_rhs => rw [(trGen b).as_sum]
  simp only [fpoly, map_sum, map_mul, eval_C, map_prod, map_pow, eval_X]
  refine Finset.sum_congr rfl fun μ _ => ?_
  conv_rhs => rw [evV, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, algebraMap_eq]
  have : (C ((trGen b).coeff μ) * ((∏ i, X i ^ μ (Sum.inl i)) *
      ∏ j, (C (v j) : MvPolynomial (Fin g ⊕ Fin t) R) ^ μ (Sum.inr j))) =
      ((trGen b).coeff μ * ∏ j, v j ^ μ (Sum.inr j)) • ∏ i, X i ^ μ (Sum.inl i) := by
    rw [smul_eq_C_mul, map_mul, map_prod]
    simp only [map_pow]
    ring
  rw [this, map_smul, smul_eq_mul]
  ring

/-- The entries of `W → 𝒲 → 𝒲/W`: polynomials `f` of total degree `≤ d` in `v` with
`f(v) = φ(T_v b)`, `b ∈ W`, `φ` vanishing on `W`. -/
def entrySet (W : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R)) (d : ℕ) : Set (MvPolynomial (Fin g) R) :=
  {f | f.totalDegree ≤ d ∧ ∃ b ∈ W, ∃ φ : Module.Dual R (MvPolynomial (Fin g ⊕ Fin t) R),
    (∀ w ∈ W, φ w = 0) ∧ ∀ v, eval v f = φ (trV v b)}

/-- `S_W` is the zero locus of the entry polynomials. -/
theorem stab_eq_zeroLocus (d : ℕ) (W : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R))
    (hW : W ≤ restrictTotalDegree (Fin g ⊕ Fin t) R d) :
    {v : Fin g → R | W.map (trV v).toLinearMap = W} =
      {v | ∀ f ∈ entrySet W d, eval v f = 0} := by
  ext v
  simp only [Set.mem_setOf_eq, map_trV_eq_iff d W hW v]
  constructor
  · rintro h f ⟨-, b, hb, φ, hφ, hf⟩
    rw [hf]
    exact hφ _ (h b hb)
  · intro h b hb
    by_contra hn
    obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    have hφW : ∀ w ∈ W, φ w = 0 := fun w hw => by
      have : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
      rwa [hφ2, Submodule.mem_bot] at this
    have hmem : fpoly φ b ∈ entrySet W d :=
      ⟨(totalDegree_fpoly_le φ b).trans ((mem_restrictTotalDegree _ _ _).1 (hW hb)),
        b, hb, φ, hφW, eval_fpoly φ b⟩
    exact hφ1 (by rw [← eval_fpoly]; exact h _ hmem)

/-- The entry polynomials of `T_u W` are those of `W` ("translations commute"). -/
theorem entrySet_map_trV (d : ℕ) (W : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R))
    (u : Fin g → R) : entrySet (W.map (trV u).toLinearMap) d = entrySet W d := by
  ext f
  constructor
  · rintro ⟨hd, _, ⟨b, hb, rfl⟩, φ, hφ, hf⟩
    refine ⟨hd, b, hb, φ.comp (trV u).toLinearMap, fun w hw => hφ _ (Submodule.mem_map_of_mem hw),
      fun v => ?_⟩
    rw [hf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      trV_apply_comm]
  · rintro ⟨hd, b, hb, φ, hφ, hf⟩
    refine ⟨hd, trV u b, Submodule.mem_map_of_mem hb, φ.comp (trV (-u)).toLinearMap, ?_, fun v => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, trV_neg_apply]
      exact hφ w hw
    · rw [hf, LinearMap.comp_apply, AlgHom.toLinearMap_apply, trV_apply_comm, trV_neg_apply]

theorem entrySet_le (W : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R)) (d : ℕ) :
    Submodule.span R (entrySet W d) ≤ restrictTotalDegree (Fin g) R d :=
  Submodule.span_le.2 fun f hf => (mem_restrictTotalDegree _ _ _).2 hf.1

end Entry

/-! ## Reduced echelon bases -/

section Echelon

variable {F : Type*} [Field F] {σ : Type*}

/-- `B` is the reduced echelon basis of `W` for the monomial numbering `num` (the shape of
`Sec9Draft.IsRedEchelon`, over an arbitrary field). -/
def IsRedEch (num : (σ →₀ ℕ) → ℕ) (W : Submodule F (MvPolynomial σ F))
    (B : Finset (MvPolynomial σ F)) : Prop :=
  Submodule.span F (B : Set (MvPolynomial σ F)) = W ∧
  ∃ piv : MvPolynomial σ F → (σ →₀ ℕ), Set.InjOn piv B ∧ ∀ b ∈ B,
    b.coeff (piv b) = 1 ∧ (∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0) ∧
    ∀ m ∈ b.support, num (piv b) ≤ num m

theorem exists_isRedEch_aux (num : (σ →₀ ℕ) → ℕ) :
    ∀ (k : ℕ) (W : Submodule F (MvPolynomial σ F)), FiniteDimensional F W →
      Module.finrank F W = k → ∃ B, IsRedEch num W B := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro W hfd hk
  by_cases hW : W = ⊥
  · refine ⟨∅, by simp [hW], fun _ => 0, by simp, by simp⟩
  have hex : ∃ n, ∃ w ∈ W, ∃ m ∈ w.support, num m = n := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨m, hm⟩ := ne_zero_iff.1 hw0
    exact ⟨_, w, hw, m, mem_support_iff.2 hm, rfl⟩
  obtain ⟨w₁, hw₁, m₁, hm₁, hn₁⟩ := Nat.find_spec hex
  have hmin : ∀ w ∈ W, ∀ m ∈ w.support, num m₁ ≤ num m := fun w hw m hm => by
    rw [hn₁]; exact Nat.find_min' hex ⟨w, hw, m, hm, rfl⟩
  set c := w₁.coeff m₁ with hc
  have hc0 : c ≠ 0 := mem_support_iff.1 hm₁
  set W' : Submodule F (MvPolynomial σ F) := W ⊓ LinearMap.ker (lcoeff F m₁) with hW'
  have hW'le : W' ≤ W := inf_le_left
  have hfd' : FiniteDimensional F W' := Submodule.finiteDimensional_of_le hW'le
  have hlt : Module.finrank F W' < k := by
    rw [← hk]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW'le fun h => ?_)
    have : w₁ ∈ W' := h ▸ hw₁
    exact hc0 (by simpa [hW'] using (Submodule.mem_inf.1 this).2)
  obtain ⟨B', hB'span, piv', hinj', hB'⟩ := ih _ hlt W' hfd' rfl
  have hB'W' : ∀ b ∈ B', b ∈ W' := fun b hb => hB'span ▸ Submodule.subset_span hb
  have hB'm₁ : ∀ b ∈ B', b.coeff m₁ = 0 := fun b hb => by
    simpa [hW'] using (Submodule.mem_inf.1 (hB'W' b hb)).2
  set w₁' := c⁻¹ • w₁ with hw₁'
  set w₀ := w₁' - ∑ b ∈ B', w₁'.coeff (piv' b) • b with hw₀
  have hw₀W : w₀ ∈ W := by
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.sum_mem _ fun b hb => ?_)
    exact Submodule.smul_mem _ _ (hW'le (hB'W' b hb))
  have hw₀m₁ : w₀.coeff m₁ = 1 := by
    simp only [hw₀, coeff_sub, coeff_sum, coeff_smul, smul_eq_mul, hw₁']
    rw [Finset.sum_eq_zero fun b hb => by rw [hB'm₁ b hb, mul_zero]]
    simp [← hc, hc0]
  have hw₀piv : ∀ b ∈ B', w₀.coeff (piv' b) = 0 := fun b hb => by
    simp only [hw₀, coeff_sub, coeff_sum, coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single b, (hB' b hb).1, mul_one, sub_self]
    · intro b' hb' hne; rw [(hB' b hb).2.1 b' hb' hne, mul_zero]
    · intro h; exact absurd hb h
  have hw₀B' : w₀ ∉ B' := fun h => by
    have := hB'm₁ _ h; rw [hw₀m₁] at this; exact one_ne_zero this
  refine ⟨insert w₀ B', ?_, fun b => if b = w₀ then m₁ else piv' b, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hw₀W
      · exact hW'le (hB'W' b hb)
    · intro w hw
      have hw' : w - w.coeff m₁ • w₀ ∈ W' := by
        refine Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hw₀W), ?_⟩
        simp [hw₀m₁]
      rw [← hB'span] at hw'
      have h1 : w = (w - w.coeff m₁ • w₀) + w.coeff m₁ • w₀ := by abel
      rw [h1]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      refine Submodule.span_mono ?_ hw'
      intro x hx; simp [Finset.coe_insert, hx]
  · intro b hb b' hb' heq
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hb hb'
    rcases hb with rfl | hb <;> rcases hb' with rfl | hb'
    · rfl
    · exfalso
      simp only [if_pos rfl, ite_true, if_true, if_neg (fun h : b' = w₀ => hw₀B' (h ▸ hb'))] at heq
      have := hB'm₁ b' hb'; rw [heq, (hB' b' hb').1] at this; exact one_ne_zero this
    · exfalso
      simp only [if_pos rfl, ite_true, if_true, if_neg (fun h : b = w₀ => hw₀B' (h ▸ hb))] at heq
      have := hB'm₁ b hb; rw [← heq, (hB' b hb).1] at this; exact one_ne_zero this
    · simp only [if_neg (fun h : b = w₀ => hw₀B' (h ▸ hb)),
        if_neg (fun h : b' = w₀ => hw₀B' (h ▸ hb'))] at heq
      exact hinj' hb hb' heq
  · intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp only [if_pos rfl]
      refine ⟨hw₀m₁, fun b' hb' hne => ?_, fun m hm => hmin _ hw₀W m hm⟩
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact absurd rfl hne
      · exact hB'm₁ b' hb'
    · have hne : b ≠ w₀ := fun h => hw₀B' (h ▸ hb)
      simp only [if_neg hne]
      refine ⟨(hB' b hb).1, fun b' hb' hne' => ?_, (hB' b hb).2.2⟩
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact hw₀piv b hb
      · exact (hB' b hb).2.1 b' hb' hne'

/-- Every finite-dimensional space of polynomials has a reduced echelon basis. -/
theorem exists_isRedEch (num : (σ →₀ ℕ) → ℕ) (W : Submodule F (MvPolynomial σ F))
    [FiniteDimensional F W] : ∃ B, IsRedEch num W B :=
  exists_isRedEch_aux num _ W inferInstance rfl

/-- An element of an echelon space with vanishing pivot coordinates is `0`. -/
theorem eq_zero_of_isRedEch {W : Submodule F (MvPolynomial σ F)}
    {B : Finset (MvPolynomial σ F)} {piv : MvPolynomial σ F → (σ →₀ ℕ)}
    (hspan : Submodule.span F (B : Set (MvPolynomial σ F)) = W)
    (hB : ∀ b ∈ B, b.coeff (piv b) = 1 ∧ (∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0))
    {w : MvPolynomial σ F} (hw : w ∈ W) (h0 : ∀ b ∈ B, w.coeff (piv b) = 0) : w = 0 := by
  classical
  rw [← hspan, Submodule.mem_span_finset] at hw
  obtain ⟨c, -, rfl⟩ := hw
  have hc : ∀ b ∈ B, c b = 0 := fun b hb => by
    have := h0 b hb
    rw [coeff_sum, Finset.sum_eq_single b] at this
    · simpa [(hB b hb).1] using this
    · intro b' hb' hne; simp [(hB b hb).2 b' hb' hne]
    · intro h; exact absurd hb h
  exact Finset.sum_eq_zero fun b hb => by rw [hc b hb, zero_smul]

end Echelon

/-! ## Explicit generators of the entry space -/

section Gens

variable {R : Type*} [Field R] {g t : ℕ}

/-- The monomials of degree `≤ d`. -/
def monD (σ : Type*) [Finite σ] (d : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) d).toFinset

theorem mem_monD {σ : Type*} [Finite σ] {d : ℕ} {m : σ →₀ ℕ} : m ∈ monD σ d ↔ m.degree ≤ d := by
  simp [monD]

theorem support_subset_monD {σ : Type*} [Finite σ] {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.totalDegree ≤ d) : P.support ⊆ monD σ d := fun m hm =>
  mem_monD.2 (le_trans (le_of_eq rfl) ((le_totalDegree hm).trans hP))

/-- The functional `φ_m(P) = P_m - ∑_{b'} P_{piv b'} b'_m`, vanishing on the echelon space. -/
def phiM {σ : Type*} (B : Finset (MvPolynomial σ R)) (piv : MvPolynomial σ R → (σ →₀ ℕ))
    (m : σ →₀ ℕ) : Module.Dual R (MvPolynomial σ R) :=
  lcoeff R m - ∑ b' ∈ B, (b'.coeff m) • lcoeff R (piv b')

theorem phiM_apply {σ : Type*} (B : Finset (MvPolynomial σ R)) (piv : MvPolynomial σ R → (σ →₀ ℕ))
    (m : σ →₀ ℕ) (P : MvPolynomial σ R) :
    phiM B piv m P = P.coeff m - ∑ b' ∈ B, P.coeff (piv b') * b'.coeff m := by
  simp [phiM, mul_comm]

theorem phiM_vanish {σ : Type*} {B : Finset (MvPolynomial σ R)} {piv : MvPolynomial σ R → (σ →₀ ℕ)}
    (hB : ∀ b ∈ B, b.coeff (piv b) = 1 ∧ (∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0))
    (m : σ →₀ ℕ) : ∀ w ∈ Submodule.span R (B : Set (MvPolynomial σ R)), phiM B piv m w = 0 := by
  classical
  intro w hw
  refine Submodule.span_induction (p := fun w _ => phiM B piv m w = 0) ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hw
  intro b hb
  rw [phiM_apply, Finset.sum_eq_single b]
  · rw [(hB b hb).1, one_mul, sub_self]
  · intro b' hb' hne; rw [(hB b' hb').2 b hb (Ne.symm hne), zero_mul]
  · intro h; exact absurd hb h

theorem dual_expand {σ : Type*} [Finite σ] {B : Finset (MvPolynomial σ R)}
    {piv : MvPolynomial σ R → (σ →₀ ℕ)}
    (hB : ∀ b ∈ B, b.coeff (piv b) = 1 ∧ (∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0))
    {d : ℕ} (hBd : ∀ b ∈ B, b.totalDegree ≤ d)
    (φ : Module.Dual R (MvPolynomial σ R))
    (hφ : ∀ w ∈ Submodule.span R (B : Set (MvPolynomial σ R)), φ w = 0)
    (P : MvPolynomial σ R) (hP : P.totalDegree ≤ d) :
    φ P = ∑ m ∈ monD σ d, φ (monomial m 1) * phiM B piv m P := by
  classical
  set P' := P - ∑ b' ∈ B, P.coeff (piv b') • b' with hP'
  have h1 : φ P = φ P' := by
    rw [hP', map_sub, hφ _ (Submodule.sum_mem _ fun b hb =>
      Submodule.smul_mem _ _ (Submodule.subset_span hb)), sub_zero]
  have hP'd : P'.totalDegree ≤ d := by
    rw [hP']
    refine (totalDegree_sub _ _).trans (max_le hP ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
    exact (totalDegree_smul_le _ _).trans (hBd b hb)
  have h2 : P' = ∑ m ∈ monD σ d, P'.coeff m • monomial m 1 := by
    conv_lhs => rw [P'.as_sum]
    rw [Finset.sum_subset (support_subset_monD hP'd)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    · intro m _ hm
      rw [notMem_support_iff.1 hm, monomial_zero]
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, phiM_apply, hP']
  simp [coeff_sum, coeff_smul]

/-- The explicit generators `fpoly φ_m b`. -/
def gens (d : ℕ) (B : Finset (MvPolynomial (Fin g ⊕ Fin t) R))
    (piv : MvPolynomial (Fin g ⊕ Fin t) R → ((Fin g ⊕ Fin t) →₀ ℕ)) : Finset (MvPolynomial (Fin g) R) := by
  classical
  exact (monD (Fin g ⊕ Fin t) d ×ˢ B).image fun p => fpoly (phiM B piv p.1) p.2

theorem span_gens [Infinite R] (d : ℕ) (W : Submodule R (MvPolynomial (Fin g ⊕ Fin t) R))
    (hW : W ≤ restrictTotalDegree (Fin g ⊕ Fin t) R d)
    (B : Finset (MvPolynomial (Fin g ⊕ Fin t) R))
    (piv : MvPolynomial (Fin g ⊕ Fin t) R → ((Fin g ⊕ Fin t) →₀ ℕ))
    (hspan : Submodule.span R (B : Set _) = W)
    (hB : ∀ b ∈ B, b.coeff (piv b) = 1 ∧ (∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0)) :
    Submodule.span R (gens d B piv : Set (MvPolynomial (Fin g) R)) =
      Submodule.span R (entrySet W d) := by
  classical
  have hBW : ∀ b ∈ B, b ∈ W := fun b hb => hspan ▸ Submodule.subset_span hb
  have hBd : ∀ b ∈ B, b.totalDegree ≤ d := fun b hb => (mem_restrictTotalDegree _ _ _).1 (hW (hBW b hb))
  apply le_antisymm
  · refine Submodule.span_mono ?_
    intro f hf
    simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product] at hf
    obtain ⟨⟨m, b⟩, ⟨-, hb⟩, rfl⟩ := hf
    exact ⟨(totalDegree_fpoly_le _ _).trans (hBd b hb), b, hBW b hb, phiM B piv m,
      fun w hw => phiM_vanish hB m w (hspan ▸ hw), eval_fpoly _ b⟩
  · refine Submodule.span_le.2 ?_
    rintro f ⟨-, b₀, hb₀, φ, hφ, hf⟩
    rw [← hspan, Submodule.mem_span_finset] at hb₀
    obtain ⟨c, -, rfl⟩ := hb₀
    have hfeq : f = ∑ b ∈ B, ∑ m ∈ monD (Fin g ⊕ Fin t) d,
        (c b * φ (monomial m 1)) • fpoly (phiM B piv m) b := by
      apply MvPolynomial.funext
      intro v
      rw [hf, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [map_smul, map_smul, smul_eq_mul, map_sum,
        dual_expand hB hBd φ (fun w hw => hφ w (hspan ▸ hw)) _
          ((totalDegree_trV_le v b).trans (hBd b hb)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_eval, eval_fpoly]
      ring
    rw [hfeq]
    refine Submodule.sum_mem _ fun b hb => Submodule.sum_mem _ fun m hm =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
    exact ⟨⟨m, b⟩, ⟨hm, hb⟩, rfl⟩

end Gens

/-! ## Integer coefficients -/

section IntCoeff

variable {R : Type*} [Field R] {g t : ℕ}

theorem trGen_map_int (P : MvPolynomial (Fin g ⊕ Fin t) ℤ) :
    trGen (R := R) (MvPolynomial.map (Int.castRingHom R) P) =
      MvPolynomial.map (Int.castRingHom R) (aeval (Sum.elim
        (fun j => X (Sum.inl (Sum.inl j)) + X (Sum.inr j))
        (fun k => (X (Sum.inl (Sum.inr k)) : MvPolynomial ((Fin g ⊕ Fin t) ⊕ Fin g) ℤ))) P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [trGen]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp]
    congr 1
    rcases i with j | k <;> simp [trGen]

theorem coeff_trGen_monomial_int (m : (Fin g ⊕ Fin t) →₀ ℕ) (μ : ((Fin g ⊕ Fin t) ⊕ Fin g) →₀ ℕ) :
    ∃ z : ℤ, (trGen (R := R) (monomial m 1)).coeff μ = z := by
  have : (monomial m (1 : R)) = MvPolynomial.map (Int.castRingHom R) (monomial m 1) := by
    simp
  rw [this, trGen_map_int, coeff_map]
  exact ⟨_, rfl⟩

theorem coeff_prod_X_pow_int {σ : Type*} [Fintype σ] (e : σ → ℕ) (μ : σ →₀ ℕ) :
    ∃ z : ℤ, (∏ i, (X i : MvPolynomial σ R) ^ e i).coeff μ = z := by
  have : (∏ i, (X i : MvPolynomial σ R) ^ e i) =
      MvPolynomial.map (Int.castRingHom R) (∏ i, (X i : MvPolynomial σ ℤ) ^ e i) := by
    simp [map_prod, map_pow]
  rw [this, coeff_map]
  exact ⟨_, rfl⟩

theorem card_le_monD {σ : Type*} [Finite σ] {d : ℕ} {B : Finset (MvPolynomial σ R)}
    {piv : MvPolynomial σ R → (σ →₀ ℕ)} (hinj : Set.InjOn piv B)
    (hB : ∀ b ∈ B, b.coeff (piv b) = 1) (hBd : ∀ b ∈ B, b.totalDegree ≤ d) :
    B.card ≤ (monD σ d).card := by
  refine Finset.card_le_card_of_injOn piv (fun b hb => ?_) hinj
  refine support_subset_monD (hBd b hb) ?_
  rw [mem_support_iff, hB b hb]; exact one_ne_zero

end IntCoeff

/-! ## Heights of echelon coordinates (Cramer's rule) -/

section Heights

open ZilberPink.Infra.FFHeight ZilberPinkLowDim.Sec9Proofs Filter Matrix
open scoped ENNReal

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "𝔥" => frakH (stdHeight Fq Kb) M U
local notation "𝒦" => UPow Kb U

theorem frakH_sum_le (hM : ∀ n, 0 < M n) {ι : Type*} (s : Finset ι) (f : ι → 𝒦) :
    𝔥 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, 𝔥 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frakH_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frakH_add_le (Fq := Fq) U M hM _ _).trans (add_le_add_right ih _)

theorem frakH_prod_le (hM : ∀ n, 0 < M n) {ι : Type*} (s : Finset ι) (f : ι → 𝒦) :
    𝔥 (∏ i ∈ s, f i) ≤ ∑ i ∈ s, 𝔥 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frakH_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (frakH_mul_le (Fq := Fq) U M hM _ _).trans (add_le_add_right ih _)

theorem frakH_intCast (hU : (U : Filter ℕ) ≤ cofinite) (hMt : Tendsto M atTop atTop) (z : ℤ) :
    𝔥 (z : 𝒦) = 0 := by
  have : (z : 𝒦) = ZilberPinkLowDim.diag U (z : Kb) := by
    unfold ZilberPinkLowDim.diag
    rw [← map_intCast (WeakZilberPink.Ultraproduct.mk U (fun _ : ℕ => Kb)) z]
    rfl
  rw [this]
  exact frakH_diag (Fq := Fq) U M hU hMt _

theorem frakH_natCast (hU : (U : Filter ℕ) ≤ cofinite) (hMt : Tendsto M atTop atTop) (z : ℕ) :
    𝔥 (z : 𝒦) = 0 := by
  have := frakH_intCast (Fq := Fq) (Kb := Kb) U M hU hMt z
  simpa using this

theorem frakH_div_le (hM : ∀ n, 0 < M n) (x y : 𝒦) : 𝔥 (x / y) ≤ 𝔥 x + 𝔥 y := by
  rw [div_eq_mul_inv]
  refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
  rw [frakH_inv (Fq := Fq) U M]

theorem frakH_det_le (hU : (U : Filter ℕ) ≤ cofinite) (hM : ∀ n, 0 < M n)
    (hMt : Tendsto M atTop atTop) {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝒦)
    (ε : ℝ≥0∞) (hA : ∀ i j, 𝔥 (A i j) ≤ ε) :
    𝔥 A.det ≤ ((Fintype.card n).factorial * Fintype.card n : ℝ≥0∞) * ε := by
  rw [Matrix.det_apply']
  refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
  have hterm : ∀ τ : Equiv.Perm n, 𝔥 (((Equiv.Perm.sign τ : ℤ) : 𝒦) * ∏ i, A (τ i) i) ≤
      (Fintype.card n : ℝ≥0∞) * ε := by
    intro τ
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    rw [frakH_intCast (Fq := Fq) U M hU hMt, zero_add]
    refine (frakH_prod_le (Fq := Fq) U M hM _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hA (τ i) i).trans ?_
    simp
  refine (Finset.sum_le_sum fun τ _ => hterm τ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, mul_assoc]


theorem frakH_sub_le (hM : ∀ n, 0 < M n) (x y : 𝒦) : 𝔥 (x - y) ≤ 𝔥 x + 𝔥 y := by
  rw [sub_eq_add_neg]
  refine (frakH_add_le (Fq := Fq) U M hM _ _).trans ?_
  rw [frakH_neg (Fq := Fq) U M]

/-- Heights of the coefficients of the explicit generators. -/
theorem gens_coeff_le (hU : (U : Filter ℕ) ≤ cofinite) (hM : ∀ n, 0 < M n)
    (hMt : Tendsto M atTop atTop) {g t : ℕ} (d : ℕ)
    (B : Finset (MvPolynomial (Fin g ⊕ Fin t) 𝒦))
    (piv : MvPolynomial (Fin g ⊕ Fin t) 𝒦 → ((Fin g ⊕ Fin t) →₀ ℕ))
    (hBd : ∀ b ∈ B, b.totalDegree ≤ d) (ε : ℝ≥0∞) (hε : ∀ b ∈ B, ∀ m, 𝔥 (b.coeff m) ≤ ε) :
    ∀ f ∈ gens d B piv, ∀ ν, 𝔥 (f.coeff ν) ≤
      (((monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card : ℝ≥0∞) *
        ((monD (Fin g ⊕ Fin t) d).card + B.card)) * ε := by
  classical
  intro f hf ν
  simp only [gens, Finset.mem_image, Finset.mem_product] at hf
  obtain ⟨⟨m, b⟩, ⟨-, hb⟩, rfl⟩ := hf
  have hint : ∀ z : ℤ, 𝔥 (z : 𝒦) = 0 := frakH_intCast (Fq := Fq) U M hU hMt
  -- coefficients of the generic translate
  have hc : ∀ μ, 𝔥 ((trGen b).coeff μ) ≤ ((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε := by
    intro μ
    have hb' : b = ∑ m' ∈ b.support, b.coeff m' • monomial m' (1 : 𝒦) := by
      conv_lhs => rw [b.as_sum]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hb', map_sum, coeff_sum]
    refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
    have hterm : ∀ m' ∈ b.support, 𝔥 ((trGen (b.coeff m' • monomial m' (1 : 𝒦))).coeff μ) ≤ ε := by
      intro m' _
      rw [map_smul, coeff_smul, smul_eq_mul]
      refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
      obtain ⟨z, hz⟩ := coeff_trGen_monomial_int (R := 𝒦) m' μ
      rw [hz, hint, add_zero]
      exact hε b hb m'
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact support_subset_monD (hBd b hb)
  -- values of `φ_m` on monomials
  have hφ : ∀ e : (Fin g ⊕ Fin t) → ℕ,
      𝔥 (phiM B piv m (∏ i, X i ^ e i)) ≤ (B.card : ℝ≥0∞) * ε := by
    intro e
    rw [phiM_apply]
    refine (frakH_sub_le U M hM _ _).trans ?_
    obtain ⟨z, hz⟩ := coeff_prod_X_pow_int (R := 𝒦) e m
    rw [hz, hint, zero_add]
    refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
    have hterm : ∀ b' ∈ B, 𝔥 ((∏ i, (X i : MvPolynomial (Fin g ⊕ Fin t) 𝒦) ^ e i).coeff (piv b') *
        b'.coeff m) ≤ ε := by
      intro b' hb'
      refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
      obtain ⟨z', hz'⟩ := coeff_prod_X_pow_int (R := 𝒦) e (piv b')
      rw [hz', hint, zero_add]
      exact hε b' hb' m
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [fpoly, coeff_sum]
  refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
  have hterm : ∀ μ ∈ (trGen b).support, 𝔥 ((C ((trGen b).coeff μ *
      phiM B piv m (∏ i, X i ^ μ (Sum.inl i))) * ∏ j, (X j : MvPolynomial (Fin g) 𝒦) ^ μ (Sum.inr j)).coeff ν) ≤
      ((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε + (B.card : ℝ≥0∞) * ε := by
    intro μ _
    rw [coeff_C_mul]
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    obtain ⟨z, hz⟩ := coeff_prod_X_pow_int (R := 𝒦) (fun j => μ (Sum.inr j)) ν
    rw [hz, hint, add_zero]
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans (add_le_add (hc μ) (hφ _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((trGen b).support.card : ℝ≥0∞) ≤ (monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card := by
    exact_mod_cast Finset.card_le_card (support_subset_monD ((totalDegree_trGen_le b).trans (hBd b hb)))
  calc ((trGen b).support.card : ℝ≥0∞) * (((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε +
        (B.card : ℝ≥0∞) * ε)
      ≤ (monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card * (((monD (Fin g ⊕ Fin t) d).card : ℝ≥0∞) * ε +
        (B.card : ℝ≥0∞) * ε) := by gcongr
    _ = _ := by ring

/-- **Cramer's rule bound.** If `W` is spanned by `G`, all of whose coordinates have
`𝔥 ≤ ε`, then the reduced echelon coordinates of `W` have `𝔥 ≤ C ε` with `C` depending only on
`dim W`. -/
theorem echelon_coeff_le (hU : (U : Filter ℕ) ≤ cofinite) (hM : ∀ n, 0 < M n)
    (hMt : Tendsto M atTop atTop) {σ : Type*} (num : (σ →₀ ℕ) → ℕ)
    (W : Submodule 𝒦 (MvPolynomial σ 𝒦)) (B : Finset (MvPolynomial σ 𝒦)) (hB : IsRedEch num W B)
    (G : Finset (MvPolynomial σ 𝒦)) (hG : Submodule.span 𝒦 (G : Set (MvPolynomial σ 𝒦)) = W)
    (ε : ℝ≥0∞) (hε : ∀ g ∈ G, ∀ m, 𝔥 (g.coeff m) ≤ ε) :
    ∀ b ∈ B, ∀ m, 𝔥 (b.coeff m) ≤
      ((B.card : ℝ≥0∞) * (2 * ((B.card.factorial : ℝ≥0∞) * B.card) + 1)) * ε := by
  classical
  obtain ⟨hspan, piv, hinj, hBp⟩ := hB
  have hBli : LinearIndependent 𝒦 (fun x : B => (x : MvPolynomial σ 𝒦)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have := congrArg (fun P : MvPolynomial σ 𝒦 => P.coeff (piv x)) hc
    simp only [coeff_sum, coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single x] at this
    · simpa [(hBp x x.2).1] using this
    · intro y _ hne
      rw [(hBp x x.2).2.1 y y.2 (fun h => hne (Subtype.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  obtain ⟨s, hsG, hsspan, hsli⟩ := exists_linearIndependent 𝒦 (G : Set (MvPolynomial σ 𝒦))
  have hsfin : s.Finite := G.finite_toSet.subset hsG
  let _ := hsfin.fintype
  have hrangeB : Set.range (fun x : B => (x : MvPolynomial σ 𝒦)) = (B : Set _) := by
    ext y; simp
  have hcard : Fintype.card s = Fintype.card B := by
    have h1 := finrank_span_eq_card hsli
    have h2 := finrank_span_eq_card hBli
    rw [Subtype.range_coe, hsspan, hG] at h1
    rw [hrangeB, hspan] at h2
    rw [← h1, ← h2]
  let e : B ≃ s := Fintype.equivOfCardEq hcard.symm
  let A : Matrix B B 𝒦 := fun i j => ((e i : s) : MvPolynomial σ 𝒦).coeff (piv j)
  have hemem : ∀ i, ((e i : s) : MvPolynomial σ 𝒦) ∈ W := fun i =>
    hG ▸ Submodule.subset_span (hsG (e i).2)
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz0, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hz0
    have hw : (∑ i, z i • ((e i : s) : MvPolynomial σ 𝒦)) = 0 := by
      refine eq_zero_of_isRedEch hspan (fun b hb => ⟨(hBp b hb).1, (hBp b hb).2.1⟩)
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hemem i)) fun b hb => ?_
      have := congrFun hz ⟨b, hb⟩
      simpa [Matrix.vecMul, dotProduct, A, coeff_sum] using this
    have hli : LinearIndependent 𝒦 (fun i : B => ((e i : s) : MvPolynomial σ 𝒦)) :=
      hsli.comp e e.injective
    exact funext (Fintype.linearIndependent_iff.1 hli z hw)
  set r := Fintype.card B with hr
  have hentry : ∀ i j, 𝔥 (A i j) ≤ ε := fun i j => hε _ (Finset.mem_coe.1 (hsG (e i).2)) _
  have hinv : ∀ k i, 𝔥 (A⁻¹ k i) ≤ (2 * ((r.factorial : ℝ≥0∞) * r)) * ε := by
    intro k i
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    rw [frakH_inv (Fq := Fq) U M, Matrix.adjugate_apply]
    have h1 := frakH_det_le (Fq := Fq) U M hU hM hMt A ε hentry
    have h2 := frakH_det_le (Fq := Fq) U M hU hM hMt (A.updateRow i (Pi.single k 1)) ε
      (fun a b => by
        rw [Matrix.updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · rw [frakH_one]; exact bot_le
          · rw [frakH_zero]; exact bot_le
        · exact hentry a b)
    calc _ ≤ ((r.factorial : ℝ≥0∞) * r) * ε + ((r.factorial : ℝ≥0∞) * r) * ε := add_le_add h1 h2
      _ = _ := by ring
  intro b₀ hb₀ m
  have hb₀W : b₀ ∈ Submodule.span 𝒦 (Set.range fun i : B => ((e i : s) : MvPolynomial σ 𝒦)) := by
    have hr' : Set.range (fun i : B => ((e i : s) : MvPolynomial σ 𝒦)) = s := by
      ext y; constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩
    rw [hr', hsspan, hG, ← hspan]
    exact Submodule.subset_span hb₀
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒦).1 hb₀W
  have hyA : y ᵥ* A = Pi.single (⟨b₀, hb₀⟩ : B) 1 := by
    funext j
    have := congrArg (fun P : MvPolynomial σ 𝒦 => P.coeff (piv j)) hy
    simp only [coeff_sum, coeff_smul, smul_eq_mul] at this
    rw [Matrix.vecMul, dotProduct]
    simp only [A]
    rw [this, Pi.single_apply]
    split_ifs with hj
    · rw [hj]; exact (hBp b₀ hb₀).1
    · exact (hBp j j.2).2.1 b₀ hb₀ (fun h => hj (Subtype.ext h.symm))
  have hy' : y = Pi.single (⟨b₀, hb₀⟩ : B) 1 ᵥ* A⁻¹ := by
    rw [← hyA, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.vecMul_one]
  have hyi : ∀ i, 𝔥 (y i) ≤ (2 * ((r.factorial : ℝ≥0∞) * r)) * ε := by
    intro i
    rw [hy']
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single (⟨b₀, hb₀⟩ : B)]
    · rw [if_pos rfl, one_mul]; exact hinv _ _
    · intro k _ hk; rw [if_neg hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hy, coeff_sum]
  refine (frakH_sum_le (Fq := Fq) U M hM _ _).trans ?_
  have hterm : ∀ i : B, 𝔥 ((y i • ((e i : s) : MvPolynomial σ 𝒦)).coeff m) ≤
      (2 * ((r.factorial : ℝ≥0∞) * r) + 1) * ε := by
    intro i
    rw [coeff_smul, smul_eq_mul]
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    calc _ ≤ (2 * ((r.factorial : ℝ≥0∞) * r)) * ε + ε := add_le_add (hyi i) (hε _ (Finset.mem_coe.1 (hsG (e i).2)) m)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  have hrB : r = B.card := by rw [hr, Fintype.card_coe]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hr, hrB, mul_assoc]

end Heights

/-! ## `S_I` is defined over `F_0` -/

section DefinedOverF0

open ZilberPink.Infra.FFHeight ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Draft Filter Topology
open scoped ENNReal

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

local notation "𝔥" => frakH (stdHeight Fq Kb) M U
local notation "𝒦" => UPow Kb U

theorem translV_eq_trV {g t : ℕ} (v : Fin g → 𝒦) : translV (Kb := Kb) U v (t := t) = trV v := rfl

/-- `idealW` at `y - u` is the translate of `idealW` at `y` (`I_N = T_{u_N} I`). -/
theorem idealW_sub {g t : ℕ} (L : Subfield 𝒦) (d : ℕ) (y : Fin g → 𝒦) (a : Fin t → 𝒦)
    (u : Fin g → L) :
    idealW U L d (fun j => y j - u j) a = (idealW U L d y a).map (trV u).toLinearMap := by
  have hcomp : ∀ (y' : Fin g → 𝒦) (u' : Fin g → L),
      (aeval (R := L) (Sum.elim (fun j => y' j - u' j) a)).comp (trV u') =
        aeval (R := L) (Sum.elim y' a) := by
    intro y' u'
    apply MvPolynomial.algHom_ext
    rintro (j | k)
    · simp [trV]; exact sub_add_cancel _ _
    · simp [trV]
  ext P
  simp only [idealW, Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker,
    AlgHom.toLinearMap_apply, mem_restrictTotalDegree]
  constructor
  · rintro ⟨hd, hP⟩
    refine ⟨trV (-u) P, ⟨(totalDegree_trV_le _ _).trans hd, ?_⟩, trV_apply_neg u P⟩
    have := congrArg (fun φ => φ (trV (-u) P)) (hcomp y u)
    simp only [AlgHom.comp_apply, trV_apply_neg] at this
    rw [← this, hP]
  · rintro ⟨Q, ⟨hd, hQ⟩, rfl⟩
    refine ⟨(totalDegree_trV_le _ _).trans hd, ?_⟩
    have := congrArg (fun φ => φ Q) (hcomp y u)
    simp only [AlgHom.comp_apply] at this
    rw [this, hQ]

theorem map_subtype_trV {g t : ℕ} (L : Subfield 𝒦) (u : Fin g → L)
    (P : MvPolynomial (Fin g ⊕ Fin t) L) :
    MvPolynomial.map L.subtype (trV u P) = trV (fun j => (u j : 𝒦)) (MvPolynomial.map L.subtype P) := by
  have : (MvPolynomial.map L.subtype).comp (trV (t := t) u).toRingHom =
      (trV (fun j => (u j : 𝒦))).toRingHom.comp (MvPolynomial.map L.subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [trV]
    · rintro (j | k) <;> simp [trV]
  exact congrArg (fun φ : MvPolynomial (Fin g ⊕ Fin t) L →+* MvPolynomial (Fin g ⊕ Fin t) 𝒦 => φ P) this

/-- The `𝒦`-span of an `L`-subspace. -/
def spanK {g t : ℕ} (L : Subfield 𝒦) (I : Submodule L (MvPolynomial (Fin g ⊕ Fin t) L)) :
    Submodule 𝒦 (MvPolynomial (Fin g ⊕ Fin t) 𝒦) :=
  Submodule.span 𝒦 (MvPolynomial.map L.subtype '' (I : Set (MvPolynomial (Fin g ⊕ Fin t) L)))

theorem spanK_map_trV {g t : ℕ} (L : Subfield 𝒦) (I : Submodule L (MvPolynomial (Fin g ⊕ Fin t) L))
    (u : Fin g → L) :
    spanK U L (I.map (trV u).toLinearMap) = (spanK U L I).map (trV (fun j => (u j : 𝒦))).toLinearMap := by
  rw [spanK, spanK, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  ext Q
  simp [map_subtype_trV]

theorem spanK_le {g t : ℕ} (L : Subfield 𝒦) (d : ℕ) (y : Fin g → 𝒦) (a : Fin t → 𝒦) :
    spanK U L (idealW U L d y a) ≤ restrictTotalDegree (Fin g ⊕ Fin t) 𝒦 d := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨P, hP, rfl⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree]
  exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans
    ((mem_restrictTotalDegree _ _ _).1 (Submodule.mem_inf.1 hP).1)

open Classical in
/-- The image of an `L`-echelon basis is a `𝒦`-echelon basis of the `𝒦`-span. -/
theorem isRedEch_map {σ : Type*} (L : Subfield 𝒦) (num : (σ →₀ ℕ) → ℕ)
    (I : Submodule L (MvPolynomial σ L)) (B : Finset (MvPolynomial σ L)) (hB : IsRedEch num I B) :
    IsRedEch num (Submodule.span 𝒦 (MvPolynomial.map L.subtype '' (I : Set (MvPolynomial σ L))))
      (B.image (MvPolynomial.map L.subtype)) := by
  classical
  obtain ⟨hspan, piv, hinj, hBp⟩ := hB
  have hinjm : Function.Injective (MvPolynomial.map (σ := σ) L.subtype) :=
    MvPolynomial.map_injective _ L.subtype_injective
  set f := MvPolynomial.map (σ := σ) L.subtype with hf
  refine ⟨?_, fun P => piv (Function.invFun f P), ?_, ?_⟩
  · apply le_antisymm
    · refine Submodule.span_mono ?_
      intro P hP
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hP
      obtain ⟨b, hb, rfl⟩ := hP
      exact ⟨b, hspan ▸ Submodule.subset_span hb, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨P, hP, rfl⟩
      rw [← hspan] at hP
      refine Submodule.span_induction (p := fun P _ => f P ∈ Submodule.span 𝒦
        ((B.image f : Finset _) : Set (MvPolynomial σ 𝒦))) ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx => ?_) hP
      · intro b hb
        exact Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨b, hb, rfl⟩)
      · have : f (c • x) = (c : 𝒦) • f x := by
          rw [hf, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]; rfl
        rw [this]; exact Submodule.smul_mem _ _ hx
  · intro P hP Q hQ hPQ
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hP hQ
    obtain ⟨b, hb, rfl⟩ := hP
    obtain ⟨b', hb', rfl⟩ := hQ
    simp only [Function.leftInverse_invFun hinjm _] at hPQ
    rw [hinj hb hb' hPQ]
  · intro P hP
    simp only [Finset.mem_image] at hP
    obtain ⟨b, hb, rfl⟩ := hP
    simp only [Function.leftInverse_invFun hinjm _]
    refine ⟨by rw [hf, coeff_map, (hBp b hb).1, map_one], fun P' hP' hne => ?_, fun m hm => ?_⟩
    · simp only [Finset.mem_image] at hP'
      obtain ⟨b', hb', rfl⟩ := hP'
      rw [hf, coeff_map, (hBp b hb).2.1 b' hb' (fun h => hne (h ▸ rfl)), map_zero]
    · refine (hBp b hb).2.2 m ?_
      rw [mem_support_iff] at hm ⊢
      rw [hf, coeff_map] at hm
      exact fun h => hm (by rw [h, map_zero])

theorem exists_isRedEch_map {σ : Type*} (L : Subfield 𝒦) (num : (σ →₀ ℕ) → ℕ)
    (I : Submodule L (MvPolynomial σ L)) (B : Finset (MvPolynomial σ L)) (hB : IsRedEch num I B) :
    ∃ B' : Finset (MvPolynomial σ 𝒦),
      IsRedEch num (Submodule.span 𝒦 (MvPolynomial.map L.subtype '' (I : Set (MvPolynomial σ L)))) B' ∧
      ∀ b ∈ B', ∃ b₀ ∈ B, b = MvPolynomial.map L.subtype b₀ := by
  classical
  refine ⟨_, isRedEch_map U L num I B hB, fun b hb => ?_⟩
  simp only [Finset.mem_image] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  exact ⟨b₀, hb₀, rfl⟩

theorem zeroLocus_span {R : Type*} [Field R] {g : ℕ} (S : Set (MvPolynomial (Fin g) R)) (v : Fin g → R) :
    (∀ f ∈ Submodule.span R S, eval v f = 0) ↔ ∀ f ∈ S, eval v f = 0 := by
  refine ⟨fun h f hf => h f (Submodule.subset_span hf), fun h f hf => ?_⟩
  refine Submodule.span_induction (p := fun f _ => eval v f = 0) h (by simp)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [smul_eval, hx, mul_zero]) hf


theorem tendsto_eps (B' : ℝ) (k : ℕ) (q : ℝ) (hq : 1 < q) :
    Tendsto (fun N : ℕ => ENNReal.ofReal (B' * ((N : ℝ) + 1) ^ k * q ^ (-(N : ℤ)))) atTop (𝓝 0) := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt k hq
  have h2 := (tendsto_add_atTop_iff_nat 1).2 h1
  have h3 := h2.const_mul (B' * q)
  rw [mul_zero] at h3
  have hq0 : q ≠ 0 := by linarith
  have heq : ∀ N : ℕ, B' * ((N : ℝ) + 1) ^ k * q ^ (-(N : ℤ)) =
      B' * q * (((N + 1 : ℕ) : ℝ) ^ k / q ^ (N + 1)) := by
    intro N
    rw [zpow_neg, zpow_natCast, pow_succ]
    push_cast
    field_simp
  simp_rw [heq]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal h3

/-- The constant of `definedOverF0_step`. -/
def stabConst (g t d r : ℕ) : ℕ :=
  r * (2 * (r.factorial * r) + 1) *
    ((monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card * ((monD (Fin g ⊕ Fin t) d).card + (monD (Fin g ⊕ Fin t) d).card))

set_option maxHeartbeats 1600000 in
/-- One step `N`: the echelon coordinates of the entry space have `𝔥 ≤ C ε_N`. -/
theorem definedOverF0_step (hUc : (U : Filter ℕ) ≤ cofinite) (hM : ∀ n, 0 < M n)
    (hMt : Tendsto M atTop atTop) {g t : ℕ} (L : Subfield 𝒦) (d : ℕ)
    (x : Fin g → 𝒦) (a : Fin t → 𝒦) (uL : Fin g → L)
    (num : ((Fin g ⊕ Fin t) →₀ ℕ) → ℕ) (εN : ℝ≥0∞)
    (hsmall : ∀ e ∈ echelonCoords U L num
      (MvPolynomial.map ((RingEquiv.refl L : L ≃+* L) : L →+* L) ''
        (idealW U L d (fun j => x j - uL j) a : Set (MvPolynomial (Fin g ⊕ Fin t) L))), 𝔥 e ≤ εN)
    (BE : Finset (MvPolynomial (Fin g) 𝒦))
    (hBE : IsRedEch (fun _ => 0) (Submodule.span 𝒦 (entrySet (spanK U L (idealW U L d x a)) d)) BE) :
    ∀ f ∈ BE, ∀ m, 𝔥 (f.coeff m) ≤ (stabConst g t d BE.card : ℝ≥0∞) * εN := by
  classical
  intro f hf m
  set IN := idealW U L d (fun j => x j - uL j) a with hINdef
  have hfd : FiniteDimensional L IN :=
    Submodule.finiteDimensional_of_le (inf_le_left : IN ≤ restrictTotalDegree _ L d)
  obtain ⟨BN, hBN⟩ := exists_isRedEch num IN
  have hmapid : MvPolynomial.map ((RingEquiv.refl L : L ≃+* L) : L →+* L) =
      RingHom.id (MvPolynomial (Fin g ⊕ Fin t) L) := by
    apply MvPolynomial.ringHom_ext <;> intro _ <;> simp
  have hBNsmall : ∀ b ∈ BN, ∀ m', 𝔥 ((b.coeff m' : L) : 𝒦) ≤ εN := by
    intro b hb m'
    refine hsmall _ ⟨BN, ?_, b, hb, m', rfl⟩
    obtain ⟨h1, h2⟩ := hBN
    refine ⟨?_, h2⟩
    rw [h1, hmapid, RingHom.coe_id, Set.image_id, Submodule.span_eq]
  obtain ⟨B', ⟨hspan', piv', hinj', hBp'⟩, hB'⟩ := exists_isRedEch_map U L num IN BN hBN
  replace hspan' : Submodule.span 𝒦 (B' : Set (MvPolynomial (Fin g ⊕ Fin t) 𝒦)) = spanK U L IN :=
    hspan'
  have hIN : IN = (idealW U L d x a).map (trV uL).toLinearMap := idealW_sub U L d x a uL
  have hEN : Submodule.span 𝒦 (entrySet (spanK U L IN) d) =
      Submodule.span 𝒦 (entrySet (spanK U L (idealW U L d x a)) d) := by
    rw [hIN, spanK_map_trV, entrySet_map_trV]
  have hINle : spanK U L IN ≤ restrictTotalDegree (Fin g ⊕ Fin t) 𝒦 d := spanK_le U L d _ a
  have hBNd : ∀ b ∈ B', b.totalDegree ≤ d := fun b hb =>
    (mem_restrictTotalDegree _ _ _).1 (hINle (hspan' ▸ Submodule.subset_span hb))
  have hgens := span_gens d (spanK U L IN) hINle B' piv'
    hspan' (fun b hb => ⟨(hBp' b hb).1, (hBp' b hb).2.1⟩)
  have hcoords : ∀ b ∈ B', ∀ m', 𝔥 (b.coeff m') ≤ εN := by
    intro b hb m'
    obtain ⟨b₀, hb₀, rfl⟩ := hB' b hb
    rw [coeff_map]
    exact hBNsmall b₀ hb₀ m'
  have hgc := gens_coeff_le (Fq := Fq) U M hUc hM hMt d _ piv' hBNd εN hcoords
  have hcard := card_le_monD hinj' (fun b hb => (hBp' b hb).1) hBNd
  set C₁ : ℝ≥0∞ := ((monD ((Fin g ⊕ Fin t) ⊕ Fin g) d).card : ℝ≥0∞) *
    ((monD (Fin g ⊕ Fin t) d).card + (monD (Fin g ⊕ Fin t) d).card) with hC₁
  have hgc' : ∀ f' ∈ gens d B' piv', ∀ ν,
      𝔥 (f'.coeff ν) ≤ C₁ * εN := by
    intro f' hf' ν
    refine (hgc f' hf' ν).trans ?_
    rw [hC₁]
    gcongr
  have := echelon_coeff_le (Fq := Fq) U M hUc hM hMt (fun _ => 0) _ BE hBE _
    (hgens.trans hEN) (C₁ * εN) hgc' f hf m
  refine this.trans (le_of_eq ?_)
  rw [hC₁, stabConst]
  push_cast
  ring

/-- **First sentence of `lem:stabilizer`, "defined over `F_0`"**, from the bounds of
`lem:smallheight` with `σ = 1` for the translates `I_N = T_{u_N} I`, `u_N ∈ L`, `ε_N → 0`. -/
theorem definedOverF0_core (hU : UltraSetting U M) {g t : ℕ} (L : Subfield 𝒦) (d : ℕ)
    (x : Fin g → 𝒦) (a : Fin t → 𝒦) (u : ℕ → Fin g → 𝒦) (hu : ∀ N j, u N j ∈ L)
    (num : ((Fin g ⊕ Fin t) →₀ ℕ) → ℕ) (ε : ℕ → ℝ≥0∞) (hε : Tendsto ε atTop (𝓝 0))
    (hsmall : ∀ N, ∀ e ∈ echelonCoords U L num
      (MvPolynomial.map ((RingEquiv.refl L : L ≃+* L) : L →+* L) ''
        (idealW U L d (fun j => x j - u N j) a : Set (MvPolynomial (Fin g ⊕ Fin t) L))), 𝔥 e ≤ ε N) :
    ∃ T : Set (MvPolynomial (Fin g) 𝒦),
      (∀ f ∈ T, ∀ m, f.coeff m ∈ F0 (stdHeight Fq Kb) M U) ∧
      {v : Fin g → 𝒦 | (spanK U L (idealW U L d x a)).map (translV U v).toLinearMap =
        spanK U L (idealW U L d x a)} = {v | ∀ f ∈ T, eval v f = 0} := by
  classical
  obtain ⟨hUc, hM, hMt⟩ := hU
  have hIK := spanK_le U L d x a
  have hE : Submodule.span 𝒦 (entrySet (spanK U L (idealW U L d x a)) d) ≤
      restrictTotalDegree (Fin g) 𝒦 d := entrySet_le _ d
  have : FiniteDimensional 𝒦 (Submodule.span 𝒦 (entrySet (spanK U L (idealW U L d x a)) d)) :=
    Submodule.finiteDimensional_of_le hE
  obtain ⟨BE, hBE⟩ := exists_isRedEch (fun _ => 0)
    (Submodule.span 𝒦 (entrySet (spanK U L (idealW U L d x a)) d))
  refine ⟨BE, ?_, ?_⟩
  · intro f hf m
    have key : ∀ N, 𝔥 (f.coeff m) ≤ (stabConst g t d BE.card : ℝ≥0∞) * ε N := fun N =>
      definedOverF0_step (Fq := Fq) U M hUc hM hMt L d x a (fun j => ⟨u N j, hu N j⟩) num (ε N)
        (hsmall N) BE hBE f hf m
    have hlim : Tendsto (fun N => (stabConst g t d BE.card : ℝ≥0∞) * ε N) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hε (Or.inr (ENNReal.natCast_ne_top (stabConst g t d BE.card)))
      simpa using this
    show 𝔥 (f.coeff m) = 0
    exact le_antisymm (ge_of_tendsto' hlim key) bot_le
  · ext v
    simp only [Set.mem_setOf_eq]
    rw [translV_eq_trV]
    have h1 := Set.ext_iff.1 (stab_eq_zeroLocus d _ hIK) v
    simp only [Set.mem_setOf_eq] at h1
    rw [h1, ← zeroLocus_span, ← hBE.1, zeroLocus_span]

end DefinedOverF0

end

end ZilberPinkLowDim.Sec9StabilizerAux
