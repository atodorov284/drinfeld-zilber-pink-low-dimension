module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields
public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerAux
public import DrinfeldZilberPinkLowDim.Proofs.Sec9SmallHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerCoset
public import DrinfeldZilberPinkLowDim.Proofs.Sec9StabilizerLimit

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
# `lem:stabilizer`: statement-first split of `Sec9Draft.stabilizer`

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, Lemma `lem:stabilizer`. Target: `stabilizer_proof`, the exact type of
the frozen draft `Sec9Draft.stabilizer`, assembled from four helpers, one per clause:

* `stab_ne_univ` (proved): "If `S_I = 𝒦^g`, then `P_0(x+v, a) = 0` for all `v`, so `a = 0`."
  (`P_0 = ∑_k A_k X^{α_k} ∈ I`, `𝒦` infinite, `α` injective.)
* `stab_subgroup` (proved): `S_I` is a subgroup (translations compose, `translV_add`).
* `stab_defined_over_F0` (proved modulo the draft `Sec9Draft.smallheight`, being proved by
  `opus-zpl-s9m`; replace the call by `smallheight_proof` once merged): "`S_I` is cut out by the
  entries of `I → 𝒲 → 𝒲/I`, polynomials in `v`; the span of the entry polynomials is the same for
  `I_N = T_{u_N} I`, and its echelon coefficients have `𝔥 ≤ B''(N+1)^{3d'}q^{-N}` for every `N` by
  Lemma `lem:smallheight` with `σ = 1`, hence `𝔥 = 0`." All the linear algebra and height
  bookkeeping is in `Proofs/Sec9StabilizerAux.lean` (`definedOverF0_core`).
* `stab_limit` (proved) from `stab_small_coset` (proved: the second ultrapower `F_{00}`,
  Nullstellensatz, Łoś, `Infra/UltraNullstellensatz.lean`, `Proofs/Sec9StabilizerCoset.lean`; small
  `v_N` with `δ_N - v_N ∈ S_I`) and `stab_limit_of_small_coset` (proved: additivity of `Q`,
  `lem:truncML`(i),(iii), continuity of `Q`, `Proofs/Sec9StabilizerLimit.lean`). The only remaining
  `sorry`s below this file are those of `lem:smallheight` (`Sec9SmallHeight`).

Author: `opus-zpl-s9j` (2026-12-26); `stab_defined_over_F0` and the split of `stab_limit` by
`opus-zpl-s9r` (2026-12-26); `stab_small_coset`, `stab_limit_of_small_coset` by `opus-zpl-f9b`
(2026-12-26).
-/

universe u v w

namespace ZilberPinkLowDim.Sec9Stabilizer

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink Filter
open ZilberPinkLowDim.Sec9Draft
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)
variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-! ## Translations -/

section Transl

variable {g t : ℕ}

theorem translV_zero : translV (Kb := Kb) U (0 : Fin g → Kst (Kb := Kb) U) (t := t) =
    AlgHom.id _ _ := by
  apply MvPolynomial.algHom_ext
  rintro (j | k) <;> simp [translV]

theorem translV_add (v v' : Fin g → Kst (Kb := Kb) U) :
    translV U (v + v') (t := t) = (translV U v).comp (translV U v') := by
  apply MvPolynomial.algHom_ext
  rintro (j | k) <;> simp [translV, add_assoc]

/-- **`S_I` is a subgroup** (first sentence of `lem:stabilizer`, group part). -/
theorem stab_subgroup
    (IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin g ⊕ Fin t) (Kst (Kb := Kb) U))) :
    0 ∈ {v : Fin g → Kst (Kb := Kb) U | IK.map (translV U v).toLinearMap = IK} ∧
    (∀ v ∈ {v : Fin g → Kst (Kb := Kb) U | IK.map (translV U v).toLinearMap = IK},
      ∀ v' ∈ {v : Fin g → Kst (Kb := Kb) U | IK.map (translV U v).toLinearMap = IK},
        v + v' ∈ {v : Fin g → Kst (Kb := Kb) U | IK.map (translV U v).toLinearMap = IK}) ∧
    ∀ v ∈ {v : Fin g → Kst (Kb := Kb) U | IK.map (translV U v).toLinearMap = IK},
      -v ∈ {v : Fin g → Kst (Kb := Kb) U | IK.map (translV U v).toLinearMap = IK} := by
  refine ⟨?_, fun v hv v' hv' => ?_, fun v hv => ?_⟩
  · show IK.map _ = IK
    rw [translV_zero, AlgHom.toLinearMap_id, Submodule.map_id]
  · show IK.map _ = IK
    rw [translV_add, AlgHom.comp_toLinearMap, Submodule.map_comp]
    rw [Set.mem_setOf_eq] at hv hv'
    rw [hv', hv]
  · show IK.map _ = IK
    rw [Set.mem_setOf_eq] at hv
    have h1 : (translV U (-v) (t := t)).comp (translV U v) = AlgHom.id _ _ := by
      rw [← translV_add, neg_add_cancel, translV_zero]
    calc IK.map (translV U (-v)).toLinearMap
        = (IK.map (translV U v).toLinearMap).map (translV U (-v)).toLinearMap := by rw [hv]
      _ = IK := by
        rw [← Submodule.map_comp, ← AlgHom.comp_toLinearMap, h1, AlgHom.toLinearMap_id,
          Submodule.map_id]

end Transl

variable (G : ProdModule Fq Kb)

/-- `S_I ≠ 𝒦^g` (first sentence of `lem:stabilizer`, properness). -/
theorem stab_ne_univ (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀) (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    SI ≠ Set.univ := by
  intro I IK SI hSI
  classical
  set P0 : MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D) :=
    ∑ k, MvPolynomial.X (Sum.inr k) * ∏ j, MvPolynomial.X (Sum.inl j) ^ (α k j) with hP0
  have hdeg : P0.totalDegree ≤ d₀ + 1 := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_) 1
    have h1 : ∑ j, (MvPolynomial.X (R := frakL U K D) (Sum.inl j : Fin G.n ⊕ Fin t) ^ (α k j)).totalDegree
        = ∑ j, α k j := Finset.sum_congr rfl fun j _ => MvPolynomial.totalDegree_X_pow _ _
    rw [h1, ← Finsupp.degree_eq_sum]
    exact hα k
  have hP0I : P0 ∈ I := by
    simp only [I]
    unfold idealW
    refine Submodule.mem_inf.2 ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).2 hdeg, ?_⟩
    rw [LinearMap.mem_ker]
    simp only [AlgHom.toLinearMap_apply, hP0, map_sum, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    exact hrel
  have hle : IK ≤ LinearMap.ker (MvPolynomial.aeval (R := Kst (Kb := Kb) U)
      (Sum.elim x a)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    have h1 := (Submodule.mem_inf.1 hr).2
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply] at h1
    rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_map]
    rw [MvPolynomial.aeval_def] at h1
    exact h1
  have hP0K : MvPolynomial.map (frakL U K D).subtype P0 ∈ IK :=
    Submodule.subset_span ⟨P0, hP0I, rfl⟩
  have hall : ∀ u : Fin G.n → Kst (Kb := Kb) U, ∑ k, a k * ∏ j, u j ^ (α k j) = 0 := by
    intro u
    have hv : (u - x) ∈ SI := by rw [hSI]; trivial
    have hmem : (translV U (u - x)).toLinearMap (MvPolynomial.map (frakL U K D).subtype P0) ∈ IK := by
      have h1 := Submodule.mem_map_of_mem (f := (translV U (u - x)).toLinearMap) hP0K
      have h2 : IK.map (translV U (u - x)).toLinearMap = IK := hv
      rwa [h2] at h1
    have h3 := hle hmem
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply] at h3
    simpa [translV, hP0, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.map_X] using h3
  set Gp : MvPolynomial (Fin G.n) (Kst (Kb := Kb) U) :=
    ∑ k, MvPolynomial.monomial (α k) (a k) with hGp
  have hG0 : Gp = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_zero, hGp, MvPolynomial.eval_sum]
    simp only [MvPolynomial.eval_monomial]
    rw [← hall u]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  apply ha0
  funext k0
  have := congrArg (fun q : MvPolynomial (Fin G.n) (Kst (Kb := Kb) U) => q.coeff (α k0)) hG0
  rw [hGp, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single k0] at this
  · simpa [MvPolynomial.coeff_monomial] using this
  · intro k _ hk; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hk (hαinj h))]
  · intro h; exact absurd (Finset.mem_univ k0) h

/-- `S_I` is Zariski closed and defined over `F_0` (first sentence of `lem:stabilizer`). -/
theorem stab_defined_over_F0 (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀) (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    ∃ T : Set (MvPolynomial (Fin G.n) (Kst (Kb := Kb) U)),
        (∀ f ∈ T, ∀ m, f.coeff m ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧
        SI = {v | ∀ f ∈ T, MvPolynomial.eval v f = 0} := by
  intro I IK SI
  classical
  obtain ⟨num, hnum⟩ := exists_injective_nat ((Fin G.n ⊕ Fin t) →₀ ℕ)
  -- `lem:smallheight` (`Proofs/Sec9SmallHeight.lean`)
  obtain ⟨B', hB'⟩ := Sec9Proofs.SmallHeightParts.smallheight_proof p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c
    hTr t d₀ α hα hαinj a ha ha0 hrel num hnum
  have hTr' := hTr
  dsimp only [TruncML] at hTr'
  have hii3 := hTr'.2.2.2.2.2.2.2.1
  set u : ℕ → Fin G.n → Kst (Kb := Kb) U := fun N j =>
    uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N with hudef
  have hu : ∀ N j, u N j ∈ frakL U K D := by
    intro N j
    obtain ⟨γ, hγ, hγeq⟩ := hii3 j N
    simp only [hudef]
    rw [hγeq]
    refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (Subfield.subset_closure (Or.inr (hγ i)))
      (Subfield.subset_closure (Or.inl ⟨_, ?_, rfl⟩))
    exact (mem_separableClosure_iff).2 ((hZc _).2.2.1 _)
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hrefl : IsWeilDeg Fq (AlgEquiv.refl : Kb ≃ₐ[K] Kb) 0 := fun y _ => by simp [twistPow]
  have hext : IsSigmaExt U K D (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (RingEquiv.refl _) :=
    ⟨fun y _ => rfl, fun y c' _ hy => by simpa using hy⟩
  exact Sec9StabilizerAux.definedOverF0_core U M hU (frakL U K D) (d₀ + 1) x a u hu num _
    (Sec9StabilizerAux.tendsto_eps B' (3 * (d₀ + 1)) _ hq1)
    (fun N e he => hB' N _ hrefl _ hext e he)

/-- `δ_N = σ u_N - u_N` (`(σ ⊗ 1)u_N - u_N`, written out as in `TruncML`(iii)). -/
def deltaN (G : ProdModule Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) (σ : Kb ≃ₐ[K] Kb)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (N : ℕ) (j : Fin G.n) : Kst (Kb := Kb) U :=
  uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N -
    uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N

/-- **Second paragraph of the proof, first half.** "Since `σI = I`, `σI_N = T_{δ_N} I_N`
and `{v : T_v I_N = σ I_N} = δ_N + S_I`. [...] In the second ultrapower `𝒦^*` indexed by `N`,
`F_{00} = {(b_N) : lim_V 𝔥(b_N) = 0}` is algebraically closed by the root bound, so the
Nullstellensatz gives a solution `(v_N) ∈ F_{00}^g`, and by Łoś's theorem `δ_N - v_N ∈ S_I` for
`V`-most `N`." Stated as: for every `ε > 0`, frequently in `N` there is `v` with `δ_N - v ∈ S_I`
and `𝔥(v_j) ≤ ε`. Needs `lem:smallheight` (for `σ` and `1`), `idealW_sub`, `F_{00}` and Łoś. -/
theorem stab_small_coset (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀) (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      MvPolynomial.map (σL : frakL U K D →+* frakL U K D) '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) = I →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ᶠ N in atTop, ∃ v : Fin G.n → Kst (Kb := Kb) U,
        (fun j => deltaN p w U G K σ Zc Y c N j - v j) ∈ SI ∧
        ∀ j, hgt (Fq := Fq) U M (v j) ≤ ε := by
  intro I IK SI σ hσ σL hσL hI ε hε
  classical
  obtain ⟨num, hnum⟩ := exists_injective_nat ((Fin G.n ⊕ Fin t) →₀ ℕ)
  -- `lem:smallheight` (`Proofs/Sec9SmallHeight.lean`), for `σ` and for `1`
  obtain ⟨B', hB'⟩ := Sec9Proofs.SmallHeightParts.smallheight_proof p w U M G hq hU hG hmax K hK t₀ ht₀
    D hD Zc hZc Λ hΛ x hx hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel num hnum
  have hTr' := hTr
  dsimp only [TruncML] at hTr'
  have hcY := hTr'.2.2.2.2.2.1
  have hYc := hTr'.2.2.2.2.2.2.1
  have hii3 := hTr'.2.2.2.2.2.2.2.1
  set u : ℕ → Fin G.n → Kst (Kb := Kb) U := fun N j =>
    uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N with hudef
  have hz : ∀ j (i : ℕ), Zc (G.cd.cls j) (-(i : ℤ)) ∈ Ksep K := fun j i =>
    (mem_separableClosure_iff).2 ((hZc _).2.2.1 _)
  have m1 : ∀ j (i : ℕ), dg U (Zc (G.cd.cls j) (-(i : ℤ))) ∈ frakL U K D := fun j i =>
    Subfield.subset_closure (Or.inl ⟨_, hz j i, rfl⟩)
  have m2 : ∀ j (a' i : ℕ), qz p w U (-(i : ℤ)) (c j a') ∈ frakL U K D := fun j a' i =>
    Subfield.subset_closure (Or.inr (hcY j a' i))
  have m3 : ∀ j (e : ℕ), qz p w U (-(e : ℤ)) (Y j) ∈ frakL U K D := fun j e =>
    Subfield.subset_closure (Or.inr (hYc j e))
  have hu : ∀ N j, u N j ∈ frakL U K D := by
    intro N j
    obtain ⟨γ, hγ, hγeq⟩ := hii3 j N
    simp only [hudef]
    rw [hγeq]
    refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (Subfield.subset_closure (Or.inr (hγ i)))
      (Subfield.subset_closure (Or.inl ⟨_, ?_, rfl⟩))
    exact (mem_separableClosure_iff).2 ((hZc _).2.2.1 _)
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hrefl : IsWeilDeg Fq (AlgEquiv.refl : Kb ≃ₐ[K] Kb) 0 := fun y _ => by simp [twistPow]
  have hext : IsSigmaExt U K D (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (RingEquiv.refl _) :=
    ⟨fun y _ => rfl, fun y c' _ hy => by simpa using hy⟩
  have core := Sec9StabilizerCoset.small_coset_core U M hU (frakL U K D) (d₀ + 1) x a σL hI
    (fun N j => ⟨u N j, hu N j⟩) num _ (Sec9StabilizerAux.tendsto_eps B' (3 * (d₀ + 1)) _ hq1)
    (fun N τ hτ e he => by
      rcases hτ with rfl | rfl
      · exact hB' N _ hrefl _ hext e he
      · exact hB' N σ hσ _ hσL e he) ε hε
  -- `(σ ⊗ 1) u_N` is `uTrunc σ`
  have hσu : ∀ N j, ((σL ⟨u N j, hu N j⟩ : frakL U K D) : Kst (Kb := Kb) U) =
      uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N := by
    intro N j
    have hdec : (⟨u N j, hu N j⟩ : frakL U K D) = ∑ a' ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.range (N + 1 - a'),
          (⟨_, m1 j i⟩ : frakL U K D) * ⟨_, m2 j a' i⟩ * ⟨_, m3 j (a' + i)⟩ := by
      apply Subtype.ext
      simp only [hudef, uTrunc, AlgEquiv.coe_refl, id_eq]
      push_cast
      rfl
    have hterm : ∀ a' i, ((σL ((⟨_, m1 j i⟩ : frakL U K D) * ⟨_, m2 j a' i⟩ * ⟨_, m3 j (a' + i)⟩) :
        frakL U K D) : Kst (Kb := Kb) U) = dg U (σ (Zc (G.cd.cls j) (-(i : ℤ)))) *
          qz p w U (-(i : ℤ)) (c j a') * qz p w U (-((a' + i : ℕ) : ℤ)) (Y j) := by
      intro a' i
      simp only [map_mul, MulMemClass.coe_mul]
      rw [hσL.2 ⟨_, m1 j i⟩ _ (hz j i) rfl, hσL.1 ⟨_, m2 j a' i⟩ (hcY j a' i),
        hσL.1 ⟨_, m3 j (a' + i)⟩ (hYc j (a' + i))]
    have hc : ∀ (s : Finset ℕ) (f : ℕ → frakL U K D),
        ((∑ i ∈ s, f i : frakL U K D) : Kst (Kb := Kb) U) = ∑ i ∈ s, (f i : Kst (Kb := Kb) U) :=
      fun s f => map_sum (frakL U K D).subtype f s
    rw [hdec]
    simp only [map_sum, hc, hterm]
    rfl
  refine core.mono fun N ⟨v, hv1, hv2⟩ => ⟨v, ?_, hv2⟩
  convert hv1 using 2 with j
  all_goals first | rfl | (rw [hσu]; rfl)

/-- **Second paragraph of the proof, second half.** "So `Q(δ_N) = Q(v_N)` and
`𝔥(Q(v_N)) → 0` along `V`. By Lemma `lem:truncML`(iii), `[δ_N] → (D_σ - 1)[x]`, and `Q` acts
continuously, so `Q(D_σ-1)[x] = 0`." Uses additivity of `Q` on the subgroup `S_I`, the height
bounds `𝔥(c v^{p^k}) ≤ p^k 𝔥(v)` for `c ∈ F_0`, `TruncML`(i) (`u_N → x`), (iii), and that
`ρ_j(σ) - 1` has no positive powers of `τ_0` (so the shifted windows of `Q (ρ_j(σ) - 1)` differ
from symmetric ones by tail terms). -/
theorem stab_limit_of_small_coset (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀) (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    ∀ Q : Fin G.n → LL p U (Kb := Kb), (∀ j, (Q j).IsPoly) →
      (∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) → Q ≠ 0 →
      (∀ v ∈ SI, ∑ j, addEval p U (Q j) (v j) = 0) →
      ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ᶠ N in atTop, ∃ v : Fin G.n → Kst (Kb := Kb) U,
        (fun j => deltaN p w U G K σ Zc Y c N j - v j) ∈ SI ∧
        ∀ j, hgt (Fq := Fq) U M (v j) ≤ ε) →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x := by
  intro I IK SI Q hQp hQ0 hQ hQS σ hσ hsmall
  classical
  obtain ⟨hUc, hM, hMt⟩ := hU
  have hU' : UltraSetting U M := ⟨hUc, hM, hMt⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, pow_zero] at hq
      exact absurd hq (Fintype.one_lt_card (α := Fq)).ne'
    · exact h
  choose Zinv hZinv using fun lam =>
    Sec9Proofs.uniformizer_inv_proof G hG K hK lam (Zc lam) (hZc lam)
  set E : Fin G.n → LL p U (Kb := Kb) := fun j =>
    embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) with hE
  have hRpos : ∀ j l, 0 < l → (E j - 1).coeff l = 0 := by
    intro j l hl
    simp only [SkewLaurent.coeff_sub, Pi.sub_apply, SkewLaurent.coeff_one, hl.ne', ite_false, sub_zero]
    exact Sec9StabLimit.embedL_coeff_pos p U w hw _ (fun m hm =>
      Sec9Proofs.TruncMLParts.rho_coeff_pos p w hq (Zc _) (Zinv _) (hZc _).1 (hZinv _).1
        (hZinv _).2.1 (hZinv _).2.2.1 σ m hm) l hl
  have hR0 : ∀ j l, hgt (Fq := Fq) U M ((E j - 1).coeff l) = 0 := by
    intro j l
    refine le_antisymm ?_ bot_le
    rw [SkewLaurent.coeff_sub, Pi.sub_apply]
    refine (Sec9Proofs.TruncMLParts.hgt_sub_le hM _ _).trans ?_
    rw [Sec9StabLimit.embedL_coeff_hgt p hU' w, SkewLaurent.coeff_one, zero_add]
    beta_reduce
    split_ifs
    · exact (Sec9Proofs.frakH_one (Fq := Fq) U M).le
    · exact (Sec9Proofs.frakH_zero (Fq := Fq) U M).le
  have hQ0' : ∀ j k, hgt (Fq := Fq) U M ((Q j).coeff k) = 0 := hQ0
  choose BQ hBQ using fun j => Sec9StabLimit.exists_bound (Q j)
  set CQ : Fin G.n → ℕ := fun j => ∑ k ∈ Finset.range (BQ j + 1), p ^ k with hCQ
  set CT : Fin G.n → ℕ := fun j => ∑ a' ∈ Finset.range (BQ j + 1), p ^ a' * a' with hCT
  have hTr' := hTr
  dsimp only [TruncML] at hTr'
  obtain ⟨hYdat, -, -, -, hi1b, -, -, -, hiii⟩ := hTr'
  obtain ⟨-, hconv⟩ := hiii σ hσ
  have hp1 : (1 : ℝ≥0∞) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq1 : (1 : ℝ≥0∞) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have herr1 : Tendsto (fun N' : ℕ => ∑ j, (CT j : ℝ≥0∞) *
      (((p : ℝ≥0∞) ^ (N' + 1))⁻¹ * hgt (Fq := Fq) U M (x j))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N' : ℕ => ((p : ℝ≥0∞) ^ (N' + 1))⁻¹) atTop (𝓝 0) :=
      (Sec9StabLimit.tendsto_inv_pow _ hp1).comp (tendsto_add_atTop_nat 1)
    have := tendsto_finsetSum (Finset.univ : Finset (Fin G.n)) fun j _ =>
      ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h0 (Or.inr (hxh j).ne))
        (Or.inr (ENNReal.natCast_ne_top (CT j)))
    simpa using this
  have herri : ∀ j, Tendsto (fun N : ℕ => hgt (Fq := Fq) U M (Y j) *
      ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ / ((Fintype.card Fq : ℝ≥0∞) - 1)) atTop (𝓝 0) := by
    intro j
    have h1 := ENNReal.Tendsto.const_mul (Sec9StabLimit.tendsto_inv_pow _ hq1)
      (Or.inr (hYdat j).2.ne)
    have h2 := ENNReal.Tendsto.div_const h1 (Or.inr (tsub_pos_of_lt hq1).ne')
    simpa using h2
  have hK : (1 + 3 * ∑ j, (CQ j : ℝ≥0∞)) ≠ ⊤ := by
    have : (1 + 3 * ∑ j, (CQ j : ℝ≥0∞)) = ((1 + 3 * ∑ j, CQ j : ℕ) : ℝ≥0∞) := by push_cast; ring
    rw [this]; exact ENNReal.natCast_ne_top _
  refine Sec9StabLimit.tendsto_of_forall_le_mul _ hK _ fun η hη => ?_
  have hη1 := (tendsto_order.1 herr1).2 η hη
  choose N0 hN0 using fun j => hconv j η hη
  have hev_i : ∀ᶠ N in atTop, ∀ j, hgt (Fq := Fq) U M (x j -
      uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) ≤ η :=
    eventually_all.2 fun j => ((herri j).eventually (eventually_le_nhds hη)).mono fun N hN =>
      (hi1b j N).trans hN
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev_i
  set Nst := Finset.univ.sup N0 ⊔ N1 ⊔ Finset.univ.sup BQ with hNst
  obtain ⟨N, ⟨v, hvS, hvh⟩, hNge⟩ := ((hsmall η hη).and_eventually (eventually_ge_atTop Nst)).exists
  filter_upwards [hη1, eventually_ge_atTop Nst] with N' hN'1 hN'2
  have hN0le : ∀ j, N0 j ≤ Nst := fun j =>
    le_trans (Finset.le_sup (f := N0) (Finset.mem_univ j)) (le_trans le_sup_left le_sup_left)
  have hBQle : ∀ j, BQ j ≤ Nst := fun j =>
    le_trans (Finset.le_sup (f := BQ) (Finset.mem_univ j)) le_sup_right
  have hN1le : N1 ≤ Nst := le_trans le_sup_right le_sup_left
  set uσ : Fin G.n → Kst (Kb := Kb) U := fun j => uTrunc p w U G σ (fun j => Zc (G.cd.cls j)) c Y j N
  set u0 : Fin G.n → Kst (Kb := Kb) U := fun j =>
    uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N
  set r : Fin G.n → Kst (Kb := Kb) U := fun j => truncApply (E j - 1) N' (x j) with hr
  have hr' : ∀ j, r j = truncApply (E j) N' (x j) - x j := fun j => by
    simp only [hr, Sec9StabLimit.truncApply_sub, Sec9StabLimit.truncApply_one]
  set d : Fin G.n → Kst (Kb := Kb) U := fun j => deltaN p w U G K σ Zc Y c N j with hd
  have hd' : ∀ j, d j = uσ j - u0 j := fun j => rfl
  -- the decomposition
  have hT : truncApplyRow (fun j => Q j * (E j - 1)) N' x =
      ∑ j, (truncApply (Q j * (E j - 1)) N' (x j) - addEval p U (Q j) (r j)) +
      ∑ j, addEval p U (Q j) (r j - d j) + ∑ j, addEval p U (Q j) (d j - v j) +
      ∑ j, addEval p U (Q j) (v j) := by
    unfold truncApplyRow
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Sec9StabLimit.addEval_sub, Sec9StabLimit.addEval_sub]
    ring
  have hX3 : ∑ j, addEval p U (Q j) (d j - v j) = 0 := hQS _ hvS
  -- the bounds
  have hX1 : hgt (Fq := Fq) U M (∑ j, (truncApply (Q j * (E j - 1)) N' (x j) -
      addEval p U (Q j) (r j))) ≤ η := by
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le hM _ _).trans (le_trans ?_ hN'1.le)
    refine Finset.sum_le_sum fun j _ => ?_
    exact Sec9StabLimit.hgt_trunc_mul_sub p hM (Q j) (E j - 1) (hQp j) (BQ j) (hBQ j) (hQ0' j)
      (hRpos j) (hR0 j) N' ((hBQle j).trans hN'2) (x j)
  have hX2 : hgt (Fq := Fq) U M (∑ j, addEval p U (Q j) (r j - d j)) ≤
      ∑ j, (CQ j : ℝ≥0∞) * (η + η) := by
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le hM _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Sec9StabLimit.hgt_addEval_le p hM (Q j) (BQ j) (hBQ j) (hQ0' j) _).trans ?_
    gcongr
    have hrd : r j - d j = -((uσ j - truncApply (E j) N' (x j)) + (x j - u0 j)) := by
      rw [hr', hd']; ring
    rw [hrd]
    show frakH _ M U (-_) ≤ _
    rw [Sec9Proofs.frakH_neg (Fq := Fq) U M]
    refine (Sec9Proofs.frakH_add_le (Fq := Fq) U M hM _ _).trans (add_le_add ?_ ?_)
    · have h := hN0 j N ((hN0le j).trans hNge) N' ((hN0le j).trans hN'2)
      have he : truncApplyRow (fun _ : Fin 1 => E j) N' (fun _ => x j) = truncApply (E j) N' (x j) := by
        simp [truncApplyRow]
      rw [he] at h
      exact h.le
    · exact (hN1 N (hN1le.trans hNge)) j
  have hX4 : hgt (Fq := Fq) U M (∑ j, addEval p U (Q j) (v j)) ≤ ∑ j, (CQ j : ℝ≥0∞) * η := by
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le hM _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Sec9StabLimit.hgt_addEval_le p hM (Q j) (BQ j) (hBQ j) (hQ0' j) _).trans ?_
    gcongr
    exact hvh j
  show hgt (Fq := Fq) U M _ ≤ _
  rw [hT, hX3, add_zero]
  calc hgt (Fq := Fq) U M _
      ≤ hgt (Fq := Fq) U M (∑ j, (truncApply (Q j * (E j - 1)) N' (x j) - addEval p U (Q j) (r j)) +
          ∑ j, addEval p U (Q j) (r j - d j)) + hgt (Fq := Fq) U M (∑ j, addEval p U (Q j) (v j)) :=
        Sec9Proofs.frakH_add_le (Fq := Fq) U M hM _ _
    _ ≤ (hgt (Fq := Fq) U M (∑ j, (truncApply (Q j * (E j - 1)) N' (x j) - addEval p U (Q j) (r j))) +
          hgt (Fq := Fq) U M (∑ j, addEval p U (Q j) (r j - d j))) +
          hgt (Fq := Fq) U M (∑ j, addEval p U (Q j) (v j)) :=
        add_le_add (Sec9Proofs.frakH_add_le (Fq := Fq) U M hM _ _) le_rfl
    _ ≤ (η + ∑ j, (CQ j : ℝ≥0∞) * (η + η)) + ∑ j, (CQ j : ℝ≥0∞) * η :=
        add_le_add (add_le_add hX1 hX2) hX4
    _ = (1 + 3 * ∑ j, (CQ j : ℝ≥0∞)) * η := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- The second sentence of `lem:stabilizer`: `Q(D_σ - 1)[x] = 0` in `\\widehat{𝓜}`. -/
theorem stab_limit (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀) (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    ∀ Q : Fin G.n → LL p U (Kb := Kb), (∀ j, (Q j).IsPoly) →
      (∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) → Q ≠ 0 →
      (∀ v ∈ SI, ∑ j, addEval p U (Q j) (v j) = 0) →
      ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      MvPolynomial.map (σL : frakL U K D →+* frakL U K D) '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) = I →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x := by
  intro I IK SI Q hQp hQ0 hQ hQS σ hσ σL hσL hI
  exact stab_limit_of_small_coset p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel Q hQp hQ0 hQ hQS σ hσ
    (stab_small_coset p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel σ hσ σL hσL hI)

/-- **`lem:stabilizer`** (`Sec9Draft.stabilizer`, same type), from the four helpers. -/
theorem stabilizer_proof (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀) (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    (SI ≠ Set.univ ∧ (0 ∈ SI ∧ (∀ v ∈ SI, ∀ v' ∈ SI, v + v' ∈ SI) ∧ ∀ v ∈ SI, -v ∈ SI) ∧
      ∃ T : Set (MvPolynomial (Fin G.n) (Kst (Kb := Kb) U)),
        (∀ f ∈ T, ∀ m, f.coeff m ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧
        SI = {v | ∀ f ∈ T, MvPolynomial.eval v f = 0}) ∧
    ∀ Q : Fin G.n → LL p U (Kb := Kb), (∀ j, (Q j).IsPoly) →
      (∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) → Q ≠ 0 →
      (∀ v ∈ SI, ∑ j, addEval p U (Q j) (v j) = 0) →
      ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      MvPolynomial.map (σL : frakL U K D →+* frakL U K D) '' (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) = I →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x := by
  intro I IK SI
  exact ⟨⟨stab_ne_univ p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hTr t d₀ α hα
      hαinj a ha ha0 hrel,
    stab_subgroup U IK,
    stab_defined_over_F0 p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hTr t d₀
      α hα hαinj a ha ha0 hrel⟩,
    stab_limit p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hTr t d₀ α hα
      hαinj a ha ha0 hrel⟩

end

end ZilberPinkLowDim.Sec9Stabilizer
