module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9TruncML
public import DrinfeldZilberPinkLowDim.Proofs.Sec9CstarSpan

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:smallheight` (`Sec9Draft.smallheight`)

"There is `B'`, independent of `N` and `σ`, such that every echelon coordinate `e` of `σ I_N`
satisfies `𝔥(e) ≤ B'(N+1)^{3d'} q^{-N}`."

`smallheight_proof` has the exact type of `Sec9Draft.smallheight`. The manuscript's proof has three
steps, isolated here as helpers with exact statements:

* `smallheight_cstar_span` (reduced in `Sec9CstarSpan.lean` to `cstar_span_basis` and
  `entry_height`, both sorried there; the kernel/Cramer step `DetKernel.cstar_kernel` is proved): the analytic heart. `I_N` is spanned by finitely many
  polynomials whose coefficients are `C^*`-combinations `∑_j b_{j𝔪} β_j` of a list
  `β_1, …, β_l ∈ K^sep` with `l = O((N+1)^{d'})`, where the `b_{j𝔪} ∈ C^*` have
  `𝔥(b_{j𝔪}) = O((N+1)^{2d'} q^{-N})` (basis of `I` with coefficients in `K^sep ⊗ C^*`, translation
  by `u_N` via `lem:truncML`(ii), the Hasse derivative matrix, `lem:hasseheight`, Cramer's rule on
  finitely many rows with the ultrametric bound for determinants).
* `sigmaL_cstar_comb` (proved): `σ ⊗ 1` fixes the `b_{j𝔪} ∈ C^*` and moves the diagonal
  `β_j ∈ K^sep` to `σ(β_j)`, whose `𝔥` is `0`.
* `echelon_height` (proved): passing from a spanning family with coefficients of `𝔥 ≤ β` to the
  reduced echelon basis costs a factor depending only on `dim 𝒲` ("passing to echelon form costs a
  bounded number of field operations"). Proof: the pivots inject the echelon basis `B` into the
  monomials of degree `≤ d'`, so `r = |B| ≤ μ`; a basis `P_1, …, P_r` of the span taken from the
  family has `P_i = ∑_j A_{ij} b_j` with `A_{ij}` the pivot coefficients, `A` is invertible and
  `b_j = ∑_i (A^{-1})_{ji} P_i`; Cramer (`A^{-1} = det(A)^{-1} adj(A)`) and `𝔥(det) ≤ r! r β`
  (`hgt_det_le`, Leibniz formula) give `𝔥 ≤ μ (2 μ! μ + 1) β`.

Proved here: `sigmaL_cstar_comb`, `hgt_sigmaL_le`, `span_map_image` (the image of a span under the
semilinear `MvPolynomial.map σL`), `hgt_prod_le`, `hgt_det_le`, `pivot_expand`, `echelon_height`,
and the assembly `smallheight_proof`. `smallheight_cstar_span` is `CstarSpan.cstar_span_proof`
(opus-zpl-f9c), whose remaining `sorry`s are `cstar_span_basis` and `entry_height`.

Author: `opus-zpl-s9m` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs.SmallHeightParts

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft Filter
open ZilberPinkLowDim.Sec9Proofs.TruncMLParts
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-! ### `σ ⊗ 1` on `C^*`-combinations of diagonal elements -/

/-- `σ ⊗ 1` maps `∑ b_i β_i` (`b_i ∈ C^*`, `β_i ∈ K^sep` diagonal) to `∑ b_i σ(β_i)`. -/
theorem sigmaL_cstar_comb (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))
    (σ : Kb ≃ₐ[K] Kb) (σL : frakL U K D ≃+* frakL U K D) (hσL : IsSigmaExt U K D σ σL) {l : ℕ}
    (b : Fin l → Kst (Kb := Kb) U) (hb : ∀ i, b i ∈ Cstar U K D) (β : Fin l → Kb)
    (hβ : ∀ i, β i ∈ Ksep K) (y : frakL U K D)
    (hy : (y : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i)) :
    ((σL y : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (σ (β i)) := by
  have hbL : ∀ i, b i ∈ frakL U K D := fun i => Subfield.subset_closure (Or.inr (hb i))
  have hβL : ∀ i, dg U (β i) ∈ frakL U K D := fun i =>
    Subfield.subset_closure (Or.inl ⟨β i, hβ i, rfl⟩)
  have hy' : y = ∑ i, (⟨b i, hbL i⟩ : frakL U K D) * ⟨dg U (β i), hβL i⟩ := by
    apply Subtype.ext
    rw [hy]
    simp
  rw [hy', map_sum]
  simp only [map_mul]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hσL.1 _ (hb i), hσL.2 _ (β i) (hβ i) rfl]

/-- `𝔥(σ ⊗ 1 (∑ b_i β_i)) ≤ ∑ 𝔥(b_i)`. -/
theorem hgt_sigmaL_le (hU : UltraSetting U M) (K : IntermediateField (RatFunc Fq) Kb)
    (D : HasseStr ℤ (Ksep K))
    (σ : Kb ≃ₐ[K] Kb) (σL : frakL U K D ≃+* frakL U K D) (hσL : IsSigmaExt U K D σ σL) {l : ℕ}
    (b : Fin l → Kst (Kb := Kb) U) (hb : ∀ i, b i ∈ Cstar U K D) (β : Fin l → Kb)
    (hβ : ∀ i, β i ∈ Ksep K) (y : frakL U K D)
    (hy : (y : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i)) :
    hgt (Fq := Fq) U M ((σL y : frakL U K D) : Kst (Kb := Kb) U) ≤
      ∑ i, hgt (Fq := Fq) U M (b i) := by
  rw [sigmaL_cstar_comb U K D σ σL hσL b hb β hβ y hy]
  refine (hgt_sum_le hU.2.1 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (frakH_mul_le (Fq := Fq) U M hU.2.1 _ _).trans (le_of_eq ?_)
  rw [frakH_diag (Fq := Fq) U M hU.1 hU.2.2, add_zero]
  rfl

/-- The span of the image of a span under `MvPolynomial.map σL` (`σL` a ring automorphism). -/
theorem span_map_image {σv : Type*} {L : Type*} [Field L] (σL : L ≃+* L)
    (A : Set (MvPolynomial σv L)) :
    Submodule.span L (MvPolynomial.map (σL : L →+* L) '' (Submodule.span L A : Set _)) =
      Submodule.span L (MvPolynomial.map (σL : L →+* L) '' A) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨P, hP, rfl⟩
  induction hP using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, ← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hx

/-! ### The two sorried steps -/

/-- **The analytic heart of `lem:smallheight`.** `I_N` is spanned by finitely many polynomials
whose coefficients are `C^*`-combinations of a list `β_1, …, β_l ∈ K^sep`, `l = O((N+1)^{d'})`,
with coefficients `b ∈ C^*` of `𝔥(b) = O((N+1)^{2d'} q^{-N})`. -/
theorem smallheight_cstar_span (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀)
    (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ N : ℕ, ∃ (l : ℕ) (β : Fin l → Kb)
      (Sp : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      (∀ i, β i ∈ Ksep K) ∧ (l : ℝ) ≤ B₁ * ((N : ℝ) + 1) ^ (d₀ + 1) ∧
      Submodule.span (frakL U K D) (Sp : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
        idealW U (frakL U K D) (d₀ + 1)
          (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
            c Y j N) a ∧
      ∀ P ∈ Sp, ∀ m, ∃ b : Fin l → Kst (Kb := Kb) U,
        (∀ i, b i ∈ Cstar U K D ∧ hgt (Fq := Fq) U M (b i) ≤
          ENNReal.ofReal (B₁ * ((N : ℝ) + 1) ^ (2 * (d₀ + 1)) *
            (Fintype.card Fq : ℝ) ^ (-(N : ℤ)))) ∧
        ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i) :=
  CstarSpan.cstar_span_proof p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hTr
    t d₀ α hα hαinj a ha ha0 hrel

/-! ### Heights of determinants and of reduced echelon bases -/

variable {U M} in
theorem hgt_prod_le (hM : ∀ n, 0 < M n) {ι : Type*} (s : Finset ι) (f : ι → Kst (Kb := Kb) U) :
    hgt (Fq := Fq) U M (∏ i ∈ s, f i) ≤ ∑ i ∈ s, hgt (Fq := Fq) U M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hgt, frakH_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (frakH_mul_le (Fq := Fq) U M hM _ _).trans (add_le_add le_rfl ih)

variable {U M} in
/-- `𝔥(det X) ≤ r! r β` if all entries of the `r × r` matrix `X` have `𝔥 ≤ β`. -/
theorem hgt_det_le (hM : ∀ n, 0 < M n) (L : Subfield (Kst (Kb := Kb) U)) {r : ℕ}
    (X : Matrix (Fin r) (Fin r) L) (β : ℝ) (hβ : 0 ≤ β)
    (hX : ∀ i j, hgt (Fq := Fq) U M ((X i j : L) : Kst (Kb := Kb) U) ≤ ENNReal.ofReal β) :
    hgt (Fq := Fq) U M ((X.det : L) : Kst (Kb := Kb) U) ≤
      ENNReal.ofReal ((r.factorial : ℝ) * r * β) := by
  classical
  have hdet : ((X.det : L) : Kst (Kb := Kb) U) = (X.map L.subtype).det := L.subtype.map_det X
  rw [hdet, Matrix.det_apply]
  refine (hgt_sum_le hM _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin r), hgt (Fq := Fq) U M (Equiv.Perm.sign σ •
      ∏ i, (X.map L.subtype) (σ i) i) ≤ ENNReal.ofReal (r * β) := by
    intro σ
    have hsm : hgt (Fq := Fq) U M (Equiv.Perm.sign σ • ∏ i, (X.map L.subtype) (σ i) i) =
        hgt (Fq := Fq) U M (∏ i, (X.map L.subtype) (σ i) i) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · rw [one_smul]
      · rw [Units.neg_smul, one_smul, hgt, hgt, frakH_neg]
    rw [hsm]
    refine (hgt_prod_le hM _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hX (σ i) i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

set_option synthInstance.maxHeartbeats 200000 in
omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Elements of the span of a reduced echelon family are determined by their pivot
coefficients. -/
theorem pivot_expand {σv : Type*} (L : Subfield (Kst (Kb := Kb) U)) (B : Finset (MvPolynomial σv L))
    (piv : MvPolynomial σv L → (σv →₀ ℕ))
    (hpiv : ∀ b ∈ B, b.coeff (piv b) = 1 ∧ ∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0)
    (P : MvPolynomial σv L) (hP : P ∈ Submodule.span L (B : Set (MvPolynomial σv L))) :
    P = ∑ b ∈ B, P.coeff (piv b) • b := by
  classical
  obtain ⟨f, -, rfl⟩ := (Submodule.mem_span_finset).1 hP
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 1
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single b]
  · rw [MvPolynomial.coeff_smul, (hpiv b hb).1, smul_eq_mul, mul_one]
  · intro b' hb' hne
    rw [MvPolynomial.coeff_smul, (hpiv b hb).2 b' hb' hne, smul_zero]
  · intro h; exact absurd hb h

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **Echelon coordinates of a span with small coefficients.** If a finite family `Sp` spans the
same subspace as a set `S` of polynomials of total degree `≤ d'`, and all coefficients of `Sp`
have `𝔥 ≤ β`, then every reduced echelon coordinate has `𝔥 ≤ C β`, with `C` depending only on
`d'` and the variables. -/
theorem echelon_height (hM : ∀ n, 0 < M n) (σv : Type*) [Fintype σv] (d' : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Subfield (Kst (Kb := Kb) U)) (num : (σv →₀ ℕ) → ℕ),
      Function.Injective num → ∀ (S : Set (MvPolynomial σv L)) (Sp : Finset (MvPolynomial σv L))
      (β : ℝ), 0 ≤ β → (∀ P ∈ S, P.totalDegree ≤ d') →
      Submodule.span L (Sp : Set (MvPolynomial σv L)) = Submodule.span L S →
      (∀ P ∈ Sp, ∀ m, hgt (Fq := Fq) U M ((P.coeff m : L) : Kst (Kb := Kb) U) ≤ ENNReal.ofReal β) →
      ∀ e ∈ echelonCoords U L num S, hgt (Fq := Fq) U M e ≤ ENNReal.ofReal (C * β) := by
  classical
  set T := (Finsupp.finite_of_degree_le (σ := σv) d').toFinset with hT
  set μ := T.card with hμ
  refine ⟨(μ : ℝ) * (2 * (μ.factorial : ℝ) * μ + 1), by positivity, ?_⟩
  intro L num hnum S Sp β hβ hdeg hspan hcoef e he
  obtain ⟨B, ⟨hBspan, piv, hpinj, hpiv⟩, b, hb, m, rfl⟩ := he
  have hpiv' : ∀ b ∈ B, b.coeff (piv b) = 1 ∧ ∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0 :=
    fun b hb => ⟨(hpiv b hb).1, (hpiv b hb).2.1⟩
  have hdegV : ∀ P ∈ Submodule.span L S, P.totalDegree ≤ d' := fun P hP => by
    have hle : Submodule.span L S ≤ MvPolynomial.restrictTotalDegree σv L d' :=
      Submodule.span_le.2 fun P hP => (MvPolynomial.mem_restrictTotalDegree _ _ _).2 (hdeg P hP)
    exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (hle hP)
  have hBV : ∀ b ∈ B, b ∈ Submodule.span L S := fun b hb => hBspan ▸ Submodule.subset_span hb
  -- `|B| ≤ μ`
  have hcard : B.card ≤ μ := by
    refine Finset.card_le_card_of_injOn piv (fun b hb => ?_) hpinj
    rw [hT, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
    have hmem : piv b ∈ b.support := by
      rw [MvPolynomial.mem_support_iff, (hpiv b hb).1]; exact one_ne_zero
    exact (MvPolynomial.le_totalDegree hmem).trans (hdegV b (hBV b hb))
  set r := B.card with hr
  -- `B` is linearly independent
  have hBli : LinearIndepOn L id (B : Set (MvPolynomial σv L)) := by
    rw [linearIndepOn_finset_iff]
    intro g hg b hb
    have := congrArg (fun P : MvPolynomial σv L => P.coeff (piv b)) hg
    simp only [id, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_zero] at this
    rw [Finset.sum_eq_single b (fun b' hb' hne => by rw [(hpiv b hb).2.1 b' hb' hne, smul_zero])
      (fun h => absurd hb h), (hpiv b hb).1, smul_eq_mul, mul_one] at this
    exact this
  -- a basis of `span S` inside `Sp`
  obtain ⟨s0, hs0Sp, hs0span, hs0li⟩ := exists_linearIndependent L (Sp : Set (MvPolynomial σv L))
  have hs0fin : s0.Finite := Sp.finite_toSet.subset hs0Sp
  set s := hs0fin.toFinset with hsdef
  have hss : (s : Set (MvPolynomial σv L)) = s0 := hs0fin.coe_toFinset
  have hsli : LinearIndepOn L id (s : Set (MvPolynomial σv L)) := by rw [hss]; exact hs0li
  have hVs : Submodule.span L (s : Set (MvPolynomial σv L)) =
      Submodule.span L (B : Set (MvPolynomial σv L)) := by rw [hss, hs0span, hspan, hBspan]
  have hcs : s.card = r := by
    have h1 := finrank_span_finset_eq_card hsli
    have h2 := finrank_span_finset_eq_card hBli
    rw [hVs] at h1
    omega
  have hsSp : ∀ P ∈ s, P ∈ Sp := fun P hP => hs0Sp (by rw [← hss]; exact hP)
  -- indexing by `Fin r`
  let eB : Fin r ≃ B := B.equivFin.symm
  let es : Fin r ≃ s := (s.equivFin.trans (finCongr hcs)).symm
  let Pv : Fin r → MvPolynomial σv L := fun i => (es i : MvPolynomial σv L)
  let bv : Fin r → MvPolynomial σv L := fun j => (eB j : MvPolynomial σv L)
  let A : Matrix (Fin r) (Fin r) L := fun i j => (Pv i).coeff (piv (bv j))
  have hexp : ∀ i, Pv i = ∑ j, A i j • bv j := by
    intro i
    have hPi : Pv i ∈ Submodule.span L (B : Set (MvPolynomial σv L)) := by
      rw [← hVs]; exact Submodule.subset_span (es i).2
    rw [pivot_expand U L B piv hpiv' (Pv i) hPi, ← Finset.sum_coe_sort B]
    exact (Equiv.sum_comp eB (fun x : B => (Pv i).coeff (piv x) • (x : MvPolynomial σv L))).symm
  have hli : LinearIndependent L Pv :=
    (hsli.linearIndependent).comp es es.injective
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv0
    funext i
    refine Fintype.linearIndependent_iff.1 hli v ?_ i
    simp_rw [hexp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul]
    have := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    rw [this, zero_smul]
  have hinv : ∀ j, bv j = ∑ i, A⁻¹ j i • Pv i := by
    intro j
    simp_rw [hexp, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hAA := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
    rw [Finset.sum_eq_single j]
    · rw [← Finset.sum_smul]
      have := congrFun (congrFun hAA j) j
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
      rw [this, one_smul]
    · intro k _ hkj
      rw [← Finset.sum_smul]
      have := congrFun (congrFun hAA j) k
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkj)] at this
      rw [this, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- the coefficient formula
  set j0 := eB.symm ⟨b, hb⟩ with hj0
  have hbj : bv j0 = b := by simp [bv, j0]
  have hcm : b.coeff m = ∑ i, A⁻¹ j0 i * (Pv i).coeff m := by
    rw [← hbj, hinv j0, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
  -- heights
  have hPv : ∀ i m', hgt (Fq := Fq) U M (((Pv i).coeff m' : L) : Kst (Kb := Kb) U) ≤
      ENNReal.ofReal β := fun i m' => hcoef _ (hsSp _ (es i).2) m'
  have hA : ∀ i j, hgt (Fq := Fq) U M ((A i j : L) : Kst (Kb := Kb) U) ≤ ENNReal.ofReal β :=
    fun i j => hPv i _
  have hdetb := hgt_det_le hM L A β hβ hA
  have hadj : ∀ i, hgt (Fq := Fq) U M ((A.adjugate j0 i : L) : Kst (Kb := Kb) U) ≤
      ENNReal.ofReal ((r.factorial : ℝ) * r * β) := by
    intro i
    rw [Matrix.adjugate_apply]
    refine hgt_det_le hM L _ β hβ fun i' j' => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne j' j0 with h | h
      · subst h
        rw [Pi.single_eq_same]
        calc _ = (0 : ℝ≥0∞) := by
              rw [hgt, show ((1 : L) : Kst (Kb := Kb) U) = 1 from rfl, frakH_one]
          _ ≤ _ := zero_le
      · rw [Pi.single_eq_of_ne h]
        calc _ = (0 : ℝ≥0∞) := by
              rw [hgt, show ((0 : L) : Kst (Kb := Kb) U) = 0 from rfl, frakH_zero]
          _ ≤ _ := zero_le
    · exact hA i' j'
  have hAinv : ∀ i, hgt (Fq := Fq) U M ((A⁻¹ j0 i : L) : Kst (Kb := Kb) U) ≤
      ENNReal.ofReal (2 * ((r.factorial : ℝ) * r * β)) := by
    intro i
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Subfield.coe_mul,
      Subfield.coe_inv]
    refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
    have h0 : (0 : ℝ) ≤ (r.factorial : ℝ) * r * β :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hβ
    rw [frakH_inv, two_mul, ENNReal.ofReal_add h0 h0]
    exact add_le_add hdetb (hadj i)
  rw [hcm]
  push_cast
  refine (hgt_sum_le hM _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (frakH_mul_le (Fq := Fq) U M hM _ _).trans
    (add_le_add (hAinv i) (hPv i m))).trans ?_
  have h00 : (0 : ℝ) ≤ 2 * ((r.factorial : ℝ) * r * β) :=
    mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hβ)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_add h00 hβ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrμ : (r : ℝ) ≤ μ := by exact_mod_cast hcard
  have hfac : (r.factorial : ℝ) ≤ μ.factorial := by exact_mod_cast Nat.factorial_le hcard
  have h1 : (r : ℝ) * (2 * ((r.factorial : ℝ) * r * β) + β) =
      (r : ℝ) * (2 * (r.factorial : ℝ) * r + 1) * β := by ring
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ hβ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
  have hf0 : (0 : ℝ) ≤ r.factorial := Nat.cast_nonneg _
  have hfμ0 : (0 : ℝ) ≤ μ.factorial := Nat.cast_nonneg _
  refine mul_le_mul hrμ ?_ (by nlinarith) hμ0
  have : (r.factorial : ℝ) * r ≤ μ.factorial * μ := mul_le_mul hfac hrμ hr0 hfμ0
  linarith

/-! ### Assembly -/

/-- **`lem:smallheight`** (exact statement `Sec9Draft.smallheight`). -/
theorem smallheight_proof (G : ProdModule Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (hU : UltraSetting U M) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀)
    (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0)
    (num : (Fin G.n ⊕ Fin t →₀ ℕ) → ℕ) (hnum : Function.Injective num) :
    ∃ B' : ℝ, ∀ (N : ℕ) (σ : Kb ≃ₐ[K] Kb), IsWeilDeg Fq σ 0 →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      ∀ e ∈ echelonCoords U (frakL U K D) num
          (MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
            (idealW U (frakL U K D) (d₀ + 1)
              (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a)),
        hgt (Fq := Fq) U M e ≤
          ENNReal.ofReal (B' * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) := by
  classical
  obtain ⟨B₁, hB₁0, hspan⟩ := smallheight_cstar_span p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc
    Λ hΛ x hx hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel
  obtain ⟨C, hC0, hech⟩ := echelon_height (Kb := Kb) (Fq := Fq) U M hU.2.1 (Fin G.n ⊕ Fin t) (d₀ + 1)
  refine ⟨C * (B₁ * B₁), fun N σ _ σL hσL e he => ?_⟩
  obtain ⟨l, β, Sp, hβ, hl, hSp, hcoef⟩ := hspan N
  set I := idealW U (frakL U K D) (d₀ + 1)
    (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a
    with hI
  set qN : ℝ := (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) with hqN
  have hqN0 : 0 ≤ qN := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  set bnd : ℝ := B₁ * ((N : ℝ) + 1) ^ (2 * (d₀ + 1)) * qN with hbnd
  have hbnd0 : 0 ≤ bnd := by positivity
  -- the spanning family of `σ I_N`
  let Sp' : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D)) :=
    Sp.image (MvPolynomial.map (σL : frakL U K D →+* frakL U K D))
  have hSp' : Submodule.span (frakL U K D)
      (Sp' : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
      Submodule.span (frakL U K D)
        (MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
          (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D)))) := by
    rw [← hSp, span_map_image]
    simp [Sp']
  have hdeg : ∀ P ∈ MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
      (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      P.totalDegree ≤ d₀ + 1 := by
    rintro _ ⟨P, hP, rfl⟩
    exact (MvPolynomial.totalDegree_le_of_support_subset (MvPolynomial.support_map_subset _ _)).trans
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hP.1)
  have hcoef' : ∀ P ∈ Sp', ∀ m, hgt (Fq := Fq) U M
      ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) ≤ ENNReal.ofReal ((l : ℝ) * bnd) := by
    intro P' hP' m
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hP'
    obtain ⟨b, hb, hPm⟩ := hcoef P hP m
    rw [MvPolynomial.coeff_map]
    refine (hgt_sigmaL_le U M hU K D σ σL hσL b (fun i => (hb i).1) β hβ _ hPm).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hb i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have := hech (frakL U K D) num hnum _ Sp' ((l : ℝ) * bnd) (mul_nonneg (Nat.cast_nonneg _) hbnd0)
    hdeg hSp' hcoef' e he
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `C l B₁ (N+1)^{2d'} q^{-N} ≤ C B₁² (N+1)^{3d'} q^{-N}`
  have hl' : (l : ℝ) * bnd ≤ B₁ * B₁ * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * qN := by
    have h1 := mul_le_mul_of_nonneg_right hl hbnd0
    refine h1.trans (le_of_eq ?_)
    rw [hbnd, show 3 * (d₀ + 1) = (d₀ + 1) + 2 * (d₀ + 1) by ring, pow_add]
    ring
  calc C * ((l : ℝ) * bnd) ≤ C * (B₁ * B₁ * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * qN) :=
        mul_le_mul_of_nonneg_left hl' hC0
    _ = C * (B₁ * B₁) * ((N : ℝ) + 1) ^ (3 * (d₀ + 1)) * qN := by ring

end

end ZilberPinkLowDim.Sec9Proofs.SmallHeightParts
