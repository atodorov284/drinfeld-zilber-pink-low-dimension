module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9DetKernel
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseC
public import DrinfeldZilberPinkLowDim.Proofs.Sec9EntryHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9CstarBasis

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The analytic heart of `lem:smallheight` (`SmallHeightParts.smallheight_cstar_span`)

"`I_N` is spanned by finitely many polynomials whose coefficients are `C^*`-combinations
`∑_j b_{j𝔪} β_j` of a list `β_1, …, β_l ∈ K^sep`, `l = O((N+1)^{d'})`, with
`𝔥(b_{j𝔪}) = O((N+1)^{2d'} q^{-N})`."

The manuscript's proof, split into three steps:

* `cstar_span_basis` (proved, `Sec9CstarBasis.lean`): a basis of `I` with coefficients in `K^sep ⊗ C^*` (clear
  denominators in `𝓛 = Frac(K^sep ⊗_κ C^*)`), translated by `u_N` (`lem:truncML`(ii)), gives a
  finite spanning family of `I_N` whose coefficients are `C^*`-combinations of a list
  `β_1, …, β_l ∈ K^sep`, `l = O((N+1)^{d'})` (old list times products of at most `d'` of the
  `z_{j,-i}`, `i ≤ N`). No height bound.
* `entry_height` (proved, `Sec9EntryHeight.lean`): every entry `D^{(ν)}(β 𝔪(s_N, a))` of the derivative matrix has
  `𝔥 ≤ C q^{-N}` with `C` independent of `ν`, `N` and `β ∈ K^sep` (`lem:hasseheight`, the pole set
  of `s_N` is fixed, `𝔥(a) = 0`, and pole orders are maximized over the Leibniz terms).
* `DetKernel.cstar_kernel` (proved): the `C^*`-kernel of `b ↦ ∑ b_{j𝔪} β_j 𝔪(s_N, a)` is
  spanned by vectors with entries of `𝔥 ≤ 2 (l μ)^2 C q^{-N}` (Cramer on a maximal nonzero minor,
  `D`-stability of the kernel, ultrametric determinant bound).

`cstar_span_proof` (proved from the three) has the exact type of `smallheight_cstar_span`.
No `sorry` remains in this file (`opus-zpl-f9d`, 2026-12-26).

Author: `opus-zpl-f9c` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs.CstarSpan

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft Filter
open ZilberPinkLowDim.Sec9Proofs.DetKernel
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- **Step 1** (basis of `I`, translation by `u_N`). -/
theorem cstar_span_basis (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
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
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ N : ℕ, ∃ (l : ℕ) (β : Fin l → Kb)
      (Sp : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      (∀ i, β i ∈ Ksep K) ∧ (l : ℝ) ≤ B₀ * ((N : ℝ) + 1) ^ (d₀ + 1) ∧
      Submodule.span (frakL U K D) (Sp : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
        idealW U (frakL U K D) (d₀ + 1)
          (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
            c Y j N) a ∧
      ∀ P ∈ Sp, ∀ m, ∃ b : Fin l → Kst (Kb := Kb) U, (∀ i, b i ∈ Cstar U K D) ∧
        ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i) :=
  CstarBasis.cstar_span_basis_proof p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh
    Y c hTr t d₀ α hα hαinj a ha ha0 hrel

/-- **Step 2** (heights of the entries of the derivative matrix). -/
theorem entry_height (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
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
    (t d₀ : ℕ) (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N ν : ℕ) (β : Kb), β ∈ Ksep K → ∀ m : Fin G.n ⊕ Fin t →₀ ℕ,
      m.degree ≤ d₀ + 1 →
      hgt (Fq := Fq) U M (Dst U K D ν (dg U β * m.prod fun i e =>
        (Sum.elim (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
          (fun j => Zc (G.cd.cls j)) c Y j N) a i) ^ e)) ≤
        ENNReal.ofReal (C * (Fintype.card Fq : ℝ) ^ (-(N : ℤ))) :=
  EntryHeight.entry_height_proof p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh
    Y c hTr t d₀ a ha

theorem upowOf_K_sub_Sst (K : IntermediateField (RatFunc Fq) Kb) (y : Kst (Kb := Kb) U)
    (hy : y ∈ upowOf U (K : Set Kb)) : y ∈ Sst U K := by
  obtain ⟨b, rfl, hb⟩ := hy
  refine mem_Sst_of_upowOf U K _ ⟨b, rfl, hb.mono fun n hn => ?_⟩
  exact IntermediateField.algebraMap_mem (Ksep K) (⟨b n, hn⟩ : K)

theorem dg_mem_Sst (K : IntermediateField (RatFunc Fq) Kb) (β : Kb) (hβ : β ∈ Ksep K) :
    dg U β ∈ Sst U K :=
  mem_Sst_of_upowOf U K _ ⟨fun _ => β, rfl, Eventually.of_forall fun _ => hβ⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **`smallheight_cstar_span`** (exact statement). -/
theorem cstar_span_proof (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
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
        ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i) := by
  classical
  have hDit : D.IsIterative := isIterative_of_taylor K t₀ ht₀ D hD
  obtain ⟨B₀, hB₀, hH1⟩ := cstar_span_basis p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ
    x hx hxh Y c hTr t d₀ α hα hαinj a ha ha0 hrel
  obtain ⟨C, hC, hent⟩ := entry_height p w U M hq hU G hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ
    x hx hxh Y c hTr t d₀ a ha
  set T := (Finsupp.finite_of_degree_le (σ := Fin G.n ⊕ Fin t) (d₀ + 1)).toFinset with hT
  set μ := T.card with hμ
  refine ⟨max B₀ (2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C), le_max_of_le_left hB₀, fun N => ?_⟩
  obtain ⟨l, β, Sp0, hβ, hl, hSp0, hco⟩ := hH1 N
  set yv : Fin G.n ⊕ Fin t → Kst (Kb := Kb) U := Sum.elim (fun j => x j - uTrunc p w U G
    (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a with hyv
  set L := frakL U K D with hL
  have hmT : ∀ m : T, m.1.degree ≤ d₀ + 1 := fun m => by
    have h := (Set.Finite.mem_toFinset _).1 m.2
    exact h
  let ι := Fin l × T
  let wc : ι → Kst (Kb := Kb) U := fun im => dg U (β im.1) * im.2.1.prod fun i e => yv i ^ e
  have hyS : ∀ i, yv i ∈ Sst U K := by
    intro i
    rcases i with j | k
    · exact upowOf_K_sub_Sst U K _ (hTr.2.2.1 j N).2
    · exact upowOf_K_sub_Sst U K _ (ha k).1
  have hw : ∀ im, wc im ∈ Sst U K := fun im =>
    Subfield.mul_mem _ (dg_mem_Sst U K _ (hβ _))
      (Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (hyS i) _)
  set q : ℝ := (Fintype.card Fq : ℝ) ^ (-(N : ℤ)) with hq'
  have hq0 : 0 ≤ q := by positivity
  set ε : ℝ≥0∞ := ENNReal.ofReal (C * q) with hε
  obtain ⟨F, v, hv, hv0, hsp⟩ := cstar_kernel U M K D hDit hU.2.1 wc hw ε
    (fun ν im => hent N ν _ (hβ _) _ (hmT im.2))
  have hCL : ∀ y, y ∈ Cstar U K D → y ∈ L := fun y hy => Subfield.subset_closure (Or.inr hy)
  have hβL : ∀ i, dg U (β i) ∈ L := fun i => Subfield.subset_closure (Or.inl ⟨β i, hβ i, rfl⟩)
  let βL : Fin l → L := fun i => ⟨_, hβL i⟩
  -- the polynomial with coefficient vector `bb`
  let poly : (ι → L) → MvPolynomial (Fin G.n ⊕ Fin t) L := fun bb =>
    ∑ im : ι, MvPolynomial.monomial im.2.1 (bb im * βL im.1)
  have hpoly_coeff : ∀ bb m, ((poly bb).coeff m : Kst (Kb := Kb) U) =
      ∑ i, (if hm : m ∈ T then (bb (i, ⟨m, hm⟩) : Kst (Kb := Kb) U) else 0) * dg U (β i) := by
    intro bb m
    simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hm : m ∈ T
    · rw [dif_pos hm, Finset.sum_eq_single (⟨m, hm⟩ : T)]
      · rw [if_pos rfl]; push_cast; rfl
      · intro m' _ hne
        rw [if_neg fun h => hne (Subtype.ext h)]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hm, zero_mul]
      refine Finset.sum_eq_zero fun m' _ => ?_
      rw [if_neg fun (h : m'.1 = m) => hm (by rw [← h]; exact m'.2)]; rfl
  have hpoly_eval : ∀ bb, MvPolynomial.aeval (R := L) yv (poly bb) =
      ∑ im, (bb im : Kst (Kb := Kb) U) * wc im := by
    intro bb
    simp only [poly, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun im _ => ?_
    simp only [wc, βL]
    rw [show algebraMap L (Kst (Kb := Kb) U) (bb im * ⟨dg U (β im.1), hβL im.1⟩) =
      (bb im : Kst (Kb := Kb) U) * dg U (β im.1) from rfl]
    ring
  have hpoly_deg : ∀ bb, poly bb ∈ MvPolynomial.restrictTotalDegree (Fin G.n ⊕ Fin t) L (d₀ + 1) := by
    intro bb
    refine Submodule.sum_mem _ fun im _ => ?_
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    exact hmT im.2
  have hpoly_lin : ∀ (s : Finset ι) (lam : ι → L) (bb : ι → ι → L),
      poly (∑ k ∈ s, lam k • bb k) = ∑ k ∈ s, lam k • poly (bb k) := by
    intro s lam bb
    simp only [poly, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun im _ => ?_
    rw [Finset.sum_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
  -- the spanning family
  let vL : ι → ι → L := fun k im => if hk : k ∈ F then ⟨v k im, hCL _ (hv k hk im).1⟩ else 0
  have hvL : ∀ k ∈ F, ∀ im, (vL k im : Kst (Kb := Kb) U) = v k im := fun k hk im => by
    simp only [vL, dif_pos hk]
  have hz : (0 : Kst (Kb := Kb) U) ∈ Cstar U K D :=
    mem_cstar_of U K D 0 (Sst U K).zero_mem fun ν _ => Dst_zero_el U K D ν
  refine ⟨l, β, F.image fun k => poly (vL k), hβ, hl.trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- the span
    have hmemI : ∀ P, P ∈ idealW U L (d₀ + 1) (fun j => x j - uTrunc p w U G
        (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N) a ↔
        P ∈ MvPolynomial.restrictTotalDegree (Fin G.n ⊕ Fin t) L (d₀ + 1) ∧
          MvPolynomial.aeval (R := L) yv P = 0 := fun P => Iff.rfl
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · intro P hP
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
      refine (hmemI _).2 ⟨hpoly_deg _, ?_⟩
      rw [hpoly_eval]
      rw [← hv0 k hk]
      exact Finset.sum_congr rfl fun im _ => by rw [hvL k hk im]
    · rw [← hSp0]
      refine Submodule.span_le.2 fun P hP => ?_
      have hPI := (hmemI P).1 (hSp0 ▸ Submodule.subset_span hP)
      choose bf hbf using fun m => hco P hP m
      let bP : ι → L := fun im => ⟨bf im.2.1 im.1, hCL _ ((hbf im.2.1).1 im.1)⟩
      have hPeq : P = poly bP := by
        ext m
        rw [hpoly_coeff]
        by_cases hm : m ∈ T
        · rw [(hbf m).2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos hm]
        · simp only [dif_neg hm, zero_mul, Finset.sum_const_zero]
          have : P.coeff m = 0 := by
            by_contra hne
            apply hm
            refine (Set.Finite.mem_toFinset _).2 ?_
            exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)).trans
              ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hPI.1)
          rw [this]; rfl
      have hrel0 : ∑ im, (bP im : Kst (Kb := Kb) U) * wc im = 0 := by
        rw [← hpoly_eval, ← hPeq]; exact hPI.2
      have hb := hsp (fun im => (bP im : Kst (Kb := Kb) U)) (fun im => (hbf im.2.1).1 im.1) hrel0
      have hbL : bP = ∑ k ∈ F, bP k • vL k := by
        funext im
        apply Subtype.ext
        have := congrFun hb im
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        rw [this]
        push_cast
        exact Finset.sum_congr rfl fun k hk => by rw [hvL k hk im]
      rw [hPeq, hbL, hpoly_lin]
      exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, hk, rfl⟩)))
  · -- coefficients
    intro P hP m
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hP
    refine ⟨fun i => if hm : m ∈ T then v k (i, ⟨m, hm⟩) else 0, fun i => ⟨?_, ?_⟩, ?_⟩
    · split_ifs with hm
      · exact (hv k hk _).1
      · exact hz
    · split_ifs with hm
      · refine (hv k hk _).2.trans ?_
        rw [hε, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard : (Fintype.card ι : ℝ) = l * μ := by
          simp [ι, Fintype.card_prod, Fintype.card_fin, hμ]
        rw [hcard]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
        have hl2 : (l : ℝ) ^ 2 ≤ (B₀ * ((N : ℝ) + 1) ^ (d₀ + 1)) ^ 2 := pow_le_pow_left₀ hl0 hl 2
        have hmax : 2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C ≤ max B₀ (2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C) :=
          le_max_right _ _
        calc 2 * ((l : ℝ) * μ) ^ 2 * (C * q)
            = 2 * (μ : ℝ) ^ 2 * C * q * (l : ℝ) ^ 2 := by ring
          _ ≤ 2 * (μ : ℝ) ^ 2 * C * q * (B₀ * ((N : ℝ) + 1) ^ (d₀ + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
          _ = (2 * (μ : ℝ) ^ 2 * B₀ ^ 2 * C) * ((N : ℝ) + 1) ^ (2 * (d₀ + 1)) * q := by ring
          _ ≤ _ := by gcongr
      · rw [hgt, frakH_zero]; exact zero_le
    · rw [hpoly_coeff]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hm
      · rw [hvL k hk]
      · rfl

end

end ZilberPinkLowDim.Sec9Proofs.CstarSpan

