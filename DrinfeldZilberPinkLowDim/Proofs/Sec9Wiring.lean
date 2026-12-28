module

public import Mathlib
public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.ZL16
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Uniformizer
public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.GaloisShort

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 9 wiring: `thm:MLfg` and `thm:finiterank` from the Section 9 drafts

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proofs of `thm:MLfg` and `thm:finiterank`. Frozen targets:
`ZilberPinkLowDim.ml_fg`, `ZilberPinkLowDim.ml_finite_rank` (`Statement.lean`).

* `ml_fg_of_drafts`: the frozen type of `ml_fg` with one extra explicit hypothesis
  `halgind : AlgindHyp Fq Kb`, the exact type of the draft `Sec9Draft.algind` (`prop:algind`,
  every binder generalized; checked against the draft by `Checks.algindHyp_of_draft` in
  `Checks/Sec9DraftCheck.lean`, which this file does not import).
* `ml_finite_rank_of_drafts`: the frozen type of `ml_finite_rank` with the same hypothesis and
  `hMM : ZL16.MMHyp`, the frozen type of `maninMumford` (`cor:MM`), which `lem:fg` needs
  (`ZL16.fg_cover_of_deps`). Proof as in the manuscript: `lem:fg` and `thm:MLfg`.

Only `prop:algind` among the Section 9 drafts enters the proof of `thm:MLfg`; the other drafts
(`frobnorm`, `intertwiner`, `truncML`, `smallheight`, `stabilizer`, `row`, `sigma_ext_exists`,
`hasseheight_*`) enter only the proof of `prop:algind`, which is not wired here.

The proof of `thm:MLfg` is split along the manuscript:

1. `exists_goodField`: the standing assumption of `sec:ML`, a good field `K` (finite over `k`,
   containing the coefficients of all `ψ_λ` and of all their endomorphisms) containing a given
   finite set. Proved: `K = k(S, κ's) ⊔ ⨆_λ E_λ` (`endField_finiteDimensional_rel`), and every
   endomorphism has coefficients in `K` by the recursion `morph_coeff_mem`.
2. `exists_goodField_defined`: "Enlarge `K` so that `C` and generators of `Γ` are defined over
   `K`". Proved from 1 (Hilbert basis theorem).
3. `exists_generic_ultrapoint`: "Take distinct points `x_n ∈ C ∩ Γ`. By Northcott's theorem
   `M_n = max_j h(x_{j,n}) → ∞`. Let `x ∈ C(𝒦)` be the class of `(x_n)` ... by Łoś's theorem `x`
   lies in no proper closed `K`-subvariety of `C`. Some `𝔥(x_j) = 1`." Proved (`curve_inter_finite`, Northcott `ZL16.finite_stdHeight_le`, `M_n = max(1, max_j h(x_{j,n}))`).
4. `oneDim_of_generic`: the rest of the proof, from `exists_isogeny_line` (the matrix `𝐁`,
   `prop:algind` for `y`, the decomposition `𝐁(C) = {s_0} × ψ_{λ_0}`) and `oneDim_of_isogeny_line`
   (`lem:normalized`(b), proved). `exists_isogeny_line` is proved from `exists_relation_matrix`
   (proved: the matrices `B^{(λ)}`, `D^{(λ)}` over `B_λ`), `algind_coords` (proved: `prop:algind`
   on the sub-product of the `y`-coordinates) and `line_of_algind` (proved: two coordinates of the
   curve `𝐁(C)` are algebraically dependent over `K`, so there is one `y`-coordinate and every
   `s_i` is algebraic over `K`, hence constant on `𝐁(C)`). The file has no `sorry`:
   `ml_fg_of_drafts` depends only on `AlgindHyp`, `ml_finite_rank_of_drafts` on `AlgindHyp` and
   `ZL16.MMHyp` (`opus-zpl-s9g`, `opus-zpl-s9l`, 2026-12-26).

Author: `opus-zpl-s9c` (2026-12-26).
-/

universe u v w z

namespace ZilberPinkLowDim.Sec9Wiring

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## The draft hypothesis `prop:algind` -/

variable (Fq Kb) in
/-- **The exact type of the draft `Sec9Draft.algind`** (`prop:algind`), with the section binders
`p`, `w`, `U`, `M`, `G` made explicit. -/
def AlgindHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (G : ProdModule Fq Kb),
    H_Zywina Fq Kb → Fintype.card Fq = p ^ w →
    UltraSetting U M → IsNormalized G → HasMaxOrders G →
    ∀ (K : IntermediateField (RatFunc Fq) Kb), IsGoodField G K →
    ∀ (Λ : Fin G.n → Set Kb), (∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j)) →
    ∀ (x : Fin G.n → Kst (Kb := Kb) U), (∀ j, x j ∈ upowOf U (Λ j)) →
    (∀ j, hgt (Fq := Fq) U M (x j) < ⊤) →
    (∀ (lam : Fin G.cd.ℓ) (e : G.Idx lam → ℕ → Kb),
      (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
      hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (x j.1)) = 0 → ∀ j, e j = 0) →
    ∀ P : MvPolynomial (Fin G.n) (Kst (Kb := Kb) U),
      (∀ m, P.coeff m ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (P.coeff m) = 0) →
      MvPolynomial.eval x P = 0 → P = 0

/-! ## The diagonal embedding as a ring homomorphism -/

/-- `k̄ → 𝒦`, `c ↦ [c, c, …]`. -/
def diagHom (U : Ultrafilter ℕ) : Kb →+* Kst (Kb := Kb) U :=
  (Ultraproduct.mk U (fun _ : ℕ => Kb)).comp (Pi.constRingHom ℕ Kb)

theorem diagHom_apply (U : Ultrafilter ℕ) (c : Kb) : diagHom U c = dg U c := rfl

/-! ## Step 1-2: the good field -/

section GoodField

variable (G : ProdModule Fq Kb)

/-- **Standing assumption of `sec:ML`**: there is a finite extension `K` of `k` over which all
`ψ_λ` and all their endomorphisms are defined, and it may be taken to contain any finite set
(`k̄` is algebraic over `k`). The endomorphisms of `ψ_λ` have coefficients in
`k(coefficients of ψ_λ, differentials)`, by the recursion `e_m (θ^{q^m} - θ) = (polynomial in
e_0, …, e_{m-1} and the coefficients of ψ_{λ,T})`, and the differentials span `E_λ`, finite over
`k`. -/
theorem theta_pow_sub_theta_ne_zero (n : ℕ) (hn : 0 < n) :
    theta Fq Kb ^ (Fintype.card Fq ^ n) - theta Fq Kb ≠ 0 := by
  unfold theta
  rw [← map_pow, ← map_sub]
  refine (map_ne_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).2 ?_
  rw [← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 ?_
  intro h
  have hq : 1 < Fintype.card Fq ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have := congrArg (fun f : Polynomial Fq => f.coeff 1) h
  have hne : (1 : ℕ) ≠ Fintype.card Fq ^ n := hq.ne
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_one, hne] at this

/-- **The coefficient recursion**: an endomorphism of `ψ` has all coefficients in any intermediate
field containing the coefficients of `ψ_T` and its differential (`b_n (θ^{q^n} - θ)` is a polynomial
in `b_0, …, b_{n-1}` and the `κ_j`). -/
theorem morph_coeff_mem (ψ : DrinfeldData Fq Kb) (L : IntermediateField (RatFunc Fq) Kb)
    (hκ : ∀ j, ψ.κ j ∈ L) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) (h0 : b 0 ∈ L) : ∀ n, b n ∈ L := by
  obtain ⟨-, -, -, heq⟩ := hb
  set q := Fintype.card Fq
  have hc : ∀ l, ψ.phiCoeffsG l ∈ L := by
    intro l
    unfold DrinfeldData.phiCoeffsG
    split_ifs
    · exact L.algebraMap_mem _
    · exact hκ l
  have hc0 : ψ.phiCoeffsG 0 = theta Fq Kb := by simp [DrinfeldData.phiCoeffsG]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    have h := congrFun heq n
    simp only [addCompG] at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self, hc0, Nat.sub_zero,
      pow_zero, pow_one] at h
    set A := ∑ i ∈ Finset.range n, b i * ψ.phiCoeffsG (n - i) ^ q ^ i
    set B := ∑ i ∈ Finset.range n, ψ.phiCoeffsG (i + 1) * b (n - (i + 1)) ^ q ^ (i + 1)
    have hA : A ∈ L := sum_mem fun i hi =>
      mul_mem (ih i (Finset.mem_range.1 hi)) (pow_mem (hc _) _)
    have hB : B ∈ L := sum_mem fun i hi => mul_mem (hc _) (pow_mem (ih _ (by omega)) _)
    have hne := theta_pow_sub_theta_ne_zero (Fq := Fq) (Kb := Kb) n hn
    have hbn : b n = (B - A) / (theta Fq Kb ^ q ^ n - theta Fq Kb) := by
      rw [eq_div_iff hne]; linear_combination h
    rw [hbn]
    exact div_mem (sub_mem hB hA) (sub_mem (pow_mem (L.algebraMap_mem _) _) (L.algebraMap_mem _))

theorem exists_goodField (S : Finset Kb) :
    ∃ K : IntermediateField (RatFunc Fq) Kb, IsGoodField G K ∧ ∀ s ∈ S, s ∈ K := by
  classical
  have hE : ∀ lam, FiniteDimensional (RatFunc Fq) (endField (G.cd.ψ lam)) := fun lam =>
    endField_finiteDimensional_rel _ (G.cd.ψ_s lam)
  set T : Finset Kb := S ∪ Finset.univ.biUnion (fun lam : Fin G.cd.ℓ =>
    (Finset.range ((G.cd.ψ lam).r + 1)).image (G.cd.ψ lam).κ) with hT
  set L := IntermediateField.adjoin (RatFunc Fq) (T : Set Kb)
  have hLfin : FiniteDimensional (RatFunc Fq) L :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  set K := L ⊔ ⨆ lam, endField (G.cd.ψ lam)
  have hLK : L ≤ K := le_sup_left
  have hEK : ∀ lam, endField (G.cd.ψ lam) ≤ K := fun lam =>
    (le_iSup (fun lam => endField (G.cd.ψ lam)) lam).trans le_sup_right
  have hκ : ∀ lam j, (G.cd.ψ lam).κ j ∈ K := by
    intro lam j
    by_cases hj : j ≤ (G.cd.ψ lam).r
    · refine hLK (IntermediateField.subset_adjoin _ _ ?_)
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨lam, Finset.mem_univ _, ?_⟩)
      exact Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
    · rw [(G.cd.ψ lam).κ_supp j (Or.inr (by omega))]; exact zero_mem K
  refine ⟨K, ⟨inferInstance, hκ, ?_⟩, fun s hs => hLK (IntermediateField.subset_adjoin _ _
    (Finset.mem_union_left _ hs))⟩
  intro lam b hb
  refine morph_coeff_mem _ K (hκ lam) hb ?_
  exact hEK lam (IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩)

/-- **"Enlarge `K` so that `C` and generators of `Γ` are defined over `K`"** (proof of
`thm:MLfg`, first sentence). -/
theorem exists_goodField_defined (Cv : Set (Fin G.n → Kb)) (hC : IsZarClosed Cv)
    (S : Finset (Fin G.n → Kb)) :
    ∃ K : IntermediateField (RatFunc Fq) Kb, IsGoodField G K ∧ IsDefinedOver K Cv ∧
      ∀ s ∈ S, ∀ i, s i ∈ K := by
  classical
  obtain ⟨I, rfl⟩ := hC
  obtain ⟨T, hT⟩ := (isNoetherianRing_iff.1 inferInstance : IsNoetherian _ _).noetherian I
  set C : Finset Kb := T.biUnion (fun f => f.support.image f.coeff) ∪
    S.biUnion (fun s => Finset.univ.image s) with hCdef
  obtain ⟨K, hK, hCK⟩ := exists_goodField G C
  refine ⟨K, hK, ⟨(T : Set _), ?_, ?_⟩, ?_⟩
  · intro f hf m
    by_cases hm : m ∈ f.support
    · exact hCK _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image.2
        ⟨m, hm, rfl⟩⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem K
  · rw [← hT]
  · intro s hs i
    exact hCK _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_image.2
      ⟨i, Finset.mem_univ _, rfl⟩⟩))

end GoodField

/-! ## Step 3-4: the generic point and the conclusion -/

section MLfg

variable (G : ProdModule Fq Kb)

/-- A polynomial not vanishing on an irreducible curve vanishes at only finitely many of its
points. -/
theorem curve_inter_finite {n : ℕ} {Cv : Set (Fin n → Kb)} (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (f : MvPolynomial (Fin n) Kb) (hf : ¬ ∀ y ∈ Cv, MvPolynomial.eval y f = 0) :
    {y | y ∈ Cv ∧ MvPolynomial.eval y f = 0}.Finite := by
  classical
  set J : Ideal (MvPolynomial (Fin n) Kb) :=
    MvPolynomial.vanishingIdeal Kb Cv ⊔ Ideal.span {f} with hJ
  have hfin : (J.minimalPrimes).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  have hCJ : MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb Cv) ⊆ Cv := by
    obtain ⟨I, hI⟩ := hC.1
    rw [hI]
    exact MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus I)
  refine Set.Finite.subset (hfin.biUnion (t := fun P => MvPolynomial.zeroLocus Kb P)
    fun P hP => ?_) ?_
  · have hPp : P.IsPrime := hP.1.1
    have hJP : J ≤ P := hP.1.2
    have hsub : MvPolynomial.zeroLocus Kb P ⊆ Cv :=
      (MvPolynomial.zeroLocus_anti_mono (le_sup_left.trans hJP)).trans hCJ
    have hne : MvPolynomial.zeroLocus Kb P ≠ Cv := by
      intro heq
      apply hf
      intro y hy
      rw [← heq] at hy
      exact hy f (hJP (Ideal.mem_sup_right (Ideal.subset_span rfl)))
    have hirr : IsIrred (MvPolynomial.zeroLocus Kb P) := DimCoset.isIrred_zeroLocus_prime P
    have hlt := Infra.varDim_lt_of_ssubset hirr hC (ssubset_of_subset_of_ne hsub hne)
    rw [hd] at hlt
    obtain ⟨x, hx⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hirr (not_le.2 hlt)
    rw [hx]; exact Set.finite_singleton x
  · intro y hy
    obtain ⟨hyC, hyf⟩ := hy
    have hJle : J ≤ pointIdeal y := by
      refine sup_le (fun g hg => ?_) ?_
      · exact hg y hyC
      · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hyf
    obtain ⟨P, hP, hPle⟩ := Ideal.exists_minimalPrimes_le hJle
    refine Set.mem_biUnion hP ?_
    intro g hg
    exact hPle hg

/-- Evaluation commutes with the ultrapower: `P(diag)([x_n]) = [P(x_n)]`. -/
theorem eval₂_diagHom_mk (U : Ultrafilter ℕ) {n : ℕ} (xs : ℕ → Fin n → Kb)
    (f : MvPolynomial (Fin n) Kb) :
    MvPolynomial.eval₂ (diagHom U) (fun j => Ultraproduct.mk U (fun _ : ℕ => Kb) (fun m => xs m j)) f =
      Ultraproduct.mk U (fun _ : ℕ => Kb) (fun m => MvPolynomial.eval (xs m) f) := by
  have h1 := MvPolynomial.eval₂_comp_left (Ultraproduct.mk U (fun _ : ℕ => Kb))
    (Pi.constRingHom ℕ Kb) (fun j m => xs m j) f
  rw [diagHom]
  refine h1.symm.trans ?_
  congr 1
  funext m
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : ℕ => Kb) m)
    (Pi.constRingHom ℕ Kb) (fun j m => xs m j) f
  simp only [Pi.evalRingHom_apply] at h2
  rw [h2]
  rfl

/-- **The generic point of `C` in `𝒦`** (proof of `thm:MLfg`, first paragraph). Let `K` be a good
field over which `C` is defined, `S` a finite set of `K`-points with `C ∩ ⟨S⟩_A` infinite. "Take
distinct points `x_n ∈ C ∩ Γ`. By Northcott's theorem, `M_n = max_j h(x_{j,n}) → ∞`. Let
`x ∈ C(𝒦)` be the class of `(x_n)`. Every proper closed subset of `C` over `K` is finite and
contains only finitely many `x_n`, so by Łoś's theorem `x` lies in no proper closed
`K`-subvariety of `C`. Some `𝔥(x_j) = 1`, so some `[x_j] ≠ 0`." Here `Λ_j` is the `ψ_j`-span of
the `j`-th coordinates of `S` (`aSpan_coord_subset`), and "`x ∈ C(𝒦)`, in no proper closed
`K`-subvariety" is: a polynomial over `K` vanishes at `x` iff it vanishes on `C`. -/
theorem exists_generic_ultrapoint (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hCK : IsDefinedOver K Cv) (S : Finset (Fin G.n → Kb)) (hS : ∀ s ∈ S, ∀ i, s i ∈ K)
    (hinf : (Cv ∩ aSpan G Kb (S : Set (Fin G.n → Kb))).Infinite) :
    ∃ (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : Fin G.n → Kst (Kb := Kb) U),
      UltraSetting U M ∧
      (∀ j, x j ∈ upowOf U (psiSpan (G.cd.ψ (G.cd.cls j))
        ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb))))) ∧
      (∀ j, hgt (Fq := Fq) U M (x j) < ⊤) ∧ (∃ j, hgt (Fq := Fq) U M (x j) ≠ 0) ∧
      ∀ f : MvPolynomial (Fin G.n) Kb, (∀ m, f.coeff m ∈ K) →
        (MvPolynomial.eval₂ (diagHom U) x f = 0 ↔ ∀ y ∈ Cv, MvPolynomial.eval y f = 0) := by
  classical
  -- `G.n ≥ 1`
  have hnonempty : Nonempty (Fin G.n) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hinf (Set.toFinite _)
  have := hK.1
  -- the points `x_n`
  set e := hinf.natEmbedding
  set X : ℕ → Fin G.n → Kb := fun n => (e n : Fin G.n → Kb) with hXdef
  have hXinj : Function.Injective X := fun a b hab => e.injective (Subtype.ext hab)
  have hXC : ∀ n, X n ∈ Cv := fun n => (e n).2.1
  have hXspan : ∀ n, X n ∈ aSpan G Kb (S : Set (Fin G.n → Kb)) := fun n => (e n).2.2
  have hXcoord : ∀ n j, X n j ∈ psiSpan (G.cd.ψ (G.cd.cls j))
      ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb))) := fun n j =>
    ZL16.aSpan_coord_subset G hG _ j _ (hXspan n)
  have hXK : ∀ n j, X n j ∈ K := by
    intro n j
    refine hXcoord n j (K : Set Kb) ⟨⟨zero_mem K, fun a ha b hb => add_mem ha hb,
      fun a c hc => ZL16.psiAct_mem G K hK _ a hc⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hS s hs j
  -- heights and the normalization `M_n`
  set h : ℕ → Fin G.n → ℝ := fun n j => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (X n j)
  have hjm : ∀ n, ∃ j, ∀ j', h n j' ≤ h n j := fun n => Finite.exists_max (h n)
  choose jm hjm using hjm
  set M : ℕ → ℝ := fun n => max 1 (h n (jm n)) with hMdef
  have hMpos : ∀ n, 0 < M n := fun n => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hhM : ∀ n j, h n j ≤ M n := fun n j => (hjm n j).trans (le_max_right _ _)
  -- Northcott
  have hnorth : ∀ B : ℝ, {n | M n ≤ B}.Finite := by
    intro B
    set T : Set Kb := {z : Kb | IsAlgebraic (RatFunc Fq) z ∧
      (minpoly (RatFunc Fq) z).natDegree ≤ Module.finrank (RatFunc Fq) K ∧
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb z ≤ B}
    have hT : T.Finite := ZL16.finite_stdHeight_le _ _
    have hpi : (Set.pi Set.univ fun _ : Fin G.n => T).Finite := Set.Finite.pi fun _ => hT
    refine (hpi.preimage hXinj.injOn).subset ?_
    intro n hn j _
    refine ⟨Algebra.IsAlgebraic.isAlgebraic _, ?_, (hhM n j).trans hn⟩
    have h1 := minpoly.natDegree_le (A := RatFunc Fq) (⟨X n j, hXK n j⟩ : K)
    rwa [IntermediateField.minpoly_eq] at h1
  have hMtend : Filter.Tendsto M Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [← Nat.cofinite_eq_atTop]
    refine (hnorth B).subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    exact (not_le.1 hn).le
  set U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hUle : (U : Filter ℕ) ≤ Filter.atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact Filter.hyperfilter_le_cofinite
  have hseq : ∀ j, hgt (Fq := Fq) U M (Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => X n j)) =
      Filter.limsup (fun n => ENNReal.ofReal (h n j / M n)) (U : Filter ℕ) := by
    intro j
    exact frakH_mk _ _ _ _
  refine ⟨U, M, fun j => Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => X n j),
    ⟨Filter.hyperfilter_le_cofinite, hMpos, hMtend⟩, fun j => ⟨_, rfl, Filter.Eventually.of_forall
      fun n => hXcoord n j⟩, ?_, ?_, ?_⟩
  · intro j
    rw [hseq]
    refine lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.Eventually.of_forall fun n => ?_)) ENNReal.one_lt_top
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (hMpos n)).2 (hhM n j))
  · obtain ⟨j₀, -, hj₀⟩ := (Ultrafilter.finite_biUnion_mem_iff (f := U) (is := Set.univ) Set.finite_univ
      (s := fun j => {n | jm n = j})).1 (by
        have : (⋃ i ∈ (Set.univ : Set (Fin G.n)), {n | jm n = i}) = Set.univ := by
          ext n; simp
        rw [this]; exact Filter.univ_mem)
    refine ⟨j₀, ?_⟩
    rw [hseq]
    have hev : ∀ᶠ n in (U : Filter ℕ), ENNReal.ofReal (h n j₀ / M n) = 1 := by
      filter_upwards [hj₀, (hMtend.eventually_gt_atTop 1).filter_mono hUle] with n hn hM1
      have hMn : M n = h n j₀ := by
        rw [← hn]
        simp only [hMdef] at hM1 ⊢
        rcases le_total 1 (h n (jm n)) with h' | h'
        · exact max_eq_right h'
        · rw [max_eq_left h'] at hM1; exact absurd hM1 (lt_irrefl _)
      rw [← hMn, div_self (hMpos n).ne', ENNReal.ofReal_one]
    rw [Filter.limsup_congr hev, Filter.limsup_const]
    exact one_ne_zero
  · intro f _
    rw [eval₂_diagHom_mk, Ultraproduct.mk_eq_zero_iff]
    constructor
    · intro hev
      by_contra hnot
      have hfin := (curve_inter_finite hC hd f hnot).preimage hXinj.injOn
      refine hfin.subset ?_ |>.notMem_hyperfilter hev
      intro n hn
      exact ⟨hXC n, hn⟩
    · intro hall
      exact Filter.Eventually.of_forall fun n => hall _ (hXC n)

/-- The blockwise endomorphism `𝐁 = diag(B^{(λ)})` of `G'` with entries `Bm i j ∈ Hom(ψ_j, ψ_i)`
(zero across blocks), applied to a point of `G'(k̄)`. -/
def bApply (Bm : Fin G.n → Fin G.n → ℕ → Kb) (z : Fin G.n → Kb) : Fin G.n → Kb :=
  fun i => ∑ j, evalAdd (Fintype.card Fq) (Bm i j) (z j)

/-- `Bm` is a blockwise matrix of homomorphisms: `Bm i j ∈ Hom(ψ_{λ(j)}, ψ_{λ(i)})`, and `0` for
`λ(i) ≠ λ(j)`. -/
def IsBlockMatrix (Bm : Fin G.n → Fin G.n → ℕ → Kb) : Prop :=
  (∀ i j, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls i)) (Bm i j)) ∧
    ∀ i j, G.cd.cls i ≠ G.cd.cls j → Bm i j = 0

/-! ### Helpers for `oneDim_of_isogeny_line` (`opus-zpl-s9g`) -/

/-- The entries of a block matrix have a common support bound. -/
theorem isBlockMatrix_supp {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm) :
    ∃ N, ∀ i j k, N < k → Bm i j k = 0 := by
  choose N hN using fun i j => (hB.1 i j).2.2.1
  refine ⟨∑ i, ∑ j, N i j, fun i j k hk => hN i j k (lt_of_le_of_lt ?_ hk)⟩
  exact (Finset.single_le_sum (f := fun j => N i j) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, N i j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The polynomials of `𝐁` (support bound `N`). -/
def bPoly (Bm : Fin G.n → Fin G.n → ℕ → Kb) (N : ℕ) (i : Fin G.n) : MvPolynomial (Fin G.n) Kb :=
  ∑ j, ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.C (Bm i j k) * MvPolynomial.X j ^ (Fintype.card Fq ^ k)

theorem eval_bPoly {Bm : Fin G.n → Fin G.n → ℕ → Kb} {N : ℕ}
    (hN : ∀ i j k, N < k → Bm i j k = 0) (z : Fin G.n → Kb) (i : Fin G.n) :
    MvPolynomial.eval z (bPoly G Bm N i) = bApply G Bm z i := by
  simp only [bPoly, bApply, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Periodic.evalAdd_eq_range' _ (hN i j)]
  rfl

theorem polyMap_bPoly {Bm : Fin G.n → Fin G.n → ℕ → Kb} {N : ℕ}
    (hN : ∀ i j k, N < k → Bm i j k = 0) :
    WeakZilberPink.polyMap (bPoly G Bm N) = bApply G Bm :=
  funext fun z => funext fun i => eval_bPoly G hN z i

theorem evalAdd_zero_right (c : ℕ → Kb) : evalAdd (Fintype.card Fq) c (0 : Kb) = 0 := by
  have h : ∀ k, (0 : Kb) ^ (Fintype.card Fq ^ k) = 0 := fun k =>
    zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  simp [evalAdd, h]

theorem evalAdd_zero_coeff (z : Kb) : evalAdd (Fintype.card Fq) (0 : ℕ → Kb) z = 0 := by
  simp [evalAdd]

theorem evalAdd_sum_of_supp {c : ℕ → Kb} {N : ℕ} (hc : ∀ i, N < i → c i = 0) {ι : Type*}
    (s : Finset ι) (f : ι → Kb) :
    evalAdd (Fintype.card Fq) c (∑ j ∈ s, f j) = ∑ j ∈ s, evalAdd (Fintype.card Fq) c (f j) := by
  classical
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  induction s using Finset.induction_on with
  | empty => simp [evalAdd_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ZilberPink.Infra.evalAdd_add_of_supp Kb hc, ih]

theorem bApply_add {Bm : Fin G.n → Fin G.n → ℕ → Kb} {N : ℕ}
    (hN : ∀ i j k, N < k → Bm i j k = 0) (z w : Fin G.n → Kb) :
    bApply G Bm (z + w) = bApply G Bm z + bApply G Bm w := by
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  funext i
  simp only [bApply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => ZilberPink.Infra.evalAdd_add_of_supp Kb (hN i j) _ _

/-- `𝐁` as an additive map. -/
def bHom {Bm : Fin G.n → Fin G.n → ℕ → Kb} {N : ℕ} (hN : ∀ i j k, N < k → Bm i j k = 0) :
    (Fin G.n → Kb) →+ (Fin G.n → Kb) :=
  AddMonoidHom.mk' (bApply G Bm) (bApply_add G hN)

/-- `𝐁` commutes with `ψ(A)`. -/
theorem bApply_Phi (hG : IsNormalized G) {Bm : Fin G.n → Fin G.n → ℕ → Kb}
    (hB : IsBlockMatrix G Bm) (a : Polynomial Fq) (z : Fin G.n → Kb) :
    bApply G Bm (G.Phi Kb a z) = G.Phi Kb a (bApply G Bm z) := by
  funext i
  have hs : (G.φ i).s = 1 := by rw [hG.2 i]; exact (hB.1 i i).1
  obtain ⟨A, hA⟩ := (SubmoduleLinear.isMorphG_phiAG (G.φ i) hs a).2.2.1
  show ∑ j, evalAdd (Fintype.card Fq) (Bm i j) (G.Phi Kb a z j) =
    evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (∑ j, evalAdd (Fintype.card Fq) (Bm i j) (z j))
  rw [evalAdd_sum_of_supp hA]
  refine Finset.sum_congr rfl fun j _ => ?_
  show evalAdd (Fintype.card Fq) (Bm i j) (evalAdd (Fintype.card Fq) (phiAG (G.φ j) a) (z j)) = _
  by_cases hij : G.cd.cls i = G.cd.cls j
  · have hm := hB.1 i j
    rw [← hij] at hm
    rw [hG.2 i, hG.2 j, ← hij]
    exact PointClosureProof.evalAdd_comm_phiAG hm.1 hm a (z j)
  · rw [hB.2 i j hij, evalAdd_zero_coeff, evalAdd_zero_coeff, evalAdd_zero_right]

/-- `Φ_b` is surjective on `G(k̄)` for `b ≠ 0`. -/
theorem Phi_surjective (hG : IsNormalized G) {b : Polynomial Fq} (hb : b ≠ 0) :
    Function.Surjective (G.Phi Kb b) := by
  have hU := ZL2.isSubModule_specialSet G (C := Kb) hG RelSys.lieAll
  rw [SpecialGeneric.specialSet_lieAll] at hU
  have h := normalized_divisible_proof G hG _ hU b hb
  intro y
  obtain ⟨z, -, hz⟩ := h.symm ▸ Set.mem_univ y
  exact ⟨z, hz⟩

/-- A surjective `𝐁` preserves dimensions (it is finite, `Infra.isIntegral_aeval_of_additive`). -/
theorem varDim_image_bApply {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm)
    (hs : Function.Surjective (bApply G Bm)) (X : Set (Fin G.n → Kb)) :
    varDim (bApply G Bm '' X) = varDim X := by
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have hP := polyMap_bPoly G hN
  rw [← hP]
  refine Infra.varDim_image_of_isIntegral _
    (Infra.isIntegral_aeval_of_additive (ringChar Fq) le_rfl _ ?_ ?_) X
  · intro i x y
    rw [eval_bPoly G hN, eval_bPoly G hN, eval_bPoly G hN, bApply_add G hN]
    rfl
  · rw [hP]; exact hs

/-- The coordinate line `{z : z_i = 0 for i ≠ j₀}` is Zariski closed. -/
theorem isZarClosed_coordLine (j₀ : Fin G.n) :
    IsZarClosed {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = 0} := by
  refine ⟨Ideal.span (Set.range fun i : {i : Fin G.n // i ≠ j₀} => MvPolynomial.X i.1), ?_⟩
  ext z
  have key : z ∈ MvPolynomial.zeroLocus Kb
      (Ideal.span (Set.range fun i : {i : Fin G.n // i ≠ j₀} => MvPolynomial.X i.1)) ↔
      Ideal.span (Set.range fun i : {i : Fin G.n // i ≠ j₀} => (MvPolynomial.X i.1 :
        MvPolynomial (Fin G.n) Kb)) ≤ RingHom.ker (MvPolynomial.eval z) :=
    ⟨fun hz p hp => RingHom.mem_ker.2 (hz p hp), fun hz p hp => RingHom.mem_ker.1 (hz hp)⟩
  rw [key, Ideal.span_le, Set.range_subset_iff]
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_X,
    Subtype.forall]

/-! ### The split of `exists_isogeny_line` (`opus-zpl-s9g`) -/

/-- `𝐁x ∈ 𝒦^n` for `x ∈ 𝒦^n`. -/
def bApplyU (U : Ultrafilter ℕ) (Bm : Fin G.n → Fin G.n → ℕ → Kb) (x : Fin G.n → Kst (Kb := Kb) U) :
    Fin G.n → Kst (Kb := Kb) U :=
  fun i => ∑ j, evalAdd (Fintype.card Fq) (Bm i j) (x j)

/-- The coordinates of `x` lie in `K^*`. -/
theorem mem_upowOf_K (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (S : Finset (Fin G.n → Kb)) (hS : ∀ s ∈ S, ∀ i, s i ∈ K)
    (U : Ultrafilter ℕ) (x : Fin G.n → Kst (Kb := Kb) U)
    (hx : ∀ j, x j ∈ upowOf U (psiSpan (G.cd.ψ (G.cd.cls j))
        ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb))))) (j : Fin G.n) :
    x j ∈ upowOf U (K : Set Kb) := by
  obtain ⟨a, ha, hev⟩ := hx j
  refine ⟨a, ha, hev.mono fun n hn => ?_⟩
  refine hn (K : Set Kb) ⟨⟨zero_mem K, fun a ha b hb => add_mem ha hb,
    fun a c hc => ZL16.psiAct_mem G K hK _ a hc⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hS s hs j

section S9lHelpers

open Filter Topology

/-! ### Heights of additive polynomials on `𝒦` (`opus-zpl-s9l`) -/

theorem evalAdd_mk (U : Ultrafilter ℕ) {f : ℕ → Kb} {N : ℕ} (hf : ∀ i, N < i → f i = 0)
    (a : ℕ → Kb) :
    evalAdd (Fintype.card Fq) f (Ultraproduct.mk U (fun _ : ℕ => Kb) a) =
      Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => evalAdd (Fintype.card Fq) f (a n)) := by
  rw [Periodic.evalAdd_eq_range' _ hf]
  have : (fun n => evalAdd (Fintype.card Fq) f (a n)) =
      ∑ i ∈ Finset.range (N + 1), (fun n => f i * a n ^ (Fintype.card Fq ^ i)) := by
    funext n
    rw [Periodic.evalAdd_eq_range' _ hf, Finset.sum_apply]
    rfl
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ultraproduct.algebraMap_eq, ← map_pow, ← map_mul]
  rfl

theorem seqHt_le_of_le (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {a b : ℕ → Kb}
    {c₁ c₂ C : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : ∀ n, c₁ * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (b n) ≤
      c₂ * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (a n) + C) :
    ENNReal.ofReal c₁ * seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U b ≤
      ENNReal.ofReal c₂ * seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U a := by
  unfold seqHt
  rw [← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top,
    ← ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  have h0 : limsup (fun n => ENNReal.ofReal (max C 0 / M n)) (U : Filter ℕ) = 0 := by
    have h1 : Tendsto (fun n => max C 0 / M n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hU.2.2
    have h2 : Tendsto (fun n => ENNReal.ofReal (max C 0 / M n)) (U : Filter ℕ) (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.tendsto_ofReal h1).mono_left (hU.1.trans Nat.cofinite_eq_atTop.le)
    exact h2.limsup_eq
  calc limsup (fun n => ENNReal.ofReal c₁ * ENNReal.ofReal
        (ZilberPink.Infra.FFHeight.stdHeight Fq Kb (b n) / M n)) (U : Filter ℕ)
      ≤ limsup ((fun n => ENNReal.ofReal c₂ * ENNReal.ofReal
        (ZilberPink.Infra.FFHeight.stdHeight Fq Kb (a n) / M n)) +
          fun n => ENNReal.ofReal (max C 0 / M n)) (U : Filter ℕ) := by
        refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
        have hM := hU.2.1 n
        simp only [Pi.add_apply]
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂]
        refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_add_le)
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hM.le
        linarith [h n, le_max_left C 0]
    _ = _ := by rw [Sec9Proofs.limsup_add_ultra, h0, add_zero]

/-- `𝔥(f(x)) = q^D 𝔥(x)` for a nonzero additive polynomial `f` of `τ`-degree `D`. -/
theorem hgt_evalAdd_eq (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {f : ℕ → Kb}
    {D : ℕ} (hD : ∀ i, D < i → f i = 0) (hfD : f D ≠ 0) (x : Kst (Kb := Kb) U) :
    hgt (Fq := Fq) U M (evalAdd (Fintype.card Fq) f x) =
      ((Fintype.card Fq : ℝ≥0∞) ^ D) * hgt (Fq := Fq) U M x := by
  obtain ⟨C, hC⟩ := ZilberPinkLowDim.exists_abs_stdHeight_evalAdd_sub_le (Fq := Fq) hD hfD
  obtain ⟨a, rfl⟩ := Sec9Proofs.exists_mk U x
  unfold hgt
  rw [evalAdd_mk U hD, frakH_mk, frakH_mk]
  have hq : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ D := by positivity
  have hcast : ENNReal.ofReal ((Fintype.card Fq : ℝ) ^ D) = (Fintype.card Fq : ℝ≥0∞) ^ D := by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine le_antisymm ?_ ?_
  · have := seqHt_le_of_le (Fq := Fq) U M hU (a := a)
      (b := fun n => evalAdd (Fintype.card Fq) f (a n)) zero_le_one hq (C := C) fun n => by
        have := (abs_le.1 (hC (a n))).2
        linarith
    rwa [ENNReal.ofReal_one, one_mul, hcast] at this
  · have := seqHt_le_of_le (Fq := Fq) U M hU (b := a)
      (a := fun n => evalAdd (Fintype.card Fq) f (a n)) hq zero_le_one (C := C) fun n => by
        have := (abs_le.1 (hC (a n))).1
        linarith
    rwa [ENNReal.ofReal_one, one_mul, hcast] at this

theorem evalAdd_zero_seq_U (U : Ultrafilter ℕ) (y : Kst (Kb := Kb) U) :
    evalAdd (Fintype.card Fq) (0 : ℕ → Kb) y = 0 := by
  simp [evalAdd]

theorem hgt_zero' (U : Ultrafilter ℕ) (M : ℕ → ℝ) : hgt (Fq := Fq) U M (0 : Kst (Kb := Kb) U) = 0 :=
  Sec9Proofs.frakH_zero (Fq := Fq) U M

theorem hgt_evalAdd_of_zero (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {f : ℕ → Kb}
    (hf : ∃ N, ∀ i, N < i → f i = 0) {x : Kst (Kb := Kb) U} (hx : hgt (Fq := Fq) U M x = 0) :
    hgt (Fq := Fq) U M (evalAdd (Fintype.card Fq) f x) = 0 := by
  by_cases hne : f = 0
  · rw [hne, evalAdd_zero_seq_U, hgt_zero']
  obtain ⟨D, hD0, hD⟩ := exists_top_coeff hf hne
  rw [hgt_evalAdd_eq U M hU hD hD0, hx, mul_zero]

theorem hgt_eq_zero_of_evalAdd (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {f : ℕ → Kb}
    (hf : ∃ N, ∀ i, N < i → f i = 0) (hne : f ≠ 0) {x : Kst (Kb := Kb) U}
    (h : hgt (Fq := Fq) U M (evalAdd (Fintype.card Fq) f x) = 0) : hgt (Fq := Fq) U M x = 0 := by
  obtain ⟨D, hD0, hD⟩ := exists_top_coeff hf hne
  rw [hgt_evalAdd_eq U M hU hD hD0] at h
  refine (mul_eq_zero.1 h).resolve_left ?_
  exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)

theorem hgt_evalAdd_lt_top (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {f : ℕ → Kb}
    (hf : ∃ N, ∀ i, N < i → f i = 0) {x : Kst (Kb := Kb) U} (hx : hgt (Fq := Fq) U M x < ⊤) :
    hgt (Fq := Fq) U M (evalAdd (Fintype.card Fq) f x) < ⊤ := by
  by_cases hne : f = 0
  · rw [hne, evalAdd_zero_seq_U, hgt_zero']; exact ENNReal.zero_lt_top
  obtain ⟨D, hD0, hD⟩ := exists_top_coeff hf hne
  rw [hgt_evalAdd_eq U M hU hD hD0]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top _)) hx

theorem hgt_sum_eq_zero (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*}
    (s : Finset ι) (g : ι → Kst (Kb := Kb) U) (hg : ∀ i ∈ s, hgt (Fq := Fq) U M (g i) = 0) :
    hgt (Fq := Fq) U M (∑ i ∈ s, g i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, hgt_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_antisymm ?_ zero_le
    have h := Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 (g a) (∑ i ∈ s, g i)
    unfold hgt at hg ih ⊢
    rw [hg a (Finset.mem_insert_self a s), ih fun i hi => hg i (Finset.mem_insert_of_mem hi),
      add_zero] at h
    exact h

theorem hgt_sum_lt_top (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*}
    (s : Finset ι) (g : ι → Kst (Kb := Kb) U) (hg : ∀ i ∈ s, hgt (Fq := Fq) U M (g i) < ⊤) :
    hgt (Fq := Fq) U M (∑ i ∈ s, g i) < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, hgt_zero']; exact ENNReal.zero_lt_top
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 (g a) (∑ i ∈ s, g i)
    unfold hgt at hg ih ⊢
    exact lt_of_le_of_lt h (ENNReal.add_lt_top.2 ⟨hg a (Finset.mem_insert_self a s),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)⟩)

theorem evalAdd_sum_U (U : Ultrafilter ℕ) {c : ℕ → Kb} (hc : ∃ N, ∀ i, N < i → c i = 0) {ι : Type*}
    (s : Finset ι) (f : ι → Kst (Kb := Kb) U) :
    evalAdd (Fintype.card Fq) c (∑ j ∈ s, f j) = ∑ j ∈ s, evalAdd (Fintype.card Fq) c (f j) := by
  classical
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  obtain ⟨N, hN⟩ := hc
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h := ZilberPink.Infra.evalAdd_add_of_supp (Fq := Fq) (Kst (Kb := Kb) U) hN 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ZilberPink.Infra.evalAdd_add_of_supp (Kst (Kb := Kb) U) hN, ih]

/-- **Clearing an endomorphism to `A`**: for a nonzero endomorphism `e` of `ψ_λ` (maximal orders)
there is an endomorphism `c` with `c ∘ e = ψ_b`, `b ≠ 0`. -/
theorem exists_endo_denom (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    {e : ℕ → Kb} (he : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) e) (hne : e ≠ 0) :
    ∃ (c : ℕ → Kb) (b : Polynomial Fq), IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) c ∧ b ≠ 0 ∧
      addCompG (Fintype.card Fq) c e = phiAG (G.cd.ψ lam) b := by
  have hs := G.cd.ψ_s lam
  have hd : e 0 ≠ 0 := he.coeff_zero_ne_zero hne
  have hdE : e 0 ∈ G.E lam := ParamConstr.endDiffs_subset_endField _ ⟨e, he, rfl⟩
  obtain ⟨a, ha, hadm⟩ := ParamConstr.exists_A_denom G hmax (fun _ : Unit => lam)
    (fun _ => (e 0)⁻¹) (fun _ => inv_mem hdE)
  obtain ⟨c, hc, hc0⟩ := hadm ()
  refine ⟨c, a, hc, ha, PointClosureProof.endo_eq_of_diff (isMorphG_comp_any he hc)
    (SubmoduleLinear.isMorphG_phiAG _ hs a) ?_⟩
  rw [addCompG_zero_apply, hc0, inv_mul_cancel_right₀ hd]
  exact (Invariant.phiAG_zero (G.cd.ψ lam) a).symm

section RelMat

variable {C : Type*} [Field C] [Algebra Kb C]

theorem evalAdd_neg_arg {b : ℕ → Kb} (hb : ∃ B, ∀ i, B < i → b i = 0) (y : C) :
    evalAdd (Fintype.card Fq) b (-y) = -evalAdd (Fintype.card Fq) b y :=
  map_neg (PointClosureProof.evalAddHom (C := C) hb) y

theorem evalAdd_sum_arg {b : ℕ → Kb} (hb : ∃ B, ∀ i, B < i → b i = 0) {ι : Type*} (s : Finset ι)
    (f : ι → C) :
    evalAdd (Fintype.card Fq) b (∑ j ∈ s, f j) = ∑ j ∈ s, evalAdd (Fintype.card Fq) b (f j) :=
  map_sum (PointClosureProof.evalAddHom (C := C) hb) f s

theorem evalAdd_add_arg {b : ℕ → Kb} (hb : ∃ B, ∀ i, B < i → b i = 0) (y z : C) :
    evalAdd (Fintype.card Fq) b (y + z) =
      evalAdd (Fintype.card Fq) b y + evalAdd (Fintype.card Fq) b z :=
  map_add (PointClosureProof.evalAddHom (C := C) hb) y z

theorem evalAdd_zero_arg (b : ℕ → Kb) : evalAdd (Fintype.card Fq) b (0 : C) = 0 :=
  QuotientProof.evalAdd_zero_right b

theorem evalAdd_zero_coeff' (y : C) : evalAdd (Fintype.card Fq) (0 : ℕ → Kb) y = 0 := by
  simp [evalAdd]

theorem evalAdd_neg_coeff {b : ℕ → Kb} (hb : ∃ B, ∀ i, B < i → b i = 0) (y : C) :
    evalAdd (Fintype.card Fq) (-b) y = -evalAdd (Fintype.card Fq) b y := by
  obtain ⟨B, hB⟩ := hb
  have hB' : ∀ i, B < i → (-b) i = 0 := fun i hi => by simp [hB i hi]
  rw [Periodic.evalAdd_eq_range' _ hB, Periodic.evalAdd_eq_range' _ hB', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, map_neg, neg_mul]

end RelMat

theorem addCompG_zero_right' (f : ℕ → Kb) : addCompG (Fintype.card Fq) f (0 : ℕ → Kb) = 0 := by
  funext n
  simp [addCompG, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

theorem isBlockMatrix_of {Bm : Fin G.n → Fin G.n → ℕ → Kb}
    (h1 : ∀ i j, G.cd.cls j = G.cd.cls i →
      IsMorphG (G.cd.ψ (G.cd.cls i)) (G.cd.ψ (G.cd.cls i)) (Bm i j))
    (h2 : ∀ i j, G.cd.cls i ≠ G.cd.cls j → Bm i j = 0) : IsBlockMatrix G Bm := by
  refine ⟨fun i j => ?_, h2⟩
  by_cases h : G.cd.cls j = G.cd.cls i
  · rw [h]; exact h1 i j h
  · rw [h2 i j (Ne.symm h)]
    exact ParamConstr.isMorphG_zero_any _ _ (G.cd.ψ_s _) (G.cd.ψ_s _)

/-! ### `prop:algind` on the sub-product of the `y`-coordinates (`opus-zpl-s9l`) -/

theorem evalAdd_mem_psiSpan_of_endo {ψ : DrinfeldData Fq Kb} (hs : ψ.s = 1) {f : ℕ → Kb}
    (hf : IsMorphG ψ ψ f) {S₀ T₀ : Set Kb}
    (hST : ∀ y ∈ S₀, evalAdd (Fintype.card Fq) f y ∈ psiSpan ψ T₀) :
    ∀ y ∈ psiSpan ψ S₀, evalAdd (Fintype.card Fq) f y ∈ psiSpan ψ T₀ := by
  intro y hy
  have hT := ZL16.isPsiModule_psiSpan ψ T₀
  refine hy {y | evalAdd (Fintype.card Fq) f y ∈ psiSpan ψ T₀} ⟨⟨?_, ?_, ?_⟩, hST⟩
  · rw [Set.mem_setOf_eq, evalAdd_zero_arg]; exact hT.1
  · intro a ha b hb
    rw [Set.mem_setOf_eq, evalAdd_add_arg hf.2.2.1]; exact hT.2.1 _ ha _ hb
  · intro a c hc
    rw [Set.mem_setOf_eq]
    unfold psiAct
    rw [PointClosureProof.evalAdd_comm_phiAG hs hf a c]
    exact hT.2.2 a _ hc

theorem sum_mem_psiModule {ψ : DrinfeldData Fq Kb} {Λ : Set Kb} (hΛ : IsPsiModule ψ Λ) {ι : Type*}
    (s : Finset ι) (g : ι → Kb) (hg : ∀ i ∈ s, g i ∈ Λ) : ∑ i ∈ s, g i ∈ Λ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hΛ.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hΛ.2.1 _ (hg a (Finset.mem_insert_self a s)) _
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem evalAdd_mem_K (K : IntermediateField (RatFunc Fq) Kb) {f : ℕ → Kb}
    (hf : ∃ N, ∀ i, N < i → f i = 0) (hfK : ∀ i, f i ∈ K) {y : Kb} (hy : y ∈ K) :
    evalAdd (Fintype.card Fq) f y ∈ K := by
  obtain ⟨N, hN⟩ := hf
  rw [Periodic.evalAdd_eq_range' _ hN]
  exact sum_mem fun i _ => mul_mem (by simpa using hfK i) (pow_mem hy _)

end S9lHelpers

/-- **The matrix `𝐁`** (proof of `thm:MLfg`, second paragraph, up to "the classes `[y]` are
blockwise independent"). "For each block let `k_λ` be the `E_λ`-dimension of the relations among
the `[x_j]` with `λ(j) = λ`, and choose `B^{(λ)} ∈ M_{n_λ}(B_λ)`, invertible over `E_λ`, whose first
`k_λ` rows span them, with `D^{(λ)}B^{(λ)} = B^{(λ)}D^{(λ)} = b_λ ≠ 0`, using that `B_λ` is
commutative. ... Write `𝐁x = (s, y)` with `s` the first `k_λ` coordinates of each block. Then
`𝔥(s) = 0`, ... `k' = ∑ k_λ < n`, the classes `[y]` are blockwise independent." Here `Sx` is the set
of the `s`-coordinates, a relation among the `[y_j]` of block `λ` is a row `e` of endomorphisms of
`ψ_λ` with `𝔥(∑ e_j(y_j)) = 0`, and `k' < n` is `∃ j ∉ Sx` (from `𝔥(x_{j}) ≠ 0` for some `j`).
Proof (`opus-zpl-s9l`): instead of an `E_λ`-basis of the relations we take a maximal set `T` of
coordinates whose classes are blockwise independent (`y = x_T`). Every `j ∉ T` has a relation
`ψ_{b_j}(x_j) + ∑_{i ∈ T} r_{ji}(x_i)` of height `0` with `b_j ∈ A ∖ {0}` (`exists_endo_denom`, maximal
orders), and `𝐁` is the triangular matrix with these rows and the identity on `T`; `𝐃` is its
adjugate up to `b = ∏ b_j`. Heights: `𝔥(f(x)) = q^D 𝔥(x)` (`hgt_evalAdd_eq`). -/
theorem exists_relation_matrix (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (S : Finset (Fin G.n → Kb)) (hS : ∀ s ∈ S, ∀ i, s i ∈ K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : Fin G.n → Kst (Kb := Kb) U)
    (hU : UltraSetting U M)
    (hx : ∀ j, x j ∈ upowOf U (psiSpan (G.cd.ψ (G.cd.cls j))
        ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb)))))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) (hx0 : ∃ j, hgt (Fq := Fq) U M (x j) ≠ 0) :
    ∃ (Bm Dm : Fin G.n → Fin G.n → ℕ → Kb) (b : Polynomial Fq) (Sx : Finset (Fin G.n)),
      IsBlockMatrix G Bm ∧ IsBlockMatrix G Dm ∧ b ≠ 0 ∧
      (∀ z, bApply G Bm (bApply G Dm z) = G.Phi Kb b z) ∧
      (∀ z, bApply G Dm (bApply G Bm z) = G.Phi Kb b z) ∧
      (∃ j, j ∉ Sx) ∧
      (∀ i ∈ Sx, hgt (Fq := Fq) U M (bApplyU G U Bm x i) = 0) ∧
      ∀ (lam : Fin G.cd.ℓ) (e : {j : Fin G.n // j ∉ Sx ∧ G.cd.cls j = lam} → ℕ → Kb),
        (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
        hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (bApplyU G U Bm x j.1)) = 0 →
        ∀ j, e j = 0 := by
  classical
  -- independent sets of coordinates
  let Ind : Finset (Fin G.n) → Prop := fun T => ∀ (lam : Fin G.cd.ℓ) (e : Fin G.n → ℕ → Kb),
      (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
      (∀ j, ¬ (j ∈ T ∧ G.cd.cls j = lam) → e j = 0) →
      hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (x j)) = 0 → ∀ j, e j = 0
  have hInd0 : Ind ∅ := fun lam e _ hsupp _ j => hsupp j (by simp)
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image (Finset.univ.filter Ind) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hInd0⟩⟩
  have hT : Ind T := (Finset.mem_filter.1 hTmem).2
  -- a relation for every coordinate outside `T`
  have hrel : ∀ j, ∃ (r : Fin G.n → ℕ → Kb) (b : Polynomial Fq), j ∉ T →
      (∀ i, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls j)) (r i)) ∧
      (∀ i, i ≠ j → ¬ (i ∈ T ∧ G.cd.cls i = G.cd.cls j) → r i = 0) ∧
      b ≠ 0 ∧ r j = phiAG (G.cd.ψ (G.cd.cls j)) b ∧
      hgt (Fq := Fq) U M (∑ i, evalAdd (Fintype.card Fq) (r i) (x i)) = 0 := by
    intro j
    by_cases hj : j ∈ T
    · exact ⟨0, 0, fun h => absurd hj h⟩
    have hnot : ¬ Ind (insert j T) := by
      intro h
      have := hTmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
    simp only [Ind, not_forall] at hnot
    obtain ⟨lam, e, he, hsupp, hsum, i₀, hi₀⟩ := hnot
    have hsupp' : ∀ i, i ≠ j → ¬ (i ∈ T ∧ G.cd.cls i = lam) → e i = 0 := fun i hij hi =>
      hsupp i fun ⟨h1, h2⟩ => hi ⟨(Finset.mem_insert.1 h1).resolve_left hij, h2⟩
    have hej : e j ≠ 0 := by
      intro hej0
      apply hi₀
      refine hT lam e he (fun i hi => ?_) hsum i₀
      by_cases hij : i = j
      · rw [hij]; exact hej0
      · exact hsupp' i hij hi
    have hcls : G.cd.cls j = lam := by
      by_contra h
      exact hej (hsupp j fun ⟨_, h2⟩ => h h2)
    subst hcls
    obtain ⟨c, b, hc, hb, hcb⟩ := exists_endo_denom G hmax _ (he j) hej
    refine ⟨fun i => if e i = 0 then 0 else addCompG (Fintype.card Fq) c (e i), b,
      fun _ => ⟨fun i => ?_, fun i hij hi => ?_, hb, ?_, ?_⟩⟩
    · dsimp only
      split_ifs
      · exact QuotientProof.isMorphG_zero' _ (G.cd.ψ_s _)
      · exact isMorphG_comp_any (he i) hc
    · simp [hsupp' i hij hi]
    · dsimp only; rw [if_neg hej]; exact hcb
    · have hsum' : (∑ i, evalAdd (Fintype.card Fq)
          (if e i = 0 then 0 else addCompG (Fintype.card Fq) c (e i)) (x i)) =
          evalAdd (Fintype.card Fq) c (∑ i, evalAdd (Fintype.card Fq) (e i) (x i)) := by
        rw [evalAdd_sum_arg hc.2.2.1]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [h, evalAdd_zero_coeff', evalAdd_zero_arg]
        · exact PointClosureProof.evalAdd_addCompG' hc.2.2.1 (he i).2.2.1 _
      rw [hsum']
      exact hgt_evalAdd_of_zero U M hU hc.2.2.1 hsum
  choose r bb hr using hrel
  have hs : ∀ i, (G.cd.ψ (G.cd.cls i)).s = 1 := fun i => G.cd.ψ_s _
  have hphs : ∀ i (c : Polynomial Fq), ∃ N, ∀ k, N < k → phiAG (G.cd.ψ (G.cd.cls i)) c k = 0 :=
    fun i c => (SubmoduleLinear.isMorphG_phiAG _ (hs i) c).2.2.1
  let bb' : Fin G.n → Polynomial Fq := fun j => if j ∈ T then 1 else bb j
  have hbb' : ∀ k, bb' k ≠ 0 := by
    intro k
    by_cases hk : k ∈ T
    · simp only [bb', if_pos hk]; exact one_ne_zero
    · simp only [bb', if_neg hk]; exact (hr k hk).2.2.1
  let a : Polynomial Fq := ∏ k, bb' k
  let α : Fin G.n → Polynomial Fq := fun i => ∏ k ∈ Finset.univ.erase i, bb' k
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hbb' k
  have hba : ∀ i, i ∉ T → bb i * α i = a := by
    intro i hi
    have h := Finset.mul_prod_erase Finset.univ bb' (Finset.mem_univ i)
    simp only [bb', if_neg hi] at h
    exact h
  let Bm : Fin G.n → Fin G.n → ℕ → Kb := fun i j =>
    if i ∈ T then (if j = i then addIdG else 0) else r i j
  let Dm : Fin G.n → Fin G.n → ℕ → Kb := fun i j =>
    if i ∈ T then (if j = i then phiAG (G.cd.ψ (G.cd.cls i)) a else 0)
    else if j = i then phiAG (G.cd.ψ (G.cd.cls i)) (α i)
    else -(addCompG (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i)) (r i j))
  have hrs : ∀ i, i ∉ T → ∀ j, ∃ N, ∀ k, N < k → r i j k = 0 := fun i hi j =>
    ((hr i hi).1 j).2.2.1
  -- rows of `𝐁` through `T` are coordinate projections
  have hBT : ∀ (y : Fin G.n → Kb) i, i ∈ T → bApply G Bm y i = y i := by
    intro y i hi
    show ∑ j, evalAdd (Fintype.card Fq) (Bm i j) (y j) = _
    rw [Finset.sum_eq_single i (fun j _ hji => by
      simp only [Bm, if_pos hi, if_neg hji]; exact evalAdd_zero_coeff' _) (by simp)]
    simp only [Bm, if_pos hi, if_true]
    exact ZL6.evalAdd_addIdG _
  have hBTU : ∀ i, i ∈ T → bApplyU G U Bm x i = x i := by
    intro i hi
    show ∑ j, evalAdd (Fintype.card Fq) (Bm i j) (x j) = _
    rw [Finset.sum_eq_single i (fun j _ hji => by
      simp only [Bm, if_pos hi, if_neg hji]; exact evalAdd_zero_coeff' _) (by simp)]
    simp only [Bm, if_pos hi, if_true]
    exact ZL6.evalAdd_addIdG _
  have hDT : ∀ (y : Fin G.n → Kb) i, i ∈ T →
      bApply G Dm y i = evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) a) (y i) := by
    intro y i hi
    show ∑ j, evalAdd (Fintype.card Fq) (Dm i j) (y j) = _
    rw [Finset.sum_eq_single i (fun j _ hji => by
      simp only [Dm, if_pos hi, if_neg hji]; exact evalAdd_zero_coeff' _) (by simp)]
    simp only [Dm, if_pos hi, if_true]
  refine ⟨Bm, Dm, a, Finset.univ.filter (fun j => j ∉ T), ?_, ?_, ha, ?_, ?_, ?_, ?_, ?_⟩
  · refine isBlockMatrix_of G (fun i j _ => ?_) (fun i j hij => ?_)
    · show IsMorphG _ _ (if i ∈ T then (if j = i then addIdG else 0) else r i j)
      split_ifs with hi hji
      · exact (isMorphG_id _ (hs i)).1
      · exact QuotientProof.isMorphG_zero' _ (hs i)
      · exact (hr i hi).1 j
    · show (if i ∈ T then (if j = i then addIdG else 0) else r i j) = 0
      split_ifs with hi hji
      · exact absurd (hji ▸ rfl) hij
      · rfl
      · exact (hr i hi).2.1 j (fun h => hij (h ▸ rfl)) (fun h => hij h.2.symm)
  · refine isBlockMatrix_of G (fun i j _ => ?_) (fun i j hij => ?_)
    · show IsMorphG _ _ (if i ∈ T then (if j = i then phiAG (G.cd.ψ (G.cd.cls i)) a else 0)
        else if j = i then phiAG (G.cd.ψ (G.cd.cls i)) (α i)
        else -(addCompG (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i)) (r i j)))
      split_ifs with hi hji hji
      · exact SubmoduleLinear.isMorphG_phiAG _ (hs i) a
      · exact QuotientProof.isMorphG_zero' _ (hs i)
      · exact SubmoduleLinear.isMorphG_phiAG _ (hs i) (α i)
      · have h := isMorphG_sub (QuotientProof.isMorphG_zero' _ (hs i))
          (isMorphG_comp_any ((hr i hi).1 j) (SubmoduleLinear.isMorphG_phiAG _ (hs i) (α i)))
        rwa [zero_sub] at h
    · show (if i ∈ T then (if j = i then phiAG (G.cd.ψ (G.cd.cls i)) a else 0)
        else if j = i then phiAG (G.cd.ψ (G.cd.cls i)) (α i)
        else -(addCompG (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i)) (r i j))) = 0
      split_ifs with hi hji hji
      · exact absurd (hji ▸ rfl) hij
      · rfl
      · exact absurd (hji ▸ rfl) hij
      · rw [(hr i hi).2.1 j (fun h => hij (h ▸ rfl)) (fun h => hij h.2.symm), addCompG_zero_right',
          neg_zero]
  · intro z
    funext i
    show ∑ j, evalAdd (Fintype.card Fq) (Bm i j) (bApply G Dm z j) =
      evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (z i)
    rw [hG.2 i]
    by_cases hi : i ∈ T
    · show bApply G Bm (bApply G Dm z) i = _
      rw [hBT _ i hi, hDT z i hi]
    obtain ⟨hrm, hrsupp, -, hrb, -⟩ := hr i hi
    simp only [Bm, if_neg hi]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hterm : ∀ j ∈ Finset.univ.erase i, evalAdd (Fintype.card Fq) (r i j) (bApply G Dm z j) =
        evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) a)
          (evalAdd (Fintype.card Fq) (r i j) (z j)) := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      by_cases hjT : j ∈ T ∧ G.cd.cls j = G.cd.cls i
      · rw [hDT z j hjT.1, hjT.2]
        exact PointClosureProof.evalAdd_comm_phiAG (hs i) (hrm j) a (z j)
      · rw [hrsupp j hji hjT, evalAdd_zero_coeff', evalAdd_zero_coeff', evalAdd_zero_arg]
    have hDi : bApply G Dm z i = evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i)) (z i) +
        ∑ j ∈ Finset.univ.erase i, -(evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i))
          (evalAdd (Fintype.card Fq) (r i j) (z j))) := by
      show ∑ k, evalAdd (Fintype.card Fq) (Dm i k) (z k) = _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [Dm, if_neg hi, if_true]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Finset.ne_of_mem_erase hj), evalAdd_neg_coeff
        (isMorphG_comp_any (hrm j) (SubmoduleLinear.isMorphG_phiAG _ (hs i) (α i))).2.2.1,
        PointClosureProof.evalAdd_addCompG' (hphs i _) (hrs i hi j)]
    rw [Finset.sum_congr rfl hterm, ← evalAdd_sum_arg (hphs i a), hDi, hrb,
      evalAdd_add_arg (hphs i _), evalAdd_sum_arg (hphs i _)]
    simp only [evalAdd_neg_arg (hphs i _), ← ZilberPink.Infra.evalAdd_phiAG_mul, hba i hi]
    rw [evalAdd_sum_arg (hphs i a), Finset.sum_neg_distrib]
    abel
  · intro z
    funext i
    show ∑ j, evalAdd (Fintype.card Fq) (Dm i j) (bApply G Bm z j) =
      evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (z i)
    rw [hG.2 i]
    by_cases hi : i ∈ T
    · show bApply G Dm (bApply G Bm z) i = _
      rw [hDT _ i hi, hBT z i hi]
    obtain ⟨hrm, hrsupp, -, hrb, -⟩ := hr i hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Dm, if_neg hi, if_true]
    have hterm : ∀ j ∈ Finset.univ.erase i, evalAdd (Fintype.card Fq)
        (if j = i then phiAG (G.cd.ψ (G.cd.cls i)) (α i)
          else -(addCompG (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i)) (r i j)))
        (bApply G Bm z j) = -(evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (α i))
          (evalAdd (Fintype.card Fq) (r i j) (z j))) := by
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      rw [if_neg hji, evalAdd_neg_coeff
        (isMorphG_comp_any (hrm j) (SubmoduleLinear.isMorphG_phiAG _ (hs i) (α i))).2.2.1,
        PointClosureProof.evalAdd_addCompG' (hphs i _) (hrs i hi j)]
      by_cases hjT : j ∈ T ∧ G.cd.cls j = G.cd.cls i
      · rw [hBT z j hjT.1]
      · rw [hrsupp j hji hjT, evalAdd_zero_coeff', evalAdd_zero_coeff']
    have hBi : bApply G Bm z i = evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (bb i)) (z i) +
        ∑ j ∈ Finset.univ.erase i, evalAdd (Fintype.card Fq) (r i j) (z j) := by
      show ∑ k, evalAdd (Fintype.card Fq) (Bm i k) (z k) = _
      simp only [Bm, if_neg hi]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hrb]
    rw [Finset.sum_congr rfl hterm, hBi, evalAdd_add_arg (hphs i _), evalAdd_sum_arg (hphs i _),
      ← ZilberPink.Infra.evalAdd_phiAG_mul, mul_comm (α i), hba i hi, Finset.sum_neg_distrib]
    abel
  · obtain ⟨j₀, hj₀⟩ := hx0
    by_contra hall
    push_neg at hall
    have hnT : ∀ j, j ∉ T := fun j => (Finset.mem_filter.1 (hall j)).2
    obtain ⟨-, hrsupp, hb0, hrb, hsum⟩ := hr j₀ (hnT j₀)
    rw [Finset.sum_eq_single j₀ (fun i _ hij => by
      rw [hrsupp i hij (fun h => hnT i h.1), evalAdd_zero_coeff']) (by simp), hrb] at hsum
    have hne : phiAG (G.cd.ψ (G.cd.cls j₀)) (bb j₀) ≠ 0 := by
      intro h
      have h0 : phiAG (G.cd.ψ (G.cd.cls j₀)) (bb j₀) 0 = polyToK (Fq := Fq) (Kb := Kb) (bb j₀) :=
        Invariant.phiAG_zero _ _
      rw [h, Pi.zero_apply] at h0
      have hinj : Function.Injective (polyToK (Fq := Fq) (Kb := Kb)) :=
        (algebraMap (RatFunc Fq) Kb).injective.comp
          (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))
      exact hb0 (hinj (h0.symm.trans (map_zero _).symm))
    exact hj₀ (hgt_eq_zero_of_evalAdd U M hU (hphs j₀ _) hne hsum)
  · intro i hi
    have hiT : i ∉ T := (Finset.mem_filter.1 hi).2
    show hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (Bm i j) (x j)) = 0
    simp only [Bm, if_neg hiT]
    exact (hr i hiT).2.2.2.2
  · intro lam e he hsum j
    have hmemS : ∀ k, k ∉ Finset.univ.filter (fun j => j ∉ T) ↔ k ∈ T := by simp
    let e' : Fin G.n → ℕ → Kb := fun k =>
      if h : k ∉ Finset.univ.filter (fun j => j ∉ T) ∧ G.cd.cls k = lam then e ⟨k, h⟩ else 0
    have he' : ∀ k, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e' k) := by
      intro k
      simp only [e']
      split_ifs with h
      · exact he _
      · exact QuotientProof.isMorphG_zero' _ (G.cd.ψ_s lam)
    have hsupp : ∀ k, ¬ (k ∈ T ∧ G.cd.cls k = lam) → e' k = 0 := by
      intro k hk
      simp only [e']
      rw [dif_neg]
      rwa [hmemS]
    have hsum' : (∑ k, evalAdd (Fintype.card Fq) (e' k) (x k)) =
        ∑ j, evalAdd (Fintype.card Fq) (e j) (bApplyU G U Bm x j.1) := by
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun k => k ∉ Finset.univ.filter (fun j => j ∉ T) ∧ G.cd.cls k = lam)]
      have h0 : ∑ k : {k // ¬ (k ∉ Finset.univ.filter (fun j => j ∉ T) ∧ G.cd.cls k = lam)},
          evalAdd (Fintype.card Fq) (e' k.1) (x k.1) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp only [e']; rw [dif_neg k.2, evalAdd_zero_coeff']
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [e']
      rw [dif_pos k.2, hBTU k.1 ((hmemS k.1).1 k.2.1)]
    have h := hT lam e' he' hsupp (by rw [hsum']; exact hsum) j.1
    simp only [e'] at h
    rwa [dif_pos j.2] at h

/-- The entries of a block matrix lie in a good field (a copy of `bm_mem`, which is stated
further down). -/
theorem bm_mem' (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm) (i j : Fin G.n) (k : ℕ) :
    Bm i j k ∈ K := by
  by_cases h : G.cd.cls i = G.cd.cls j
  · have hm := hB.1 i j
    rw [← h] at hm
    exact hK.2.2 _ _ hm k
  · rw [hB.2 i j h]; exact zero_mem K

/-- **`prop:algind` for `y`** (proof of `thm:MLfg`, second paragraph, last two sentences). "The
entries of `y` lie in `Λ'^*` for a finitely generated `Λ' ⊆ K`. By Proposition `prop:algind`, `y`
is algebraically independent over `K^* ∩ F_0`." `prop:algind` (`halgind`) is applied to the
sub-product of the coordinates `j ∉ Sx` of `G` (same classes `ψ_λ`, so normalized, with maximal
orders, and `K` is good for it), with `Λ'_j` the `ψ_{λ(j)}`-span of the `𝐁`-images of the
coordinates of `S`. The sub-product is `ParamConstr.subProd` (classes re-indexed); the
independence hypothesis is transported along the bijection of the index sets (`opus-zpl-s9l`). -/
theorem algind_coords (hZ : H_Zywina Fq Kb) (halgind : AlgindHyp Fq Kb)
    (p w : ℕ) [Fact p.Prime] [CharP Kb p] (hq : Fintype.card Fq = p ^ w)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (S : Finset (Fin G.n → Kb)) (hS : ∀ s ∈ S, ∀ i, s i ∈ K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : Fin G.n → Kst (Kb := Kb) U)
    (hU : UltraSetting U M)
    (hx : ∀ j, x j ∈ upowOf U (psiSpan (G.cd.ψ (G.cd.cls j))
        ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb)))))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Bm : Fin G.n → Fin G.n → ℕ → Kb) (hB : IsBlockMatrix G Bm) (Sx : Finset (Fin G.n))
    (hind : ∀ (lam : Fin G.cd.ℓ) (e : {j : Fin G.n // j ∉ Sx ∧ G.cd.cls j = lam} → ℕ → Kb),
        (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
        hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (bApplyU G U Bm x j.1)) = 0 →
        ∀ j, e j = 0) :
    ∀ P : MvPolynomial {j : Fin G.n // j ∉ Sx} (Kst (Kb := Kb) U),
      (∀ m, P.coeff m ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (P.coeff m) = 0) →
      MvPolynomial.eval (fun j => bApplyU G U Bm x j.1) P = 0 → P = 0 := by
  classical
  intro P hPc hP0
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  have hBs : ∀ i j, ∃ N, ∀ k, N < k → Bm i j k = 0 := fun i j => ⟨N, hN i j⟩
  let σ : Fin (Fintype.card {j : Fin G.n // j ∉ Sx}) ≃ {j : Fin G.n // j ∉ Sx} :=
    (Fintype.equivFin _).symm
  let e : Fin (Fintype.card {j : Fin G.n // j ∉ Sx}) → Fin G.n := fun t => (σ t).1
  let G' := ParamConstr.subProd G e
  have he_symm : ∀ j : {j : Fin G.n // j ∉ Sx}, e (σ.symm j) = j.1 := fun j => by
    simp only [e, Equiv.apply_symm_apply]
  let x' : Fin (Fintype.card {j : Fin G.n // j ∉ Sx}) → Kst (Kb := Kb) U :=
    fun t => bApplyU G U Bm x (e t)
  -- the good field
  have hK' : IsGoodField G' K := ⟨hK.1, fun μ j => hK.2.1 _ j, fun μ b hb j => hK.2.2 _ b hb j⟩
  -- the modules `Λ'_t`
  let Tf : Fin G'.n → Finset Kb := fun t => (S ×ˢ (Finset.univ : Finset (Fin G.n))).image
    (fun q : (Fin G.n → Kb) × Fin G.n => evalAdd (Fintype.card Fq) (Bm (e t) q.2) (q.1 q.2))
  let Λ : Fin G'.n → Set Kb := fun t => psiSpan (G.cd.ψ (G.cd.cls (e t))) (Tf t : Set Kb)
  have hΛK : ∀ t, Λ t ⊆ K := by
    intro t y hy
    refine hy (K : Set Kb) ⟨⟨zero_mem K, fun a ha b hb => add_mem ha hb,
      fun a c hc => ZL16.psiAct_mem G K hK _ a hc⟩, ?_⟩
    intro z hz
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hz
    exact evalAdd_mem_K K (hBs _ _) (bm_mem' G K hK hB _ _) (hS _ (Finset.mem_product.1 hq').1 _)
  have hΛ : ∀ t, IsFGPsiModuleIn (G'.cd.ψ (G'.cd.cls t)) K (Λ t) := by
    intro t
    show IsFGPsiModuleIn ((ParamConstr.subProd G e).cd.ψ ((ParamConstr.subProd G e).cd.cls t)) K (Λ t)
    rw [show (ParamConstr.subProd G e).cd.ψ ((ParamConstr.subProd G e).cd.cls t) =
      G.cd.ψ (G.cd.cls (e t)) from ParamConstr.subProd_ψ_cls G e t]
    exact ⟨hΛK t, ZL16.isPsiModule_psiSpan _ _, Tf t, rfl⟩
  -- `x'_t ∈ Λ_t^*`
  have hx' : ∀ t, x' t ∈ upowOf U (Λ t) := by
    choose a ha hev using hx
    have hev' : ∀ᶠ n in (U : Filter ℕ), ∀ i, a i n ∈ psiSpan (G.cd.ψ (G.cd.cls i))
        ((fun s : Fin G.n → Kb => s i) '' (S : Set (Fin G.n → Kb))) :=
      Filter.eventually_all.2 hev
    intro t
    refine ⟨fun n => ∑ i, evalAdd (Fintype.card Fq) (Bm (e t) i) (a i n), ?_, ?_⟩
    · show ∑ i, evalAdd (Fintype.card Fq) (Bm (e t) i) (x i) = _
      have : (fun n => ∑ i, evalAdd (Fintype.card Fq) (Bm (e t) i) (a i n)) =
          ∑ i, fun n => evalAdd (Fintype.card Fq) (Bm (e t) i) (a i n) := by
        funext n; rw [Finset.sum_apply]
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha i, evalAdd_mk U (hN _ _)]
    · filter_upwards [hev'] with n hn
      refine sum_mem_psiModule (ZL16.isPsiModule_psiSpan _ _) _ _ fun i _ => ?_
      by_cases hcl : G.cd.cls i = G.cd.cls (e t)
      · have hm := hB.1 (e t) i
        rw [hcl] at hm
        refine evalAdd_mem_psiSpan_of_endo (G.cd.ψ_s _) hm ?_ (a i n) (hcl ▸ hn i)
        rintro _ ⟨s, hs, rfl⟩
        exact fun M hM => hM.2 (Finset.mem_image.2 ⟨(s, i), Finset.mem_product.2 ⟨hs,
          Finset.mem_univ _⟩, rfl⟩)
      · rw [hB.2 _ _ (Ne.symm hcl), evalAdd_zero_coeff']
        exact (ZL16.isPsiModule_psiSpan _ _).1
  have hxh' : ∀ t, hgt (Fq := Fq) U M (x' t) < ⊤ := fun t =>
    hgt_sum_lt_top U M hU _ _ fun i _ => hgt_evalAdd_lt_top U M hU (hBs _ _) (hxh i)
  -- the independence hypothesis for `G'`
  have hind' : ∀ (lam' : Fin G'.cd.ℓ) (e' : G'.Idx lam' → ℕ → Kb),
      (∀ j, IsMorphG (G'.cd.ψ lam') (G'.cd.ψ lam') (e' j)) →
      hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e' j) (x' j.1)) = 0 → ∀ j, e' j = 0 := by
    intro lam' e' he' hsum
    let lam : Fin G.cd.ℓ := ((ParamConstr.clsEquiv G e).symm lam').1
    have hcls : ∀ t : G'.Idx lam', G.cd.cls (e t.1) = lam := by
      intro t
      have h := congrArg (fun μ => ((ParamConstr.clsEquiv G e).symm μ).1) t.2
      simpa [G', ParamConstr.subProd, ParamConstr.subCD] using h
    have hclsG' : ∀ t, G'.cd.cls t =
        ParamConstr.clsEquiv G e ⟨G.cd.cls (e t), ParamConstr.cls_mem_clsSet G e t⟩ := fun t => rfl
    let ε : G'.Idx lam' ≃ {j : Fin G.n // j ∉ Sx ∧ G.cd.cls j = lam} :=
      { toFun := fun t => ⟨e t.1, (σ t.1).2, hcls t⟩
        invFun := fun j => ⟨σ.symm ⟨j.1, j.2.1⟩, by
          refine (hclsG' (σ.symm ⟨j.1, j.2.1⟩)).trans
            (((ParamConstr.clsEquiv G e).apply_eq_iff_eq_symm_apply).2 (Subtype.ext ?_))
          simp only [he_symm]
          exact j.2.2⟩
        left_inv := fun t => by
          apply Subtype.ext
          show σ.symm ⟨(σ t.1).1, _⟩ = t.1
          simp only [Subtype.coe_eta]
          exact σ.symm_apply_apply t.1
        right_inv := fun j => by
          apply Subtype.ext
          exact he_symm ⟨j.1, j.2.1⟩ }
    have h := hind lam (fun j => e' (ε.symm j)) (fun j => he' _) (by
      rw [← hsum]
      congr 1
      exact (Fintype.sum_equiv ε _ _ fun t => by rw [Equiv.symm_apply_apply]; rfl).symm)
    intro t
    have := h (ε t)
    simpa using this
  -- apply `prop:algind`
  have hPc' : ∀ m, (MvPolynomial.rename σ.symm P).coeff m ∈ upowOf U (K : Set Kb) ∧
      hgt (Fq := Fq) U M ((MvPolynomial.rename σ.symm P).coeff m) = 0 := by
    intro m
    have hm : m = Finsupp.mapDomain σ.symm (Finsupp.mapDomain σ m) := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rw [hm, MvPolynomial.coeff_rename_mapDomain _ σ.symm.injective]
    exact hPc _
  have heval : MvPolynomial.eval x' (MvPolynomial.rename σ.symm P) = 0 := by
    have hx'' : x' ∘ σ.symm = fun j => bApplyU G U Bm x j.1 := by
      funext j
      simp only [Function.comp_apply, x', he_symm]
    rw [MvPolynomial.eval_rename, hx'']
    exact hP0
  have h0 : MvPolynomial.rename σ.symm P = 0 := halgind p w U M G' hZ hq hU (ParamConstr.subProd_isNormalized G e hG)
    (ParamConstr.subProd_hasMaxOrders G e hmax) K hK' Λ hΛ x' hx' hxh' hind' _ hPc' heval
  have := congrArg (MvPolynomial.rename σ) h0
  rwa [MvPolynomial.rename_rename, map_zero, Equiv.self_comp_symm, MvPolynomial.rename_id_apply]
    at this

/-! ### Helpers for `line_of_algind` (`opus-zpl-s9g`) -/

/-- The entries of a block matrix have coefficients in a good field. -/
theorem bm_mem (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm) (i j : Fin G.n) (k : ℕ) :
    Bm i j k ∈ K := by
  by_cases h : G.cd.cls i = G.cd.cls j
  · have hm := hB.1 i j
    rw [← h] at hm
    exact hK.2.2 _ _ hm k
  · rw [hB.2 i j h]; exact zero_mem K

/-- `bPoly` over `K`. -/
def bPolyK (K : IntermediateField (RatFunc Fq) Kb) {Bm : Fin G.n → Fin G.n → ℕ → Kb}
    (hmem : ∀ i j k, Bm i j k ∈ K) (N : ℕ) (i : Fin G.n) : MvPolynomial (Fin G.n) K :=
  ∑ j, ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.C (⟨Bm i j k, hmem i j k⟩ : K) * MvPolynomial.X j ^ (Fintype.card Fq ^ k)

set_option synthInstance.maxHeartbeats 400000 in
theorem map_bPolyK (K : IntermediateField (RatFunc Fq) Kb) {Bm : Fin G.n → Fin G.n → ℕ → Kb}
    (hmem : ∀ i j k, Bm i j k ∈ K) (N : ℕ) (i : Fin G.n) :
    MvPolynomial.map (algebraMap K Kb) (bPolyK G K hmem N i) = bPoly G Bm N i := by
  unfold bPolyK bPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
  rfl

theorem eval₂_diag_bPoly {Bm : Fin G.n → Fin G.n → ℕ → Kb} {N : ℕ}
    (hN : ∀ i j k, N < k → Bm i j k = 0) (U : Ultrafilter ℕ) (x : Fin G.n → Kst (Kb := Kb) U)
    (i : Fin G.n) : MvPolynomial.eval₂ (diagHom U) x (bPoly G Bm N i) = bApplyU G U Bm x i := by
  rw [← MvPolynomial.coe_eval₂Hom]
  simp only [bPoly, bApplyU, map_sum, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Periodic.evalAdd_eq_range' _ (hN i j)]
  rfl

/-- Evaluation of a polynomial over `K` in the entries of `𝐁`. -/
theorem eval₂_aeval_bPolyK {T : Type*} [CommRing T] (ρ : Kb →+* T) (w : Fin G.n → T)
    (K : IntermediateField (RatFunc Fq) Kb) {Bm : Fin G.n → Fin G.n → ℕ → Kb}
    (hmem : ∀ i j k, Bm i j k ∈ K) (N : ℕ) {ι : Type*} (g : ι → Fin G.n)
    (F : MvPolynomial ι K) :
    MvPolynomial.eval₂ ρ w (MvPolynomial.map (algebraMap K Kb)
      (MvPolynomial.aeval (fun o => bPolyK G K hmem N (g o)) F)) =
      MvPolynomial.eval₂ (ρ.comp (algebraMap K Kb))
        (fun o => MvPolynomial.eval₂ ρ w (bPoly G Bm N (g o))) F := by
  rw [MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom (ρ.comp (algebraMap K Kb)) w)
    (algebraMap K (MvPolynomial (Fin G.n) K)) (fun o => bPolyK G K hmem N (g o)) F
  rw [MvPolynomial.coe_eval₂Hom] at h
  rw [h]
  congr 1
  · ext c
    simp [MvPolynomial.algebraMap_eq]
  · funext o
    simp only [Function.comp, MvPolynomial.coe_eval₂Hom]
    rw [← map_bPolyK G K hmem N (g o), MvPolynomial.eval₂_map]

/-- Evaluation of a one-variable polynomial over `K` in one entry of `𝐁`. -/
theorem eval₂_paeval_bPolyK {T : Type*} [CommRing T] (ρ : Kb →+* T) (w : Fin G.n → T)
    (K : IntermediateField (RatFunc Fq) Kb) {Bm : Fin G.n → Fin G.n → ℕ → Kb}
    (hmem : ∀ i j k, Bm i j k ∈ K) (N : ℕ) (i : Fin G.n) (f : Polynomial K) :
    MvPolynomial.eval₂ ρ w (MvPolynomial.map (algebraMap K Kb)
      (Polynomial.aeval (bPolyK G K hmem N i) f)) =
      Polynomial.eval₂ (ρ.comp (algebraMap K Kb)) (MvPolynomial.eval₂ ρ w (bPoly G Bm N i)) f := by
  rw [MvPolynomial.eval₂_map, Polynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom,
    Polynomial.hom_eval₂]
  congr 1
  · ext c
    simp [MvPolynomial.algebraMap_eq]
  · rw [MvPolynomial.coe_eval₂Hom, ← map_bPolyK G K hmem N i, MvPolynomial.eval₂_map]

theorem eval_aeval_X_comp {ι : Type*} (K : IntermediateField (RatFunc Fq) Kb) (g : ι → Fin G.n)
    (w : Fin G.n → Kb) (F : MvPolynomial ι K) :
    MvPolynomial.eval w (MvPolynomial.aeval
      (fun o => (MvPolynomial.X (g o) : MvPolynomial (Fin G.n) Kb)) F) =
      MvPolynomial.eval₂ (algebraMap K Kb) (fun o => w (g o)) F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext c
    show MvPolynomial.eval w (algebraMap K (MvPolynomial (Fin G.n) Kb) c) = algebraMap K Kb c
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval_C]
  · funext o; simp

/-- `𝐁` is finite. -/
theorem bPoly_isIntegral {Bm : Fin G.n → Fin G.n → ℕ → Kb} {N : ℕ}
    (hN : ∀ i j k, N < k → Bm i j k = 0) (hs : Function.Surjective (bApply G Bm)) :
    (MvPolynomial.aeval (bPoly G Bm N) : MvPolynomial (Fin G.n) Kb →ₐ[Kb]
      MvPolynomial (Fin G.n) Kb).toRingHom.IsIntegral := by
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  refine Infra.isIntegral_aeval_of_additive (ringChar Fq) le_rfl _ ?_ ?_
  · intro i x y
    rw [eval_bPoly G hN, eval_bPoly G hN, eval_bPoly G hN, bApply_add G hN]
    rfl
  · rw [polyMap_bPoly G hN]; exact hs

theorem isIrred_image_bApply {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm)
    (hs : Function.Surjective (bApply G Bm)) {Cv : Set (Fin G.n → Kb)} (hC : IsIrred Cv) :
    IsIrred (bApply G Bm '' Cv) := by
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  rw [← polyMap_bPoly G hN]
  exact ⟨Infra.isZarClosed_image_of_isIntegral _ (bPoly_isIntegral G hN hs) hC.1,
    DimCoset.isPrime_image_polyMap _ hC.2⟩

theorem isZarClosed_coord_eq (i : Fin G.n) (r : Kb) :
    IsZarClosed {z : Fin G.n → Kb | z i = r} := by
  refine ⟨Ideal.span {MvPolynomial.X i - MvPolynomial.C r}, ?_⟩
  ext z
  have key : z ∈ MvPolynomial.zeroLocus Kb (Ideal.span {MvPolynomial.X i - MvPolynomial.C r}) ↔
      Ideal.span {(MvPolynomial.X i - MvPolynomial.C r : MvPolynomial (Fin G.n) Kb)} ≤
        RingHom.ker (MvPolynomial.eval z) :=
    ⟨fun hz p hp => RingHom.mem_ker.2 (hz p hp), fun hz p hp => RingHom.mem_ker.1 (hz hp)⟩
  rw [key, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  simp [sub_eq_zero]

theorem vanishingIdeal_univ' {m : ℕ} :
    MvPolynomial.vanishingIdeal Kb (Set.univ : Set (Fin m → Kb)) = ⊥ := by
  ext f
  simp only [MvPolynomial.mem_vanishingIdeal_iff, Set.mem_univ, true_implies, Ideal.mem_bot]
  constructor
  · intro h
    exact MvPolynomial.funext fun x => by simpa using h x
  · rintro rfl x
    simp

theorem varDim_univ' {m : ℕ} : varDim (Set.univ : Set (Fin m → Kb)) = (m : WithBot ℕ∞) := by
  unfold varDim
  rw [vanishingIdeal_univ', ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A coordinate line is an irreducible curve. -/
theorem coordLine_irred (j₀ : Fin G.n) (s₀ : Fin G.n → Kb) :
    IsIrred {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = s₀ i} ∧
      varDim {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = s₀ i} = 1 := by
  classical
  set P : Fin G.n → MvPolynomial (Fin 1) Kb := fun i => if i = j₀ then MvPolynomial.X 0 else 0
  have hH : {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = 0} = WeakZilberPink.polyMap P '' Set.univ := by
    ext z
    constructor
    · intro hz
      refine ⟨fun _ => z j₀, Set.mem_univ _, funext fun i => ?_⟩
      by_cases hi : i = j₀
      · subst hi; simp [WeakZilberPink.polyMap, P]
      · simp [WeakZilberPink.polyMap, P, hi, hz i hi]
    · rintro ⟨t, -, rfl⟩ i hi
      simp [WeakZilberPink.polyMap, P, hi]
  have hsurj : Function.Surjective (MvPolynomial.aeval P :
      MvPolynomial (Fin G.n) Kb →ₐ[Kb] MvPolynomial (Fin 1) Kb) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => exact ⟨MvPolynomial.C a, by simp⟩
    | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨p' + q', map_add _ _ _⟩
    | mul_X p k hp =>
      obtain ⟨p', rfl⟩ := hp
      refine ⟨p' * MvPolynomial.X j₀, ?_⟩
      rw [map_mul, MvPolynomial.aeval_X, Subsingleton.elim k 0]
      simp [P]
  have hHirr : IsIrred {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = 0} := by
    refine ⟨isZarClosed_coordLine G j₀, ?_⟩
    rw [hH]
    refine DimCoset.isPrime_image_polyMap _ ?_
    rw [vanishingIdeal_univ']
    exact Ideal.isPrime_bot
  have hHdim : varDim {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = 0} = 1 := by
    rw [hH, varDim_image_polyMap P hsurj, varDim_univ']
    rfl
  set s₁ := Function.update s₀ j₀ 0
  have hL : {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = s₀ i} =
      transl s₁ {z : Fin G.n → Kb | ∀ i, i ≠ j₀ → z i = 0} := by
    ext z
    constructor
    · intro hz
      refine ⟨z - s₁, fun i hi => ?_, by simp⟩
      simp [s₁, hi, hz i hi]
    · rintro ⟨h, hh, rfl⟩ i hi
      simp [s₁, hi, hh i hi]
  rw [hL]
  exact ⟨Periodic.isIrred_transl hHirr s₁, by rw [varDim_transl, hHdim]⟩

/-- The elements of `K^*`, a `K`-subalgebra of `𝒦`. -/
def upowSub (U : Ultrafilter ℕ) (K : IntermediateField (RatFunc Fq) Kb) :
    Subalgebra K (Kst (Kb := Kb) U) where
  carrier := upowOf U (K : Set Kb)
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a * b, (map_mul _ _ _).symm, by filter_upwards [ha, hb] with n h1 h2; exact mul_mem h1 h2⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a + b, (map_add _ _ _).symm, by filter_upwards [ha, hb] with n h1 h2; exact add_mem h1 h2⟩
  algebraMap_mem' := fun c => ⟨fun _ => (c : Kb), rfl, Filter.Eventually.of_forall fun _ => c.2⟩

/-- The elements of `K^* ∩ F_0`, a `K`-subalgebra of `𝒦`. -/
def upowSub0 (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (K : IntermediateField (RatFunc Fq) Kb) : Subalgebra K (Kst (Kb := Kb) U) where
  carrier := {c | c ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M c = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨(upowSub U K).mul_mem ha hb, le_antisymm ?_ zero_le⟩
    have := Sec9Proofs.frakH_mul_le (Fq := Fq) U M hU.2.1 a b
    unfold hgt at ha0 hb0 ⊢
    rw [ha0, hb0, add_zero] at this
    exact this
  add_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨(upowSub U K).add_mem ha hb, le_antisymm ?_ zero_le⟩
    have := Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 a b
    unfold hgt at ha0 hb0 ⊢
    rw [ha0, hb0, add_zero] at this
    exact this
  algebraMap_mem' := fun c => ⟨(upowSub U K).algebraMap_mem c,
    Sec9Proofs.frakH_diag (Fq := Fq) U M hU.1 hU.2.2 (c : Kb)⟩

theorem bApplyU_mem (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm) (U : Ultrafilter ℕ)
    (x : Fin G.n → Kst (Kb := Kb) U) (hxK : ∀ j, x j ∈ upowOf U (K : Set Kb)) (i : Fin G.n) :
    bApplyU G U Bm x i ∈ upowSub U K := by
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  have hmem := bm_mem G K hK hB
  rw [← eval₂_diag_bPoly G hN U x i, ← map_bPolyK G K hmem N i, MvPolynomial.eval₂_map]
  have h : MvPolynomial.eval₂ ((diagHom U).comp (algebraMap K Kb)) x (bPolyK G K hmem N i) =
      MvPolynomial.aeval x (bPolyK G K hmem N i) := rfl
  rw [h]
  have hr : MvPolynomial.aeval x (bPolyK G K hmem N i) ∈ (MvPolynomial.aeval x :
      MvPolynomial (Fin G.n) K →ₐ[K] Kst (Kb := Kb) U).range := ⟨_, rfl⟩
  rw [MvPolynomial.aeval_range] at hr
  refine Algebra.adjoin_le ?_ hr
  rintro _ ⟨j, rfl⟩
  exact hxK j

/-- **Two coordinates of `𝐁x` are algebraically dependent over `K`** (`𝐁(C)` is a curve, and
`k̄/K` is algebraic). -/
theorem not_algIndep_pair (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (U : Ultrafilter ℕ) (x : Fin G.n → Kst (Kb := Kb) U)
    (hgen : ∀ f : MvPolynomial (Fin G.n) Kb, (∀ m, f.coeff m ∈ K) →
        (MvPolynomial.eval₂ (diagHom U) x f = 0 ↔ ∀ y ∈ Cv, MvPolynomial.eval y f = 0))
    {Bm : Fin G.n → Fin G.n → ℕ → Kb} (hB : IsBlockMatrix G Bm)
    (hs : Function.Surjective (bApply G Bm)) {i j : Fin G.n} (hij : i ≠ j) :
    ¬ AlgebraicIndependent K
      (fun o : Option Unit => bApplyU G U Bm x (o.elim j fun _ => i)) := by
  classical
  intro hInd
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  have hmem := bm_mem G K hK hB
  set g : Option Unit → Fin G.n := fun o => o.elim j fun _ => i with hg
  set W := bApply G Bm '' Cv with hW
  have hWdim : varDim W = 1 := by rw [hW, varDim_image_bApply G hB hs, hd]
  have hWirr : IsIrred W := isIrred_image_bApply G hB hs hC
  haveI : (MvPolynomial.vanishingIdeal Kb W).IsPrime := hWirr.2
  set I := MvPolynomial.vanishingIdeal Kb W
  set v : Option Unit → MvPolynomial (Fin G.n) Kb ⧸ I :=
    fun o => Ideal.Quotient.mk I (MvPolynomial.X (g o)) with hv
  have hvK : AlgebraicIndependent K v := by
    rw [algebraicIndependent_iff]
    intro F hF
    refine (algebraicIndependent_iff.1 hInd) F ?_
    have hmemW : MvPolynomial.aeval (fun o => (MvPolynomial.X (g o) :
        MvPolynomial (Fin G.n) Kb)) F ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rw [← hF]
      have := MvPolynomial.comp_aeval_apply
        (f := fun o => (MvPolynomial.X (g o) : MvPolynomial (Fin G.n) Kb))
        (Ideal.Quotient.mkₐ K I) F
      rw [Ideal.Quotient.mkₐ_eq_mk] at this
      exact this
    have hvan : ∀ y ∈ Cv, MvPolynomial.eval y (MvPolynomial.map (algebraMap K Kb)
        (MvPolynomial.aeval (fun o => bPolyK G K hmem N (g o)) F)) = 0 := by
      intro y hy
      change MvPolynomial.eval₂ (RingHom.id Kb) y _ = 0
      rw [eval₂_aeval_bPolyK, RingHom.id_comp]
      have h1 := (MvPolynomial.mem_vanishingIdeal_iff.1 hmemW) _ ⟨y, hy, rfl⟩
      change MvPolynomial.eval (bApply G Bm y) _ = 0 at h1
      rw [eval_aeval_X_comp] at h1
      rw [← h1]
      congr 1
      funext o
      exact eval_bPoly G hN y (g o)
    have h2 := (hgen _ (fun m => by rw [MvPolynomial.coeff_map]; exact Subtype.prop _)).2
      hvan
    rw [eval₂_aeval_bPolyK] at h2
    rw [MvPolynomial.aeval_def]
    rw [← h2]
    congr 1
    funext o
    exact (eval₂_diag_bPoly G hN U x (g o)).symm
  have hvKb : AlgebraicIndependent Kb v := hvK.extendScalars Kb
  set s : Finset (Fin G.n) := {i, j}
  set σ : s → Option Unit := fun t => if t.1 = j then none else some ()
  have hσ : Function.Injective σ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ha hb
    simp only [σ] at hab
    apply Subtype.ext
    by_cases h1 : a = j <;> by_cases h2 : b = j <;> simp_all
  have hw : AlgebraicIndependent Kb (fun t : s => Ideal.Quotient.mk I (MvPolynomial.X t.1)) := by
    have := hvKb.comp σ hσ
    convert this using 1
    funext ⟨t, ht⟩
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Function.comp, σ, v, g]
    by_cases h : t = j
    · simp [h]
    · simp [ht.resolve_right h, hij]
  have hind : Optimal.IndepOn W s := by
    intro p hp
    refine (algebraicIndependent_iff.1 hw) p ?_
    rw [MvPolynomial.rename_eq_aeval, ← Ideal.Quotient.eq_zero_iff_mem] at hp
    rw [← hp]
    have := MvPolynomial.comp_aeval_apply
      (f := fun t : s => (MvPolynomial.X t.1 : MvPolynomial (Fin G.n) Kb))
      (Ideal.Quotient.mkₐ Kb I) p
    rw [Ideal.Quotient.mkₐ_eq_mk] at this
    exact this.symm
  have hcard := Optimal.card_le_varDim_of_indepOn hWirr hind
  rw [hWdim, Finset.card_pair hij] at hcard
  exact absurd hcard (by decide)

/-- **`𝐁(C)` is a coordinate line** (proof of `thm:MLfg`, third paragraph). "Let `Y_0` be the
closure of the projection of `𝐁(C)` to the `s`-coordinates. If `∑_α f_α(S)Y'^α` over `K` vanishes
on `𝐁(C)`, then `∑_α f_α(s)y^α = 0` with `f_α(s) ∈ K^* ∩ F_0`, so `f_α(s) = 0` ... As
`dim 𝐁(C) = 1` and `k' < n`, `Y_0` is a point and exactly one coordinate is free, so
`𝐁(C) = {s_0} × ψ_{λ_0}`." Formalized through transcendence degree one: two coordinates of the curve
`𝐁(C)` are algebraically dependent over `K` (over `k̄` by `card_le_varDim_of_indepOn`, then over
`K` since `k̄/K` is algebraic), so at most one `y`-coordinate exists, and each `s`-coordinate `s_i`
is algebraic over `K`, hence constant on `𝐁(C)` by genericity of `x`. -/
theorem line_of_algind (hG : IsNormalized G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : Fin G.n → Kst (Kb := Kb) U) (hU : UltraSetting U M)
    (hxK : ∀ j, x j ∈ upowOf U (K : Set Kb))
    (hgen : ∀ f : MvPolynomial (Fin G.n) Kb, (∀ m, f.coeff m ∈ K) →
        (MvPolynomial.eval₂ (diagHom U) x f = 0 ↔ ∀ y ∈ Cv, MvPolynomial.eval y f = 0))
    (Bm Dm : Fin G.n → Fin G.n → ℕ → Kb) (b : Polynomial Fq)
    (hB : IsBlockMatrix G Bm) (hD : IsBlockMatrix G Dm) (hb : b ≠ 0)
    (hBD : ∀ z, bApply G Bm (bApply G Dm z) = G.Phi Kb b z)
    (hDB : ∀ z, bApply G Dm (bApply G Bm z) = G.Phi Kb b z)
    (Sx : Finset (Fin G.n)) (hSx : ∃ j, j ∉ Sx)
    (hs0 : ∀ i ∈ Sx, hgt (Fq := Fq) U M (bApplyU G U Bm x i) = 0)
    (halg : ∀ P : MvPolynomial {j : Fin G.n // j ∉ Sx} (Kst (Kb := Kb) U),
      (∀ m, P.coeff m ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (P.coeff m) = 0) →
      MvPolynomial.eval (fun j => bApplyU G U Bm x j.1) P = 0 → P = 0) :
    ∃ (j₀ : Fin G.n) (s₀ : Fin G.n → Kb), bApply G Bm '' Cv = {z | ∀ i, i ≠ j₀ → z i = s₀ i} := by
  classical
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  have hmem := bm_mem G K hK hB
  set z := bApplyU G U Bm x with hz
  have hfsurj : Function.Surjective (bApply G Bm) := fun y => by
    obtain ⟨w, rfl⟩ := Phi_surjective G hG hb y
    exact ⟨bApply G Dm w, hBD w⟩
  set W := bApply G Bm '' Cv with hW
  have hWirr : IsIrred W := isIrred_image_bApply G hB hfsurj hC
  have hWdim : varDim W = 1 := by rw [hW, varDim_image_bApply G hB hfsurj, hd]
  obtain ⟨j₀, hj₀⟩ := hSx
  -- at most one `y`-coordinate
  have huniq : ∀ j, j ∉ Sx → j = j₀ := by
    intro j hj
    by_contra hne
    apply not_algIndep_pair G K hK Cv hC hd U x hgen hB hfsurj hne
    rw [algebraicIndependent_iff]
    intro F hF
    set ι : Option Unit → {j : Fin G.n // j ∉ Sx} := fun o => o.elim ⟨j₀, hj₀⟩ fun _ => ⟨j, hj⟩
      with hιdef
    have hι : Function.Injective ι := by
      intro a b hab
      rcases a with _ | ⟨⟨⟩⟩ <;> rcases b with _ | ⟨⟨⟩⟩
      · rfl
      · exact absurd (congrArg Subtype.val hab).symm hne
      · exact absurd (congrArg Subtype.val hab) hne
      · rfl
    have hP := halg (MvPolynomial.map (algebraMap K (Kst (Kb := Kb) U)) (MvPolynomial.rename ι F))
      (fun m => by
        rw [MvPolynomial.coeff_map]
        exact (upowSub0 U M hU K).algebraMap_mem _) (by
        rw [MvPolynomial.eval_map, MvPolynomial.eval₂_rename]
        rw [MvPolynomial.aeval_def] at hF
        convert hF using 2
        funext o
        rcases o with _ | ⟨⟨⟩⟩ <;> rfl)
    have h1 : MvPolynomial.rename ι F = 0 := MvPolynomial.map_injective _
      (algebraMap K (Kst (Kb := Kb) U)).injective (by rw [hP]; exact (map_zero _).symm)
    exact MvPolynomial.rename_injective ι hι (by rw [h1]; exact (map_zero _).symm)
  -- the `s`-coordinates are constant on `𝐁(C)`
  have hconst : ∀ i ∈ Sx, ∃ r : Kb, W ⊆ {w | w i = r} := by
    intro i hi
    have hij : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
    have hzi : z i ∈ upowSub0 U M hU K := ⟨bApplyU_mem G K hK hB U x hxK i, hs0 i hi⟩
    have halgi : IsAlgebraic K (z i) := by
      by_contra hT
      apply not_algIndep_pair G K hK Cv hC hd U x hgen hB hfsurj hij
      have h1 : AlgebraicIndependent K (fun _ : Unit => z i) :=
        algebraicIndependent_unique_type_iff.2 hT
      have h2 : Transcendental (Algebra.adjoin K (Set.range fun _ : Unit => z i)) (z j₀) := by
        rintro ⟨q, hq0, hq⟩
        apply hq0
        have hadj : Algebra.adjoin K (Set.range fun _ : Unit => z i) ≤ upowSub0 U M hU K :=
          Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact hzi)
        set Gp : Polynomial (Kst (Kb := Kb) U) :=
          q.map (algebraMap (Algebra.adjoin K (Set.range fun _ : Unit => z i)) (Kst (Kb := Kb) U))
          with hGp
        have hcoef : ∀ k, Gp.coeff k ∈ upowSub0 U M hU K := fun k => by
          rw [hGp, Polynomial.coeff_map]; exact hadj (q.coeff k).2
        set P : MvPolynomial {j : Fin G.n // j ∉ Sx} (Kst (Kb := Kb) U) :=
          Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X ⟨j₀, hj₀⟩) Gp with hPdef
        have hevalP : ∀ t : {j : Fin G.n // j ∉ Sx} → Kst (Kb := Kb) U,
            MvPolynomial.eval t P = Gp.eval (t ⟨j₀, hj₀⟩) := by
          intro t
          rw [hPdef, Polynomial.hom_eval₂]
          have hc : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id _ := by
            ext c; simp
          rw [hc, MvPolynomial.eval_X]
          rfl
        have hP0 : P = 0 := by
          refine halg P (fun m => ?_) ?_
          · have : P.coeff m ∈ upowSub0 U M hU K := by
              rw [hPdef, Polynomial.eval₂_eq_sum, Polynomial.sum_def, MvPolynomial.coeff_sum]
              refine Subalgebra.sum_mem _ fun k _ => ?_
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
              refine Subalgebra.mul_mem _ (hcoef k) ?_
              split_ifs
              · exact Subalgebra.one_mem _
              · exact Subalgebra.zero_mem _
            exact this
          · rw [hevalP, hGp, Polynomial.eval_map, ← Polynomial.aeval_def]
            exact hq
        have hG0 : Gp = 0 := Polynomial.funext fun r => by
          rw [← hevalP (fun _ => r), hP0, map_zero, Polynomial.eval_zero]
        refine Polynomial.map_injective
          (algebraMap (Algebra.adjoin K (Set.range fun _ : Unit => z i)) (Kst (Kb := Kb) U))
          (fun a b h => Subtype.ext h) ?_
        rw [← hGp, hG0, Polynomial.map_zero]
      have h3 := AlgebraicIndependent.option_iff.2 ⟨h1, h2⟩
      convert h3 using 1
      funext o
      rcases o with _ | ⟨⟨⟩⟩ <;> rfl
    obtain ⟨f, hf0, hf⟩ := halgi
    set hpoly := MvPolynomial.map (algebraMap K Kb) (Polynomial.aeval (bPolyK G K hmem N i) f)
    have hvan := (hgen hpoly (fun m => by rw [MvPolynomial.coeff_map]; exact Subtype.prop _)).1 (by
      rw [eval₂_paeval_bPolyK, eval₂_diag_bPoly G hN U x i]
      rw [Polynomial.aeval_def] at hf
      exact hf)
    have hfb0 : f.map (algebraMap K Kb) ≠ 0 := Polynomial.map_ne_zero hf0
    obtain ⟨r, -, hr⟩ := ZL2.subset_of_subset_biUnion hWirr (f.map (algebraMap K Kb)).roots.toFinset
      (fun r => {w : Fin G.n → Kb | w i = r}) (fun r _ => isZarClosed_coord_eq G i r) (by
        rintro _ ⟨y, hy, rfl⟩
        have h1 := hvan y hy
        change MvPolynomial.eval₂ (RingHom.id Kb) y hpoly = 0 at h1
        rw [eval₂_paeval_bPolyK, RingHom.id_comp] at h1
        refine Set.mem_iUnion₂.2 ⟨bApply G Bm y i, ?_, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hfb0, Polynomial.IsRoot,
          Polynomial.eval_map, ← eval_bPoly G hN y i]
        exact h1)
    exact ⟨r, hr⟩
  choose! r hr using hconst
  refine ⟨j₀, r, ?_⟩
  have hWL : W ⊆ {w | ∀ i, i ≠ j₀ → w i = r i} := by
    intro w hw i hi
    have hiS : i ∈ Sx := by
      by_contra h
      exact hi (huniq i h)
    exact hr i hiS hw
  obtain ⟨hLirr, hLdim⟩ := coordLine_irred G j₀ r
  by_contra hne
  have := Anomalous.varDim_lt_of_ssubset hWirr hLirr hWL hne
  rw [hWdim, hLdim] at this
  exact lt_irrefl _ this

/-- **The isogeny `𝐁` and the line `𝐁(C)`** (proof of `thm:MLfg`, second and third paragraphs, up
to "`𝐁(C) = {s_0} × ψ_{λ_0}`"). "For each block let `k_λ` be the `E_λ`-dimension of the relations
among the `[x_j]` with `λ(j) = λ`, and choose `B^{(λ)} ∈ M_{n_λ}(B_λ)`, invertible over `E_λ`, whose
first `k_λ` rows span them, with `D^{(λ)}B^{(λ)} = B^{(λ)}D^{(λ)} = b_λ ≠ 0` ... Write
`𝐁x = (s, y)` ... By Proposition `prop:algind`, `y` is algebraically independent over
`K^* ∩ F_0`. ... As `dim 𝐁(C) = 1` and `k' < n`, `Y_0` is a point and exactly one coordinate is
free, so `𝐁(C) = {s_0} × ψ_{λ_0}`." Here `b = ∏_λ b_λ` (`D = diag(b / b_λ · D^{(λ)})`), and the
conclusion is `𝐁(C) = {z : z_i = s_{0,i} for i ≠ j_0}`. Proved from the helpers
`exists_relation_matrix` (the matrix), `algind_coords` (`prop:algind` for `y`) and
`line_of_algind` (the geometry) (`opus-zpl-s9g`). -/
theorem exists_isogeny_line (hZ : H_Zywina Fq Kb) (halgind : AlgindHyp Fq Kb)
    (p w : ℕ) [Fact p.Prime] [CharP Kb p] (hq : Fintype.card Fq = p ^ w)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hCK : IsDefinedOver K Cv) (S : Finset (Fin G.n → Kb)) (hS : ∀ s ∈ S, ∀ i, s i ∈ K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : Fin G.n → Kst (Kb := Kb) U)
    (hU : UltraSetting U M)
    (hx : ∀ j, x j ∈ upowOf U (psiSpan (G.cd.ψ (G.cd.cls j))
        ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb)))))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) (hx0 : ∃ j, hgt (Fq := Fq) U M (x j) ≠ 0)
    (hgen : ∀ f : MvPolynomial (Fin G.n) Kb, (∀ m, f.coeff m ∈ K) →
        (MvPolynomial.eval₂ (diagHom U) x f = 0 ↔ ∀ y ∈ Cv, MvPolynomial.eval y f = 0)) :
    ∃ (Bm Dm : Fin G.n → Fin G.n → ℕ → Kb) (b : Polynomial Fq) (j₀ : Fin G.n) (s₀ : Fin G.n → Kb),
      IsBlockMatrix G Bm ∧ IsBlockMatrix G Dm ∧ b ≠ 0 ∧
      (∀ z, bApply G Bm (bApply G Dm z) = G.Phi Kb b z) ∧
      (∀ z, bApply G Dm (bApply G Bm z) = G.Phi Kb b z) ∧
      bApply G Bm '' Cv = {z | ∀ i, i ≠ j₀ → z i = s₀ i} := by
  obtain ⟨Bm, Dm, b, Sx, hB, hD, hb, hBD, hDB, hSx, hs0, hind⟩ :=
    exists_relation_matrix G hG hmax K hK S hS U M x hU hx hxh hx0
  have halg := algind_coords G hZ halgind p w hq hG hmax K hK S hS U M x hU hx hxh Bm hB Sx hind
  obtain ⟨j₀, s₀, hline⟩ := line_of_algind G hG K hK Cv hC hd U M x hU
    (mem_upowOf_K G K hK S hS U x hx) hgen Bm Dm b hB hD hb hBD hDB Sx hSx hs0 halg
  exact ⟨Bm, Dm, b, j₀, s₀, hB, hD, hb, hBD, hDB, hline⟩

/-- **`C` is a translate of a one-dimensional special subgroup** (proof of `thm:MLfg`, last three
sentences). "Then `𝐁^{-1}(s_0 + H')` is a translate of the closed subgroup `𝐁^{-1}(H')`, which is
stable under `ψ(A)` and of dimension one, and `C` is one of its components. So `C` is a translate
of `(𝐁^{-1}(H'))^0`, which is special by Lemma `lem:normalized`(b)." (`lem:normalized`(b) is
`ZL2.normalized_closed_subgroup_proof`.) Proof: `M = 𝐁^{-1}(H')` is a closed `Φ_T`-stable subgroup,
`C - c ⊆ M^0 = H_R` for `c ∈ C`, and `dim H_R ≤ 1` because `H_R = Φ_b(H_R) ⊆ 𝐃(H')` with `𝐃` finite
(`varDim_image_bApply`). Proved (`opus-zpl-s9g`). -/
theorem oneDim_of_isogeny_line (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (Bm Dm : Fin G.n → Fin G.n → ℕ → Kb) (b : Polynomial Fq) (j₀ : Fin G.n) (s₀ : Fin G.n → Kb)
    (hB : IsBlockMatrix G Bm) (hD : IsBlockMatrix G Dm) (hb : b ≠ 0)
    (hBD : ∀ z, bApply G Bm (bApply G Dm z) = G.Phi Kb b z)
    (hDB : ∀ z, bApply G Dm (bApply G Bm z) = G.Phi Kb b z)
    (hline : bApply G Bm '' Cv = {z | ∀ i, i ≠ j₀ → z i = s₀ i}) :
    IsOneDimSpecialTranslate G Kb Cv := by
  classical
  obtain ⟨N, hN⟩ := isBlockMatrix_supp G hB
  set f := bApply G Bm with hfdef
  have hfadd : ∀ z w, f (z + w) = f z + f w := bApply_add G hN
  have hfneg : ∀ z, f (-z) = -f z := fun z => (bHom G hN).map_neg z
  have hf0 : f 0 = 0 := (bHom G hN).map_zero
  have hfsurj : Function.Surjective f := fun y => by
    obtain ⟨z, rfl⟩ := Phi_surjective G hG hb y
    exact ⟨bApply G Dm z, hBD z⟩
  have hgsurj : Function.Surjective (bApply G Dm) := fun y => by
    obtain ⟨z, rfl⟩ := Phi_surjective G hG hb y
    exact ⟨f z, hDB z⟩
  obtain ⟨c, hc⟩ : Cv.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hC.2
    rw [h, MvPolynomial.vanishingIdeal_empty] at this
    exact this.ne_top rfl
  set H' : Set (Fin G.n → Kb) := {z | ∀ i, i ≠ j₀ → z i = 0} with hH'def
  set M : Set (Fin G.n → Kb) := {z | f z ∈ H'} with hMdef
  have hMsub : IsAlgSubgroup M := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := Anomalous.isZarClosed_preimage_polyMap (bPoly G Bm N) (isZarClosed_coordLine G j₀)
      rwa [polyMap_bPoly G hN] at h
    · intro i _; rw [hf0]; rfl
    · intro z hz w hw i hi
      rw [hfadd, Pi.add_apply, hz i hi, hw i hi, add_zero]
    · intro z hz i hi
      rw [hfneg, Pi.neg_apply, hz i hi, neg_zero]
  have hMT : ∀ y ∈ M, G.Phi Kb Polynomial.X y ∈ M := by
    intro y hy i hi
    show bApply G Bm (G.Phi Kb Polynomial.X y) i = 0
    rw [bApply_Phi G hG hB]
    show evalAdd (Fintype.card Fq) (phiAG (G.φ i) Polynomial.X) (f y i) = 0
    rw [hy i hi, evalAdd_zero_right]
  obtain ⟨⟨R, hR⟩, -⟩ := normalized_closed_subgroup_proof G hP hT hG M hMsub hMT
  set Y := transl (-c) Cv with hYdef
  have hYirr : IsIrred Y := Periodic.isIrred_transl hC (-c)
  have hY0 : (0 : Fin G.n → Kb) ∈ Y := ⟨c, hc, neg_add_cancel c⟩
  have hfC : ∀ z ∈ Cv, ∀ i, i ≠ j₀ → f z i = s₀ i := by
    intro z hz
    have : f z ∈ bApply G Bm '' Cv := ⟨z, hz, rfl⟩
    rw [hline] at this
    exact this
  have hYM : Y ⊆ M := by
    rintro _ ⟨z, hz, rfl⟩ i hi
    show f (-c + z) i = 0
    rw [hfadd, hfneg, Pi.add_apply, Pi.neg_apply, hfC z hz i hi, hfC c hc i hi, neg_add_cancel]
  have hYR : Y ⊆ R.specialSet Kb := by
    rw [← hR]
    exact fun y hy => Set.mem_sUnion.2 ⟨Y, ⟨hYirr, hY0, hYM⟩, hy⟩
  have hdimY : varDim Y = 1 := by rw [hYdef, varDim_transl]; exact hd
  have hRsub : R.specialSet Kb ⊆ bApply G Dm '' H' := by
    intro w hw
    have hdiv := normalized_divisible_proof G hG _ (ZL2.isSubModule_specialSet G (C := Kb) hG R) b hb
    rw [← hdiv] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    have huM : u ∈ M := by
      rw [← hR] at hu
      obtain ⟨Y', ⟨-, -, hY'⟩, huY'⟩ := hu
      exact hY' huY'
    exact ⟨f u, huM, hDB u⟩
  have hH' : H' = transl (-s₀) (bApply G Bm '' Cv) := by
    rw [hline]
    ext z
    constructor
    · intro hz
      refine ⟨s₀ + z, fun i hi => ?_, by simp⟩
      rw [Pi.add_apply, hz i hi, add_zero]
    · rintro ⟨v, hv, rfl⟩ i hi
      show -s₀ i + v i = 0
      rw [hv i hi, neg_add_cancel]
  have hH'dim : varDim H' = 1 := by
    rw [hH', varDim_transl, varDim_image_bApply G hB hfsurj, hd]
  have hRdim : varDim (R.specialSet Kb) ≤ 1 :=
    (varDim_mono hRsub).trans (by rw [varDim_image_bApply G hD hgsurj, hH'dim])
  have hRirr : IsIrred (R.specialSet Kb) :=
    ⟨SpecialGeneric.specialSet_isZarClosed Kb R, by
      rw [SpecialGeneric.vanishingIdeal_specialSet]
      exact SpecialGeneric.specialIdeal_isPrime Kb R⟩
  have heq : Y = R.specialSet Kb := by
    by_contra hne
    have := Anomalous.varDim_lt_of_ssubset hYirr hRirr hYR hne
    rw [hdimY] at this
    exact absurd hRdim (not_le.2 this)
  refine ⟨c, R, ?_, ?_⟩
  · have h := SpecialGeneric.varDim_specialSet Kb R
    rw [← heq, hdimY] at h
    exact_mod_cast h.symm
  · rw [← heq, hYdef, transl, transl, Set.image_image]
    simp

/-- **`thm:MLfg` from the generic point** (proof of `thm:MLfg`, second and third paragraphs). "For
each block let `k_λ` be the `E_λ`-dimension of the relations among the `[x_j]` with `λ(j) = λ`,
and choose `B^{(λ)} ∈ M_{n_λ}(B_λ)`, invertible over `E_λ`, whose first `k_λ` rows span them ...
Write `𝐁x = (s, y)` ... By Proposition `prop:algind`, `y` is algebraically independent over
`K^* ∩ F_0`. ... `𝐁(C) = {s_0} × ψ_{λ_0}` is a translate of a one-dimensional special subgroup
`H'`. ... So `C` is a translate of `(𝐁^{-1}(H'))^0`, which is special by
Lemma `lem:normalized`(b)." `prop:algind` enters as `halgind` (applied to the sub-product of the
`y`-coordinates) with `hZ : H_Zywina` (which contains the Frobenius norm formula since the second
freeze). -/
theorem oneDim_of_generic (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hZ : H_Zywina Fq Kb) (halgind : AlgindHyp Fq Kb)
    (p w : ℕ) [Fact p.Prime] [CharP Kb p] (hq : Fintype.card Fq = p ^ w)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hCK : IsDefinedOver K Cv) (S : Finset (Fin G.n → Kb)) (hS : ∀ s ∈ S, ∀ i, s i ∈ K)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (x : Fin G.n → Kst (Kb := Kb) U)
    (hU : UltraSetting U M)
    (hx : ∀ j, x j ∈ upowOf U (psiSpan (G.cd.ψ (G.cd.cls j))
        ((fun s : Fin G.n → Kb => s j) '' (S : Set (Fin G.n → Kb)))))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) (hx0 : ∃ j, hgt (Fq := Fq) U M (x j) ≠ 0)
    (hgen : ∀ f : MvPolynomial (Fin G.n) Kb, (∀ m, f.coeff m ∈ K) →
        (MvPolynomial.eval₂ (diagHom U) x f = 0 ↔ ∀ y ∈ Cv, MvPolynomial.eval y f = 0)) :
    IsOneDimSpecialTranslate G Kb Cv := by
  obtain ⟨Bm, Dm, b, j₀, s₀, hB, hD, hb, hBD, hDB, hline⟩ :=
    exists_isogeny_line G hZ halgind p w hq hG hmax K hK Cv hC hd hCK S hS U M x hU hx hxh hx0 hgen
  exact oneDim_of_isogeny_line G hP hT hG Cv hC hd Bm Dm b j₀ s₀ hB hD hb hBD hDB hline

/-- **`thm:MLfg`**, the frozen type of `ml_fg` with the draft `prop:algind` as an explicit
hypothesis. -/
theorem ml_fg_of_drafts (halgind : AlgindHyp Fq Kb)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hZ : H_Zywina Fq Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (Γ : Set (Fin G.n → Kb))
    (hΓ : IsFinGenAModule G Kb Γ) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv)
    (hd : varDim Cv = 1) (hinf : (Cv ∩ Γ).Infinite) : IsOneDimSpecialTranslate G Kb Cv := by
  obtain ⟨-, S, rfl⟩ := hΓ
  obtain ⟨K, hK, hCK, hSK⟩ := exists_goodField_defined G Cv hC.1 S
  obtain ⟨p, w, hp, hchar, hq⟩ := Sec9Proofs.exists_charP_card (Fq := Fq) (Kb := Kb)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨U, M, x, hU, hx, hxh, hx0, hgen⟩ :=
    exists_generic_ultrapoint G hG K hK Cv hC hd hCK S hSK hinf
  exact oneDim_of_generic G hP hT hZ halgind p w hq hG hmax K hK Cv hC hd hCK S hSK
    U M x hU hx hxh hx0 hgen

/-- **`thm:finiterank`**, the frozen type of `ml_finite_rank` with the draft
`prop:algind` and the frozen type of `cor:MM` (needed by `lem:fg`, `ZL16.fg_cover_of_deps`) as
explicit hypotheses. "By Lemma `lem:fg`, `C ∩ Γ' ⊆ C ∩ Γ_1` with `Γ_1` finitely generated, and
`C ∩ Γ_1` is finite by Theorem `thm:MLfg`." -/
theorem ml_finite_rank_of_drafts (hMM : ZL16.MMHyp.{v, w, z})
    (halgind : AlgindHyp Fq Kb)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (hnot : ¬ IsOneDimSpecialTranslate G Kb Cv) (Γ' : Set (Fin G.n → Kb))
    (hΓ' : IsFinRankAModule G Kb Γ') : (Cv ∩ Γ').Finite := by
  obtain ⟨K, hK, hCK, -⟩ := exists_goodField_defined G Cv hC.1 ∅
  obtain ⟨Γ₁, hΓ₁, hsub⟩ := ZL16.fg_cover_of_deps G hMM hP hT hPR hBG hBK hPo hG hmax K hK Cv hC
    hd hCK hnot Γ' hΓ'
  by_contra hinf
  have hinf₁ : (Cv ∩ Γ₁).Infinite := fun hfin =>
    hinf (hfin.subset fun y hy => ⟨hy.1, hsub hy⟩)
  exact hnot (ml_fg_of_drafts G halgind hP hT hZ hG hmax Γ₁ hΓ₁ Cv hC hd hinf₁)

end MLfg

end

end ZilberPinkLowDim.Sec9Wiring
