module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.Proofs.Sec9FixingField
public import DrinfeldZilberPinkLowDim.Proofs.Sec9AdditiveQ
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Taylor
public import DrinfeldZilberPinkLowDim.Proofs.Sec9RowsStable

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:algind` from the Section 9 drafts

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proof of `prop:algind`. Target: `Sec9Wiring.AlgindHyp`, the exact
type of the frozen draft `Sec9Draft.algind` (every binder generalized).

`algind_of_drafts` proves `AlgindHyp` from the draft lemmas that the proof of `prop:algind` uses
directly, each taken as an explicit hypothesis whose type is the frozen draft type
(the type of `Sec9Draft.foo` at the given `Fq`, `Kb`, every other binder generalized, written out
in `Sec9Hyps.lean` and checked against the draft in `Checks/Sec9DraftCheck.lean`):

* `TruncMLHyp` (`lem:truncML`), `SigmaExtHyp` (the linear disjointness claim after `lem:hasse`),
  `StabilizerHyp` (`lem:stabilizer`), `IntertwinerHyp` (`lem:intertwiner`), `RowHyp` (`lem:row`),
* `UniformizerHyp`, the type of the frozen `ZilberPinkLowDim.uniformizer` (`lem:uniformizer`, first
  sentence; this file does not import `Statement.lean`, so the type is written out).

The remaining drafts enter only through these: `smallheight` and `hasseheight_*` are used in the
proof of `lem:stabilizer`, `frobnorm` in the proof of `lem:intertwiner`, `hasse_b`, `hasse_c`
(proved, `Sec9HasseB`, `Sec9HasseC`) in the proofs of `lem:smallheight` and of the linear
disjointness claim. They are not hypotheses here.

The proof follows the manuscript. Steps that are not draft statements are separate helpers:

* `exists_relation` (proved): a nonzero `P` with coefficients in `K^* ∩ F_0` vanishing at `x` gives
  the relation data `∑_α a_α x^α = 0` of `lem:smallheight`, `lem:stabilizer`.
* `exists_separating_taylor` (proved in `Sec9Taylor` from two field-theory helpers,
  `exists_isSeparating` and `isPBasis_ksep`; not a manuscript label): a separating transcendental
  `t_0 ∈ K` and a Hasse-Schmidt structure on `K^sep` with `D(t_0) = t_0 + U` (`sec:ML`, before
  `lem:hasse`: "Fix a separating transcendental `t_0 ∈ K`" and the iterative derivation).
* `exists_fixing_field` (proved, `Sec9FixingField`): "Fix a finite extension `K'' ⊆ K^sep` of `K` containing the
  finite list of the proof of Lemma `lem:smallheight`, the coefficients of a basis of `I`. Every
  `σ ∈ W''` fixes that basis and `C^*`, so `σI = I`."
* `exists_additive_vanishing` (proved, `Sec9AdditiveQ`; takes the standing `hq`, `hU`, which give
  the algebraically closed field `F_0`): the nonzero additive `Q = ∑_j Q_j(X_j)`,
  `Q_j ∈ F_0[τ_0]`, vanishing on `S_I` (proof of `lem:stabilizer`: "A nonzero polynomial of least
  degree vanishing on `S_I(F_0)`, which is dense, is additive ... `Q_j ∈ F_0[τ_0]`").
* `rows_stable` (`Sec9RowsStable.rows_stable_proof`, from the abstract `RowSpan.good_pow` and
  helpers listed in `Sec9RowsStable`): paragraphs two and three of the proof of `prop:algind` (the
  `𝕃`-span `U` of the rows `Q(D_σ - 1)`, its reduced echelon basis, `Q ∈ U`, the echelon rows
  intertwine, `lem:intertwiner`, so `U 𝐓 ⊆ U` and `Q 𝐓^m [x] = 0`).
* `row_contra` (proved): the row of `lem:row` is "a nonzero `B_λ`-relation among the `[x_j]`
  of one block, a contradiction" with the independence hypothesis (the partial sums of a row of
  additive polynomials stabilize, `truncApply_embedL_addSkew`, and `ψ_b` has linear coefficient
  `b(θ) ≠ 0`).

Author: `opus-zpl-s9d` (2026-12-26).
-/

universe u v w z

namespace ZilberPinkLowDim.Sec9Algind

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
open ZilberPinkLowDim.Sec9Wiring
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## The draft hypotheses -/

/-! The propositions `TruncMLHyp`, `SigmaExtHyp`, `StabilizerHyp`, `IntertwinerHyp`, `RowHyp` (the
types of the frozen drafts) are stated in `Sec9Hyps.lean`; that they are the draft types is checked
in `Checks/Sec9DraftCheck.lean`. -/

variable (Fq Kb) in
/-- The type of the frozen `ZilberPinkLowDim.uniformizer` (`lem:uniformizer`, first sentence). -/
def UniformizerHyp : Prop :=
  ∀ (G : ProdModule Fq Kb), IsNormalized G → ∀ (K : IntermediateField (RatFunc Fq) Kb),
    IsGoodField G K → ∀ lam : Fin G.cd.ℓ, ∃ Z : ℤ → Kb, IsAdmissibleSeries (G.cd.ψ lam) K Z

/-! ## Helpers -/

theorem skewOf_coeff {K : Type*} [CommRing K] {s : RingAut K} (f : ℤ → K)
    (hf : BddAbove (Function.support f)) : (skewOf (s := s) f).coeff = f := by
  unfold skewOf; rw [dif_pos hf]; rfl

theorem bddAbove_support_of_le {K : Type*} [Zero K] (f : ℤ → K) (B : ℤ) (hf : ∀ k, B < k → f k = 0) :
    BddAbove (Function.support f) :=
  ⟨B, fun k hk => by by_contra h; exact hk (hf k (lt_of_not_ge h))⟩


section Helpers

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
variable (G : ProdModule Fq Kb)

/-- **The relation data.** A nonzero `P` with coefficients `a_α` vanishing at `x` is a relation
`∑_α a_α x^α = 0` with a nonzero tuple `a`, indexed by the support (`t = |supp P|`), of total degree
at most `d_0 = deg P`. -/
theorem exists_relation {R : Type*} [CommRing R] {n : ℕ} (Pc : Set R) (P : MvPolynomial (Fin n) R)
    (hP : ∀ m, P.coeff m ∈ Pc) (hP0 : P ≠ 0) (x : Fin n → R) (hPx : MvPolynomial.eval x P = 0) :
    ∃ (t d₀ : ℕ) (α : Fin t → (Fin n →₀ ℕ)), (∀ k, (α k).degree ≤ d₀) ∧ Function.Injective α ∧
      ∃ a : Fin t → R, (∀ k, a k ∈ Pc) ∧ a ≠ 0 ∧ ∑ k, a k * ∏ j, x j ^ (α k j) = 0 := by
  classical
  set e := P.support.equivFin
  refine ⟨P.support.card, P.totalDegree, fun k => (e.symm k : Fin n →₀ ℕ), fun k => ?_, ?_,
    fun k => P.coeff (e.symm k), fun k => hP _, ?_, ?_⟩
  · rw [Finsupp.degree_apply]
    exact MvPolynomial.le_totalDegree (e.symm k).2
  · intro k k' h
    exact e.symm.injective (Subtype.ext h)
  · intro h0
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hP0
    have hms : m ∈ P.support := MvPolynomial.mem_support_iff.2 hm
    have := congrFun h0 (e ⟨m, hms⟩)
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at this
    exact hm this
  · rw [MvPolynomial.eval_eq'] at hPx
    rw [← hPx, ← Finset.sum_coe_sort P.support]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- **The separating element and the Hasse-Schmidt structure** (`sec:ML`, before `lem:hasse`):
`K`, finite over `k`, has a separating transcendental `t_0`, and `K^sep` carries a Hasse-Schmidt
structure with `D(t_0) = t_0 + U` (the iterative derivation `d/dt_0` extended to `K^sep`). Not a
draft statement. -/
theorem exists_separating_taylor (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) :
    ∃ (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K)),
      D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩) :=
  Sec9Taylor.exists_separating_taylor_proof K hKf

/-- **`σ I = I` for `σ ∈ W''`** (proof of `prop:algind`, first paragraph). "Fix a finite extension
`K'' ⊆ K^sep` of `K` containing the finite list of the proof of Lemma `lem:smallheight`, the
coefficients of a basis of `I`. Every `σ ∈ W''` fixes that basis and `C^*`, so `σI = I`." -/
theorem exists_fixing_field (K : IntermediateField (RatFunc Fq) Kb)
    (hKf : FiniteDimensional (RatFunc Fq) K) (D : HasseStr ℤ (Ksep K))
    (x : Fin G.n → Kst (Kb := Kb) U) (t d₀ : ℕ) (a : Fin t → Kst (Kb := Kb) U) :
    ∃ K'' : IntermediateField (RatFunc Fq) Kb, K ≤ K'' ∧ FiniteDimensional (RatFunc Fq) K'' ∧
      ∀ σ : Kb ≃ₐ[K] Kb, (∀ c ∈ K'', σ c = c) →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
          (idealW U (frakL U K D) (d₀ + 1) x a :
            Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
        idealW U (frakL U K D) (d₀ + 1) x a :=
  Sec9FixingField.exists_fixing_field_proof Fq U K hKf D x t d₀ a

/-- **The additive polynomial `Q`** (proof of `lem:stabilizer`, end of the first paragraph). "A
nonzero polynomial of least degree vanishing on `S_I(F_0)`, which is dense, is additive ...
Additive polynomials in characteristic `p` are `p`-polynomials, so `Q_j ∈ F_0[τ_0]`." The input is
the first part of the conclusion of `lem:stabilizer`. -/
theorem exists_additive_vanishing (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (SI : Set (Fin G.n → Kst (Kb := Kb) U))
    (hSI : SI ≠ Set.univ ∧ (0 ∈ SI ∧ (∀ v ∈ SI, ∀ v' ∈ SI, v + v' ∈ SI) ∧ ∀ v ∈ SI, -v ∈ SI) ∧
      ∃ T : Set (MvPolynomial (Fin G.n) (Kst (Kb := Kb) U)),
        (∀ f ∈ T, ∀ m, f.coeff m ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧
        SI = {v | ∀ f ∈ T, MvPolynomial.eval v f = 0}) :
    ∃ Q : Fin G.n → LL p U (Kb := Kb), (∀ j, (Q j).IsPoly) ∧
      (∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧ Q ≠ 0 ∧
      ∀ v ∈ SI, ∑ j, addEval p U (Q j) (v j) = 0 :=
  Sec9AdditiveQ.exists_additive_vanishing_proof p w U M hq hU SI hSI

/-- **The rows `Q(D_σ - 1)` span a `𝐓`-stable space** (proof of `prop:algind`, second and third
paragraphs). "Let `U ⊆ 𝕃^g` be the left `𝕃`-span of the rows `Q(D_σ-1)`. Every row of `U` kills
`[x]`, and ... `U` is stable under right multiplication by every `D_η`. ... First, `Q ∈ U`. ...
Next, the echelon rows intertwine. ... By Lemma `lem:intertwiner`, `R_jΦ_j = Φ_iR_j`, so
`R𝐓 = Φ_iR ∈ U`. Hence `U` is stable under `𝐓`, `Q𝐓^m[x] = 0` for all `m ≥ 0`." -/
theorem rows_stable (hInt : IntertwinerHyp Fq Kb) (hZ : H_Zywina Fq Kb)
    (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (x : Fin G.n → Kst (Kb := Kb) U) (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Q : Fin G.n → LL p U (Kb := Kb)) (hQp : ∀ j, (Q j).IsPoly)
    (hQ0 : ∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) (hQ : Q ≠ 0)
    (hQσ : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x) :
    ∀ m : ℕ, IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun j => Q j * embedL p w (Kst (Kb := Kb) U) (psiSkew p w (G.cd.ψ (G.cd.cls j))
        Polynomial.X) ^ m) x :=
  Sec9RowsStable.rows_stable_proof p w U M hInt hZ hq hU G hG hmax K hK Zc hZc K'' hKK hK'' x hxh Q
    hQp hQ0 hQ hQσ

/-- The partial sums of `embedL (addSkew e)` applied to `y` stabilize at `∑ e_i y^{q^i}`. -/
theorem truncApply_embedL_addSkew (hw : 0 < w) (e : ℕ → Kb) (N₀ : ℕ)
    (he : ∀ i, N₀ < i → e i = 0) (N : ℕ) (hN : w * N₀ ≤ N) (y : Kst (Kb := Kb) U) :
    truncApply (embedL p w (Kst (Kb := Kb) U) (addSkew p w e)) N y =
      evalAdd (p ^ w) e y := by
  classical
  have hA : (addSkew p w e).coeff = twOfAdd e := by
    unfold addSkew
    refine skewOf_coeff _ (bddAbove_support_of_le _ N₀ fun k hk => ?_)
    unfold twOfAdd
    rw [if_pos (by omega)]
    exact he _ (by omega)
  set g : ℤ → Kst (Kb := Kb) U := fun n => if (w : ℤ) ∣ n then
    algebraMap Kb (Kst (Kb := Kb) U) ((addSkew p w e).coeff (n / w)) else 0 with hg
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hgz : ∀ k, (w * N₀ : ℤ) < k → g k = 0 := by
    intro k hk
    simp only [hg]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hA]
      unfold twOfAdd
      split_ifs with hm
      · rw [he _ (by
          have : (N₀ : ℤ) < m := by nlinarith
          omega), map_zero]
      · exact map_zero _
    · rfl
  have hE : (embedL p w (Kst (Kb := Kb) U) (addSkew p w e)).coeff = g :=
    skewOf_coeff _ (bddAbove_support_of_le _ _ hgz)
  unfold truncApply evalAdd
  rw [hE, finsum_eq_sum_of_support_subset (s := Finset.range (N₀ + 1)) _ (by
    intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by rw [he i (by omega), map_zero, zero_mul]))]
  have himg : (Finset.range (N₀ + 1)).image (fun i : ℕ => ((w * i : ℕ) : ℤ)) ⊆
      Finset.Icc (-(N : ℤ)) N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    constructor
    · have : (0 : ℤ) ≤ ((w * i : ℕ) : ℤ) := Int.natCast_nonneg _
      omega
    · have : w * i ≤ w * N₀ := Nat.mul_le_mul_left _ (by omega)
      exact_mod_cast this.trans hN
  rw [← Finset.sum_subset himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg]
    rw [if_pos (by push_cast; exact Dvd.intro _ rfl)]
    push_cast
    rw [Int.mul_ediv_cancel_left _ hwz.ne', hA]
    unfold twOfAdd
    rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast, ← Nat.cast_mul, zpow_natCast,
      frob_pow_apply, pow_mul]
  · intro i _ j _ hij
    have h' : ((w * i : ℕ) : ℤ) = ((w * j : ℕ) : ℤ) := hij
    exact Nat.eq_of_mul_eq_mul_left hw (by exact_mod_cast h')
  · intro k _ hk
    simp only [hg]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hA]
      unfold twOfAdd
      split_ifs with hm
      · by_cases hmN : m.toNat ≤ N₀
        · exfalso
          refine hk (Finset.mem_image.2 ⟨m.toNat, Finset.mem_range.2 (by omega), ?_⟩)
          push_cast
          rw [Int.toNat_of_nonneg hm]
        · rw [he _ (by omega), map_zero, zero_mul]
      · rw [map_zero, zero_mul]
    · rw [zero_mul]

theorem evalAdd_zero_seq {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] (Q : ℕ) (y : Ω) :
    evalAdd Q (0 : ℕ → K₀) y = 0 := by
  simp [evalAdd]

/-- **The row of `lem:row` contradicts the independence hypothesis** (proof of `prop:algind`, last
sentence): "Lemma `lem:row` gives a nonzero `B_λ`-relation among the `[x_j]` of one block, a
contradiction." -/
theorem row_contra (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M) (hG : IsNormalized G)
    (x : Fin G.n → Kst (Kb := Kb) U) (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (hind : ∀ (lam : Fin G.cd.ℓ) (e : G.Idx lam → ℕ → Kb),
      (∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e j)) →
      hgt (Fq := Fq) U M (∑ j, evalAdd (Fintype.card Fq) (e j) (x j.1)) = 0 → ∀ j, e j = 0)
    (h : Fin G.n) (P : Fin G.n → ℕ → Kb) (b : Polynomial Fq)
    (hP : ∀ j, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls h)) (P j)) (hb : b ≠ 0)
    (hPh : P h = phiAG (G.cd.ψ (G.cd.cls h)) b)
    (hPx : IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => embedL p w (Kst (Kb := Kb) U) (addSkew p w (P j))) x)
    (hblk : ∀ j, G.cd.cls j ≠ G.cd.cls h → P j = 0) : False := by
  classical
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := Fintype.one_lt_card (α := Fq); rw [hq, pow_zero] at this; exact absurd this (lt_irrefl _)
    · exact hw
  choose Nj hNj using fun j => (hP j).2.2.1
  set N₀ := Finset.univ.sup Nj
  set Sm := ∑ j, evalAdd (Fintype.card Fq) (P j) (x j) with hSm
  have htr : ∀ N, w * N₀ ≤ N →
      truncApplyRow (fun j => embedL p w (Kst (Kb := Kb) U) (addSkew p w (P j))) N x = Sm := by
    intro N hN
    unfold truncApplyRow
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq]
    exact truncApply_embedL_addSkew p w U hw (P j) N₀
      (fun i hi => hNj j i (lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ j)) hi)) N hN (x j)
  have h0 : hgt (Fq := Fq) U M Sm = 0 := by
    have := hPx.congr' (Filter.eventually_atTop.2 ⟨w * N₀, fun N hN => by rw [htr N hN]⟩)
    exact tendsto_const_nhds_iff.1 this
  set lam := G.cd.cls h
  have he : ∀ j : G.Idx lam, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (P j.1) := by
    intro j
    have := hP j.1
    rwa [j.2] at this
  have hsum : ∑ j : G.Idx lam, evalAdd (Fintype.card Fq) (P j.1) (x j.1) = Sm := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => G.cd.cls j = lam) (by simp)
      (fun j => evalAdd (Fintype.card Fq) (P j) (x j))]
    rw [hSm, Finset.sum_filter_of_ne]
    intro j _ hj
    by_contra hne
    exact hj (by rw [hblk j hne, evalAdd_zero_seq])
  have hzero := hind lam (fun j => P j.1) he (by rw [hsum]; exact h0) ⟨h, rfl⟩
  simp only at hzero
  have h00 := congrFun (hPh.symm.trans hzero) 0
  have hα : WeakZilberPink.Invariant.alpha (K := Kb) b = 0 :=
    (WeakZilberPink.Invariant.phiAG_zero (φ := G.cd.ψ lam) b).symm.trans h00
  apply hb
  unfold WeakZilberPink.Invariant.alpha at hα
  have h00 := hα
  rw [ map_eq_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))] at h00
  exact h00

/-- `σ ∈ Gal(k̄/K'')` as an element of `Gal(k̄/K)` for `K ≤ K''` (same underlying map). -/
def restrictGal {K K'' : IntermediateField (RatFunc Fq) Kb} (hKK : K ≤ K'') (σ : Kb ≃ₐ[K''] Kb) :
    Kb ≃ₐ[K] Kb :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun c => by
    have := σ.commutes ⟨c, hKK c.2⟩
    exact this

theorem restrictGal_apply {K K'' : IntermediateField (RatFunc Fq) Kb} (hKK : K ≤ K'')
    (σ : Kb ≃ₐ[K''] Kb) (c : Kb) : restrictGal hKK σ c = σ c := rfl

end Helpers

/-! ## `prop:algind` -/

/-- **`prop:algind` from the drafts.** -/
theorem algind_of_drafts (hTr : TruncMLHyp Fq Kb) (hSig : SigmaExtHyp Fq Kb)
    (hStab : StabilizerHyp Fq Kb) (hInt : IntertwinerHyp Fq Kb) (hRow : RowHyp Fq Kb)
    (hUnif : UniformizerHyp Fq Kb) : AlgindHyp Fq Kb := by
  intro p _ _ w U M G hZ hq hU hG hmax K hK Λ hΛ x hx hxh hind P hP hPx
  by_contra hP0
  -- "Suppose that a nontrivial relation exists."
  obtain ⟨t, d₀, α, hα, hαinj, a, ha, ha0, hrel⟩ :=
    exists_relation {c | c ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M c = 0} P hP hP0 x hPx
  have hKf : FiniteDimensional (RatFunc Fq) K := hK.1
  obtain ⟨t₀, ht₀, D, hD⟩ := exists_separating_taylor K hKf
  choose Zc hZc using hUnif G hG K hK
  obtain ⟨Y, c, hYc⟩ := hTr p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh
  obtain ⟨K'', hKK, hK'', hfix⟩ := exists_fixing_field U G K hKf D x t d₀ a
  have hS := hStab p w U M G hq hU hG hmax K hK t₀ ht₀ D hD Zc hZc Λ hΛ x hx hxh Y c hYc t d₀ α hα
    hαinj a ha ha0 hrel
  obtain ⟨hSI, hSQ⟩ := hS
  obtain ⟨Q, hQp, hQ0, hQ, hQS⟩ := exists_additive_vanishing p w U M G hq hU _ hSI
  -- "Lemma `lem:stabilizer` gives `Q(D_σ - 1)[x] = 0` for all `σ ∈ W''`."
  have hQσ : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x := by
    intro σ hσ
    have hσK : IsWeilDeg Fq (restrictGal hKK σ) 0 := hσ
    obtain ⟨σL, hσL⟩ := hSig p w U M hq hU K hKf t₀ ht₀ D hD (restrictGal hKK σ) hσK
    exact hSQ Q hQp hQ0 hQ hQS (restrictGal hKK σ) hσK σL hσL
      (hfix _ (fun c hc => σ.commutes ⟨c, hc⟩) σL hσL)
  have hQT := rows_stable p w U M G hInt hZ hq hU hG hmax K hK Zc hZc K'' hKK hK'' x hxh Q hQp
    hQ0 hQ hQσ
  obtain ⟨h, Pr, b, hPr, hb, hPh, hPx', hblk⟩ := hRow p w U M G hq hU hG hmax x hxh Q hQp hQ0 hQ hQT
  exact row_contra p w U M G hq hU hG x hxh hind h Pr b hPr hb hPh hPx' hblk

end

end ZilberPinkLowDim.Sec9Algind
