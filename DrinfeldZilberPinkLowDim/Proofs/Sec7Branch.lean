module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Infra.ConvLocal
public import DrinfeldZilberPinkLowDim.Infra.AlgSlice
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:branch` (Section 7 draft, `branch`)

`branch_proof` has the exact type of `ZilberPinkLowDim.Sec7Draft.branch`. It is reduced to
`branch_core` (a sub-germ `Γ''` of the branch `Γ'` whose projection `X = pr_z(Γ'')` has
`dim X ≥ 1` and `dim \overline{Ω_Λ(p_u(Γ''))}^{Zar} ≤ dim X`), which is proved here from:

* `alg_slice` (proved in `Infra/AlgSlice.lean` by prime avoidance): polynomials `L_1, …, L_k` through
  `y_σ` (in place of the manuscript's generic `N'`), `k ≤ b - 1`, cutting `Ȳ = Zar(Γ)` in
  dimension `≤ b - k` at `y_σ` and isolating `y_σ` in `Ȳ ∩ {Ω_Λ u = Ω_Λ u_σ} ∩ {L = 0}`;
* the local algebra of `convPS` in `Infra/ConvLocal.lean`: locality (proved), the variables
  generate the maximal ideal (proved), slicing `exists_prime_slice` and the fibre inequality
  `germDim_le_germDim_comap_inr` (both from Noetherianity), and `convPS_isNoetherianRing`
  (**sorried**).

* `germIdeal_ZR_le` (proved): the projection of a germ of `X ⊆ Ŵ` lies in `Z_R`.
* `omegaZar_le_germZarImage` (proved): on germs of `Ŵ` inside `{M' = M'_0}`,
  `ℓ_0(z) = Ω_Λ u`, so the Zariski closure of `ℓ_0(pr_z Γ'')` lies in that of `Ω_Λ(p_u Γ'')`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `Ω_Λ u` (row `r`) as a polynomial in the coordinates `(y, z)`. -/
def omegaFull (ch : Chart G) (P : PeriodData G Ki) (r : ch.RIdx) :
    MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki :=
  ∑ j, MvPolynomial.C (P.ω r.1 j) * MvPolynomial.X (Sum.inl (Sum.inr ⟨r.1, r.2, j⟩))

/-- Evaluation of a renamed series: `(rename e f)(x) = f(x ∘ e)`. -/
theorem evalPS_rename {K : Type*} [NormedField K] {σ τ : Type*} (e : σ ↪ τ)
    (f : MvPowerSeries σ K) (x : τ → K) :
    evalPS (MvPowerSeries.rename e f) x = evalPS f (x ∘ e) := by
  classical
  unfold evalPS
  rw [← (Finsupp.embDomain_injective e).tsum_eq]
  · refine tsum_congr fun m => ?_
    rw [MvPowerSeries.coeff_embDomain_rename, Finsupp.prod_embDomain]
    rfl
  · intro w hw
    by_contra hr
    apply hw
    have hr' : w ∉ Set.range (Finsupp.mapDomain e) := by
      rintro ⟨s, rfl⟩
      exact hr ⟨s, Finsupp.embDomain_eq_mapDomain e s⟩
    show MvPowerSeries.coeff w (MvPowerSeries.rename e f) * _ = 0
    rw [MvPowerSeries.coeff_rename_eq_zero _ _ hr', zero_mul]

/-- The projection to the `z`-coordinates of a germ of `X ⊆ Ŵ` lies in `Z_R`: a series vanishing
on `Z_R` near `z_σ`, renamed to the coordinates `(y, z)`, vanishes on `X` near `(y_σ, z_σ)`. -/
theorem germIdeal_ZR_le (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (yσ : ch.PIdx → Ki) (zσ : Fin G.n → Ki) (X : Set (ch.PIdx ⊕ Fin G.n → Ki))
    (hX : X ⊆ incid ch P V R) (𝔮 : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n)))
    (h𝔮 : germIdeal (pairPt ch yσ zσ) X ≤ 𝔮) :
    germIdeal zσ (ZR G V R) ≤ 𝔮.comap (renameConv (K := Ki) Function.Embedding.inr) := by
  rw [Rigid.germIdeal, Ideal.span_le]
  rintro g ⟨r, hr, hres, hv⟩
  apply h𝔮
  apply Ideal.subset_span
  refine ⟨r, hr, isRestricted_rename _ hres, fun w hw hwr => ?_⟩
  change evalPS (MvPowerSeries.rename Function.Embedding.inr (g : MvPowerSeries (Fin G.n) Ki))
    (w - pairPt ch yσ zσ) = 0
  rw [evalPS_rename]
  have h1 := hv (fun i => w (Sum.inr i)) (hX hw).1 (fun i => hwr (Sum.inr i))
  convert h1 using 2
  funext i
  simp [pairPt]

/-- On polynomials, `evalPS` is evaluation (any index type). -/
theorem branch_evalPS_coe_poly {K σ : Type*} [NormedField K] (Q : MvPolynomial σ K) (a : σ → K) :
    evalPS (Q : MvPowerSeries σ K) a = MvPolynomial.eval a Q := by
  classical
  unfold evalPS
  rw [tsum_eq_sum (s := Q.support) (fun m hm => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
    MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_coe]
  rfl

/-- A polynomial vanishing on `S`, recentred at `p`, lies in the germ ideal of `S` at `p` (any
index type). -/
theorem branch_polyGerm_mem_germIdeal {K σ : Type*} [NormedField K] [IsUltrametricDist K] (p : σ → K)
    (S : Set (σ → K)) (Q : MvPolynomial σ K) (hQ : ∀ x ∈ S, MvPolynomial.eval x Q = 0) :
    polyGerm p Q ∈ germIdeal p S := by
  apply Ideal.subset_span
  refine ⟨1, one_pos, MvPolynomial.isRestricted _ _, fun x hx _ => ?_⟩
  change evalPS ((MvPolynomial.aeval (fun i => MvPolynomial.C (p i) + MvPolynomial.X i) Q :
    MvPolynomial σ K) : MvPowerSeries σ K) (x - p) = 0
  rw [branch_evalPS_coe_poly, eval_aeval_polyMap]
  have hpm : WeakZilberPink.polyMap (fun i => MvPolynomial.C (p i) + MvPolynomial.X i) (x - p) =
      x := by funext i; simp [WeakZilberPink.polyMap]
  rw [hpm]
  exact hQ x hx

/-- Renaming commutes with recentring. -/
theorem renameConv_polyGerm {K σ τ : Type*} [NormedField K] [IsUltrametricDist K] (e : σ ↪ τ)
    (q : τ → K) (Q : MvPolynomial σ K) :
    renameConv e (polyGerm (q ∘ e) Q) = polyGerm q (MvPolynomial.rename e Q) := by
  apply Subtype.ext
  change MvPowerSeries.rename e ((MvPolynomial.aeval
      (fun i => MvPolynomial.C ((q ∘ e) i) + MvPolynomial.X i) Q : MvPolynomial σ K) :
        MvPowerSeries σ K) =
    ((MvPolynomial.aeval (fun i => MvPolynomial.C (q i) + MvPolynomial.X i)
      (MvPolynomial.rename e Q) : MvPolynomial τ K) : MvPowerSeries τ K)
  rw [MvPowerSeries.rename_coe, MvPolynomial.aeval_rename]
  congr 1
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  exact congrArg (fun g => MvPolynomial.aeval g Q) (funext fun i => by simp)

/-- Congruent substitutions give congruent values. -/
theorem aeval_sub_mem {K ι ρ S : Type*} [Field K] [CommRing S]
    (φ : MvPolynomial ι K →+* S) (I : Ideal S) (A B : ρ → MvPolynomial ι K)
    (hAB : ∀ r, φ (A r) - φ (B r) ∈ I) (Q : MvPolynomial ρ K) :
    φ (MvPolynomial.aeval A Q) - φ (MvPolynomial.aeval B Q) ∈ I := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    have := I.add_mem hp hq
    convert this using 1; ring
  | mul_X p r hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    have := I.add_mem (I.mul_mem_left (φ (MvPolynomial.aeval A p)) (hAB r))
      (I.mul_mem_right (φ (B r)) hp)
    convert this using 1; ring

/-- On a germ `𝔮` of `X ⊆ Ŵ` inside `{M' = M'_0}` (`M'_0 = M'(y_σ)`), `ℓ_0(z) = Ω_Λ u`, so a
polynomial vanishing on `Ω_Λ(p_u(𝔮))` vanishes on `ℓ_0(pr_z(𝔮))`. -/
theorem omegaZar_le_germZarImage (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb))
    (R : ℝ) (yσ : ch.PIdx → Ki) (zσ : Fin G.n → Ki) (X : Set (ch.PIdx ⊕ Fin G.n → Ki))
    (hX : X ⊆ incid ch P V R) (Γ : Ideal (convPS Ki ch.PIdx))
    (hΓM : germIdeal yσ {y | ∀ a : ch.MIdx, y (Sum.inl a) = yσ (Sum.inl a)} ≤ Γ)
    (𝔮 : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n))) (h𝔮 : 𝔮.IsPrime)
    (h𝔮X : germIdeal (pairPt ch yσ zσ) X ≤ 𝔮)
    (h𝔮Γ : Γ ≤ 𝔮.comap (renameConv (K := Ki) Function.Embedding.inl)) :
    (germZar (pairPt ch yσ zσ) 𝔮).comap (MvPolynomial.aeval (R := Ki) (omegaFull G ch P)).toRingHom ≤
      germZarImage zσ (𝔮.comap (renameConv (K := Ki) Function.Embedding.inr))
        (ch.rowPolys (ch.Mof P yσ)) := by
  classical
  intro Q hQ
  set w₀ := pairPt ch yσ zσ with hw₀
  have hQ' : polyGerm w₀ (MvPolynomial.aeval (omegaFull G ch P) Q) ∈ 𝔮 := hQ
  show polyGerm zσ (MvPolynomial.aeval (ch.rowPolys (ch.Mof P yσ)) Q) ∈
    𝔮.comap (renameConv (K := Ki) Function.Embedding.inr)
  rw [Ideal.mem_comap, show zσ = w₀ ∘ Function.Embedding.inr from rfl, renameConv_polyGerm,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  -- the `M'`-coordinates are fixed on `𝔮`
  have hM : ∀ a : ch.MIdx, polyGerm w₀ (MvPolynomial.X (Sum.inl (Sum.inl a)) -
      MvPolynomial.C (yσ (Sum.inl a))) ∈ 𝔮 := by
    intro a
    have h1 : polyGerm yσ (MvPolynomial.X (Sum.inl a) - MvPolynomial.C (yσ (Sum.inl a))) ∈ Γ :=
      hΓM (branch_polyGerm_mem_germIdeal yσ _ _ fun y hy => by simp [hy a])
    have h2 := h𝔮Γ h1
    rw [Ideal.mem_comap, show yσ = w₀ ∘ Function.Embedding.inl from rfl, renameConv_polyGerm]
      at h2
    simpa [hw₀, pairPt] using h2
  -- the incidence equations
  have hinc : ∀ r : ch.RIdx, polyGerm w₀ (MvPolynomial.X (Sum.inr (ch.piv r.1 r.2).1) +
      ∑ c : ch.NP r.1, (∑ j, MvPolynomial.C (algebraMap Kb Ki (P.ε r.1 j)) *
        MvPolynomial.X (Sum.inl (Sum.inl ⟨r.1, j, r.2, c⟩))) * MvPolynomial.X (Sum.inr c.1.1) -
      omegaFull G ch P r) ∈ 𝔮 := by
    intro r
    refine h𝔮X (branch_polyGerm_mem_germIdeal w₀ X _ fun w hw => ?_)
    have h := congrFun (hX hw).2 r
    simp only [Chart.rowEq, Chart.Mof, Chart.omegaMap, Chart.uOf] at h
    simp [omegaFull, h]
  apply (Ideal.Quotient.eq_zero_iff_mem).1
  have hsub := aeval_sub_mem (polyGerm w₀) 𝔮
    (fun r => MvPolynomial.rename Function.Embedding.inr (ch.rowPolys (ch.Mof P yσ) r))
    (omegaFull G ch P) (fun r => ?_) Q
  · rw [← Ideal.Quotient.eq] at hsub
    rw [show (fun i => MvPolynomial.rename Function.Embedding.inr (ch.rowPolys (ch.Mof P yσ) i)) =
      (fun r => MvPolynomial.rename Function.Embedding.inr (ch.rowPolys (ch.Mof P yσ) r)) from rfl,
      hsub, Ideal.Quotient.eq_zero_iff_mem]
    exact hQ'
  · rw [← map_sub]
    have hdiff : MvPolynomial.rename Function.Embedding.inr (ch.rowPolys (ch.Mof P yσ) r) -
        omegaFull G ch P r =
        (MvPolynomial.X (Sum.inr (ch.piv r.1 r.2).1) +
          ∑ c : ch.NP r.1, (∑ j, MvPolynomial.C (algebraMap Kb Ki (P.ε r.1 j)) *
            MvPolynomial.X (Sum.inl (Sum.inl ⟨r.1, j, r.2, c⟩))) * MvPolynomial.X (Sum.inr c.1.1) -
          omegaFull G ch P r) -
        ∑ c : ch.NP r.1, ∑ j, MvPolynomial.C (algebraMap Kb Ki (P.ε r.1 j)) *
          (MvPolynomial.X (Sum.inl (Sum.inl ⟨r.1, j, r.2, c⟩)) -
            MvPolynomial.C (yσ (Sum.inl ⟨r.1, j, r.2, c⟩))) * MvPolynomial.X (Sum.inr c.1.1) := by
      simp only [Chart.rowPolys, Chart.Mof, map_add, map_sum, map_mul, MvPolynomial.rename_X,
        MvPolynomial.rename_C, Function.Embedding.inr_apply, map_sum, Finset.sum_mul, mul_sub,
        sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hdiff, map_sub]
    refine 𝔮.sub_mem (hinc r) ?_
    rw [map_sum]
    refine 𝔮.sum_mem fun c _ => ?_
    rw [map_sum]
    refine 𝔮.sum_mem fun j _ => ?_
    rw [map_mul, map_mul]
    exact 𝔮.mul_mem_right _ (𝔮.mul_mem_left _ (hM _))

/-! ### The core of `lem:branch`

The manuscript's proof, with the generic linear subspace `N'` replaced by polynomials `L_1, …, L_k`
through `y_σ` chosen by prime avoidance (`alg_slice`):

1. `alg_slice` (algebra in `K[y]`): with `Ȳ = Zar(Γ)` (prime `P`, dimension `b`) and the fibre
   `F = Ȳ ∩ {Ω_Λ u = Ω_Λ u_σ}` (proper, as `Ω_Λ` is nonconstant on `Γ`), there are `k ≤ b - 1`
   polynomials `L_i` through `y_σ` such that every irreducible subvariety of `Ȳ ∩ {L = 0}` through
   `y_σ` has dimension `≤ b - k`, and `y_σ` is isolated in `F ∩ {L = 0}` (some `h` with
   `h(y_σ) ≠ 0` has `h · (y - y_σ)^N ⊆ I(Ȳ) + (L) + (Ω_Λ u - Ω_Λ u_σ)`).
2. `exists_prime_slice`: a component `𝔮` of `Γ' ∩ {L = 0}` of dimension `≥ b - k ≥ 1`.
3. On `𝔮`, `Ω_Λ u = ℓ_0(z)`, so the `y`-coordinates are nilpotent modulo `𝔮` and the
   `z`-coordinates, and `germDim_le_germDim_comap_inr` gives `dim 𝔮 ≤ dim pr_z(𝔮)`.
4. `dim Zar(Ω_Λ(𝔮)) ≤ dim Zar(p_y(𝔮)) ≤ b - k` (step 1, transcendence degrees).
-/

/-- **Choice of the slice** (algebra; see the section docstring, step 1; proved in
`Infra/AlgSlice.lean`). -/
theorem alg_slice {k : Type*} [Field k] {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (P : Ideal (MvPolynomial ι k)) [P.IsPrime] (y : ι → k) (b : ℕ) (hb : 1 ≤ b)
    (hPdim : ringKrullDim (MvPolynomial ι k ⧸ P) = b)
    (hPy : ∀ Q ∈ P, MvPolynomial.eval y Q = 0)
    (F : ρ → MvPolynomial ι k) (hFy : ∀ r, MvPolynomial.eval y (F r) = 0) (hF : ∃ r, F r ∉ P) :
    ∃ (c : ℕ) (L : Fin c → MvPolynomial ι k), c + 1 ≤ b ∧ (∀ i, MvPolynomial.eval y (L i) = 0) ∧
      (∀ Q : Ideal (MvPolynomial ι k), Q.IsPrime → P ≤ Q → (∀ i, L i ∈ Q) →
        (∀ g ∈ Q, MvPolynomial.eval y g = 0) →
          ringKrullDim (MvPolynomial ι k ⧸ Q) ≤ (((b - c : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
      ∃ (h : MvPolynomial ι k) (N : ℕ), MvPolynomial.eval y h ≠ 0 ∧
        ∀ i : ι, h * (MvPolynomial.X i - MvPolynomial.C (y i)) ^ N ∈
          P ⊔ Ideal.span (Set.range L) ⊔ Ideal.span (Set.range F) := by
  exact AlgSlice.alg_slice_proof P y b hb hPdim hPy F hFy hF

/-- The image of a prime under a polynomial map has Zariski closure of dimension at most that of
the source: `dim k[ρ]/ψ⁻¹(Q) ≤ dim k[ι]/Q`. -/
theorem ringKrullDim_quotient_comap_le {k : Type*} [Field k] {ι ρ : Type} [Finite ι] [Finite ρ]
    (ψ : MvPolynomial ρ k →ₐ[k] MvPolynomial ι k) (Q : Ideal (MvPolynomial ι k)) [Q.IsPrime] :
    ringKrullDim (MvPolynomial ρ k ⧸ Q.comap ψ) ≤ ringKrullDim (MvPolynomial ι k ⧸ Q) := by
  haveI : (Q.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  let φ : (MvPolynomial ρ k ⧸ Q.comap ψ) →ₐ[k] (MvPolynomial ι k ⧸ Q) :=
    Ideal.quotientMapₐ Q ψ le_rfl
  have hφ : Function.Injective φ := Ideal.quotientMap_injective
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k, TauCeti.ringKrullDim_eq_toNat_trdeg k]
  have h1 := trdeg_le_of_injective φ hφ
  have h2 := trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial ι k ⧸ Q)
  exact_mod_cast Cardinal.toNat_le_toNat h1 h2

/-- The constant term of `P(p + X)` is `P(p)`. -/
theorem constantCoeff_polyGerm {σ : Type*} (p : σ → Ki) (Q : MvPolynomial σ Ki) :
    MvPowerSeries.constantCoeff ((polyGerm p Q : convPS Ki σ) : MvPowerSeries σ Ki) =
      MvPolynomial.eval p Q := by
  rw [← evalPS_zero]
  change evalPS ((MvPolynomial.aeval (fun i => MvPolynomial.C (p i) + MvPolynomial.X i) Q :
    MvPolynomial σ Ki) : MvPowerSeries σ Ki) 0 = _
  rw [branch_evalPS_coe_poly, eval_aeval_polyMap]
  have hpm : WeakZilberPink.polyMap (fun i => MvPolynomial.C (p i) + MvPolynomial.X i)
      (0 : σ → Ki) = p := by funext i; simp [WeakZilberPink.polyMap]
  rw [hpm]

/-- The centred coordinate `X_i - p_i`, recentred at `p`, is the variable `X_i`. -/
theorem polyGerm_X_sub_C {σ : Type*} (p : σ → Ki) (i : σ) :
    polyGerm p (MvPolynomial.X i - MvPolynomial.C (p i)) = convX (K := Ki) i := by
  apply Subtype.ext
  simp [polyGerm, convX]

/-- Renaming a variable. -/
theorem renameConv_convX {σ τ : Type*} (e : σ ↪ τ) (i : σ) :
    renameConv e (convX (K := Ki) i) = convX (e i) := by
  apply Subtype.ext
  change MvPowerSeries.rename e ((MvPolynomial.X i : MvPolynomial σ Ki) : MvPowerSeries σ Ki) = _
  rw [MvPowerSeries.rename_coe, MvPolynomial.rename_X]
  rfl

/-- On a germ `𝔮` of `X ⊆ Ŵ` inside `{M' = M'_0}`, `ℓ_0(z) ≡ Ω_Λ u` modulo `𝔮`. -/
theorem rowPolys_sub_omegaFull_mem (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb))
    (R : ℝ) (yσ : ch.PIdx → Ki) (zσ : Fin G.n → Ki) (X : Set (ch.PIdx ⊕ Fin G.n → Ki))
    (hX : X ⊆ incid ch P V R) (Γ : Ideal (convPS Ki ch.PIdx))
    (hΓM : germIdeal yσ {y | ∀ a : ch.MIdx, y (Sum.inl a) = yσ (Sum.inl a)} ≤ Γ)
    (𝔮 : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n)))
    (h𝔮X : germIdeal (pairPt ch yσ zσ) X ≤ 𝔮)
    (h𝔮Γ : Γ ≤ 𝔮.comap (renameConv (K := Ki) Function.Embedding.inl)) (r : ch.RIdx) :
    polyGerm (pairPt ch yσ zσ)
        (MvPolynomial.rename Function.Embedding.inr (ch.rowPolys (ch.Mof P yσ) r)) -
      polyGerm (pairPt ch yσ zσ) (omegaFull G ch P r) ∈ 𝔮 := by
  classical
  set w₀ := pairPt ch yσ zσ with hw₀
  have hM : ∀ a : ch.MIdx, polyGerm w₀ (MvPolynomial.X (Sum.inl (Sum.inl a)) -
      MvPolynomial.C (yσ (Sum.inl a))) ∈ 𝔮 := by
    intro a
    have h1 : polyGerm yσ (MvPolynomial.X (Sum.inl a) - MvPolynomial.C (yσ (Sum.inl a))) ∈ Γ :=
      hΓM (branch_polyGerm_mem_germIdeal yσ _ _ fun y hy => by simp [hy a])
    have h2 := h𝔮Γ h1
    rw [Ideal.mem_comap, show yσ = w₀ ∘ Function.Embedding.inl from rfl, renameConv_polyGerm]
      at h2
    simpa [hw₀, pairPt] using h2
  have hinc : polyGerm w₀ (MvPolynomial.X (Sum.inr (ch.piv r.1 r.2).1) +
      ∑ c : ch.NP r.1, (∑ j, MvPolynomial.C (algebraMap Kb Ki (P.ε r.1 j)) *
        MvPolynomial.X (Sum.inl (Sum.inl ⟨r.1, j, r.2, c⟩))) * MvPolynomial.X (Sum.inr c.1.1) -
      omegaFull G ch P r) ∈ 𝔮 := by
    refine h𝔮X (branch_polyGerm_mem_germIdeal w₀ X _ fun w hw => ?_)
    have h := congrFun (hX hw).2 r
    simp only [Chart.rowEq, Chart.Mof, Chart.omegaMap, Chart.uOf] at h
    simp [omegaFull, h]
  rw [← map_sub]
  have hdiff : MvPolynomial.rename Function.Embedding.inr (ch.rowPolys (ch.Mof P yσ) r) -
      omegaFull G ch P r =
      (MvPolynomial.X (Sum.inr (ch.piv r.1 r.2).1) +
        ∑ c : ch.NP r.1, (∑ j, MvPolynomial.C (algebraMap Kb Ki (P.ε r.1 j)) *
          MvPolynomial.X (Sum.inl (Sum.inl ⟨r.1, j, r.2, c⟩))) * MvPolynomial.X (Sum.inr c.1.1) -
        omegaFull G ch P r) -
      ∑ c : ch.NP r.1, ∑ j, MvPolynomial.C (algebraMap Kb Ki (P.ε r.1 j)) *
        (MvPolynomial.X (Sum.inl (Sum.inl ⟨r.1, j, r.2, c⟩)) -
          MvPolynomial.C (yσ (Sum.inl ⟨r.1, j, r.2, c⟩))) * MvPolynomial.X (Sum.inr c.1.1) := by
    simp only [Chart.rowPolys, Chart.Mof, map_add, map_sum, map_mul, MvPolynomial.rename_X,
      MvPolynomial.rename_C, Function.Embedding.inr_apply, map_sum, Finset.sum_mul, mul_sub,
      sub_mul, Finset.sum_sub_distrib]
    ring
  rw [hdiff, map_sub]
  refine 𝔮.sub_mem hinc ?_
  rw [map_sum]
  refine 𝔮.sum_mem fun c _ => ?_
  rw [map_sum]
  refine 𝔮.sum_mem fun j _ => ?_
  rw [map_mul, map_mul]
  exact 𝔮.mul_mem_right _ (𝔮.mul_mem_left _ (hM _))

/-- **The core of `lem:branch`** (see the section docstring). -/
theorem branch_core (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (yσ : ch.PIdx → Ki) (zσ : Fin G.n → Ki) (X : Set (ch.PIdx ⊕ Fin G.n → Ki))
    (hX : X ⊆ incid ch P V R) (hxX : pairPt ch yσ zσ ∈ X) (Γ : Ideal (convPS Ki ch.PIdx))
    (hΓ : Γ.IsPrime) (b : ℕ) (hb : 1 ≤ b) (hΓdim : germDim Γ = b)
    (hΓzar : ringKrullDim (MvPolynomial ch.PIdx Ki ⧸ germZar yσ Γ) = b)
    (hΓM : germIdeal yσ {y | ∀ a : ch.MIdx, y (Sum.inl a) = yσ (Sum.inl a)} ≤ Γ)
    (hΓΩ : ∃ r, polyGerm yσ (ch.omegaPoly P (ch.uOf yσ) r) ∉ Γ)
    (Γ' : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n))) (hΓ' : Γ'.IsPrime)
    (hΓ'X : germIdeal (pairPt ch yσ zσ) X ≤ Γ')
    (hΓ'Γ : Γ'.comap (renameConv (K := Ki) Function.Embedding.inl) = Γ)
    (hΓ'dim : germDim Γ' = b) :
    ∃ 𝔮 : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n)), 𝔮.IsPrime ∧ Γ' ≤ 𝔮 ∧
      1 ≤ germDim (𝔮.comap (renameConv (K := Ki) Function.Embedding.inr)) ∧
      ringKrullDim (MvPolynomial ch.RIdx Ki ⧸
          (germZar (pairPt ch yσ zσ) 𝔮).comap (MvPolynomial.aeval (R := Ki) (omegaFull G ch P)).toRingHom) ≤
        germDim (𝔮.comap (renameConv (K := Ki) Function.Embedding.inr)) := by
  classical
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI := hΓ
  haveI := hΓ'
  haveI := convPS_isLocalRing (K := Ki) (σ := ch.PIdx)
  set w₀ := pairPt ch yσ zσ with hw₀
  have hw₀l : yσ = w₀ ∘ Function.Embedding.inl := rfl
  have hw₀r : zσ = w₀ ∘ Function.Embedding.inr := rfl
  -- step 1: the algebraic slice
  set Pz := germZar yσ Γ with hPz
  haveI : Pz.IsPrime := Ideal.comap_isPrime _ _
  have hPy : ∀ Q ∈ Pz, MvPolynomial.eval yσ Q = 0 := fun Q hQ => by
    rw [← constantCoeff_polyGerm]
    exact constantCoeff_eq_zero_of_mem_prime (𝔭 := Γ) hQ
  have hFy : ∀ r, MvPolynomial.eval yσ (ch.omegaPoly P (ch.uOf yσ) r) = 0 := fun r => by
    simp [Chart.omegaPoly, Chart.uOf]
  obtain ⟨c, L, hcb, hLy, hdimQ, h, N, hh, hmem⟩ := alg_slice Pz yσ b hb hΓzar hPy
    (ch.omegaPoly P (ch.uOf yσ)) hFy (by
      obtain ⟨r, hr⟩ := hΓΩ
      exact ⟨r, hr⟩)
  -- step 2: the analytic slice
  let g : Fin c → convPS Ki (ch.PIdx ⊕ Fin G.n) := fun i =>
    polyGerm w₀ (MvPolynomial.rename Function.Embedding.inl (L i))
  have hgr : ∀ i, g i = renameConv Function.Embedding.inl (polyGerm yσ (L i)) := fun i => by
    rw [hw₀l, renameConv_polyGerm]
  have hg0 : ∀ i, MvPowerSeries.constantCoeff
      (g i : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) = 0 := fun i => by
    simp only [g, constantCoeff_polyGerm, MvPolynomial.eval_rename]
    exact hLy i
  obtain ⟨𝔮, h𝔮, hΓ'𝔮, hg𝔮, hdim𝔮⟩ := exists_prime_slice Γ' b hΓ'dim c g hg0
  haveI := h𝔮
  have h𝔮X : germIdeal w₀ X ≤ 𝔮 := hΓ'X.trans hΓ'𝔮
  have h𝔮Γ : Γ ≤ 𝔮.comap (renameConv (K := Ki) Function.Embedding.inl) :=
    hΓ'Γ ▸ Ideal.comap_mono hΓ'𝔮
  -- step 3: the fibre inequality
  set Zs : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n)) :=
    Ideal.span (Set.range fun j : Fin G.n => convX (K := Ki) (Sum.inr j)) with hZs
  have hZimg : ∀ f : convPS Ki (Fin G.n), MvPowerSeries.constantCoeff
      (f : MvPowerSeries (Fin G.n) Ki) = 0 → renameConv Function.Embedding.inr f ∈ Zs := by
    intro f hf
    have h1 := convPS_mem_span_X f hf
    have h2 : renameConv (K := Ki) (Function.Embedding.inr (α := ch.PIdx) (β := Fin G.n)) f ∈
        (Ideal.span (Set.range (convX (K := Ki) (σ := Fin G.n)))).map
          (renameConv (K := Ki) (Function.Embedding.inr (α := ch.PIdx) (β := Fin G.n))) :=
      Ideal.mem_map_of_mem _ h1
    refine (Ideal.map_le_iff_le_comap.mpr ?_) h2
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, renameConv_convX]
    exact Ideal.subset_span ⟨j, rfl⟩
  let Φ : MvPolynomial ch.PIdx Ki →+* convPS Ki (ch.PIdx ⊕ Fin G.n) :=
    (polyGerm w₀).comp (MvPolynomial.rename (R := Ki) Function.Embedding.inl).toRingHom
  have hΦ : ∀ Q, Φ Q = renameConv Function.Embedding.inl (polyGerm yσ Q) := fun Q => by
    show polyGerm w₀ (MvPolynomial.rename _ Q) = _
    rw [hw₀l, renameConv_polyGerm]
  have hmap : (Pz ⊔ Ideal.span (Set.range L) ⊔
      Ideal.span (Set.range (ch.omegaPoly P (ch.uOf yσ)))).map Φ ≤ 𝔮 ⊔ Zs := by
    rw [Ideal.map_le_iff_le_comap]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro Q hQ
      rw [Ideal.mem_comap, hΦ]
      exact Ideal.mem_sup_left (h𝔮Γ hQ)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_sup_left (hg𝔮 i)
    · rw [Ideal.span_le]
      rintro _ ⟨r, rfl⟩
      show Φ (ch.omegaPoly P (ch.uOf yσ) r) ∈ 𝔮 ⊔ Zs
      set c0 := ch.omegaMap P (ch.uOf yσ) r with hc0
      have hrename : MvPolynomial.rename Function.Embedding.inl (ch.omegaPoly P (ch.uOf yσ) r) =
          omegaFull G ch P r - MvPolynomial.C c0 := by
        simp only [Chart.omegaPoly, omegaFull, hc0, Chart.omegaMap, Chart.uOf, map_sum, map_mul,
          map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X, mul_sub, Finset.sum_sub_distrib]
        rfl
      have hpt := congrFun (hX hxX).2 r
      have hc0' : c0 = MvPolynomial.eval zσ (ch.rowPolys (ch.Mof P yσ) r) := by
        rw [hc0, ← show ch.rowEq (ch.Mof P yσ) zσ r = ch.omegaMap P (ch.uOf yσ) r from hpt]
        simp [Chart.rowEq, Chart.rowPolys]
      have hA := rowPolys_sub_omegaFull_mem G ch P V R yσ zσ X hX Γ hΓM 𝔮 h𝔮X h𝔮Γ r
      have hB : polyGerm w₀ (MvPolynomial.rename Function.Embedding.inr
          (ch.rowPolys (ch.Mof P yσ) r)) - polyGerm w₀ (MvPolynomial.C c0) ∈ Zs := by
        rw [← map_sub, show (MvPolynomial.C c0 : MvPolynomial (ch.PIdx ⊕ Fin G.n) Ki) =
          MvPolynomial.rename Function.Embedding.inr (MvPolynomial.C c0) by simp, ← map_sub,
          ← renameConv_polyGerm]
        refine hZimg _ ?_
        rw [constantCoeff_polyGerm, map_sub, MvPolynomial.eval_C, hc0']
        exact sub_self _
      have : Φ (ch.omegaPoly P (ch.uOf yσ) r) =
          (polyGerm w₀ (MvPolynomial.rename Function.Embedding.inr
            (ch.rowPolys (ch.Mof P yσ) r)) - polyGerm w₀ (MvPolynomial.C c0)) -
          (polyGerm w₀ (MvPolynomial.rename Function.Embedding.inr
            (ch.rowPolys (ch.Mof P yσ) r)) - polyGerm w₀ (omegaFull G ch P r)) := by
        show polyGerm w₀ (MvPolynomial.rename _ _) = _
        rw [hrename, map_sub]
        ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_sup_right hB) (Ideal.mem_sup_left hA)
  have hfib : ∀ i : ch.PIdx, convX (K := Ki) (Sum.inl i) ^ N ∈ 𝔮 ⊔ Zs := by
    intro i
    have h1 := hmap (Ideal.mem_map_of_mem Φ (hmem i))
    rw [map_mul, map_pow] at h1
    have hu : IsUnit (Φ h) := by
      refine convPS_isUnit_of_constantCoeff_ne_zero _ ?_
      show MvPowerSeries.constantCoeff ((polyGerm w₀ (MvPolynomial.rename
        (Function.Embedding.inl : ch.PIdx ↪ ch.PIdx ⊕ Fin G.n) h) :
        convPS Ki (ch.PIdx ⊕ Fin G.n)) : MvPowerSeries (ch.PIdx ⊕ Fin G.n) Ki) ≠ 0
      rw [constantCoeff_polyGerm, MvPolynomial.eval_rename]
      exact hh
    have hX' : Φ (MvPolynomial.X i - MvPolynomial.C (yσ i)) = convX (Sum.inl i) := by
      show polyGerm w₀ (MvPolynomial.rename _ _) = _
      rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
      exact polyGerm_X_sub_C w₀ (Sum.inl i)
    rw [hX'] at h1
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    have := Ideal.mul_mem_left _ v h1
    rwa [← mul_assoc, hv, one_mul] at this
  have hfibre := germDim_le_germDim_comap_inr 𝔮 N hfib
  -- step 4: the Zariski closure of `Ω_Λ(𝔮)`
  set Qy := germZar yσ (𝔮.comap (renameConv (K := Ki) Function.Embedding.inl)) with hQy
  haveI : (𝔮.comap (renameConv (K := Ki) Function.Embedding.inl)).IsPrime :=
    Ideal.comap_isPrime _ _
  haveI : Qy.IsPrime := Ideal.comap_isPrime _ _
  have hQdim : ringKrullDim (MvPolynomial ch.PIdx Ki ⧸ Qy) ≤ (((b - c : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    refine hdimQ Qy inferInstance (Ideal.comap_mono h𝔮Γ) (fun i => ?_) (fun Q hQ => ?_)
    · show polyGerm yσ (L i) ∈ 𝔮.comap _
      rw [Ideal.mem_comap, ← hgr]
      exact hg𝔮 i
    · rw [← constantCoeff_polyGerm]
      exact constantCoeff_eq_zero_of_mem_prime
        (𝔭 := 𝔮.comap (renameConv (K := Ki) Function.Embedding.inl)) hQ
  let Ωy : ch.RIdx → MvPolynomial ch.PIdx Ki := fun r =>
    ∑ j, MvPolynomial.C (P.ω r.1 j) * MvPolynomial.X (Sum.inr ⟨r.1, r.2, j⟩)
  have hΩ : (germZar w₀ 𝔮).comap (MvPolynomial.aeval (R := Ki) (omegaFull G ch P)).toRingHom =
      Qy.comap (MvPolynomial.aeval (R := Ki) Ωy).toRingHom := by
    have hcomp : (MvPolynomial.aeval (R := Ki) (omegaFull G ch P)) =
        (MvPolynomial.rename (R := Ki) Function.Embedding.inl).comp (MvPolynomial.aeval Ωy) := by
      apply MvPolynomial.algHom_ext
      intro r
      simp [Ωy, omegaFull, map_sum]
    ext Q
    simp only [Ideal.mem_comap, germZar, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp,
      AlgHom.comp_apply]
    rw [← renameConv_polyGerm]
    rfl
  have hΩdim : ringKrullDim (MvPolynomial ch.RIdx Ki ⧸
      (germZar w₀ 𝔮).comap (MvPolynomial.aeval (R := Ki) (omegaFull G ch P)).toRingHom) ≤
      (((b - c : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hΩ]
    exact (ringKrullDim_quotient_comap_le (MvPolynomial.aeval Ωy) Qy).trans hQdim
  have hbc : (1 : WithBot ℕ∞) ≤ (((b - c : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ b - c)
  refine ⟨𝔮, h𝔮, hΓ'𝔮, (hbc.trans hdim𝔮).trans hfibre, hΩdim.trans (hdim𝔮.trans hfibre)⟩

/-- **lem:branch**, exact type of `ZilberPinkLowDim.Sec7Draft.branch` (modulo the sorried
helper `branch_core`). -/
theorem branch_proof (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (yσ : ch.PIdx → Ki) (zσ : Fin G.n → Ki) (X : Set (ch.PIdx ⊕ Fin G.n → Ki))
    (hX : X ⊆ incid ch P V R) (hxX : pairPt ch yσ zσ ∈ X) (Γ : Ideal (convPS Ki ch.PIdx))
    (hΓ : Γ.IsPrime) (b : ℕ) (hb : 1 ≤ b) (hΓdim : germDim Γ = b)
    (hΓzar : ringKrullDim (MvPolynomial ch.PIdx Ki ⧸ germZar yσ Γ) = b)
    (hΓM : germIdeal yσ {y | ∀ a : ch.MIdx, y (Sum.inl a) = yσ (Sum.inl a)} ≤ Γ)
    (hΓΩ : ∃ r, polyGerm yσ (ch.omegaPoly P (ch.uOf yσ) r) ∉ Γ)
    (Γ' : Ideal (convPS Ki (ch.PIdx ⊕ Fin G.n))) (hΓ' : Γ'.IsPrime)
    (hΓ'X : germIdeal (pairPt ch yσ zσ) X ≤ Γ')
    (hΓ'Γ : Γ'.comap (renameConv (K := Ki) Function.Embedding.inl) = Γ)
    (hΓ'dim : germDim Γ' = b) :
    ∃ 𝔭 : Ideal (convPS Ki (Fin G.n)), 𝔭.IsPrime ∧ germIdeal zσ (ZR G V R) ≤ 𝔭 ∧
      1 ≤ germDim 𝔭 ∧
      ringKrullDim (MvPolynomial ch.RIdx Ki ⧸ germZarImage zσ 𝔭 (ch.rowPolys (ch.Mof P yσ))) ≤
        germDim 𝔭 := by
  obtain ⟨𝔮, h𝔮, hΓ'𝔮, h1, h2⟩ := branch_core G ch P V R yσ zσ X hX hxX Γ hΓ b hb hΓdim hΓzar
    hΓM hΓΩ Γ' hΓ' hΓ'X hΓ'Γ hΓ'dim
  have h𝔮X : germIdeal (pairPt ch yσ zσ) X ≤ 𝔮 := hΓ'X.trans hΓ'𝔮
  have h𝔮Γ : Γ ≤ 𝔮.comap (renameConv (K := Ki) Function.Embedding.inl) :=
    hΓ'Γ ▸ Ideal.comap_mono hΓ'𝔮
  refine ⟨𝔮.comap (renameConv (K := Ki) Function.Embedding.inr), Ideal.comap_isPrime _ _,
    germIdeal_ZR_le G ch P V R yσ zσ X hX 𝔮 h𝔮X, h1, le_trans ?_ h2⟩
  have hle := omegaZar_le_germZarImage G ch P V R yσ zσ X hX Γ hΓM 𝔮 h𝔮 h𝔮X h𝔮Γ
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)

end

end ZilberPinkLowDim.Sec7Proofs
