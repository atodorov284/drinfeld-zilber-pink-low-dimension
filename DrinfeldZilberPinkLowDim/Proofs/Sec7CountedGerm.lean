module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Infra.RigidRename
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
# Step 1 of `prop:leaf`: the germ `Γ` of a counted point (`counted_germ_proof`)

For a counted parameter point `y_σ = (M'_0, u)` with `u ∈ V(𝔔)` (`IsCountedOn`), we build the germ
`Γ` of `𝒮_j` at `y_σ` used in the proof of `prop:leaf` (AUDIT1 §2.5):

1. a germ component `𝔭` of `V(𝔔)` at `u` of dimension `b` (`exists_germ_component'`);
2. `Γ = 𝔭` pushed into the parameter coordinates over `M' = M'_0` (contraction along `killConv`,
   which sets the centred `M'`-coordinates to `0`); it lies in `𝒮_j` and in `{M' = M'_0}`, and has
   dimension `b`;
3. its Zariski closure: `germZar Γ` is the contraction of `germZar 𝔭` along `M' ↦ M'_0`, and
   `germZar 𝔭 = I(V(𝔔)) = I(Z)` because `I(V(𝔔)) ⊆ germZar 𝔭` are primes with
   `dim ≥ b = dim` (`germDim_le_zar'`, `isPrime_vanishingIdeal_anSetAt`, and the dimension formula
   of Tau Ceti `Ideal.height_add_ringKrullDim_quotient_of_finiteType`).

Helpers `exists_germ_component'`, `germDim_le_zar'`, `isPrime_vanishingIdeal_anSetAt`: the
versions of `Rigid.exists_germ_component`, `Rigid.germDim_le_zar`,
`Rigid.isIrred_zarClosure_anZeroAt` for an arbitrary finite index type, proved in
`ZilberPinkLowDim.Infra.RigidRename` by renaming the coordinates along `σ ≃ Fin (card σ)`
(`exists_germ_component'` still rests on `Rigid.germDim_of_mem_minimalPrimes_germIdeal`).
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

section General

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- On a polynomial, `evalPS` is polynomial evaluation (any index type). -/
theorem evalPS_coe_poly {σ : Type*} (P : MvPolynomial σ K) (a : σ → K) :
    evalPS (P : MvPowerSeries σ K) a = MvPolynomial.eval a P := by
  unfold evalPS
  rw [tsum_eq_sum (s := P.support) (fun e he => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp he, zero_mul]),
    MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_coe]
  rfl

theorem polyGerm_mem_germIdeal' {σ : Type*} (p : σ → K) (S : Set (σ → K))
    (P : MvPolynomial σ K) (hP : ∀ x ∈ S, MvPolynomial.eval x P = 0) :
    polyGerm p P ∈ germIdeal p S := by
  apply Ideal.subset_span
  refine ⟨1, one_pos, MvPolynomial.isRestricted _ _, fun x hx _ => ?_⟩
  change evalPS ((MvPolynomial.aeval (fun i => MvPolynomial.C (p i) + MvPolynomial.X i) P :
    MvPolynomial σ K) : MvPowerSeries σ K) (x - p) = 0
  rw [evalPS_coe_poly, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  convert hP x hx using 1
  rw [← MvPolynomial.eval₂_id]
  congr 1
  · ext a
    simp
  · funext i
    simp

theorem vanishingIdeal_le_germZar' {σ : Type*} (p : σ → K) (S : Set (σ → K))
    (𝔭 : Ideal (convPS K σ)) (h : germIdeal p S ≤ 𝔭) :
    MvPolynomial.vanishingIdeal K S ≤ germZar p 𝔭 := fun P hP =>
  h (polyGerm_mem_germIdeal' p S P fun x hx => (MvPolynomial.mem_vanishingIdeal_iff.mp hP) x hx)

/-- Evaluating after killing the coordinates `inl` is evaluating at `(0, a)`. -/
theorem evalPS_killCompl_inr {α β : Type*} (g : MvPowerSeries (α ⊕ β) K) (a : β → K) :
    evalPS (MvPowerSeries.killCompl (Function.Embedding.inr (α := α) (β := β)) g) a =
      evalPS g (Sum.elim (0 : α → K) a) := by
  classical
  unfold evalPS
  set F : ((α ⊕ β) →₀ ℕ) → K := fun m =>
    MvPowerSeries.coeff m g * m.prod (fun i k => Sum.elim (0 : α → K) a i ^ k)
  have hsupp : Function.support F ⊆
      Set.range (Finsupp.embDomain (Function.Embedding.inr (α := α) (β := β))) := by
    intro m hm
    by_contra hnot
    apply hm
    have : ∃ j : α, m (Sum.inl j) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnot
      refine ⟨m.comapDomain (Function.Embedding.inr (α := α) (β := β))
        (Function.Embedding.inr (α := α) (β := β)).injective.injOn,
        Finsupp.embDomain_comapDomain ?_⟩
      intro i hi
      cases i with
      | inl j => exact absurd (hall j) (Finsupp.mem_support_iff.mp hi)
      | inr b => exact ⟨b, rfl⟩
    obtain ⟨j, hj⟩ := this
    change MvPowerSeries.coeff m g * m.prod (fun i k => Sum.elim (0 : α → K) a i ^ k) = 0
    rw [Finsupp.prod, Finset.prod_eq_zero (i := Sum.inl j) (Finsupp.mem_support_iff.mpr hj)
      (by rw [Sum.elim_inl, Pi.zero_apply, zero_pow hj]), mul_zero]
  refine Eq.trans ?_
    ((Finsupp.embDomain_injective (Function.Embedding.inr (α := α) (β := β))).tsum_eq hsupp)
  refine tsum_congr fun n => ?_
  change _ = MvPowerSeries.coeff _ g * (Finsupp.embDomain _ n).prod
    (fun i k => Sum.elim (0 : α → K) a i ^ k)
  rw [MvPowerSeries.coeff_killCompl, Finsupp.prod_embDomain]
  rfl

end General

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `Rigid.exists_germ_component` for any finite index type. -/
theorem exists_germ_component' [CompleteSpace Ki] [IsAlgClosed Ki]
    (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    (hρ : IsRadius Ki ρ) (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))
    (h𝔔 : 𝔔.IsPrime) (p : σ → Ki)
    (hp : p ∈ anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)))) :
    ∃ 𝔭 : Ideal (convPS Ki σ), 𝔭.IsPrime ∧
      germIdeal p (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring
        (R := Ki) ρ)))) ≤ 𝔭 ∧
      germDim 𝔭 = ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) :=
  exists_germ_component_fintype hKi c ρ hρ 𝔔 h𝔔 p hp

/-- `Rigid.germDim_le_zar` for any finite index type. -/
theorem germDim_le_zar' [CompleteSpace Ki] (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type}
    [Fintype σ] (p : σ → Ki) (𝔭 : Ideal (convPS Ki σ))
    (h𝔭 : 𝔭.IsPrime) : germDim 𝔭 ≤ ringKrullDim (MvPolynomial σ Ki ⧸ germZar p 𝔭) :=
  germDim_le_zar_fintype hKi p 𝔭 h𝔭

/-- `Rigid.isIrred_zarClosure_anZeroAt` for any finite index type: the vanishing ideal of a
nonempty `V(𝔔)`, `𝔔` prime, is prime. -/
theorem isPrime_vanishingIdeal_anSetAt [CompleteSpace Ki] [IsAlgClosed Ki] {σ : Type} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    (hρ : IsRadius Ki ρ) (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))
    (h𝔔 : 𝔔.IsPrime)
    (hne : (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring
      (R := Ki) ρ)))).Nonempty) :
    (MvPolynomial.vanishingIdeal Ki (anSetAt c ρ ((↑) '' (𝔔 : Set
      (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))).IsPrime :=
  isPrime_vanishingIdeal_anSetAt_fintype c ρ hρ 𝔔 h𝔔 hne

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
/-- Two primes `P ≤ Q` of a polynomial ring with `dim R/P ≤ dim R/Q < ∞` are equal. -/
theorem prime_eq_of_le_of_dim {σ : Type} [Finite σ] {P Q : Ideal (MvPolynomial σ Ki)}
    (hP : P.IsPrime) (hQ : Q.IsPrime) (hPQ : P ≤ Q)
    (hfin : ringKrullDim (MvPolynomial σ Ki ⧸ P) ≠ ⊤)
    (hdim : ringKrullDim (MvPolynomial σ Ki ⧸ P) ≤ ringKrullDim (MvPolynomial σ Ki ⧸ Q)) :
    P = Q := by
  by_contra hne
  set A := MvPolynomial σ Ki ⧸ P
  set Q' := Q.map (Ideal.Quotient.mk P)
  have hQ' : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPQ)
  have hbot : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  have hlt : (⊥ : Ideal A) < Q' := by
    refine bot_lt_iff_ne_bot.mpr fun h => hne (le_antisymm hPQ ?_)
    intro q hq
    have : Ideal.Quotient.mk P q ∈ Q' := Ideal.mem_map_of_mem _ hq
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType Ki Q'
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ)] at hform
  -- `ht Q' ≥ 1`, so `dim R/Q + 1 ≤ dim R/P`
  have hht : (1 : WithBot ℕ∞) ≤ Q'.height := by
    have : (1 : ℕ∞) ≤ Q'.height := le_trans (by simp) h1
    exact_mod_cast this
  have hle : ringKrullDim (MvPolynomial σ Ki ⧸ Q) + 1 ≤ ringKrullDim A :=
    calc ringKrullDim (MvPolynomial σ Ki ⧸ Q) + 1 = 1 + ringKrullDim (MvPolynomial σ Ki ⧸ Q) :=
          add_comm _ _
      _ ≤ (Q'.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ Ki ⧸ Q) :=
          add_le_add_left hht _
      _ = ringKrullDim A := hform
  have hQfin : ringKrullDim (MvPolynomial σ Ki ⧸ Q) ≠ ⊤ := ne_top_of_le_ne_top hfin
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hPQ) (Ideal.Quotient.factor_surjective hPQ))
  have hQbot : ringKrullDim (MvPolynomial σ Ki ⧸ Q) ≠ ⊥ := by
    have : Nontrivial (MvPolynomial σ Ki ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
    exact ne_bot_of_le_ne_bot (by simp) ringKrullDim_nonneg_of_nontrivial
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ringKrullDim (MvPolynomial σ Ki ⧸ Q) = n := by
    rcases h : ringKrullDim (MvPolynomial σ Ki ⧸ Q) with _ | m
    · exact absurd h hQbot
    · rcases m with _ | m
      · exact absurd h hQfin
      · exact ⟨m, rfl⟩
  have := hle.trans hdim
  rw [hn] at this
  have h2 : ((n : WithBot ℕ∞) + 1) = ((n + 1 : ℕ) : WithBot ℕ∞) := by push_cast; rfl
  rw [h2] at this
  exact absurd this (by exact_mod_cast Nat.not_succ_le_self n)

omit [IsUltrametricDist Ki] [CinfField Fq Ki] in
theorem vanishingIdeal_zeroLocus_vanishingIdeal {σ : Type*} (Y : Set (σ → Ki)) :
    MvPolynomial.vanishingIdeal Ki (MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki Y)) =
      MvPolynomial.vanishingIdeal Ki Y := by
  refine le_antisymm (MvPolynomial.vanishingIdeal_anti_mono fun y hy q hq => ?_)
    (MvPolynomial.le_vanishingIdeal_zeroLocus _)
  exact (MvPolynomial.mem_vanishingIdeal_iff.mp hq) y hy

/-- Quotients by the contraction along a surjection have the same dimension. -/
theorem ringKrullDim_quotient_comap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (J : Ideal S) :
    ringKrullDim (R ⧸ J.comap f) = ringKrullDim (S ⧸ J) :=
  ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap J f le_rfl)
    ⟨Ideal.quotientMap_injective' le_rfl, Ideal.quotientMap_surjective hf⟩)

/-- **Step 1 of `prop:leaf`.** -/
theorem counted_germ_proof (ch : Chart G) (M₀ : ch.MIdx → RatFunc Fq) (S : Set (ch.PIdx → Ki))
    (b : ℕ) (hb : 1 ≤ b) (Z : Set (ch.UIdx → Ki)) (hZ : IsZarClosed Z) (hZb : varDim Z = b)
    (u : ch.UIdx → RatFunc Fq) (c : ch.UIdx → Ki) (ρ : ch.UIdx → ℝ)
    (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)) (hρ : IsRadius Ki ρ)
    (h𝔔 : 𝔔.IsPrime)
    (hdim : ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) = b)
    (hu : (fun a => algebraMap (RatFunc Fq) Ki (u a)) ∈
        anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))
    (hsub : anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ⊆
        {u' | Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) u' ∈ S})
    (hZar : MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki
        (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))) = Z) :
    ∃ Γ : Ideal (convPS Ki ch.PIdx), Γ.IsPrime ∧
      germIdeal (ch.ptK (Ki := Ki) (Sum.elim M₀ u)) S ≤ Γ ∧ germDim Γ = b ∧
      ringKrullDim (MvPolynomial ch.PIdx Ki ⧸ germZar (ch.ptK (Sum.elim M₀ u)) Γ) = b ∧
      germIdeal (ch.ptK (Sum.elim M₀ u))
          {y | ∀ a : ch.MIdx, y (Sum.inl a) = ch.ptK (Ki := Ki) (Sum.elim M₀ u) (Sum.inl a)} ≤ Γ ∧
      ∀ p ∈ Z, ∀ Q ∈ germZar (ch.ptK (Sum.elim M₀ u)) Γ,
        MvPolynomial.eval (Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) p) Q = 0 := by
  classical
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hKi := exists_norm_pos_lt_one_of_cinfField Fq Ki
  set Y := anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ)))
    with hY
  set p : ch.UIdx → Ki := fun a => algebraMap (RatFunc Fq) Ki (u a) with hp
  set yσ : ch.PIdx → Ki := ch.ptK (Sum.elim M₀ u) with hyσ
  set M0' : ch.MIdx → Ki := fun a => algebraMap (RatFunc Fq) Ki (M₀ a) with hM0'
  obtain ⟨𝔭, h𝔭, h𝔭Y, h𝔭dim⟩ := exists_germ_component' hKi c ρ hρ 𝔔 h𝔔 p hu
  rw [hdim] at h𝔭dim
  set κ := killConv (K := Ki) (Function.Embedding.inr (α := ch.MIdx) (β := ch.UIdx)) with hκ
  set Γ := 𝔭.comap κ with hΓ
  have hgerm : ∀ T : Set (ch.PIdx → Ki), (∀ u' ∈ Y, Sum.elim M0' u' ∈ T) →
      germIdeal yσ T ≤ Γ := by
    intro T hT
    refine Ideal.span_le.mpr ?_
    rintro g ⟨r, hr, hg, hv⟩
    change κ g ∈ 𝔭
    apply h𝔭Y
    apply Ideal.subset_span
    refine ⟨r, hr, isRestricted_killCompl _ hg, fun u' hu' hball => ?_⟩
    have hκg : ((κ g : convPS Ki ch.UIdx) : MvPowerSeries ch.UIdx Ki) =
        MvPowerSeries.killCompl (Function.Embedding.inr (α := ch.MIdx) (β := ch.UIdx))
          (g : MvPowerSeries ch.PIdx Ki) := rfl
    rw [hκg, evalPS_killCompl_inr]
    have heq : Sum.elim (0 : ch.MIdx → Ki) (u' - p) = Sum.elim M0' u' - yσ := by
      funext i
      cases i with
      | inl a => simp [yσ, M0', Chart.ptK]
      | inr b => simp [yσ, p, Chart.ptK]
    rw [heq]
    refine hv _ (hT u' hu') fun i => ?_
    cases i with
    | inl a => simp [yσ, M0', Chart.ptK, hr.le]
    | inr b => simpa [yσ, p, Chart.ptK] using hball b
  have hΓp : Γ.IsPrime := Ideal.comap_isPrime _ _
  have hκsurj : Function.Surjective κ := fun g =>
    ⟨renameConv (K := Ki) (Function.Embedding.inr (α := ch.MIdx) (β := ch.UIdx)) g,
      Subtype.ext (MvPowerSeries.killCompl_rename_app _)⟩
  have hΓdim : germDim Γ = b := by
    rw [← h𝔭dim]
    exact ringKrullDim_quotient_comap κ hκsurj 𝔭
  -- the Zariski closure
  set φ0 : MvPolynomial ch.PIdx Ki →ₐ[Ki] MvPolynomial ch.UIdx Ki :=
    MvPolynomial.aeval (Sum.elim (fun a => MvPolynomial.C (M0' a)) MvPolynomial.X) with hφ0
  have hcomp : κ.comp (polyGerm yσ) = (polyGerm p).comp φ0.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · apply Subtype.ext
      change MvPowerSeries.killCompl _ ((MvPolynomial.aeval _ (MvPolynomial.C r) :
          MvPolynomial ch.PIdx Ki) : MvPowerSeries ch.PIdx Ki) =
        ((MvPolynomial.aeval _ (φ0 (MvPolynomial.C r)) : MvPolynomial ch.UIdx Ki) :
          MvPowerSeries ch.UIdx Ki)
      simp [MvPowerSeries.killCompl_C]
    · apply Subtype.ext
      change MvPowerSeries.killCompl _ ((MvPolynomial.aeval _ (MvPolynomial.X i) :
          MvPolynomial ch.PIdx Ki) : MvPowerSeries ch.PIdx Ki) =
        ((MvPolynomial.aeval _ (φ0 (MvPolynomial.X i)) : MvPolynomial ch.UIdx Ki) :
          MvPowerSeries ch.UIdx Ki)
      cases i with
      | inl a =>
        have h0 : MvPowerSeries.killCompl (R := Ki)
            (Function.Embedding.inr (α := ch.MIdx) (β := ch.UIdx))
            (MvPowerSeries.X (Sum.inl a)) = 0 :=
          MvPowerSeries.killCompl_X_eq_zero (by rintro ⟨b, hb⟩; exact Sum.inr_ne_inl hb)
        simp [hφ0, h0, MvPowerSeries.killCompl_C, yσ, M0', Chart.ptK]
      | inr b =>
        have h1 : MvPowerSeries.killCompl (R := Ki)
            (Function.Embedding.inr (α := ch.MIdx) (β := ch.UIdx))
            (MvPowerSeries.X (Sum.inr b)) = MvPowerSeries.X b :=
          MvPowerSeries.killCompl_X b
        simp [hφ0, h1, MvPowerSeries.killCompl_C, yσ, p, Chart.ptK]
  have hZarΓ : germZar yσ Γ = (germZar p 𝔭).comap φ0.toRingHom := by
    change (𝔭.comap κ).comap (polyGerm yσ) = (𝔭.comap (polyGerm p)).comap φ0.toRingHom
    rw [Ideal.comap_comap, Ideal.comap_comap, hcomp]
  have hφ0surj : Function.Surjective φ0.toRingHom := fun Q =>
    ⟨MvPolynomial.rename Sum.inr Q, by
      change MvPolynomial.aeval _ (MvPolynomial.rename Sum.inr Q) = Q
      rw [MvPolynomial.aeval_rename]
      exact MvPolynomial.aeval_X_left_apply Q⟩
  -- `germZar 𝔭 = I(V(𝔔)) = I(Z)`
  have hYne : Y.Nonempty := ⟨p, hu⟩
  have hYp := isPrime_vanishingIdeal_anSetAt c ρ hρ 𝔔 h𝔔 hYne
  have hYle : MvPolynomial.vanishingIdeal Ki Y ≤ germZar p 𝔭 :=
    vanishingIdeal_le_germZar' p Y 𝔭 h𝔭Y
  have hIZ : MvPolynomial.vanishingIdeal Ki Z = MvPolynomial.vanishingIdeal Ki Y := by
    rw [← hZar]; exact vanishingIdeal_zeroLocus_vanishingIdeal Y
  have hYdim : ringKrullDim (MvPolynomial ch.UIdx Ki ⧸ MvPolynomial.vanishingIdeal Ki Y) = b := by
    rw [← hIZ]; exact hZb
  have hzdim : (b : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial ch.UIdx Ki ⧸ germZar p 𝔭) :=
    h𝔭dim ▸ germDim_le_zar' hKi p 𝔭 h𝔭
  have hgp : (germZar p 𝔭).IsPrime := Ideal.comap_isPrime _ _
  have hEq : MvPolynomial.vanishingIdeal Ki Y = germZar p 𝔭 :=
    prime_eq_of_le_of_dim hYp hgp hYle (by
      rw [hYdim]
      intro h
      have : ((b : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
      exact ENat.natCast_ne_top b (WithBot.coe_injective this)) (by rw [hYdim]; exact hzdim)
  refine ⟨Γ, hΓp, hgerm S fun u' hu' => hsub hu', hΓdim, ?_, hgerm _ fun u' _ a => rfl, ?_⟩
  · rw [hZarΓ, ringKrullDim_quotient_comap _ hφ0surj, ← hEq, hYdim]
  · intro p' hp' Q hQ
    rw [hZarΓ, Ideal.mem_comap, ← hEq, ← hIZ] at hQ
    have h := (MvPolynomial.mem_vanishingIdeal_iff.mp hQ) p' hp'
    have hev : (MvPolynomial.eval p').comp φ0.toRingHom =
        MvPolynomial.eval (Sum.elim M0' p') := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [hφ0]
      · cases i <;> simp [hφ0]
    rw [← hev]
    exact h

end

end ZilberPinkLowDim.Sec7Proofs
