module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7AL
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Branch
public import DrinfeldZilberPinkLowDim.Proofs.Sec7CountedGerm

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `prop:leaf` (Section 7 draft, `leaf`)

Proves `ZilberPinkLowDim.Sec7Draft.leaf` as `leaf_proof`, by the argument of AUDIT1 §2.5
(deviation E6). Let `u₁, u₂` be counted on `Z`, with data `x, z_σ, V(𝔔)` for `u₁`.

1. `counted_germ` (proved in `Sec7CountedGerm` from Fintype-index versions of the RigidFacts): `V(𝔔)` has at `u₁` a germ component of
   dimension `b` (equidimensionality, `Rigid.exists_germ_component`); its image `Γ` in the parameter
   coordinates (over `M' = M'_0`) is a germ of `𝒮_j` of dimension `b`, inside `{M' = M'_0}`, whose
   Zariski closure is `{M'_0} × Z` (it lies in the Zariski closure `Z` of `V(𝔔)`, which is
   irreducible of dimension `b` (`Rigid.isIrred_zarClosure_anZeroAt`), and has dimension `≥ b`
   (`Rigid.germDim_le_zar`)). The helper transports these facts from the `Fin m` coordinates of
   `RigidFacts` to the coordinates `UIdx`, `PIdx = MIdx ⊕ UIdx`.
2. `Ω_Λ` is constant on `Γ`: otherwise `HasBranches` (the conclusion of `lem:dominance`) gives a
   branch `Γ'`, `lem:branch` (`branch_proof`) gives a germ `X` contradicting `prop:AL` (`AL_proof`).
3. So `Ω_Λ u = Ω_Λ u₁` on `Z ∋ u₂`, and `u₂ - u₁ ∈ k^{UIdx}` is killed by `Ω_Λ`, hence `0` by the
   `k_∞`-independence of the periods (`Rigid.periodBasis_kinf_independent`).

`IsCountedOn` is defined in the draft statement file, which proof files do not import; it is
restated here verbatim as `IsCountedOn'` (definitionally equal; the type check
`example : type_of% @Sec7Draft.leaf := @leaf_proof` unfolds both).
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

/-- Verbatim copy of `ZilberPinkLowDim.Sec7Draft.IsCountedOn`. -/
def IsCountedOn' (V : Set (Fin G.n → Kb)) (P : PeriodData G Ki) (ch : Chart G) (R : ℝ)
    (M₀ : ch.MIdx → RatFunc Fq) (S : Set (ch.PIdx → Ki)) (X : Set (ch.PIdx ⊕ Fin G.n → Ki))
    (b : ℕ) (Z : Set (ch.UIdx → Ki)) (u : ch.UIdx → RatFunc Fq) : Prop :=
  ∃ (x : Fin G.n → Kb) (t : Fin G.n → Kb) (Rel : G.RelSys) (zσ : Fin G.n → Ki),
    x ∈ optimalPoints G Kb V ∧ IsSpecialClosure G Kb (transl t (Rel.specialSet Kb)) {x} ∧
    (∀ z : Fin G.n → Ki,
      z ∈ Rel.lieSet Ki ↔ ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M₀ u))) z = 0) ∧
    G.expPt Ki zσ = embPt x ∧ pairPt ch (ch.ptK (Sum.elim M₀ u)) zσ ∈ X ∧
    HasBranches S X (pairPt ch (ch.ptK (Sum.elim M₀ u)) zσ) ∧
    ∃ (c : ch.UIdx → Ki) (ρ : ch.UIdx → ℝ) (𝔔 : Ideal (MvPowerSeries.IsRestricted.subring
        (R := Ki) ρ)),
      IsRadius Ki ρ ∧ 𝔔.IsPrime ∧
      ringKrullDim (MvPowerSeries.IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) = b ∧
      (fun a => algebraMap (RatFunc Fq) Ki (u a)) ∈
        anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ∧
      anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))) ⊆
        {u' | Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) u' ∈ S} ∧
      MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki
        (anSetAt c ρ ((↑) '' (𝔔 : Set (MvPowerSeries.IsRestricted.subring (R := Ki) ρ))))) = Z

/-- **Step 1 of `prop:leaf`** (`counted_germ_proof`, `Proofs/Sec7CountedGerm.lean`; see the module docstring): a germ
`Γ` of `𝒮_j` at `y_σ = (M'_0, u)` of dimension `b`, inside `{M' = M'_0}`, with Zariski closure of
dimension `b` containing `{M'_0} × Z`. -/
theorem counted_germ (ch : Chart G) (M₀ : ch.MIdx → RatFunc Fq) (S : Set (ch.PIdx → Ki)) (b : ℕ)
    (hb : 1 ≤ b) (Z : Set (ch.UIdx → Ki)) (hZ : IsZarClosed Z) (hZb : varDim Z = b)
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
        MvPolynomial.eval (Sum.elim (fun a => algebraMap (RatFunc Fq) Ki (M₀ a)) p) Q = 0 :=
  counted_germ_proof G ch M₀ S b hb Z hZ hZb u c ρ 𝔔 hρ h𝔔 hdim hu hsub hZar

/-- **`prop:leaf`** (form of AUDIT1 §2.5, deviation E6). -/
theorem leaf_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVK : IsDefinedOver K V)
    (P : PeriodData G Ki) (ch : Chart G) (R : ℝ) (M₀ : ch.MIdx → RatFunc Fq)
    (S : Set (ch.PIdx → Ki)) (X : Set (ch.PIdx ⊕ Fin G.n → Ki)) (hX : X ⊆ incid ch P V R)
    (hXS : ∀ w ∈ X, (fun a => w (Sum.inl a)) ∈ S) (b : ℕ) (hb : 1 ≤ b)
    (Z : Set (ch.UIdx → Ki)) (hZ : IsZarClosed Z) (hZb : varDim Z = b) :
    {u : ch.UIdx → RatFunc Fq | IsCountedOn' G V P ch R M₀ S X b Z u}.Subsingleton := by
  intro u₁ hu₁ u₂ hu₂
  obtain ⟨x, t, Rel, zσ, hxopt, hcl, hM, hexp, hmemX, hbr, c, ρ, 𝔔, hρ, h𝔔, hdim, hu, hsub,
    hZar⟩ := hu₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c₂, ρ₂, 𝔔₂, -, -, -, hu₂', -, hZar₂⟩ := hu₂
  obtain ⟨Γ, hΓ, hΓS, hΓdim, hΓzar, hΓM, hΓZ⟩ :=
    counted_germ G ch M₀ S b hb Z hZ hZb u₁ c ρ 𝔔 hρ h𝔔 hdim hu hsub hZar
  -- step 2: `Ω_Λ` is constant on `Γ`
  have hconst : ∀ r, polyGerm (ch.ptK (Ki := Ki) (Sum.elim M₀ u₁))
      (ch.omegaPoly P (ch.uOf (ch.ptK (Sum.elim M₀ u₁))) r) ∈ Γ := by
    by_contra hnc
    push Not at hnc
    obtain ⟨Γ', hΓ', hΓ'X, hΓ'Γ, hΓ'dim⟩ := hbr Γ hΓ hΓS
    obtain ⟨𝔭, h𝔭, h𝔭Z, h𝔭1, h𝔭dim⟩ := branch_proof G ch P V R _ zσ X hX hmemX Γ hΓ b hb
      hΓdim hΓzar hΓM hnc Γ' hΓ' hΓ'X hΓ'Γ (hΓ'dim.trans hΓdim)
    exact AL_proof G hP hT hG hmax V hV x hxopt t Rel hcl ch _ hM R zσ hexp 𝔭 h𝔭 h𝔭Z
      ⟨h𝔭1, h𝔭dim⟩
  -- step 3: `u₂` lies on `Z`, so `Ω_Λ (u₂ - u₁) = 0`
  have hp₂ : (fun a => algebraMap (RatFunc Fq) Ki (u₂ a)) ∈ Z := by
    rw [← hZar₂]
    intro Q hQ
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hQ) _ hu₂'
  funext a
  obtain ⟨lam, i, j⟩ := a
  have hrow := hΓZ _ hp₂ _ (hconst ⟨lam, i⟩)
  have hind := periodBasis_kinf_independent (G.cd.ψ lam) (P.ω lam) (P.hω lam)
    (fun j => algebraMap (RatFunc Fq) Ki (u₂ ⟨lam, i, j⟩ - u₁ ⟨lam, i, j⟩))
    (fun j => Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.mpr ⟨_, rfl⟩)) (by
      simp only [Chart.omegaPoly, Chart.uOf, Chart.ptK, map_sum, map_mul, map_sub,
        MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr] at hrow
      rw [← hrow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sub, mul_comm])
  have := congr_fun hind j
  simp only [Pi.zero_apply, map_sub, sub_eq_zero] at this
  exact ((algebraMap (RatFunc Fq) Ki).injective this).symm

end

end ZilberPinkLowDim.Sec7Proofs
