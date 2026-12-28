module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Proofs.Sec7PosFibres
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Order.OrderClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `prop:AL` (Section 7 draft, `AL`): Ax-Lindemann with an inequality

Manuscript *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, Section 7,
Proposition `prop:AL`. `AL_proof` has the exact type of `ZilberPinkLowDim.Sec7Draft.AL`.

## Proof (the manuscript's, in the germ language of `RigidGerm`)

Suppose `e = dim 𝔭 ≥ 1` and `e_F = dim \overline{ℓ_0(𝔭)} ≤ e`.

* **From the germ to an affinoid** (`exists_tate_contraction`). A chain of primes of length `e`
  in `K{X}/𝔭` contracts to a chain of the same length in the Tate algebra `T_r` of a small
  polydisc around `z_σ`; so `𝔔 = 𝔭 ∩ T_r` has `dim T_r/𝔔 ≥ e`. Every element of `𝔭` has constant
  coefficient `0` (`constantCoeff_eq_zero_of_mem`: a convergent series with nonzero constant term
  is a unit on a smaller polydisc), so `z_σ ∈ Y = V(𝔔)`. Since `𝔭` lies in `Z_R`, `e(Y) ⊆ V`, and
  the Zariski closure `Ẑ` of `Y` lies in the Zariski closure of the germ.
* **Ax-Schanuel** (`WeakZilberPink.analyticAS_proof`, as in `lem:posfibres`), applied to
  `W = Ẑ × V'`, `V'` the Zariski closure of `e(Y)`, `L_1 = L_Y`: `e + dim L_1 ≤ dim W`.
* **Counting** independent coordinates on `W`: at most `dim Ẑ ≤ min(dim L_1, e_F + κ_1)` in the
  first factor (`Ẑ ⊆ z_σ + S_{L_1}`, and the linear fibre bound `varDim_le_linFibre` for
  `ℓ_0` on `z_σ + S_{L_1}`, whose kernel `S_{L_1} ∩ Lie H` has dimension
  `κ_1 = dim (L_1 ∩ Lie H)`), at most `dim V'` in the second. So `dim V' ≥ e ≥ 1` and
  `dim L_1 ≤ κ_1 + dim V'`.
* **Optimality.** `V' ⊆ σx + H_1 ⊆ σt + H_{Lie H + L_1}`, and its `k̄`-closure `𝒱 ⊆ V`
  (`Proofs.Descent.kbClosure`) is irreducible, contains `x`, has `dim 𝒱 ≥ dim V' ≥ 1` and
  `dim ⟨𝒱⟩ ≤ dim (Lie H + L_1) = dim H + dim L_1 - κ_1 ≤ dim H + dim 𝒱`. This contradicts the
  optimality of `x`. (The manuscript's case `H_1 ⊆ H`, via `lem:isolation`, is the same
  inequality with `dim V' ≥ e ≥ 1`.)
-/

universe u v w

namespace ZilberPinkLowDim.Sec7ALProof

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid MvPolynomial MvPowerSeries

noncomputable section

/-! ## 1. Germs and Tate algebras -/

section Germ

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {m : ℕ}

/-- **A germ of dimension `≥ e` contracts to an affinoid of dimension `≥ e`.** A chain of primes
of length `e` of `K{X}/𝔭` contracts to a chain of the same length in the Tate algebra of a small
polydisc (the argument of `germDim_le_zar_proof`). -/
theorem exists_tate_contraction (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1)
    (𝔭 : Ideal (convPS K (Fin m))) [𝔭.IsPrime] (e : ℕ) (he : (e : WithBot ℕ∞) ≤ germDim 𝔭) :
    ∃ (r : ℝ) (hr : 0 < r), IsRadius K (fun _ : Fin m => r) ∧
      (e : WithBot ℕ∞) ≤
        ringKrullDim (polydiscRing K (fun _ : Fin m => r) ⧸ 𝔭.comap (tateToConv hr)) := by
  classical
  obtain ⟨a, ha0, ha1⟩ := hK
  rw [germDim, ringKrullDim, Order.le_krullDim_iff] at he
  obtain ⟨s, hs⟩ := he
  have hstep : ∀ i : Fin s.length, ∃ y : convPS K (Fin m),
      Ideal.Quotient.mk 𝔭 y ∈ (s i.succ).asIdeal ∧ Ideal.Quotient.mk 𝔭 y ∉ (s i.castSucc).asIdeal := by
    intro i
    have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.step i
    obtain ⟨x, hx1, hx2⟩ := IsConcreteLE.exists_of_lt hlt
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, hx1, hx2⟩
  choose y hy1 hy2 using hstep
  have hrad : ∀ i, ∃ k : ℕ,
      IsRestricted (fun _ : Fin m => ‖a‖ ^ k) (y i : MvPowerSeries (Fin m) K) := by
    intro i
    obtain ⟨r, hr, hres⟩ := (y i).2
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr ha1
    exact ⟨k, TauCeti.MvPowerSeries.isRestricted_of_le hres (fun _ => (pow_pos ha0 k).le)
      (fun _ => hk.le)⟩
  choose k hk using hrad
  set N := Finset.univ.sup k
  set r := ‖a‖ ^ N with hrdef
  have hr0 : 0 < r := pow_pos ha0 _
  have hres : ∀ i, IsRestricted (fun _ : Fin m => r) (y i : MvPowerSeries (Fin m) K) := fun i =>
    TauCeti.MvPowerSeries.isRestricted_of_le (hk i) (fun _ => hr0.le)
      (fun _ => pow_le_pow_of_le_one ha0.le ha1.le (Finset.le_sup (Finset.mem_univ i)))
  have hρ : IsRadius K (fun _ : Fin m => r) := fun _ =>
    ⟨a ^ N, pow_ne_zero _ (norm_pos_iff.mp ha0), by simp [hrdef, norm_pow]⟩
  refine ⟨r, hr0, hρ, ?_⟩
  set ι := tateToConv (K := K) (m := m) hr0
  set 𝔮 := 𝔭.comap ι
  let φ : polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮 →+* convPS K (Fin m) ⧸ 𝔭 :=
    Ideal.quotientMap 𝔭 ι le_rfl
  let s' : LTSeries (PrimeSpectrum (polydiscRing K (fun _ : Fin m => r) ⧸ 𝔮)) :=
    ⟨s.length, fun j => PrimeSpectrum.comap φ (s j), fun i => by
      show (PrimeSpectrum.comap φ (s i.castSucc)).asIdeal < (PrimeSpectrum.comap φ (s i.succ)).asIdeal
      rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
      refine lt_of_le_of_ne (Ideal.comap_mono (s.step i).le) fun heq => ?_
      have hz : φ (Ideal.Quotient.mk 𝔮 ⟨y i, hres i⟩) = Ideal.Quotient.mk 𝔭 (y i) := rfl
      have h1 : Ideal.Quotient.mk 𝔮 ⟨y i, hres i⟩ ∈ (s i.succ).asIdeal.comap φ := by
        rw [Ideal.mem_comap, hz]; exact hy1 i
      rw [← heq, Ideal.mem_comap, hz] at h1
      exact hy2 i h1⟩
  have hlen : (e : WithBot ℕ∞) = s'.length := by rw [← hs]
  rw [hlen]
  exact Order.LTSeries.length_le_krullDim s'

/-- **Elements of a proper ideal of `K{X}` have constant coefficient `0`**: a convergent series
with nonzero constant coefficient is a unit on a small polydisc, hence in `K{X}`. -/
theorem constantCoeff_eq_zero_of_mem {σ : Type*} (𝔭 : Ideal (convPS K σ)) (h𝔭 : 𝔭 ≠ ⊤)
    (g : convPS K σ) (hg : g ∈ 𝔭) : MvPowerSeries.constantCoeff (g : MvPowerSeries σ K) = 0 := by
  classical
  by_contra hc
  obtain ⟨r, hr, hres⟩ := g.2
  obtain ⟨B, hB⟩ := hres.bddAbove_range_of_cofinite
  set c₀ := MvPowerSeries.constantCoeff (g : MvPowerSeries σ K) with hc₀
  have hc₀pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc
  set B' := max B 1 with hB'
  have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε := min 1 (‖c₀‖ / (2 * B')) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos hc₀pos (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hBε : B' * ε < ‖c₀‖ := by
    calc B' * ε ≤ B' * (‖c₀‖ / (2 * B')) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB'pos.le
      _ = ‖c₀‖ / 2 := by field_simp
      _ < ‖c₀‖ := half_lt_self hc₀pos
  obtain ⟨r', hr'⟩ : ∃ r' : ℝ, r' = r * ε := ⟨_, rfl⟩
  have hr'pos : 0 < r' := hr' ▸ mul_pos hr hεpos
  have hr'le : r' ≤ r := by
    calc r' = r * ε := hr'
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left hε1 hr.le
      _ = r := mul_one r
  have hres' : IsRestricted (fun _ : σ => r') (g : MvPowerSeries σ K) :=
    TauCeti.MvPowerSeries.isRestricted_of_le hres (fun _ => hr'pos.le) (fun _ => hr'le)
  haveI : Fact (0 < r') := ⟨hr'pos⟩
  let f : IsRestricted.subring (R := K) (fun _ : σ => r') := ⟨g, hres'⟩
  have hunit : IsUnit f := by
    refine (MvPowerSeries.isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt f).2
      ⟨hc, fun t ht => ?_⟩
    have hsplit : t.prod (fun i k => (fun _ : σ => r') i ^ k) =
        t.prod (fun _ k => r ^ k) * t.prod (fun _ k => ε ^ k) := by
      rw [← Finsupp.prod_mul]
      exact Finsupp.prod_congr fun i _ => by rw [hr', mul_pow]
    have hεt : t.prod (fun _ k => ε ^ k) ≤ ε := by
      rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      refine pow_le_of_le_one hεpos.le hε1 ?_
      intro h0
      apply ht
      ext i
      by_contra hi
      have hmem : i ∈ t.support := Finsupp.mem_support_iff.mpr hi
      have := Finset.sum_eq_zero_iff.mp h0 i hmem
      exact hi this
    have hBt : ‖MvPowerSeries.coeff t (g : MvPowerSeries σ K)‖ * t.prod (fun _ k => r ^ k) ≤ B' :=
      (hB ⟨t, rfl⟩).trans (le_max_left _ _)
    change ‖MvPowerSeries.coeff t (g : MvPowerSeries σ K)‖ *
      t.prod (fun i k => (fun _ : σ => r') i ^ k) < ‖c₀‖
    rw [hsplit, ← mul_assoc]
    calc _ ≤ B' * t.prod (fun _ k => ε ^ k) :=
          mul_le_mul_of_nonneg_right hBt (Finset.prod_nonneg fun _ _ => pow_nonneg hεpos.le _)
      _ ≤ B' * ε := mul_le_mul_of_nonneg_left hεt hB'pos.le
      _ < ‖c₀‖ := hBε
  obtain ⟨u, hu⟩ := hunit
  let h : convPS K σ := ⟨((u⁻¹ : (IsRestricted.subring (R := K) (fun _ : σ => r'))ˣ) :
    IsRestricted.subring (R := K) (fun _ : σ => r')), r', hr'pos, (u⁻¹ : _ˣ).1.2⟩
  have hgh : g * h = 1 := by
    apply Subtype.ext
    have := congrArg (fun w : IsRestricted.subring (R := K) (fun _ : σ => r') =>
      (w : MvPowerSeries σ K)) u.mul_inv
    simp only [hu, Subring.coe_mul, Subring.coe_one] at this
    simpa [h, f] using this
  apply h𝔭
  rw [Ideal.eq_top_iff_one, ← hgh]
  exact 𝔭.mul_mem_right h hg

/-- The dimension of a prime germ in `K^m` is a natural number (at most `m`). -/
theorem germDim_nat (hK : ∃ a : K, 0 < ‖a‖ ∧ ‖a‖ < 1) (p : Fin m → K)
    (𝔭 : Ideal (convPS K (Fin m))) [h𝔭 : 𝔭.IsPrime] : ∃ e : ℕ, germDim 𝔭 = e := by
  have hle := germDim_le_zar_proof hK p 𝔭 h𝔭
  have hpoly : ringKrullDim (MvPolynomial (Fin m) K ⧸ germZar p 𝔭) ≤ m := by
    refine (ringKrullDim_quotient_le _).trans (le_of_eq ?_)
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      Nat.card_eq_fintype_card, Fintype.card_fin, zero_add]
  have h0 : (0 : WithBot ℕ∞) ≤ germDim 𝔭 := ringKrullDim_nonneg_of_nontrivial
  have h1 := hle.trans hpoly
  generalize germDim 𝔭 = d at h0 h1
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((m : ℕ∞) : WithBot ℕ∞) := h1
      exact absurd (WithBot.coe_le_coe.mp h1') (by simp)
    | coe d => exact ⟨d, rfl⟩

end Germ

/-! ## 2. Linear algebra and dimension -/

section Linear

variable {C : Type*} [Field C] [IsAlgClosed C]

/-- A linear subspace of `C^n` has dimension its rank. -/
theorem varDim_submodule {n : ℕ} (U : Submodule C (Fin n → C)) :
    varDim (U : Set (Fin n → C)) = (Module.finrank C U : WithBot ℕ∞) := by
  have h := (WeakZilberPink.powImage_prime_dim U (fun _ => 1) (fun _ => one_pos)).2
  have hpm : WeakZilberPink.powMap (fun _ : Fin n => 1) '' (U : Set (Fin n → C)) = U := by
    have : WeakZilberPink.powMap (C := C) (fun _ : Fin n => 1) = id := by
      funext x i; simp [WeakZilberPink.powMap]
    rw [this, Set.image_id]
  unfold varDim
  rw [← hpm]
  exact h

/-- **Linear fibre bound.** If `Z ⊆ a + U` and a linear map `ℓ` maps `Z` into an irreducible `F`,
then `dim Z ≤ dim F + dim (U ∩ ker ℓ)`. -/
theorem varDim_le_linFibre {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    {Z : Set (σ → C)} (a : σ → C) (U : Submodule C (σ → C))
    (hZU : Z ⊆ transl a (U : Set (σ → C))) (ℓ : (σ → C) →ₗ[C] (τ → C)) {F : Set (τ → C)}
    (hF : IsIrred F) (hZF : ∀ z ∈ Z, ℓ z ∈ F) :
    varDim Z ≤ varDim F + (Module.finrank C ↥(U ⊓ LinearMap.ker ℓ) : WithBot ℕ∞) := by
  classical
  set U' := U ⊓ LinearMap.ker ℓ with hU'
  set k := Module.finrank C U' with hk
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl U'
  let μ0 : (σ → C) →ₗ[C] U' := Submodule.linearProjOfIsCompl U' T hT
  let bU := Module.finBasis C U'
  let μ : (σ → C) →ₗ[C] (Fin k → C) := bU.equivFun.toLinearMap ∘ₗ μ0
  set c := Module.finrank C ((σ → C) ⧸ U) with hc
  let bQ := Module.finBasis C ((σ → C) ⧸ U)
  let ν : (σ → C) →ₗ[C] (Fin c → C) := bQ.equivFun.toLinearMap ∘ₗ U.mkQ
  let Φ : (σ → C) →ₗ[C] (τ ⊕ (Fin k ⊕ Fin c) → C) :=
    { toFun := fun z => Sum.elim (ℓ z) (Sum.elim (μ z) (ν z))
      map_add' := fun z w => by
        funext j; rcases j with j | j | j <;> simp
      map_smul' := fun a z => by
        funext j; rcases j with j | j | j <;> simp }
  have hΦ : ∀ z, Φ z = Sum.elim (ℓ z) (Sum.elim (μ z) (ν z)) := fun z => rfl
  have hνU : ∀ u ∈ U, ν u = 0 := fun u hu => by
    simp [ν, (Submodule.Quotient.mk_eq_zero U).2 hu]
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 : ℓ z = 0 := funext fun j => congrFun hz (Sum.inl j)
    have h2 : μ z = 0 := funext fun j => congrFun hz (Sum.inr (Sum.inl j))
    have h3 : ν z = 0 := funext fun j => congrFun hz (Sum.inr (Sum.inr j))
    have hzU : z ∈ U := by
      have : U.mkQ z = 0 := bQ.equivFun.injective (by
        rw [map_zero]; exact h3)
      exact (Submodule.Quotient.mk_eq_zero U).1 this
    have hzU' : z ∈ U' := ⟨hzU, h1⟩
    have h0 : μ0 z = 0 := bU.equivFun.injective (by rw [map_zero]; exact h2)
    have := Submodule.linearProjOfIsCompl_apply_left hT ⟨z, hzU'⟩
    change μ0 z = _ at this
    rw [h0] at this
    exact (congrArg Subtype.val this).symm
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ (LinearMap.ker_eq_bot.mpr hΦinj)
  set M := LinearMap.toMatrix' Φ with hM
  have hN : LinearMap.toMatrix' Ψ * M = 1 := by
    rw [hM, ← LinearMap.toMatrix'_comp, hΨ, LinearMap.toMatrix'_id]
  have himg := varDim_image_affine M 0 ⟨_, hN⟩ Z
  have hMv : (fun x => M.mulVec x + 0) = ⇑Φ := funext fun z => by
    simp [hM, LinearMap.toMatrix'_mulVec]
  rw [hMv] at himg
  rw [← himg]
  set Z' := ⇑Φ '' Z with hZ'
  have hconst : ∀ z' ∈ Z', ∀ j : Fin c, z' (Sum.inr (Sum.inr j)) = ν a j := by
    rintro _ ⟨z, hz, rfl⟩ j
    obtain ⟨u, hu, rfl⟩ := hZU hz
    rw [hΦ]
    show ν (a + u) j = ν a j
    rw [map_add, hνU u hu, add_zero]
  have hFZ : ∀ z' ∈ Z', (fun j => z' (Sum.inl j)) ∈ F := by
    rintro _ ⟨z, hz, rfl⟩
    exact hZF z hz
  obtain ⟨dF, hdF⟩ := Optimal.varDim_irred_nat hF
  rw [hdF]
  have key : ∀ m : ℕ, (m : WithBot ℕ∞) ≤ varDim Z' → m ≤ dF + k := by
    intro m hm
    obtain ⟨s, hscard, hs⟩ := Optimal.exists_indepOn hm
    have hL : Optimal.IndepOn F s.toLeft :=
      Optimal.indepOn_restrict (Z := Z') Sum.inl hFZ
        (fun i => ⟨Sum.inl i.1, Finset.mem_toLeft.1 i.2⟩)
        (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
    have cL : s.toLeft.card ≤ dF := by
      have := Optimal.card_le_varDim_of_indepOn hF hL
      rw [hdF] at this
      exact_mod_cast this
    have hRR : s.toRight.toRight = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      have hj' : Sum.inr (Sum.inr j) ∈ s := Finset.mem_toRight.1 (Finset.mem_toRight.1 hj)
      let p : MvPolynomial s C := MvPolynomial.X ⟨_, hj'⟩ - MvPolynomial.C (ν a j)
      have hp := hs p (by
        rw [mem_vanishingIdeal_iff]
        intro z' hz'
        simp [p, hconst z' hz' j])
      have := congrArg (MvPolynomial.eval (fun _ => ν a j + 1)) hp
      simp [p] at this
    have cRL : s.toRight.toLeft.card ≤ k := by
      simpa using Finset.card_le_univ s.toRight.toLeft
    have h1 := Finset.card_toLeft_add_card_toRight (u := s)
    have h2 := Finset.card_toLeft_add_card_toRight (u := s.toRight)
    rw [hRR, Finset.card_empty] at h2
    omega
  have hle := UAS.varDim_le_card Z'
  revert key hle
  generalize varDim Z' = d
  intro key hle
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((Nat.card (τ ⊕ (Fin k ⊕ Fin c)) : ℕ∞) : WithBot ℕ∞) := hle
      rw [WithBot.coe_le_coe] at h1'
      exact absurd h1' (not_le.2 (ENat.natCast_lt_top _))
    | coe d =>
      have := key d le_rfl
      exact_mod_cast this

end Linear

/-! ## 3. Charts: `ℓ_0` and the Lie algebras as subspaces -/

section Chart

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {G : ProdModule Fq Kb}

/-- `ℓ_0 = [I | M]` as a linear map. -/
def rowLin {Ki : Type u} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki] (ch : Chart G)
    (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) : (Fin G.n → Ki) →ₗ[Ki] (ch.RIdx → Ki) where
  toFun := ch.rowEq M
  map_add' x y := by
    funext r
    simp only [Chart.rowEq, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext r
    simp only [Chart.rowEq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

variable {Ki : Type u} [Field Ki] [Algebra Kb Ki]

variable (G Ki) in
/-- `x ↦ (β_i x_i)_i`, the map `ν` of a normalized product as a linear map. -/
def nuLin : (Fin G.n → Ki) →ₗ[Ki] (Fin G.n → Ki) where
  toFun x i := algebraMap Kb Ki (G.β i) * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

variable (G Ki) in
/-- `S_L` as a `Ki`-subspace (for a normalized product). -/
def lieSub (R : G.RelSys) : Submodule Ki (Fin G.n → Ki) := (R.subspace Ki).comap (nuLin G Ki)

theorem mem_lieSub (hm : ∀ i, G.m i = 1) (R : G.RelSys) (z : Fin G.n → Ki) :
    z ∈ lieSub G Ki R ↔ z ∈ R.lieSet Ki := by
  have : nuLin G Ki z = G.nu z := funext fun i => by simp [nuLin, ProdModule.nu, hm i]
  show nuLin G Ki z ∈ R.subspace Ki ↔ G.nu z ∈ R.subspace Ki
  rw [this]

theorem finrank_lieSub [IsAlgClosed Ki] (hm : ∀ i, G.m i = 1) (R : G.RelSys) :
    Module.finrank Ki (lieSub G Ki R) = R.dim := by
  have h1 := varDim_submodule (C := Ki) (lieSub G Ki R)
  have h2 : ((lieSub G Ki R : Submodule Ki (Fin G.n → Ki)) : Set (Fin G.n → Ki)) = R.lieSet Ki :=
    Set.ext fun z => mem_lieSub hm R z
  rw [h2, (lieSet_isConnAlgSubgroup_proof G (C := Ki) R).2] at h1
  exact_mod_cast h1.symm

theorem lieSub_inf (R R' : G.RelSys) :
    lieSub G Ki (R.interL R') = (lieSub G Ki R ⊓ lieSub G Ki R' : Submodule Ki (Fin G.n → Ki)) := by
  ext z
  simp only [lieSub, Submodule.mem_comap, Submodule.mem_inf, G.subspace_interL R R' Ki]

theorem aeval_embPt {σ : Type*} (x : σ → Kb) (f : MvPolynomial σ Kb) :
    MvPolynomial.aeval (fun i => algebraMap Kb Ki (x i)) f =
      algebraMap Kb Ki (MvPolynomial.aeval x f) := by
  have := MvPolynomial.comp_aeval_apply (R := Kb) x (Algebra.ofId Kb Ki) f
  simpa using this.symm

end Chart

end

end ZilberPinkLowDim.Sec7ALProof

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid MvPolynomial ZilberPinkLowDim.Sec7ALProof

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **prop:AL** (Ax-Lindemann with an inequality), exact type of
`ZilberPinkLowDim.Sec7Draft.AL`. -/
theorem AL_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (x : Fin G.n → Kb)
    (hx : x ∈ optimalPoints G Kb V) (t : Fin G.n → Kb) (Rel : G.RelSys)
    (hcl : IsSpecialClosure G Kb (transl t (Rel.specialSet Kb)) {x}) (ch : Chart G)
    (M₀ : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (hM₀ : ∀ z : Fin G.n → Ki, z ∈ Rel.lieSet Ki ↔ ch.rowEq M₀ z = 0) (R : ℝ)
    (zσ : Fin G.n → Ki) (hzσ : G.expPt Ki zσ = embPt x) (𝔭 : Ideal (convPS Ki (Fin G.n)))
    (h𝔭 : 𝔭.IsPrime) (h𝔭Z : germIdeal zσ (ZR G V R) ≤ 𝔭) :
    ¬ (1 ≤ germDim 𝔭 ∧
      ringKrullDim (MvPolynomial ch.RIdx Ki ⧸ germZarImage zσ 𝔭 (ch.rowPolys M₀)) ≤
        germDim 𝔭) := by
  classical
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hKi := exists_norm_pos_lt_one_of_cinfField Fq Ki
  rintro ⟨h1, h2⟩
  haveI := h𝔭
  obtain ⟨e, he⟩ := germDim_nat hKi zσ 𝔭
  rw [he] at h1 h2
  have he1 : 1 ≤ e := by exact_mod_cast h1
  obtain ⟨r, hr, hρ, hdimT⟩ := exists_tate_contraction hKi 𝔭 e he.ge
  set ρ : Fin G.n → ℝ := fun _ => r with hρdef
  set 𝔔 := 𝔭.comap (tateToConv (K := Ki) (m := G.n) hr) with h𝔔def
  haveI h𝔔 : 𝔔.IsPrime := Ideal.comap_isPrime _ _
  set Y := anZeroAt zσ ρ 𝔔 with hYdef
  -- `z_σ ∈ Y`
  have hzY : zσ ∈ Y := by
    refine ⟨fun i => by simp only [sub_self, norm_zero, hρdef]; exact hr.le, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    rw [sub_self, evalPS_zero]
    exact constantCoeff_eq_zero_of_mem 𝔭 h𝔭.ne_top _ hg
  -- `e(Y) ⊆ V`
  have hexpQ : ∀ f ∈ vanishingIdeal Kb V,
      Sec7PosFibres.expAt G zσ ρ (MvPolynomial.map (algebraMap Kb Ki) f) ∈ 𝔔 := by
    intro f hf
    show tateToConv hr _ ∈ 𝔭
    apply h𝔭Z
    apply Ideal.subset_span
    refine ⟨r, hr, (Sec7PosFibres.expAt G zσ ρ (MvPolynomial.map (algebraMap Kb Ki) f)).2,
      fun z hz _ => ?_⟩
    change evalPS ((Sec7PosFibres.expAt G zσ ρ _ : polydiscRing Ki ρ) :
      MvPowerSeries (Fin G.n) Ki) (z - zσ) = 0
    rw [Sec7PosFibres.evalPS_expAt, MvPolynomial.aeval_map_algebraMap]
    exact (RigidBaseChange.mem_baseExt_iff V _).1 hz.2 f hf
  have hYV : ∀ y ∈ Y, G.expPt Ki y ∈ baseExt V := by
    intro y hy
    refine (RigidBaseChange.mem_baseExt_iff V _).2 fun f hf => ?_
    have := hy.2 _ ⟨_, hexpQ f hf, rfl⟩
    rwa [Sec7PosFibres.evalPS_expAt, MvPolynomial.aeval_map_algebraMap] at this
  -- the Zariski closure of the germ contains `Y`
  have hzar : ∀ P, P ∈ germZar zσ 𝔭 → P ∈ vanishingIdeal Ki Y := by
    intro P hP
    have hP' : polyTate ρ (shiftEquiv zσ P) ∈ 𝔔 := by
      show tateToConv hr _ ∈ 𝔭
      have : polyGerm zσ P = tateToConv hr (polyTate ρ (shiftEquiv zσ P)) := by
        rw [polyGerm_eq_comp zσ hr]; rfl
      rw [← this]; exact hP
    rw [mem_vanishingIdeal_iff]
    intro y hy
    have := hy.2 _ ⟨_, hP', rfl⟩
    rw [coe_polyTate, evalPS_coe_polynomial] at this
    have hsh : (shiftEquiv zσ P : MvPolynomial (Fin G.n) Ki) =
        aeval (fun i => MvPolynomial.C (zσ i) + MvPolynomial.X i) P := rfl
    rw [hsh, eval_aeval_polyMap] at this
    have hpm : WeakZilberPink.polyMap (fun i => MvPolynomial.C (zσ i) + MvPolynomial.X i)
        (y - zσ) = y := by funext i; simp [WeakZilberPink.polyMap]
    rw [hpm] at this
    exact this
  -- Ax-Schanuel
  set Zh := zeroLocus Ki (vanishingIdeal Ki Y) with hZhdef
  set V' := zeroLocus Ki (vanishingIdeal Ki (G.expPt Ki '' Y)) with hV'def
  have hZirr : IsIrred Zh :=
    DimCoset.isIrred_closure (vanishingIdeal_anZeroAt_isPrime zσ hρ 𝔔 h𝔔 ⟨zσ, hzY⟩)
  have hV'irr : IsIrred V' :=
    DimCoset.isIrred_closure (Sec7PosFibres.vanishingIdeal_exp_isPrime G hρ zσ 𝔔 h𝔔)
  set R₁ := G.relSysAnalytic 𝔔 with hR₁
  have hYlie := Sec7PosFibres.subset_transl_lieSet G zσ 𝔔 zσ hzY
  have hYZ : Y ⊆ Zh := fun z hz => by
    rw [hZhdef, mem_zeroLocus_iff]
    intro f hf
    exact (mem_vanishingIdeal_iff.1 hf) z hz
  have hsubV' : G.expPt Ki '' Y ⊆ V' := fun z hz => by
    rw [hV'def, mem_zeroLocus_iff]
    intro f hf
    exact (mem_vanishingIdeal_iff.1 hf) z hz
  have hV'V : V' ⊆ baseExt V :=
    DimCoset.closure_subset ⟨_, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hYV y hy)
  have hexpH : G.expPt Ki '' Y ⊆ transl (G.expPt Ki zσ) (R₁.specialSet Ki) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hYlie hy
    refine ⟨G.expPt Ki u, ?_, (ALProof.expPt_add G zσ u).symm⟩
    rw [← special_exp_image_proof G R₁]
    exact ⟨u, hu, rfl⟩
  have hV'H : V' ⊆ transl (G.expPt Ki zσ) (R₁.specialSet Ki) :=
    DimCoset.closure_subset (ALProof.isZarClosed_transl _ ⟨_, rfl⟩) hexpH
  obtain ⟨⟨hSsub, hSprime⟩, hSdim⟩ := lieSet_isConnAlgSubgroup_proof G (C := Ki) R₁
  have hZlie : Zh ⊆ transl zσ (R₁.lieSet Ki) :=
    DimCoset.closure_subset (ALProof.isZarClosed_transl _ hSsub.closed) hYlie
  set W : Set (Fin G.n ⊕ Fin G.n → Ki) :=
    {z | (fun i => z (Sum.inl i)) ∈ Zh ∧ (fun i => z (Sum.inr i)) ∈ V'} with hWdef
  set γ : Fin G.n ⊕ Fin G.n → Ki := Sum.elim zσ (G.expPt Ki zσ) with hγ
  have hAS := (analyticAS_proof G hP hT (vanishingIdeal Ki (transl (-γ) W)) ρ hρ 𝔔
    (fun P hP' => by
      intro g hg
      refine mem_of_forall_anZeroAt zσ hρ 𝔔 h𝔔 g fun y hy => ?_
      rw [hg, Sec7PosFibres.evalPS_graphEval]
      refine (mem_vanishingIdeal_iff.1 hP') _ ⟨Sum.elim y (G.expPt Ki y), ⟨hYZ hy,
        hsubV' ⟨y, hy, rfl⟩⟩, ?_⟩
      funext j
      rcases j with i | i
      · simp [hγ, neg_add_eq_sub]
      · simp [hγ, Sec7PosFibres.expPt_sub, neg_add_eq_sub])).1
  rw [varDim_closure, varDim_transl] at hAS
  have hk : ((e + R₁.dim : ℕ) : WithBot ℕ∞) ≤ varDim W := by
    calc ((e + R₁.dim : ℕ) : WithBot ℕ∞) = (e : WithBot ℕ∞) + (R₁.dim : WithBot ℕ∞) := by
          push_cast; rfl
      _ ≤ _ := add_le_add_left hdimT _
      _ ≤ _ := hAS
  -- counting independent coordinates
  obtain ⟨v, hv⟩ := Optimal.varDim_irred_nat hV'irr
  obtain ⟨s, hscard, hs⟩ := Optimal.exists_indepOn hk
  have hL : Optimal.IndepOn Zh s.toLeft :=
    Optimal.indepOn_restrict (Z := W) Sum.inl (fun z hz => hz.1)
      (fun i => ⟨Sum.inl i.1, Finset.mem_toLeft.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have hR : Optimal.IndepOn V' s.toRight :=
    Optimal.indepOn_restrict (Z := W) Sum.inr (fun z hz => hz.2)
      (fun i => ⟨Sum.inr i.1, Finset.mem_toRight.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have c2 : s.toLeft.card ≤ R₁.dim := by
    have hirr : IsIrred (transl zσ (R₁.lieSet Ki)) :=
      ALProof.isIrred_transl zσ ⟨hSsub.closed, hSprime⟩
    have := Optimal.card_le_varDim_of_indepOn hirr (Sec7PosFibres.indepOn_mono hZlie hL)
    rw [varDim_transl, hSdim] at this
    exact_mod_cast this
  have c3 : s.toRight.card ≤ v := by
    have := Optimal.card_le_varDim_of_indepOn hV'irr hR
    rw [hv] at this
    exact_mod_cast this
  -- the linear fibre bound
  set κ := (Rel.interL R₁).dim with hκ
  set Fz := zeroLocus Ki (germZarImage zσ 𝔭 (ch.rowPolys M₀)) with hFz
  haveI : (germZar zσ 𝔭).IsPrime := Ideal.comap_isPrime _ _
  haveI hFp : (germZarImage zσ 𝔭 (ch.rowPolys M₀)).IsPrime := by
    unfold germZarImage; exact Ideal.comap_isPrime _ _
  have hFirr : IsIrred Fz := DimCoset.isIrred_zeroLocus_prime _
  have hFdim : varDim Fz = ringKrullDim (MvPolynomial ch.RIdx Ki ⧸ germZarImage zσ 𝔭 (ch.rowPolys M₀)) := by
    unfold varDim
    rw [hFz, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  have hZF : ∀ z ∈ Zh, rowLin ch M₀ z ∈ Fz := by
    intro z hz
    rw [hFz, mem_zeroLocus_iff]
    intro Q hQ
    have h3 : aeval (ch.rowPolys M₀) Q ∈ vanishingIdeal Ki Y := hzar _ hQ
    have h4 : eval z (aeval (ch.rowPolys M₀) Q) = 0 := (mem_zeroLocus_iff.1 hz) _ h3
    rw [eval_aeval_polyMap] at h4
    show eval (rowLin ch M₀ z) Q = 0
    have hpm : WeakZilberPink.polyMap (ch.rowPolys M₀) z = rowLin ch M₀ z := by
      funext r'
      simp [WeakZilberPink.polyMap, rowLin, Chart.rowEq, Chart.rowPolys]
    rw [hpm] at h4
    exact h4
  have hker : (lieSub G Ki R₁ ⊓ LinearMap.ker (rowLin ch M₀) : Submodule Ki (Fin G.n → Ki)) =
      lieSub G Ki (Rel.interL R₁) := by
    rw [lieSub_inf, inf_comm]
    congr 1
    ext z
    rw [LinearMap.mem_ker, mem_lieSub hG.1]
    exact (hM₀ z).symm
  have hfib := varDim_le_linFibre zσ (lieSub G Ki R₁)
    (fun z hz => by
      obtain ⟨u, hu, rfl⟩ := hZlie hz
      exact ⟨u, (mem_lieSub hG.1 R₁ u).2 hu, rfl⟩) (rowLin ch M₀) hFirr hZF
  rw [hker, finrank_lieSub hG.1, hFdim] at hfib
  have c1 : s.toLeft.card ≤ e + κ := by
    have := (Optimal.card_le_varDim_of_indepOn hZirr hL).trans
      (hfib.trans (add_le_add h2 le_rfl))
    exact_mod_cast this
  have hsum := Finset.card_toLeft_add_card_toRight (u := s)
  have hv1 : 1 ≤ v := by omega
  have hRv : R₁.dim ≤ κ + v := by omega
  -- descent and optimality
  obtain ⟨t₀, R₀, ht₀, hS₀⟩ := hcl.1
  have hHalg : IsAlgSubgroup (Rel.specialSet Kb) :=
    (special_isConnAlgSubgroup_proof G (C := Kb) Rel).1.1
  have ht₀S : t₀ ∈ transl t (Rel.specialSet Kb) := by
    rw [hS₀]
    exact ⟨0, (special_isConnAlgSubgroup_proof G (C := Kb) R₀).1.1.zero_mem, add_zero _⟩
  have hxS : x ∈ transl t₀ (Rel.specialSet Kb) := by
    obtain ⟨h₁, hh₁, hx₁⟩ := hcl.2.1 (Set.mem_singleton x)
    obtain ⟨h₂, hh₂, ht₂⟩ := ht₀S
    refine ⟨h₁ + -h₂, hHalg.add_mem _ hh₁ _ (hHalg.neg_mem _ hh₂), ?_⟩
    rw [← hx₁, ← ht₂]
    dsimp only
    abel
  have hxKi : embPt x ∈ transl (embPt t₀) (Rel.specialSet Ki) := by
    rw [Proofs.Descent.transl_specialSet_eq_bc G (C := Ki) t₀ Rel, Proofs.Descent.bc,
      mem_zeroLocus_iff]
    intro f hf
    rw [aeval_embPt, (mem_vanishingIdeal_iff.1 hf) x hxS, map_zero]
  have hV'sum : V' ⊆ transl (embPt t₀) ((Rel.sumL R₁).specialSet Ki) := by
    intro w hw
    obtain ⟨h, hh, rfl⟩ := hV'H hw
    rw [hzσ]
    exact OptimalProofs.add_mem_transl_sumL G hxKi hh
  set 𝒱 := Proofs.Descent.kbClosure (Kb := Kb) V' with h𝒱def
  have h𝒱irr : IsIrred 𝒱 := Proofs.Descent.isIrred_kbClosure hV'irr
  have h𝒱S : 𝒱 ⊆ transl t₀ ((Rel.sumL R₁).specialSet Kb) :=
    Proofs.Descent.kbClosure_subset (ALProof.isZarClosed_transl _ ⟨_, rfl⟩)
      (by rw [← Proofs.Descent.transl_specialSet_eq_bc]; exact hV'sum)
  have h𝒱V : 𝒱 ⊆ V := Proofs.Descent.kbClosure_subset hV.1 (fun w hw => by
      rw [Proofs.Descent.bc, mem_zeroLocus_iff]
      exact (RigidBaseChange.mem_baseExt_iff V w).1 (hV'V hw))
  have hxV' : embPt x ∈ V' := hzσ ▸ hsubV' ⟨zσ, hzY, rfl⟩
  have hx𝒱 : x ∈ 𝒱 := by
    rw [h𝒱def, Proofs.Descent.kbClosure, mem_zeroLocus_iff]
    intro f hf
    have := (mem_vanishingIdeal_iff.1 hf) _ hxV'
    rw [aeval_embPt] at this
    exact (FaithfulSMul.algebraMap_injective Kb Ki) (this.trans (map_zero _).symm)
  have h𝒱dim : (v : WithBot ℕ∞) ≤ varDim 𝒱 := by
    obtain ⟨s', hs'card, hs'⟩ := Optimal.exists_indepOn (Z := V') (k := v) hv.ge
    rw [← hs'card]
    refine Optimal.card_le_varDim_of_indepOn h𝒱irr fun p hp => ?_
    apply MvPolynomial.map_injective (algebraMap Kb Ki) (FaithfulSMul.algebraMap_injective Kb Ki)
    rw [map_zero]
    apply hs'
    rw [mem_vanishingIdeal_iff]
    intro w hw
    have hw' := Proofs.Descent.subset_bc_kbClosure (Kb := Kb) hV'irr hw
    rw [Proofs.Descent.bc, mem_zeroLocus_iff] at hw'
    rw [← MvPolynomial.map_rename, MvPolynomial.aeval_map_algebraMap]
    exact hw' _ hp
  have h𝒱ne : 𝒱 ≠ {x} := by
    intro h
    rw [h, OptimalProofs.varDim_singleton] at h𝒱dim
    have : v ≤ 0 := by exact_mod_cast h𝒱dim
    omega
  have hopt := hx.2.2 𝒱 h𝒱irr (Set.singleton_subset_iff.2 hx𝒱) h𝒱V h𝒱ne
  rw [OptimalProofs.varDim_singleton] at hopt
  have hsd : specialDim G Kb 𝒱 ≤ (Rel.sumL R₁).dim := OptimalProofs.specialDim_le G ht₀ h𝒱S
  have hRel : (Rel.dim : WithBot ℕ∞) = specialDim G Kb {x} := by
    rw [← OptimalProofs.varDim_specialClosure G hcl, OptimalProofs.varDim_transl_specialSet]
  obtain ⟨d𝒱, hd𝒱⟩ := Optimal.varDim_irred_nat h𝒱irr
  rw [hd𝒱] at hopt h𝒱dim
  have hRel' : Rel.dim = specialDim G Kb {x} := by exact_mod_cast hRel
  rw [← hRel'] at hopt
  have hopt' : Rel.dim + d𝒱 < specialDim G Kb 𝒱 := by
    have : ((Rel.dim + d𝒱 : ℕ) : WithBot ℕ∞) < ((specialDim G Kb 𝒱 : ℕ) : WithBot ℕ∞) := by
      push_cast; simpa using hopt
    exact_mod_cast this
  have hvd : v ≤ d𝒱 := by exact_mod_cast h𝒱dim
  have hsumint := OptimalProofs.dim_sumL_add_dim_interL G Rel R₁
  omega

end

end ZilberPinkLowDim.Sec7Proofs
