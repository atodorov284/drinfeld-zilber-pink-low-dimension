module

public import DrinfeldZilberPinkLowDim.Infra.RigidAffinoid
public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.AL
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialExp
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.LieSet
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset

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
# Section 7: `lem:posfibres` (positive-dimensional fibres of the incidence set)

Manuscript *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, Section 7,
Lemma `lem:posfibres`. Draft statement: `ZilberPinkLowDim.Sec7Draft.posfibres`
(`ZilberPinkLowDim.StatementSec7Draft`); `posfibres_proof` has its exact type.

## Proof (as in the manuscript)

Let `Y₁ = V(𝔔) ⊆ B(c, ρ)`, `a₀ ∈ Y₁` (nonempty by the affinoid Nullstellensatz
`mem_of_forall_anZeroAt`), `R₁ = relSysAnalytic 𝔔` (the relations constant on `Y₁`, i.e.
`L₁ = L_{Y₁}`). Then

* `Y₁ ⊆ a₀ + S_{L₁}` (`subset_transl_lieSet`), so `e(Y₁) ⊆ e(a₀) + H_{L₁}` (`thm:W1`,
  `special_exp_image_proof`, additivity of `e`);
* `V'`, the Zariski closure of `e(Y₁)`, is irreducible (its ideal is the contraction of the prime
  `𝔔` along `P ↦ P(e(c + X))`, by the Nullstellensatz), and lies in `V ∩ (e(a₀) + H_{L₁})`;
* `W = ((a + L₀) ∩ (a₀ + S_{L₁})) × V'` contains the graph of `e` over `Y₁`. Translating the
  centre `c` to `0` (`W - (c, e(c))`), `WeakZilberPink.analyticAS_proof` (centre `0`, the same
  prime `𝔔`) gives `dim Y₁ + dim L₁ ≤ dim W`;
* counting independent coordinates (`Optimal.IndepOn`) on `W`, at most `min(n - m, dim L₁)` lie in
  the first factor and at most `dim V'` in the second. So `dim V' ≥ 1` and
  `m + dim L₁ + 1 ≤ dim V' + n`: `V'` is `m`-anomalous, hence `s`-anomalous for every `s ≤ m`.

The hypotheses `hG`, `hV`, `hd`, `hm` of the draft statement are not used.
-/

universe u v w

namespace ZilberPinkLowDim.Sec7PosFibres

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid MvPolynomial

noncomputable section

/-! ## 1. Evaluation through the Taylor expansion -/

theorem evalPS_eq_cc_shift {K : Type*} [NormedField K] {n : ℕ} (F : MvPowerSeries (Fin n) K)
    (y : Fin n → K) : evalPS F y = MvPowerSeries.constantCoeff (shiftSeries y F) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change _ = ∑' m : Fin n →₀ ℕ, _
  unfold evalPS
  congr 1
  funext m
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

/-! ## 2. Independent coordinates on affine subspaces -/

section Indep

variable {σ C : Type*} [Field C]

theorem indepOn_mono {Z Z' : Set (σ → C)} (h : Z ⊆ Z') {s : Finset σ} (hs : Optimal.IndepOn Z s) :
    Optimal.IndepOn Z' s :=
  fun p hp => hs p (vanishingIdeal_anti_mono h hp)

/-- Independent coordinates on an affine subspace `a + L` number at most `dim L`. -/
theorem card_le_finrank_of_indepOn [Fintype σ] (a : σ → C) (L : Submodule C (σ → C))
    {t : Finset σ} (ht : Optimal.IndepOn (transl a (L : Set (σ → C))) t) :
    t.card ≤ Module.finrank C L := by
  classical
  by_contra hlt
  push Not at hlt
  let π : L →ₗ[C] (t → C) :=
    { toFun := fun v i => (v : σ → C) i.1
      map_add' := fun v w => by funext i; simp
      map_smul' := fun r v => by funext i; simp }
  have hrange : LinearMap.range π < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have h1 := LinearMap.finrank_range_le π
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
    omega
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hrange
  let p : MvPolynomial t C := ∑ i : t, MvPolynomial.C (f (Pi.single i 1)) *
    (MvPolynomial.X i - MvPolynomial.C (a i.1))
  have hev : ∀ w : t → C, MvPolynomial.eval w p = f (fun i => w i - a i.1) := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f]
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, map_sub, MvPolynomial.eval_X, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hp0 : p = 0 := by
    apply ht
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨v, hv, rfl⟩
    rw [aeval_rename]
    change MvPolynomial.eval _ p = 0
    rw [hev]
    have hk := LinearMap.mem_ker.1 (hfle ⟨⟨v, hv⟩, rfl⟩)
    convert hk using 2
    funext i
    simp [π]
  apply hf0
  refine LinearMap.ext fun w => ?_
  have := hev (fun i => w i + a i.1)
  rw [hp0] at this
  simp only [map_zero, add_sub_cancel_right] at this
  simpa using this.symm

end Indep

/-! ## 3. The analytic set `Y₁ = V(𝔔)` -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

theorem evalPS_graphEval (P : MvPolynomial (Fin G.n ⊕ Fin G.n) Ki) (y : Fin G.n → Ki) :
    evalPS (G.graphEval Ki P) y = aeval (Sum.elim y (G.expPt Ki y)) P := by
  rw [evalPS_eq_cc_shift, ALProof.cc_shift_graphEval]

theorem evalPS_aeval_X (p : MvPolynomial (Fin G.n) Ki) (y : Fin G.n → Ki) :
    evalPS (aeval MvPowerSeries.X p) y = aeval y p := by
  rw [evalPS_eq_cc_shift, ALProof.cc_shift_poly G]

theorem expPt_sub (x y : Fin G.n → Ki) : G.expPt Ki (x - y) = G.expPt Ki x - G.expPt Ki y := by
  have := ALProof.expPt_add G (y) (x - y)
  rw [add_sub_cancel] at this
  rw [this, add_sub_cancel_left]

theorem anZeroAt_nonempty {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] {m : ℕ} (c : Fin m → K) {ρ : Fin m → ℝ} (hρ : IsRadius K ρ)
    (𝔔 : Ideal (polydiscRing K ρ)) (h𝔔 : 𝔔.IsPrime) : (anZeroAt c ρ 𝔔).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact h𝔔.ne_top ((Ideal.eq_top_iff_one _).2
    (mem_of_forall_anZeroAt c hρ 𝔔 h𝔔 1 (by simp [h])))

/-- `Y₁ ⊆ a₀ + S_{L₁}` for `L₁ = L_{Y₁}` (`relSysAnalytic`). -/
theorem subset_transl_lieSet {ρ : Fin G.n → ℝ} (c : Fin G.n → Ki) (𝔔 : Ideal (polydiscRing Ki ρ))
    (a₀ : Fin G.n → Ki) (ha₀ : a₀ ∈ anZeroAt c ρ 𝔔) :
    anZeroAt c ρ 𝔔 ⊆ transl a₀ ((G.relSysAnalytic 𝔔).lieSet Ki) := by
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  have hgen : ∀ lam (c' : G.Idx lam → G.E lam), c' ∈ (G.relSysAnalytic 𝔔).R lam →
      ∀ u ∈ anZeroAt c ρ 𝔔, G.form Ki lam c' (G.nu (u - a₀)) = 0 := by
    intro lam c' hc' u hu
    refine G.form_eq_zero_of_mem_span lam _ _ ?_ c' hc'
    rintro c'' ⟨κ, hκ⟩
    have hval : ∀ x ∈ anZeroAt c ρ 𝔔, G.form Ki lam c'' (G.nu (x - c)) = κ := by
      intro x hx
      set p : MvPolynomial (Fin G.n) Ki := G.Pform (K := Ki) lam c'' - MvPolynomial.C κ with hp
      have hF : G.form (MvPowerSeries (Fin G.n) Ki) lam c'' (G.nu MvPowerSeries.X) -
          algebraMap Ki _ κ = aeval MvPowerSeries.X p := by
        rw [hp, map_sub, aeval_Pform, MvPolynomial.aeval_C]
      have hg := hκ (ALProof.polyToPD ρ p) (by rw [ALProof.coe_polyToPD, hF])
      have h0 := hx.2 _ ⟨_, hg, rfl⟩
      rw [ALProof.coe_polyToPD, evalPS_aeval_X, hp, map_sub, aeval_Pform,
        MvPolynomial.aeval_C] at h0
      simpa [sub_eq_zero] using h0
    have h1 := hval u hu
    have h2 := hval a₀ ha₀
    have : u - a₀ = (u - c) - (a₀ - c) := by abel
    rw [this, G.nu_sub, map_sub, h1, h2, sub_self]
  intro u hu
  refine ⟨u - a₀, ?_, by simp⟩
  exact (G.mem_subspace_iff _ _).2 fun lam c' hc' => hgen lam c' hc' u hu

/-- `P ↦ P(e(c + X))`, polynomials into the Tate algebra of `B(c, ρ)`. -/
def expAt (c : Fin G.n → Ki) (ρ : Fin G.n → ℝ) : MvPolynomial (Fin G.n) Ki →+* polydiscRing Ki ρ :=
  (((aeval (G.graphSer Ki)).comp (aeval fun i => MvPolynomial.C (G.expPt Ki c i) +
    MvPolynomial.X (Sum.inr i))).toRingHom).codRestrict _
    (fun P => ALProof.isRestricted_graphEval G ρ _)

theorem evalPS_expAt (c : Fin G.n → Ki) (ρ : Fin G.n → ℝ) (P : MvPolynomial (Fin G.n) Ki)
    (x : Fin G.n → Ki) :
    evalPS ((expAt G c ρ P : polydiscRing Ki ρ) : MvPowerSeries (Fin G.n) Ki) (x - c) =
      aeval (G.expPt Ki x) P := by
  change evalPS (G.graphEval Ki (aeval (fun i => MvPolynomial.C (G.expPt Ki c i) +
    MvPolynomial.X (Sum.inr i)) P)) (x - c) = _
  rw [evalPS_graphEval, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun w => aeval w P) (funext fun i => ?_)
  simp [expPt_sub]

/-- The polynomial vanishing ideal of `e(V(𝔔))` is prime. -/
theorem vanishingIdeal_exp_isPrime {ρ : Fin G.n → ℝ} (hρ : IsRadius Ki ρ) (c : Fin G.n → Ki)
    (𝔔 : Ideal (polydiscRing Ki ρ)) (h𝔔 : 𝔔.IsPrime) :
    (vanishingIdeal Ki (G.expPt Ki '' anZeroAt c ρ 𝔔)).IsPrime := by
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have hvan : ∀ P : MvPolynomial (Fin G.n) Ki,
      P ∈ vanishingIdeal Ki (G.expPt Ki '' anZeroAt c ρ 𝔔) ↔ expAt G c ρ P ∈ 𝔔 := by
    intro P
    rw [mem_vanishingIdeal_iff]
    constructor
    · intro h
      refine mem_of_forall_anZeroAt c hρ 𝔔 h𝔔 _ fun x hx => ?_
      rw [evalPS_expAt]
      exact h _ ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      rw [← evalPS_expAt G c ρ P x]
      exact hx.2 _ ⟨_, h, rfl⟩
  obtain ⟨x, hx⟩ := anZeroAt_nonempty c hρ 𝔔 h𝔔
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h1
    have := (mem_vanishingIdeal_iff.mp h1) _ ⟨x, hx, rfl⟩
    simp at this
  · rw [hvan, map_mul] at hPQ
    rcases h𝔔.mem_or_mem hPQ with h | h
    · exact Or.inl ((hvan P).mpr h)
    · exact Or.inr ((hvan Q).mpr h)

/-! ## 4. `lem:posfibres` -/

/-- **`lem:posfibres`**, first assertion: `e(Y₁)` lies in an `m`-anomalous subvariety of `V`. -/
theorem posfibres_anomalous (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (V : Set (Fin G.n → Kb)) (R : ℝ) (m : ℕ) (a : Fin G.n → Ki)
    (L₀ : Submodule Ki (Fin G.n → Ki)) (hL₀ : Module.finrank Ki L₀ + m = G.n) (c : Fin G.n → Ki)
    (ρ : Fin G.n → ℝ) (hρ : IsRadius Ki ρ) (Y₁ : Set (Fin G.n → Ki)) (b : ℕ) (hb : 1 ≤ b)
    (hY₁ : IsIrrAnSubset c ρ Y₁ b) (hY : Y₁ ⊆ ZR G V R ∩ transl a (L₀ : Set (Fin G.n → Ki))) :
    ∃ V' : Set (Fin G.n → Ki), IsAnomalous G Ki m V' ∧ V' ⊆ baseExt V ∧
      G.expPt Ki '' Y₁ ⊆ V' := by
  classical
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨𝔔, h𝔔, hdim, rfl⟩ := hY₁
  haveI := h𝔔
  obtain ⟨a₀, ha₀⟩ := anZeroAt_nonempty c hρ 𝔔 h𝔔
  set Y₁ := anZeroAt c ρ 𝔔 with hY₁def
  set R₁ := G.relSysAnalytic 𝔔 with hR₁
  have hYlie := subset_transl_lieSet G c 𝔔 a₀ ha₀
  -- the Zariski closure `V'` of `e(Y₁)`
  set V' := zeroLocus Ki (vanishingIdeal Ki (G.expPt Ki '' Y₁)) with hV'def
  have hV'irr : IsIrred V' :=
    DimCoset.isIrred_closure (vanishingIdeal_exp_isPrime G hρ c 𝔔 h𝔔)
  have hsubV' : G.expPt Ki '' Y₁ ⊆ V' := fun z hz => by
    rw [hV'def, mem_zeroLocus_iff]
    intro f hf
    exact (mem_vanishingIdeal_iff.1 hf) z hz
  have hV'V : V' ⊆ baseExt V :=
    DimCoset.closure_subset ⟨_, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (hY hx).1.2)
  have hexpH : G.expPt Ki '' Y₁ ⊆ transl (G.expPt Ki a₀) (R₁.specialSet Ki) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hYlie hx
    refine ⟨G.expPt Ki u, ?_, (ALProof.expPt_add G a₀ u).symm⟩
    rw [← special_exp_image_proof G R₁]
    exact ⟨u, hu, rfl⟩
  have hV'H : V' ⊆ transl (G.expPt Ki a₀) (R₁.specialSet Ki) :=
    DimCoset.closure_subset (ALProof.isZarClosed_transl _ ⟨_, rfl⟩) hexpH
  -- the algebraic set `W`
  set X : Set (Fin G.n → Ki) := transl a (L₀ : Set (Fin G.n → Ki)) ∩ transl a₀ (R₁.lieSet Ki)
    with hXdef
  set W : Set (Fin G.n ⊕ Fin G.n → Ki) :=
    {z | (fun i => z (Sum.inl i)) ∈ X ∧ (fun i => z (Sum.inr i)) ∈ V'} with hWdef
  set γ : Fin G.n ⊕ Fin G.n → Ki := Sum.elim c (G.expPt Ki c) with hγ
  set W' := transl (-γ) W with hW'def
  have hAS := (analyticAS_proof G hP hT (vanishingIdeal Ki W') ρ hρ 𝔔 (fun P hP' => by
    intro g hg
    refine mem_of_forall_anZeroAt c hρ 𝔔 h𝔔 g fun x hx => ?_
    rw [hg, evalPS_graphEval]
    refine (mem_vanishingIdeal_iff.1 hP') _ ⟨Sum.elim x (G.expPt Ki x), ?_, ?_⟩
    · exact ⟨⟨(hY hx).2, hYlie hx⟩, hsubV' ⟨x, hx, rfl⟩⟩
    · funext j
      rcases j with i | i
      · simp [hγ, neg_add_eq_sub]
      · simp [hγ, expPt_sub, neg_add_eq_sub])).1
  rw [varDim_closure, hW'def, varDim_transl, hdim] at hAS
  -- counting independent coordinates
  obtain ⟨v, hv⟩ := Optimal.varDim_irred_nat hV'irr
  have hk : ((b + R₁.dim : ℕ) : WithBot ℕ∞) ≤ varDim W := by exact_mod_cast hAS
  obtain ⟨s, hscard, hs⟩ := Optimal.exists_indepOn hk
  have h1 : Optimal.IndepOn X s.toLeft :=
    Optimal.indepOn_restrict (Z := W) Sum.inl (fun z hz => hz.1)
      (fun i => ⟨Sum.inl i.1, Finset.mem_toLeft.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have h2 : Optimal.IndepOn V' s.toRight :=
    Optimal.indepOn_restrict (Z := W) Sum.inr (fun z hz => hz.2)
      (fun i => ⟨Sum.inr i.1, Finset.mem_toRight.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have c1 : s.toLeft.card ≤ Module.finrank Ki L₀ :=
    card_le_finrank_of_indepOn a L₀ (indepOn_mono Set.inter_subset_left h1)
  have c2 : s.toLeft.card ≤ R₁.dim := by
    obtain ⟨⟨hSsub, hSprime⟩, hSdim⟩ := lieSet_isConnAlgSubgroup_proof G (C := Ki) R₁
    have hirr : IsIrred (transl a₀ (R₁.lieSet Ki)) :=
      ALProof.isIrred_transl a₀ ⟨hSsub.closed, hSprime⟩
    have := Optimal.card_le_varDim_of_indepOn hirr (indepOn_mono Set.inter_subset_right h1)
    rw [varDim_transl, hSdim] at this
    exact_mod_cast this
  have c3 : s.toRight.card ≤ v := by
    have := Optimal.card_le_varDim_of_indepOn hV'irr h2
    rw [hv] at this
    exact_mod_cast this
  have hsum := Finset.card_toLeft_add_card_toRight (u := s)
  refine ⟨V', ⟨hV'irr, G.expPt Ki a₀, R₁, hV'H, ?_, ?_⟩, hV'V, hsubV'⟩
  · rw [hv]; exact_mod_cast (show 1 ≤ v by omega)
  · rw [hv]; exact_mod_cast (show m + R₁.dim + 1 ≤ v + G.n by omega)

/-- `s`-anomalous for `s ≤ m` follows from `m`-anomalous. -/
theorem isAnomalous_mono {C : Type u} [Field C] [Algebra Kb C] {s m : ℕ} (hs : s ≤ m)
    {Z : Set (Fin G.n → C)} (hZ : IsAnomalous G C m Z) : IsAnomalous G C s Z := by
  obtain ⟨hirr, y, R, hsub, h1, h2⟩ := hZ
  refine ⟨hirr, y, R, hsub, h1, le_trans ?_ h2⟩
  exact_mod_cast (show s + R.dim + 1 ≤ m + R.dim + 1 by omega)

/-- **`lem:posfibres`**, exact type of `ZilberPinkLowDim.Sec7Draft.posfibres`. -/
theorem posfibres_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (d : ℕ) (hd : varDim V = d) (R : ℝ) (m : ℕ)
    (hm : d ≤ m) (a : Fin G.n → Ki) (L₀ : Submodule Ki (Fin G.n → Ki))
    (hL₀ : Module.finrank Ki L₀ + m = G.n) (c : Fin G.n → Ki) (ρ : Fin G.n → ℝ)
    (hρ : IsRadius Ki ρ) (Y₁ : Set (Fin G.n → Ki)) (b : ℕ) (hb : 1 ≤ b)
    (hY₁ : IsIrrAnSubset c ρ Y₁ b) (hY : Y₁ ⊆ ZR G V R ∩ transl a (L₀ : Set (Fin G.n → Ki))) :
    (∃ V' : Set (Fin G.n → Ki), IsAnomalous G Ki m V' ∧ V' ⊆ baseExt V ∧
      G.expPt Ki '' Y₁ ⊆ V') ∧
    ∀ s ≤ m, G.expPt Ki '' Y₁ ⊆ anLocus G Ki s (baseExt V) := by
  obtain ⟨V', hV'an, hV'V, hsub⟩ :=
    posfibres_anomalous G hP hT V R m a L₀ hL₀ c ρ hρ Y₁ b hb hY₁ hY
  exact ⟨⟨V', hV'an, hV'V, hsub⟩, fun s hs z hz =>
    ⟨V', isAnomalous_mono G hs hV'an, hV'V, hsub hz⟩⟩

end

end ZilberPinkLowDim.Sec7PosFibres
