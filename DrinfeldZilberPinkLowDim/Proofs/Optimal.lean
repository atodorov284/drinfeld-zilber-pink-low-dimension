module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.AtypicalBasic
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Zilber-Pink in low dimension, Section 4: optimal subvarieties (tasks ZL-9 and ZL-10)

Goal document: `goals/zilber-pink-low-dim/README.md`, task split `STATEMENTS.md` section 4.
Manuscript: `~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, Section
`sec:optimal`, Lemmas `lem:atypical`, `lem:isolation`, `lem:optweak`, `lem:wslocus`,
`lem:anclosed`.

This file proves the statements `atypical_proper`, `atypical_optimal`, `atypical_finite`,
`isolation`, `defect_mono`, `optimal_weaklyOptimal`, `wslocus_optimal`, `wslocus_eq`,
`anLocus_closed` of `ZilberPinkLowDim.Statement` as `*_proof` theorems of the same types.

## Notes on the proofs

* `dim ⟨W⟩` is `ZilberPink.specialDim`, an infimum over the torsion translates `t + H_R ⊇ W`.
  The infimum is attained (`specialDim_spec`), and `specialDim W ≤ dim H_R` for every such
  translate (`specialDim_le`). This replaces the special closure `⟨W⟩` (Lemma `lem:pi`(c)) in
  `lem:atypical`, `lem:optweak` and `lem:wslocus`: no component-of-intersection argument is
  needed. If `S = ⟨W⟩` is given (`IsSpecialClosure`), then `dim S = specialDim W`
  (`varDim_specialClosure`).
* `lem:atypical`, last sentence: if `dim ⟨V⟩ < dim Q`, then `V` itself is atypical in `Q` and is
  the only maximal atypical subvariety; otherwise `dim Q = dim ⟨V⟩` and the argument of (b)
  applies with `Q` in place of `⟨V⟩` (`maxAtypical_optimal`).
* `lem:optweak`: with `Y = J_{B_0}` and `⟨A_0⟩ = t + H_{R_A}`, the translate
  `t + H_{R_A} + J_{B_0}` contains `B_0`, and `J_{A_0} ⊆ H_{R_A} ∩ J_{B_0}`, so the claim is the
  dimension formula `dim (L + L') + dim (L ∩ L') = dim L + dim L'`.
* `lem:wslocus` and `lem:anclosed`: `Σ(V)` is finite by `WeakZilberPink.Anomalous.optimal_deg`
  (Theorem `thm:W3` for the family of varieties of bounded degree). The closedness of
  `{y ∈ Y : dim_y (Y ∩ (y + J)) ≥ e}` is `WeakZilberPink.Anomalous.isZarClosed_locus` (the upper
  semicontinuity used in the companion paper's `cor:anomalous`), so no quotient map `f_N` is
  needed. The hypotheses `IsNormalized G` and `HasMaxOrders G` of `anLocus_closed` are not used,
  and neither are `H_Pink`, `H_Tate` in the statements of `lem:atypical`, `lem:isolation`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace OptimalProofs

/-! ## 1. Generalities on closed sets -/

section Closed

variable {C : Type u} [Field C]

/-- A point has dimension `0`. -/
theorem varDim_singleton {σ : Type*} (z : σ → C) : varDim ({z} : Set (σ → C)) = 0 := by
  have hvan : vanishingIdeal C ({z} : Set (σ → C)) =
      RingHom.ker (aeval z : MvPolynomial σ C →ₐ[C] C) := by
    ext f
    simp [mem_vanishingIdeal_iff, RingHom.mem_ker]
  have hsurj : Function.Surjective (aeval z : MvPolynomial σ C →ₐ[C] C) :=
    fun c => ⟨MvPolynomial.C c, by simp⟩
  unfold varDim
  rw [hvan, ringKrullDim_eq_of_ringEquiv
    (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv]
  exact ringKrullDim_eq_zero_of_field C

/-- An arbitrary intersection of closed sets is closed. -/
theorem isZarClosed_iInter {σ ι : Type*} [Finite σ] [IsAlgClosed C] (A : ι → Set (σ → C))
    (hA : ∀ i, IsZarClosed (A i)) : IsZarClosed (⋂ i, A i) := by
  refine ⟨vanishingIdeal C (⋂ i, A i), le_antisymm ?_ ?_⟩
  · intro x hx f hf
    exact (mem_vanishingIdeal_iff.1 hf) x hx
  · intro z hz
    refine Set.mem_iInter.2 fun i => ?_
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed (hA i)]
    exact zeroLocus_anti_mono (vanishingIdeal_anti_mono (Set.iInter_subset A i)) hz

/-- A union of closed sets indexed by a finite set is closed. -/
theorem isZarClosed_biUnion_finite {σ ι : Type*} [Finite σ] [IsAlgClosed C] {s : Set ι}
    (hs : s.Finite) (A : ι → Set (σ → C)) (hA : ∀ i ∈ s, IsZarClosed (A i)) :
    IsZarClosed (⋃ i ∈ s, A i) := by
  have h := Anomalous.isZarClosed_biUnion hs.toFinset A (fun i hi => hA i (hs.mem_toFinset.1 hi))
  have heq : (⋃ i ∈ hs.toFinset, A i) = ⋃ i ∈ s, A i := by
    ext x
    simp
  rwa [heq] at h

end Closed

/-! ## 2. Special subvarieties and `dim ⟨W⟩` -/

section Special

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem varDim_transl_specialSet (t : Fin G.n → C) (R : G.RelSys) :
    varDim (transl t (R.specialSet C)) = (R.dim : WithBot ℕ∞) := by
  rw [varDim_transl]
  exact SpecialGeneric.varDim_specialSet C R

theorem isIrred_specialSet (R : G.RelSys) : IsIrred (R.specialSet C) :=
  ⟨SpecialGeneric.specialSet_isZarClosed C R, by
    rw [SpecialGeneric.vanishingIdeal_specialSet]
    exact SpecialGeneric.specialIdeal_isPrime C R⟩

theorem isIrred_transl_specialSet (t : Fin G.n → C) (R : G.RelSys) :
    IsIrred (transl t (R.specialSet C)) :=
  Periodic.isIrred_transl (isIrred_specialSet G R) t

theorem specialDim_le {W : Set (Fin G.n → C)} {t : Fin G.n → C} {R : G.RelSys}
    (ht : IsTorsion G C t) (hW : W ⊆ transl t (R.specialSet C)) : specialDim G C W ≤ R.dim :=
  Nat.sInf_le ⟨t, R, ht, rfl, hW⟩

/-- The infimum defining `dim ⟨W⟩` is attained. -/
theorem specialDim_spec (W : Set (Fin G.n → C)) :
    ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = specialDim G C W ∧
      W ⊆ transl t (R.specialSet C) := by
  have hne : {d | ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = d ∧
      W ⊆ transl t (R.specialSet C)}.Nonempty := by
    refine ⟨_, 0, RelSys.lieAll, Infra.isTorsion_zero, rfl, ?_⟩
    rw [SpecialGeneric.specialSet_lieAll C]
    intro x _
    exact ⟨x, trivial, zero_add x⟩
  obtain ⟨t, R, ht, hd, hW⟩ := Nat.sInf_mem hne
  exact ⟨t, R, ht, hd, hW⟩

/-- `S = ⟨W⟩` is `t + H_R` with `dim H_R = dim ⟨W⟩`. -/
theorem specialClosure_spec {S W : Set (Fin G.n → C)} (h : IsSpecialClosure G C S W) :
    ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ S = transl t (R.specialSet C) ∧
      R.dim = specialDim G C W := by
  obtain ⟨⟨t, R, ht, rfl⟩, hWS, hmin⟩ := h
  refine ⟨t, R, ht, rfl, le_antisymm ?_ (specialDim_le G ht hWS)⟩
  obtain ⟨t', R', ht', hd, hW'⟩ := specialDim_spec G W
  have hsub := hmin _ ⟨t', R', ht', rfl⟩ hW'
  have := varDim_mono hsub
  rw [varDim_transl_specialSet, varDim_transl_specialSet] at this
  rw [← hd]
  exact_mod_cast this

theorem varDim_specialClosure {S W : Set (Fin G.n → C)} (h : IsSpecialClosure G C S W) :
    varDim S = (specialDim G C W : WithBot ℕ∞) := by
  obtain ⟨t, R, -, rfl, hd⟩ := specialClosure_spec G h
  rw [varDim_transl_specialSet, hd]

/-- A subset `Z` of `⟨W⟩` has `dim ⟨Z⟩ ≤ dim ⟨W⟩`. -/
theorem specialDim_le_of_subset_closure {S W Z : Set (Fin G.n → C)}
    (h : IsSpecialClosure G C S W) (hZ : Z ⊆ S) : specialDim G C Z ≤ specialDim G C W := by
  obtain ⟨t, R, ht, rfl, hd⟩ := specialClosure_spec G h
  rw [← hd]
  exact specialDim_le G ht hZ

/-- `x + h ∈ t + H_{L + L'}` for `x ∈ t + H_L` and `h ∈ H_{L'}`. -/
theorem add_mem_transl_sumL {t x h : Fin G.n → C} {R R' : G.RelSys}
    (hx : x ∈ transl t (R.specialSet C)) (hh : h ∈ R'.specialSet C) :
    x + h ∈ transl t ((R.sumL R').specialSet C) := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨a + h, ?_, ?_⟩
  · rw [SpecialGeneric.specialSet_sumL C R R']
    exact ⟨a, ha, h, hh, rfl⟩
  · simp only
    abel

theorem dim_sumL_add_dim_interL (R R' : G.RelSys) :
    (R.sumL R').dim + (R.interL R').dim = R.dim + R'.dim := by
  obtain ⟨hi, hs⟩ := subspace_interL_sumL_proof G R R'
  unfold RelSys.dim
  rw [hi, hs]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem dim_sumL_le (R R' : G.RelSys) : (R.sumL R').dim ≤ R.dim + R'.dim := by
  have := dim_sumL_add_dim_interL G R R'
  omega

/-- The hypothesis `SubsetIffHyp` of `WeakZilberPink.Optimal`, from the proved
`specialSet_subset_iff`. -/
theorem subsetIffHyp : Optimal.SubsetIffHyp.{u} G :=
  fun _ _ _ _ R R' => specialSet_subset_iff_proof G R R'

theorem closureDim_spec (X : Set (Fin G.n → C)) (hX : IsIrred X) :
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ (∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)) ∧
      G.closureDim C X = R.dim := by
  obtain ⟨R, hR, hRx⟩ := special_closure_proof G X hX
  exact ⟨R, hR, hRx, Optimal.closureDim_eq C (subsetIffHyp G) hR⟩

/-- Irreducible closed subsets of `C^n` have natural dimensions `≤ n`. -/
theorem dimNat {X : Set (Fin G.n → C)} (hX : IsIrred X) : ∃ d : ℕ, varDim X = d ∧ d ≤ G.n := by
  obtain ⟨d, hd⟩ := Optimal.varDim_irred_nat hX
  refine ⟨d, hd, ?_⟩
  have := UAS.varDim_le_card X
  rw [hd, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact_mod_cast this

end Special

/-! ## 3. `lem:atypical` -/

section Atypical

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- An atypical `W` in `V` relative to `Q` has `dim V + dim ⟨W⟩ < dim W + dim Q`. -/
theorem atypical_ineq {Q V W : Set (Fin G.n → C)} (h : IsAtypical G C Q V W) :
    varDim V + (specialDim G C W : WithBot ℕ∞) < varDim W + varDim Q := by
  obtain ⟨t, R, ht, hc, hd⟩ := h
  have hle : specialDim G C W ≤ R.dim :=
    specialDim_le G ht (hc.2.1.trans Set.inter_subset_right)
  calc varDim V + (specialDim G C W : WithBot ℕ∞) ≤ varDim V + (R.dim : WithBot ℕ∞) := by
        gcongr
    _ < varDim W + varDim Q := hd

/-- If `V` is atypical in `Q`, it is the only maximal atypical subvariety of `V` in `Q`. -/
theorem maxAtypical_eq_singleton {Q V : Set (Fin G.n → C)} (hV : IsAtypical G C Q V V) :
    {W | IsMaxAtypical G C Q V W} = {V} := by
  ext W
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hW
    exact (hW.2 V hV (Infra.IsAtypical.subset hW.1)).symm
  · rintro rfl
    exact ⟨hV, fun W' hW' hWW' => Set.Subset.antisymm (Infra.IsAtypical.subset hW') hWW'⟩

/-- `V` is atypical in `Q` as soon as `V` lies in a torsion translate `t + H_R` with
`dim H_R < dim Q`. -/
theorem atypical_self {Q V : Set (Fin G.n → C)} (hV : IsIrred V) {t : Fin G.n → C}
    {R : G.RelSys} (ht : IsTorsion G C t) (hVt : V ⊆ transl t (R.specialSet C))
    (hlt : (R.dim : WithBot ℕ∞) < varDim Q) : IsAtypical G C Q V V := by
  refine ⟨t, R, ht, ⟨hV, Set.subset_inter subset_rfl hVt,
    fun X' _ hVX' hX' => Set.Subset.antisymm (hX'.trans Set.inter_subset_left) hVX'⟩, ?_⟩
  obtain ⟨d, hd, -⟩ := dimNat G hV
  rw [hd]
  obtain ⟨q, hq⟩ : ∃ q : ℕ, varDim Q = q := by
    induction h : varDim Q using WithBot.recBotCoe with
    | bot => rw [h] at hlt; exact absurd hlt (not_lt_bot)
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        exfalso
        have := UAS.varDim_le_card Q
        rw [h] at this
        have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((Nat.card (Fin G.n) : ℕ∞) : WithBot ℕ∞) := this
        rw [WithBot.coe_le_coe] at h'
        exact absurd h' (not_le.2 (ENat.natCast_lt_top _))
      | coe q => exact ⟨q, rfl⟩
  rw [hq] at hlt ⊢
  have : R.dim < q := by exact_mod_cast hlt
  exact_mod_cast (show d + R.dim < d + q by omega)

/-- **`lem:atypical`(b), general form.** If `dim Q = dim ⟨V⟩`, every maximal atypical
subvariety of `V` in `Q` is optimal in `V`. -/
theorem maxAtypical_optimal {Q V W : Set (Fin G.n → C)} (hV : IsIrred V)
    (hQ : varDim Q = (specialDim G C V : WithBot ℕ∞)) (hW : IsMaxAtypical G C Q V W) :
    IsOptimal G C W V := by
  have hWirr := Infra.IsAtypical.isIrred hW.1
  have hWV := Infra.IsAtypical.subset hW.1
  obtain ⟨dV, hdV, -⟩ := dimNat G hV
  obtain ⟨dW, hdW, -⟩ := dimNat G hWirr
  have hWineq : dV + specialDim G C W < dW + specialDim G C V := by
    have := atypical_ineq G hW.1
    rw [hdV, hdW, hQ] at this
    exact_mod_cast this
  refine ⟨hWirr, hWV, fun W' hW' hWW' hW'V hne => ?_⟩
  obtain ⟨d', hd', -⟩ := dimNat G hW'
  rw [hd', hdW]
  by_contra hcon
  have hcon' : specialDim G C W' + dW ≤ specialDim G C W + d' := by
    rw [not_lt] at hcon
    exact_mod_cast hcon
  -- a maximal `M ⊇ W'` in `V` with `δ(M) ≤ δ(W)`
  let P : Set (Fin G.n → C) → Prop := fun X => IsIrred X ∧ X ⊆ V ∧
    ∃ d : ℕ, varDim X = d ∧ specialDim G C X + dW ≤ specialDim G C W + d
  obtain ⟨M, hW'M, ⟨hM, hMV, dM, hdM, hMδ⟩, hMmax⟩ :=
    Infra.exists_maximal_superset P (fun _ h => h.1) ⟨hW', hW'V, d', hd', hcon'⟩
  obtain ⟨t, R, ht, hRd, hMt⟩ := specialDim_spec G M
  obtain ⟨X, hX, hMX⟩ := Optimal.exists_component_superset
    (Infra.isZarClosed_inter_transl_specialSet G C hV.1 t R) hM (Set.subset_inter hMV hMt)
  obtain ⟨dX, hdX, -⟩ := dimNat G hX.1
  have hdMX : dM ≤ dX := by
    have := varDim_mono hMX
    rw [hdM, hdX] at this
    exact_mod_cast this
  have hXat : IsAtypical G C Q V X := by
    refine ⟨t, R, ht, hX, ?_⟩
    rw [hdV, hdX, hQ, hRd]
    exact_mod_cast (show dV + specialDim G C M < dX + specialDim G C V by omega)
  have hXW := hW.2 X hXat ((hWW'.trans hW'M).trans hMX)
  apply hne
  exact Set.Subset.antisymm ((hW'M.trans hMX).trans hXW.le) hWW'

end Atypical

/-! ## 4. `lem:wslocus` and `lem:anclosed`: auxiliary facts -/

section WS

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- `H_R` is the closure `J` of each of its translates. -/
theorem isClosureOf_transl (y : Fin G.n → C) (R : G.RelSys) :
    R.IsClosureOf C (transl y (R.specialSet C)) := by
  have hy : y ∈ transl y (R.specialSet C) :=
    ⟨0, G.zero_mem_specialSet C R, by simp⟩
  refine ⟨⟨y, hy, subset_rfl⟩, fun R'' ⟨x₀, _, hsub⟩ => ?_⟩
  have hsub' := SpecialGeneric.subset_transl_of_mem C R'' hsub hy
  intro h hh
  obtain ⟨h'', hh'', heq⟩ := hsub' ⟨h, hh, rfl⟩
  have : h'' = h := add_left_cancel heq
  rwa [← this]

/-- A special subgroup of dimension `0` is `{0}`. -/
theorem specialSet_eq_zero_of_dim {R : G.RelSys} (h : R.dim = 0) :
    R.specialSet C = {0} := by
  by_contra hne
  have hlt := Anomalous.varDim_lt_of_ssubset (Anomalous.isIrred_singleton (0 : Fin G.n → C))
    (isIrred_specialSet G R) (Set.singleton_subset_iff.2 (G.zero_mem_specialSet C R))
    (Ne.symm hne)
  rw [varDim_singleton, SpecialGeneric.varDim_specialSet C R, h] at hlt
  exact absurd hlt (lt_irrefl _)

/-- `Σ(V)` is finite for every irreducible `V` (`thm:W3`). -/
theorem sigmaSet_finite (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧ ∀ (W : Set (Fin G.n → C)) (R : G.RelSys),
      G.IsWeaklyOptimal C W V → R.IsClosureOf C W → ∃ R' ∈ Sig, R'.specialSet C = R.specialSet C ∧
        R'.dim = R.dim := by
  obtain ⟨δ, hδ⟩ := Anomalous.exists_cutOutDeg G hV.1
  obtain ⟨Sig, hSig, hSigW⟩ := Anomalous.optimal_deg G hP hT δ
  refine ⟨Sig, hSig, fun W R hW hR => ?_⟩
  have hRx : ∀ x₀ ∈ W, W ⊆ transl x₀ (R.specialSet C) := by
    obtain ⟨⟨x₁, _, hW₁⟩, _⟩ := hR
    exact fun x₀ hx₀ => SpecialGeneric.subset_transl_of_mem C R hW₁ hx₀
  obtain ⟨R', hR'Sig, hR'eq⟩ := hSigW C V hδ hV W hW R hR hRx
  refine ⟨R', hR'Sig, le_antisymm ((specialSet_subset_iff_proof G R' R).2 hR'eq.le)
    ((specialSet_subset_iff_proof G R R').2 hR'eq.ge), ?_⟩
  unfold RelSys.dim
  rw [hR'eq]

theorem sigmaSet_finite' (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) : (sigmaSet G C V).Finite := by
  obtain ⟨Sig, hSig, h⟩ := sigmaSet_finite G hP hT V hV
  refine (hSig.image (fun R => R.specialSet C)).subset ?_
  rintro H ⟨W, R, hW, hR, rfl⟩
  obtain ⟨R', hR', hset, -⟩ := h W R hW hR
  exact ⟨R', hR', hset⟩

end WS

end OptimalProofs

open OptimalProofs

/-! ## 5. The statements -/

section Statements

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **`lem:atypical`(a).** -/
theorem atypical_proper_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (Q V S : Set (Fin G.n → C))
    (hQ : IsSpecialVar G C Q) (hV : IsIrred V) (hVQ : V ⊆ Q) (hS : IsSpecialClosure G C S V)
    (hSQ : S ⊂ Q) : {W | IsMaxAtypical G C Q V W} = {V} := by
  obtain ⟨⟨t, R, ht, rfl⟩, hVS, -⟩ := hS
  obtain ⟨tQ, RQ, -, rfl⟩ := hQ
  have hlt := Infra.varDim_lt_of_ssubset (isIrred_transl_specialSet G t R)
    (isIrred_transl_specialSet G tQ RQ) hSQ
  rw [varDim_transl_specialSet] at hlt
  exact maxAtypical_eq_singleton G (atypical_self G hV ht hVS hlt)

/-- **`lem:atypical`(b).** -/
theorem atypical_optimal_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (Q V W : Set (Fin G.n → C))
    (hV : IsIrred V) (hQ : IsSpecialClosure G C Q V) (hW : IsMaxAtypical G C Q V W) :
    IsOptimal G C W V :=
  maxAtypical_optimal G hV (varDim_specialClosure G hQ) hW

/-- **`lem:atypical`, last sentence.** -/
theorem atypical_finite_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) (hfin : (optimalSet G C V).Finite) (Q : Set (Fin G.n → C))
    (hQ : IsSpecialVar G C Q) (hVQ : V ⊆ Q) : {W | IsMaxAtypical G C Q V W}.Finite := by
  obtain ⟨tQ, RQ, htQ, rfl⟩ := hQ
  have hle : specialDim G C V ≤ RQ.dim := specialDim_le G htQ hVQ
  rcases Nat.lt_or_ge (specialDim G C V) RQ.dim with hlt | hge
  · obtain ⟨t, R, ht, hRd, hVt⟩ := specialDim_spec G V
    have hlt' : (R.dim : WithBot ℕ∞) < varDim (transl tQ (RQ.specialSet C)) := by
      rw [varDim_transl_specialSet, hRd]
      exact_mod_cast hlt
    rw [maxAtypical_eq_singleton G (atypical_self G hV ht hVt hlt')]
    exact Set.finite_singleton V
  · have hQd : varDim (transl tQ (RQ.specialSet C)) = (specialDim G C V : WithBot ℕ∞) := by
      rw [varDim_transl_specialSet]
      exact_mod_cast le_antisymm hge hle
    exact hfin.subset fun W hW => maxAtypical_optimal G hV hQd hW

/-- **`lem:isolation`.** -/
theorem isolation_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) :
    (∀ x ∈ optimalPoints G C V, ∀ S, IsSpecialClosure G C S {x} → IsIsolatedIn G C x (V ∩ S)) ∧
      ∀ W ∈ optimalSet G C V, ∀ S, IsSpecialClosure G C S W → IsComponentOf W (V ∩ S) := by
  -- the common argument: an irreducible `Z ⊋ W` in `V ∩ ⟨W⟩` contradicts optimality
  have key : ∀ W S Z : Set (Fin G.n → C), IsOptimal G C W V → IsSpecialClosure G C S W →
      IsIrred Z → W ⊆ Z → Z ⊆ V ∩ S → Z = W := by
    intro W S Z hW hS hZ hWZ hZS
    by_contra hne
    have h := hW.2.2 Z hZ hWZ (hZS.trans Set.inter_subset_left) hne
    have hsd := specialDim_le_of_subset_closure G hS (hZS.trans Set.inter_subset_right)
    obtain ⟨dZ, hdZ, -⟩ := dimNat G hZ
    obtain ⟨dW, hdW, -⟩ := dimNat G hW.1
    have hmono := varDim_mono hWZ
    rw [hdZ, hdW] at h hmono
    have h' : specialDim G C W + dZ < specialDim G C Z + dW := by exact_mod_cast h
    have hmono' : dW ≤ dZ := by exact_mod_cast hmono
    omega
  refine ⟨fun x hx S hS => ⟨⟨hx.2.1 rfl, hS.2.1 rfl⟩, fun Z hZ hxZ hZS =>
    key {x} S Z hx hS hZ (Set.singleton_subset_iff.2 hxZ) hZS⟩,
    fun W hW S hS => ⟨hW.1, Set.subset_inter hW.2.1 hS.2.1, fun X' hX' hWX' hX'S =>
      key W S X' hW hS hX' hWX' hX'S⟩⟩

/-- **`lem:optweak`, inequality.** -/
theorem defect_mono_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (A₀ B₀ : Set (Fin G.n → C))
    (hA : IsIrred A₀) (hB : IsIrred B₀) (hAB : A₀ ⊆ B₀) :
    specialDim G C B₀ + G.closureDim C A₀ ≤ specialDim G C A₀ + G.closureDim C B₀ := by
  obtain ⟨RB, -, hRBx, hcB⟩ := closureDim_spec G B₀ hB
  obtain ⟨RJ, hRJ, -, hcA⟩ := closureDim_spec G A₀ hA
  obtain ⟨t, RA, ht, hRAd, hAt⟩ := specialDim_spec G A₀
  obtain ⟨P, hP⟩ := Optimal.irred_nonempty hA
  -- `B₀ ⊆ t + H_{L_A + L_B}`
  have hB : specialDim G C B₀ ≤ (RA.sumL RB).dim := by
    refine specialDim_le G ht fun b hb => ?_
    obtain ⟨h, hh, rfl⟩ := hRBx P (hAB hP) hb
    exact add_mem_transl_sumL G (hAt hP) hh
  -- `J_{A₀} ⊆ H_{L_A ∩ L_B}`
  have hJA : RJ.subspace Kb ≤ RA.subspace Kb :=
    (specialSet_subset_iff_proof G RJ RA).1
      (hRJ.2 RA ⟨P, hP, SpecialGeneric.subset_transl_of_mem C RA hAt hP⟩)
  have hJB : RJ.subspace Kb ≤ RB.subspace Kb :=
    (specialSet_subset_iff_proof G RJ RB).1 (hRJ.2 RB ⟨P, hP, hAB.trans (hRBx P (hAB hP))⟩)
  have hJ : RJ.dim ≤ (RA.interL RB).dim := by
    apply Optimal.dim_le_dim
    rw [(subspace_interL_sumL_proof G RA RB).1]
    exact le_inf hJA hJB
  have := dim_sumL_add_dim_interL G RA RB
  rw [hcA, hcB, ← hRAd]
  omega

/-- **`lem:optweak`, consequence.** -/
theorem optimal_weaklyOptimal_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (W V : Set (Fin G.n → C)) (hV : IsIrred V) (hW : IsOptimal G C W V) :
    G.IsWeaklyOptimal C W V ∧
      ∀ R : G.RelSys, R.IsClosureOf C W → R.specialSet C ∈ sigmaSet G C V := by
  have hwo : G.IsWeaklyOptimal C W V := by
    refine ⟨hW.1, hW.2.1, fun W' hW' hWW' hW'V hne => ?_⟩
    have h := hW.2.2 W' hW' hWW' hW'V hne
    have hmono := defect_mono_proof G hP hT W W' hW.1 hW' hWW'
    obtain ⟨dW, hdW, -⟩ := dimNat G hW.1
    obtain ⟨d', hd', -⟩ := dimNat G hW'
    rw [hdW, hd'] at h ⊢
    have h' : specialDim G C W + d' < specialDim G C W' + dW := by exact_mod_cast h
    exact_mod_cast (show G.closureDim C W + d' < G.closureDim C W' + dW by omega)
  exact ⟨hwo, fun R hR => ⟨W, R, hwo, hR, rfl⟩⟩

/-- **`lem:wslocus`, first sentence.** -/
theorem wslocus_optimal_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) : Disjoint (optimalPoints G C V) (wsLocus G C V) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨y, R, hR1, hxZ, hZV⟩
  set Z := transl y (R.specialSet C) with hZdef
  have hZ : IsIrred Z := isIrred_transl_specialSet G y R
  have hdZ : varDim Z = (R.dim : WithBot ℕ∞) := varDim_transl_specialSet G y R
  have hne : Z ≠ {x} := by
    intro h
    rw [h, varDim_singleton] at hdZ
    have : R.dim = 0 := by exact_mod_cast hdZ.symm
    omega
  have h := hx.2.2 Z hZ (Set.singleton_subset_iff.2 hxZ) hZV hne
  rw [hdZ, varDim_singleton] at h
  have h' : specialDim G C {x} + R.dim < specialDim G C Z := by exact_mod_cast h
  -- `Z = x + H_R ⊆ t + H_{L_x + L}`
  obtain ⟨t, Rx, ht, hRxd, hxt⟩ := specialDim_spec G {x}
  have hZx := SpecialGeneric.subset_transl_of_mem C R (subset_refl Z) hxZ
  have hle : specialDim G C Z ≤ (Rx.sumL R).dim := by
    refine specialDim_le G ht fun z hz => ?_
    obtain ⟨h, hh, rfl⟩ := hZx hz
    exact add_mem_transl_sumL G (hxt rfl) hh
  have := dim_sumL_le G Rx R
  omega

/-- **`lem:wslocus`, second sentence.** -/
theorem wslocus_eq_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (V : Set (Fin G.n → Kb))
    (hV : IsIrred V) :
    wsLocus G Kb V = (⋃ H ∈ sigmaSet G Kb V, ⋃ (_ : H ≠ {0}), {x ∈ V | transl x H ⊆ V}) ∧
      IsZarClosed (wsLocus G Kb V) := by
  have hEq : wsLocus G Kb V =
      ⋃ H ∈ sigmaSet G Kb V, ⋃ (_ : H ≠ {0}), {x ∈ V | transl x H ⊆ V} := by
    ext v
    constructor
    · rintro ⟨y, R, hR1, hvZ, hZV⟩
      -- a maximal weakly special `M = y' + H_{R'}` in `V` containing `y + H_R`
      let P : Set (Fin G.n → Kb) → Prop := fun X => IsIrred X ∧ X ⊆ V ∧
        ∃ (y' : Fin G.n → Kb) (R' : G.RelSys), X = transl y' (R'.specialSet Kb)
      obtain ⟨M, hZM, ⟨hM, hMV, y', R', rfl⟩, hMmax⟩ :=
        Infra.exists_maximal_superset P (fun _ h => h.1)
          ⟨isIrred_transl_specialSet G y R, hZV, y, R, rfl⟩
      have hy'M : y' ∈ transl y' (R'.specialSet Kb) :=
        ⟨0, G.zero_mem_specialSet Kb R', by simp⟩
      -- `M` is weakly optimal in `V`
      have hwo : G.IsWeaklyOptimal Kb (transl y' (R'.specialSet Kb)) V := by
        refine ⟨hM, hMV, fun W' hW' hMW' hW'V hne => ?_⟩
        have hcM : G.closureDim Kb (transl y' (R'.specialSet Kb)) ≤ R'.dim :=
          Nat.sInf_le ⟨R', rfl, y', hy'M, subset_rfl⟩
        obtain ⟨RW, -, hRWx, hcW⟩ := closureDim_spec G W' hW'
        obtain ⟨x₀, hx₀⟩ := Optimal.irred_nonempty hW'
        have hW'sub := hRWx x₀ hx₀
        obtain ⟨d', hd', -⟩ := dimNat G hW'
        have hd'le : d' ≤ RW.dim := by
          have := varDim_mono hW'sub
          rw [hd', varDim_transl_specialSet] at this
          exact_mod_cast this
        have hd'lt : d' < RW.dim := by
          rcases Nat.lt_or_ge d' RW.dim with h | h
          · exact h
          · exfalso
            have heq : W' = transl x₀ (RW.specialSet Kb) := by
              by_contra hne'
              have hlt := Anomalous.varDim_lt_of_ssubset hW' (isIrred_transl_specialSet G x₀ RW)
                hW'sub hne'
              rw [hd', varDim_transl_specialSet] at hlt
              have : d' < RW.dim := by exact_mod_cast hlt
              omega
            exact hne (hMmax W' ⟨hW', hW'V, x₀, RW, heq⟩ hMW')
        rw [varDim_transl_specialSet, hd', hcW]
        exact_mod_cast (show G.closureDim Kb (transl y' (R'.specialSet Kb)) + d' <
          RW.dim + R'.dim by omega)
      have hsig : R'.specialSet Kb ∈ sigmaSet G Kb V :=
        ⟨_, R', hwo, isClosureOf_transl G y' R', rfl⟩
      have hR'1 : 1 ≤ R'.dim := by
        have := varDim_mono hZM
        rw [varDim_transl_specialSet, varDim_transl_specialSet] at this
        have : R.dim ≤ R'.dim := by exact_mod_cast this
        omega
      have hne0 : R'.specialSet Kb ≠ {0} := by
        intro h
        have := SpecialGeneric.varDim_specialSet Kb R'
        rw [h, varDim_singleton] at this
        have : R'.dim = 0 := by exact_mod_cast this.symm
        omega
      refine Set.mem_biUnion hsig (Set.mem_iUnion.2 ⟨hne0, hZV hvZ, ?_⟩)
      obtain ⟨h₀, hh₀, hv⟩ := hZM hvZ
      rintro _ ⟨h, hh, rfl⟩
      refine hMV ⟨h₀ + h, SpecialGeneric.specialSet_add_mem Kb R' hh₀ hh, ?_⟩
      simp only at hv ⊢
      rw [← hv]
      abel
    · intro hv
      obtain ⟨H, ⟨W, R, -, -, rfl⟩, hv⟩ := Set.mem_iUnion₂.1 hv
      obtain ⟨hne, hvV, hsub⟩ := Set.mem_iUnion.1 hv
      refine ⟨v, R, ?_, ⟨0, G.zero_mem_specialSet Kb R, by simp⟩, hsub⟩
      by_contra h0
      exact hne (specialSet_eq_zero_of_dim G (by omega))
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hfin : {H | H ∈ sigmaSet G Kb V ∧ H ≠ {0}}.Finite :=
    (sigmaSet_finite' G hP hT V hV).subset fun H hH => hH.1
  have heq2 : (⋃ H ∈ sigmaSet G Kb V, ⋃ (_ : H ≠ {0}), {x ∈ V | transl x H ⊆ V}) =
      ⋃ H ∈ {H | H ∈ sigmaSet G Kb V ∧ H ≠ {0}}, {x ∈ V | transl x H ⊆ V} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, and_assoc]
  rw [heq2]
  refine isZarClosed_biUnion_finite hfin _ fun H _ => ?_
  -- `{x ∈ V : x + H ⊆ V} = V ∩ ⋂_{h ∈ H} (V - h)`
  have heq3 : {x ∈ V | transl x H ⊆ V} =
      V ∩ ⋂ h : H, transl (-(h : Fin G.n → Kb)) V := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hxV, hsub⟩
      refine ⟨hxV, fun h => ⟨x + h, hsub ⟨h, h.2, rfl⟩, by simp⟩⟩
    · rintro ⟨hxV, hall⟩
      refine ⟨hxV, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hall ⟨h, hh⟩
      simp only at hwx
      have : w = x + h := by rw [← hwx]; abel
      show x + h ∈ V
      rw [← this]
      exact hw
  rw [heq3]
  exact Infra.isZarClosed_inter hV.1
    (isZarClosed_iInter _ fun h => Infra.isZarClosed_transl _ hV.1)

/-- **`lem:anclosed`** for any algebraically closed `C` and any product (the normalization and
maximal order hypotheses of the manuscript are not needed). -/
theorem anLocus_closed_general (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (Y : Set (Fin G.n → C)) (hY : IsIrred Y) (s : ℕ) :
    IsZarClosed (anLocus G C s Y) := by
  classical
  obtain ⟨Sig, hSig, hSigW⟩ := sigmaSet_finite G hP hT Y hY
  have hEq : anLocus G C s Y =
      ⋃ R ∈ Sig, Anomalous.locus Y (R.specialSet C) (max 1 (s + R.dim + 1 - G.n)) := by
    ext v
    constructor
    · rintro ⟨Z, ⟨hZ, y, J, hZJ, h1, hlt⟩, hZY, hvZ⟩
      obtain ⟨dZ, hdZ, hdZn⟩ := dimNat G hZ
      -- choose `W ⊇ Z` minimizing `dim J_W - dim W`, then maximizing `dim W`
      let Pm : ℕ → Prop := fun m => ∃ W : Set (Fin G.n → C), IsIrred W ∧ Z ⊆ W ∧ W ⊆ Y ∧
        ∃ d : ℕ, varDim W = d ∧ (G.closureDim C W + G.n - d) * (G.n + 1) + (G.n - d) = m
      have hPm : ∃ m, Pm m := ⟨_, Z, hZ, subset_rfl, hZY, dZ, hdZ, rfl⟩
      obtain ⟨W, hW, hZW, hWY, dW, hdW, hm⟩ := Nat.find_spec hPm
      have hdWn : dW ≤ G.n := by
        obtain ⟨d, hd, hdn⟩ := dimNat G hW
        rw [hdW] at hd
        have : dW = d := by exact_mod_cast hd
        omega
      have hmin : ∀ m, Pm m → Nat.find hPm ≤ m := fun m hm => Nat.find_min' hPm hm
      have hWopt : G.IsWeaklyOptimal C W Y := by
        refine ⟨hW, hWY, fun W' hW' hWW' hW'Y hne => ?_⟩
        obtain ⟨d', hd', hd'n⟩ := dimNat G hW'
        have hlt' : dW < d' := by
          have := Anomalous.varDim_lt_of_ssubset hW hW' hWW' (Ne.symm hne)
          rw [hdW, hd'] at this
          exact_mod_cast this
        rw [hd', hdW]
        by_contra hcon
        have hcon' : G.closureDim C W' + dW ≤ G.closureDim C W + d' := by
          rw [not_lt] at hcon
          exact_mod_cast hcon
        have := hmin _ ⟨W', hW', hZW.trans hWW', hW'Y, d', hd', rfl⟩
        rw [← hm] at this
        have hlex := Anomalous.lex_lt (N := G.n + 1)
          (show G.closureDim C W' + G.n - d' ≤ G.closureDim C W + G.n - dW by omega)
          (show G.n - d' < G.n - dW by omega)
        omega
      obtain ⟨RW, hRW, hRWx, hcW⟩ := closureDim_spec G W hW
      obtain ⟨R', hR'Sig, hset, hdimeq⟩ := hSigW W RW hWopt hRW
      have hcZ : G.closureDim C Z ≤ J.dim :=
        Nat.sInf_le ⟨J, rfl, v, hvZ, SpecialGeneric.subset_transl_of_mem C J hZJ hvZ⟩
      have hmZ := hmin _ ⟨Z, hZ, subset_rfl, hZY, dZ, hdZ, rfl⟩
      rw [← hm] at hmZ
      have hAW := Anomalous.le_of_lex_le (show G.n - dZ < G.n + 1 by omega) hmZ
      have h1' : 1 ≤ dZ := by rw [hdZ] at h1; exact_mod_cast h1
      have hlt'' : s + J.dim + 1 ≤ dZ + G.n := by rw [hdZ] at hlt; exact_mod_cast hlt
      have hdZW : dZ ≤ dW := by
        have := varDim_mono hZW
        rw [hdZ, hdW] at this
        exact_mod_cast this
      refine Set.mem_biUnion hR'Sig ⟨W, hW, hZW hvZ, hWY, ?_, ?_⟩
      · rw [hset]; exact hRWx v (hZW hvZ)
      · rw [hdW, hdimeq]
        exact_mod_cast (show max 1 (s + RW.dim + 1 - G.n) ≤ dW by omega)
    · intro hv
      obtain ⟨R, -, X, hX, hvX, hXY, hXH, hk⟩ := Set.mem_iUnion₂.1 hv
      obtain ⟨d, hd, -⟩ := dimNat G hX
      rw [hd] at hk
      have hk' : max 1 (s + R.dim + 1 - G.n) ≤ d := by exact_mod_cast hk
      refine ⟨X, ⟨hX, v, R, hXH, ?_, ?_⟩, hXY, hvX⟩
      · rw [hd]; exact_mod_cast (show 1 ≤ d by omega)
      · rw [hd]; exact_mod_cast (show s + R.dim + 1 ≤ d + G.n by omega)
  rw [hEq]
  exact isZarClosed_biUnion_finite hSig _ fun R _ =>
    Anomalous.isZarClosed_locus hY.1 (SpecialGeneric.specialSet_isZarClosed C R) _

/-- **`lem:anclosed`.** -/
theorem anLocus_closed_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) (s : ℕ) :
    IsZarClosed (anLocus G Kb s Y) :=
  anLocus_closed_general G hP hT Y hY s

end Statements

end

end ZilberPinkLowDim
