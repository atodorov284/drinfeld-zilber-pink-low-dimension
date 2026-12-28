module

public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.SpecialTransl
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialSubset
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
public import DrinfeldZilberPinkLowDim.Infra.AlgGroup
public import DrinfeldZilberPinkLowDim.Proofs.ZL1
public import DrinfeldZilberPinkLowDim.Proofs.ZL2
public import DrinfeldZilberPinkLowDim.Proofs.Param
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Anomalous

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-17: `thm:maurin`

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1,
Section `sec:ML`, Theorem `thm:maurin`. Statement: `ZilberPinkLowDim.maurin` (frozen).

`thm:maurin` uses `thm:finiterank` (`ml_finite_rank`, task ZL-21), which is not proved yet. This
file proves `maurin_of_deps`, the frozen type of `maurin` with one extra explicit hypothesis
`hML : MLFiniteRankHyp`, the frozen type of `ml_finite_rank` (copied verbatim, all binders
generalized). Once `ml_finite_rank_proof` lands, `maurin_proof` is the one-liner
`maurin_of_deps @ml_finite_rank_proof`.

## Proof (manuscript, `thm:maurin`)

Choose `γ ∈ C` with `C ⊆ γ + J_C` (from `RJ.IsClosureOf`). The core `maurin_core` is the
manuscript's block computation: for each admissible `x` some nonzero `A`-multiple of `y = x - γ`
lies in the `A`-span of one fixed finite set `S₀ ⊆ G'(k̄)` (the `B_λ`-span of the coordinates of
`γ_λ`, written through a finite `A`-basis of `B_λ`). Then `y ∈ Γ' = {y | ∃ a ≠ 0, Φ_a y ∈ ⟨S₀⟩}`,
an `A`-module of finite rank (`isFinRankAModule_divHull`), and `C - γ` is an irreducible curve that
is not a translate of a one-dimensional special subgroup (`not_oneDim_transl`, since
`dim J_C ≥ 2`). `thm:finiterank` makes `(C - γ) ∩ Γ'` finite, and `x ↦ x - γ` is injective.

Status: `maurin_core` is proved from `maurin_sum_univ` (`H_x + J_C = G'`),
`isTorsion_of_mem_finite` and `maurin_projection` (the uniform projection of `γ` onto `J_C` along
any complementary special `H`), all proved. `maurin_projection`: `R_λ + R^J_λ = E_λ^{I_λ}`
(`sup_eq_top_of_finite`), so `β_i^{-1} e_i = ρ + r` with `ρ ∈ R_λ`, `r ∈ R^J_λ`; a row `u` with
differentials `D ρ_j β_j` (`exists_A_denom`) vanishes on `H` and `u - ψ_D e_i` vanishes on `J_C`,
so `ψ_D(j_i) = f_u(γ)`; `exists_endo_basis` writes every endomorphism through one finite family
after an `A`-multiple. Writing `γ = h + j` as there, `u = (x - γ) + j`
lies in `J_C ∩ (t' + H_x)`, so a multiple of `u` lies in the finite `A`-stable set `H_x ∩ J_C` and
`u` is torsion; hence `x - γ = u - j` is in the division hull.
-/

universe u v w z

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace ZL17

/-- **The frozen type of `ml_finite_rank`** (`thm:finiterank`), copied from
`ZilberPinkLowDim.Statement` with every binder of the section made explicit. -/
def MLFiniteRankHyp : Prop :=
  ∀ {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [IsAlgClosed Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki],
    H_Pink.{v} Fq → H_Tate.{v} Fq → H_PinkRutsche Fq Kb → H_BosserGalateau Fq Kb →
    H_BinyaminiKato Fq Ki → H_Poonen Fq Kb → H_Zywina Fq Kb → IsNormalized G → HasMaxOrders G →
    ∀ (Cv : Set (Fin G.n → Kb)), IsIrred Cv → varDim Cv = 1 →
    ¬ IsOneDimSpecialTranslate G Kb Cv → ∀ (Γ' : Set (Fin G.n → Kb)),
    IsFinRankAModule G Kb Γ' → (Cv ∩ Γ').Finite

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Modules

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [Algebra Kb C]

/-- The `A`-span of a set is an `A`-module. -/
theorem isAModule_aSpan (S : Set (Fin G.n → C)) : IsAModule G C (aSpan G C S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ hΓ; exact hΓ.1.1
  · intro x hx y hy Γ hΓ; exact hΓ.1.2.1 x (hx Γ hΓ) y (hy Γ hΓ)
  · intro a x hx Γ hΓ; exact hΓ.1.2.2 a x (hx Γ hΓ)

/-- The division hull `{y | ∃ a ≠ 0, Φ_a y ∈ ⟨S₀⟩}` of the `A`-span of a finite set. -/
def divHull (S₀ : Finset (Fin G.n → C)) : Set (Fin G.n → C) :=
  {y | ∃ a : Polynomial Fq, a ≠ 0 ∧ G.Phi C a y ∈ aSpan G C (S₀ : Set (Fin G.n → C))}

/-- The division hull of a finitely generated `A`-module has finite rank. -/
theorem isFinRankAModule_divHull (S₀ : Finset (Fin G.n → C)) :
    IsFinRankAModule G C (divHull G S₀) := by
  have hM := isAModule_aSpan G (C := C) (S₀ : Set (Fin G.n → C))
  refine ⟨⟨⟨1, one_ne_zero, ?_⟩, ?_, ?_⟩, S₀, fun y hy => hy⟩
  · rw [ZilberPink.Infra.Phi_zero']; exact hM.1
  · rintro x ⟨a, ha, hax⟩ y ⟨b, hb, hby⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [ZilberPink.Infra.Phi_add']
    refine hM.2.1 _ ?_ _ ?_
    · rw [mul_comm, ZilberPink.Infra.Phi_mul']; exact hM.2.2 b _ hax
    · rw [ZilberPink.Infra.Phi_mul']; exact hM.2.2 a _ hby
  · rintro c x ⟨a, ha, hax⟩
    refine ⟨a, ha, ?_⟩
    rw [ZilberPink.Infra.Phi_comm]
    exact hM.2.2 c _ hax

end Modules

variable (G : ProdModule Fq Kb)

/-- If `dim J_C ≥ 2`, then no translate of `C` is a translate of a one-dimensional special
subgroup. -/
theorem not_oneDim_transl (Cv : Set (Fin G.n → Kb)) (RJ : G.RelSys) (hRJ : RJ.IsClosureOf Kb Cv)
    (h2 : 2 ≤ RJ.dim) (γ : Fin G.n → Kb) :
    ¬ IsOneDimSpecialTranslate G Kb (transl γ Cv) := by
  rintro ⟨y, R, hR1, hyR⟩
  have hCv : Cv = transl (-γ + y) (R.specialSet Kb) := by
    ext v
    constructor
    · intro hv
      have : γ + v ∈ transl γ Cv := ⟨v, hv, rfl⟩
      rw [hyR] at this
      obtain ⟨h, hh, hh'⟩ := this
      refine ⟨h, hh, ?_⟩
      simp only at hh' ⊢
      rw [add_assoc, hh', neg_add_cancel_left]
    · rintro ⟨h, hh, rfl⟩
      have : y + h ∈ transl γ Cv := by rw [hyR]; exact ⟨h, hh, rfl⟩
      obtain ⟨v, hv, hv'⟩ := this
      simp only at hv' ⊢
      rw [add_assoc, ← hv', neg_add_cancel_left]
      exact hv
  have hx₀ : -γ + y ∈ Cv := by
    rw [hCv]; exact ⟨0, G.zero_mem_specialSet Kb R, add_zero _⟩
  have hsub := hRJ.2 R ⟨-γ + y, hx₀, hCv.le⟩
  rw [specialSet_subset_iff_proof G RJ R] at hsub
  have hle : RJ.dim ≤ R.dim := Submodule.finrank_mono hsub
  omega

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `Φ_{-c} = -Φ_c`. -/
theorem Phi_neg_left (c : Polynomial Fq) (w : Fin G.n → Kb) :
    G.Phi Kb (-c) w = -G.Phi Kb c w := by
  have h := ZilberPink.Infra.Phi_add_left G Kb (-c) c w
  have h0 : G.Phi Kb (-c + c) w = 0 := by
    rw [neg_add_cancel]; funext i; exact ZilberPink.Infra.evalAdd_phiAG_zero_left _ Kb (w i)
  rw [h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A point with a nonzero multiple in a finite `Φ`-stable set is torsion. -/
theorem isTorsion_of_mem_finite {F : Set (Fin G.n → Kb)} (hF : F.Finite)
    (hFst : ∀ b : Polynomial Fq, ∀ w ∈ F, G.Phi Kb b w ∈ F) {w : Fin G.n → Kb} (hw : w ∈ F) :
    IsTorsion G Kb w := by
  haveI := hF.to_subtype
  obtain ⟨b₁, b₂, hb, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun b : Polynomial Fq => (⟨G.Phi Kb b w, hFst b w hw⟩ : F))
  refine ⟨b₁ - b₂, sub_ne_zero.2 hb, ?_⟩
  rw [ZL2.Phi_sub_left (C := Kb) G, sub_eq_zero]
  exact congrArg Subtype.val heq

/-- **`H_x + J_C = G'`** (manuscript, proof of `thm:maurin`, second sentence): `t + (H_x + J_C)` is
a special subvariety containing `C` (as `C ⊆ γ + J_C = x + J_C`), so it is everything. -/
theorem maurin_sum_univ (Cv : Set (Fin G.n → Kb)) (huniv : IsSpecialClosure G Kb Set.univ Cv)
    (RJ : G.RelSys) (γ : Fin G.n → Kb) (hCγ : Cv ⊆ transl γ (RJ.specialSet Kb))
    {x t : Fin G.n → Kb} (hxC : x ∈ Cv) (ht : IsTorsion G Kb t) (R : G.RelSys)
    (hx : x ∈ transl t (R.specialSet Kb)) :
    Set.image2 (· + ·) (R.specialSet Kb) (RJ.specialSet Kb) = Set.univ := by
  have hJ := (special_isConnAlgSubgroup_proof G (C := Kb) RJ).1.1
  have hsum := (specialSet_inter_add_proof G (C := Kb) R RJ).2
  have hS : IsSpecialVar G Kb (transl t ((R.sumL RJ).specialSet Kb)) :=
    ZilberPink.Infra.isSpecialVar_transl_specialSet G Kb _ ht
  have hCS : Cv ⊆ transl t ((R.sumL RJ).specialSet Kb) := by
    intro c hc
    rw [Infra.AlgGroup.mem_transl_iff, hsum]
    have hc' := (Infra.AlgGroup.mem_transl_iff _ _ _).1 (hCγ hc)
    have hx' := (Infra.AlgGroup.mem_transl_iff _ _ _).1 (hCγ hxC)
    have hxt := (Infra.AlgGroup.mem_transl_iff _ _ _).1 hx
    have hcx : (c - γ) - (x - γ) ∈ RJ.specialSet Kb := by
      have := hJ.add_mem _ hc' _ (hJ.neg_mem _ hx')
      rwa [← sub_eq_add_neg] at this
    refine ⟨x - t, hxt, (c - γ) - (x - γ), hcx, ?_⟩
    show x - t + (c - γ - (x - γ)) = c - t
    abel
  have huS := huniv.2.2 _ hS hCS
  rw [← hsum]
  refine Set.eq_univ_of_forall fun z => ?_
  have := huS (Set.mem_univ (t + z))
  rw [Infra.AlgGroup.mem_transl_iff, add_sub_cancel_left] at this
  exact this

/-! ### The uniform projection: helpers -/

theorem subset_aSpan (S : Set (Fin G.n → Kb)) : S ⊆ aSpan G Kb S :=
  fun _ hx _ hΓ => hΓ.2 hx

theorem isAModule_divHull (S₀ : Finset (Fin G.n → Kb)) : IsAModule G Kb (divHull G S₀) :=
  (isFinRankAModule_divHull G S₀).1

theorem aSpan_subset_divHull (S₀ : Finset (Fin G.n → Kb)) :
    aSpan G Kb (S₀ : Set (Fin G.n → Kb)) ⊆ divHull G S₀ :=
  fun y hy => ⟨1, one_ne_zero, by rw [ZilberPink.Infra.Phi_one]; exact hy⟩

/-- The division hull is saturated. -/
theorem mem_divHull_of_Phi {S₀ : Finset (Fin G.n → Kb)} {a : Polynomial Fq} (ha : a ≠ 0)
    {y : Fin G.n → Kb} (hy : G.Phi Kb a y ∈ divHull G S₀) : y ∈ divHull G S₀ := by
  obtain ⟨b, hb, hby⟩ := hy
  exact ⟨b * a, mul_ne_zero hb ha, by rw [ZilberPink.Infra.Phi_mul']; exact hby⟩

theorem sum_mem_of_isAModule {Γ : Set (Fin G.n → Kb)} (hΓ : IsAModule G Kb Γ) {ι : Type*}
    (s : Finset ι) (f : ι → Fin G.n → Kb) (h : ∀ i ∈ s, f i ∈ Γ) : ∑ i ∈ s, f i ∈ Γ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hΓ.1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hΓ.2.1 _ (h a (Finset.mem_insert_self _ _)) _
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `Φ_a` on a point with one nonzero coordinate. -/
theorem Phi_single (a : Polynomial Fq) (i : Fin G.n) (x : Kb) :
    G.Phi Kb a (Pi.single i x) = Pi.single i (evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) x) := by
  funext k
  rw [ZilberPink.Infra.Phi_apply]
  by_cases hk : k = i
  · subst hk; simp
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, ZilberPink.Infra.evalAdd_phiAG_zero]

theorem single_sum {ι : Type*} (s : Finset ι) (i : Fin G.n) (f : ι → Kb) :
    (Pi.single i (∑ t ∈ s, f t) : Fin G.n → Kb) = ∑ t ∈ s, Pi.single i (f t) :=
  map_sum (AddMonoidHom.single (fun _ : Fin G.n => Kb) i) f s

theorem evalAdd_phiAG_neg_left (ψ : DrinfeldData Fq Kb) (c : Polynomial Fq) (x : Kb) :
    evalAdd (Fintype.card Fq) (phiAG ψ (-c)) x = -evalAdd (Fintype.card Fq) (phiAG ψ c) x := by
  have h := ZilberPink.Infra.evalAdd_phiAG_add_left ψ Kb (-c) c x
  rw [neg_add_cancel, ZilberPink.Infra.evalAdd_phiAG_zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **A finite `A`-generating family of endomorphisms.** For each class there are finitely many
endomorphisms `e_t` of `ψ_λ` such that every endomorphism `b` satisfies
`ψ_d ∘ b = ∑_t ψ_{p_t} ∘ e_t` for some `d ≠ 0` and `p_t ∈ A` (the differentials of the `e_t` are a
`k`-basis of `E_λ`, scaled into `B_λ` by `exists_A_denom`). -/
theorem exists_endo_basis (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) :
    ∃ (m : ℕ) (e : Fin m → ℕ → Kb), (∀ t, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e t)) ∧
      ∀ b : ℕ → Kb, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b → ∃ d : Polynomial Fq, d ≠ 0 ∧
        ∃ p : Fin m → Polynomial Fq, ∀ z : Kb,
          evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) d) (evalAdd (Fintype.card Fq) b z) =
            ∑ t, evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) (p t))
              (evalAdd (Fintype.card Fq) (e t) z) := by
  classical
  have hs := G.cd.ψ_s lam
  have : FiniteDimensional (RatFunc Fq) (G.E lam) := endField_finiteDimensional_rel _ hs
  let B := Module.finBasis (RatFunc Fq) (G.E lam)
  obtain ⟨a, ha, hadm⟩ := ParamConstr.exists_A_denom G hmax
    (fun _ : Fin (Module.finrank (RatFunc Fq) (G.E lam)) => lam) (fun t => (B t : Kb))
    (fun t => (B t).2)
  choose e he he0 using hadm
  refine ⟨_, e, he, fun b hb => ?_⟩
  have hbE : b 0 ∈ G.E lam := ParamConstr.endDiffs_subset_endField _ ⟨b, hb, rfl⟩
  let κ := B.repr ⟨b 0, hbE⟩
  obtain ⟨⟨d, hd⟩, hdκ⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial Fq))
    Finset.univ (fun t => κ t)
  choose p hp using fun t => hdκ t (Finset.mem_univ t)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ⟨d * a, mul_ne_zero hd0 ha, p, fun z => ?_⟩
  -- the identity of differentials
  have hsum : (b 0 : Kb) = ∑ t, algebraMap (RatFunc Fq) Kb (κ t) * (B t : Kb) := by
    have h := congrArg (fun x : G.E lam => (x : Kb)) (B.sum_repr ⟨b 0, hbE⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h
    rw [← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Algebra.smul_def]
  have hdiff : polyToK (Fq := Fq) (Kb := Kb) (d * a) * b 0 =
      ∑ t, polyToK (Fq := Fq) (Kb := Kb) (p t) * e t 0 := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [he0 t]
    have hpt : polyToK (Fq := Fq) (Kb := Kb) (p t) =
        polyToK (Fq := Fq) (Kb := Kb) d * algebraMap (RatFunc Fq) Kb (κ t) := by
      show algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) (p t)) = _
      rw [hp t, Algebra.smul_def, map_mul]
      rfl
    rw [hpt, map_mul]
    ring
  -- the identity of endomorphisms, through `evalEnd`
  let bd : endDiffSubring (G.cd.ψ lam) hs := ⟨b 0, ⟨b, hb, rfl⟩⟩
  let ed : Fin _ → endDiffSubring (G.cd.ψ lam) hs := fun t => ⟨e t 0, ⟨e t, he t, rfl⟩⟩
  have hX : Infra.EndoDegree.polyD (G.cd.ψ lam) hs (d * a) * bd =
      ∑ t, Infra.EndoDegree.polyD (G.cd.ψ lam) hs (p t) * ed t := by
    apply Subtype.ext
    have hc := map_sum (endDiffSubring (G.cd.ψ lam) hs).subtype
      (fun t => Infra.EndoDegree.polyD (G.cd.ψ lam) hs (p t) * ed t) Finset.univ
    simp only [Subring.coe_subtype] at hc
    rw [Subring.coe_mul, hc]
    simp only [Subring.coe_mul]
    exact hdiff
  have h := congrArg (fun x => Infra.EndoDegree.evalEnd (G.cd.ψ lam) hs x z) hX
  simp only [map_sum (Infra.EndoDegree.evalEnd (G.cd.ψ lam) hs)] at h
  rw [map_mul (Infra.EndoDegree.evalEnd (G.cd.ψ lam) hs),
    Infra.EndoDegree.addMonoidEnd_sum_apply] at h
  rw [← Infra.EndoDegree.evalEnd_polyD (G.cd.ψ lam) hs,
    ← Infra.EndoDegree.evalEnd_apply_of (G.cd.ψ lam) hs hb bd rfl]
  refine h.trans (Finset.sum_congr rfl fun t _ => ?_)
  rw [← Infra.EndoDegree.evalEnd_polyD (G.cd.ψ lam) hs,
    ← Infra.EndoDegree.evalEnd_apply_of (G.cd.ψ lam) hs (he t) (ed t) rfl,
    map_mul (Infra.EndoDegree.evalEnd (G.cd.ψ lam) hs)]
  rfl

/-- If `H_R ∩ H_{R'}` is finite then `R_λ + R'_λ = E_λ^{I_λ}` for every class. -/
theorem sup_eq_top_of_finite (R RJ : G.RelSys)
    (hfin : (R.specialSet Kb ∩ RJ.specialSet Kb).Finite) (lam : Fin G.cd.ℓ) :
    R.R lam ⊔ RJ.R lam = ⊤ := by
  classical
  have hcomp := (specialSet_inter_add_proof G (C := Kb) R RJ).1
  set X := (R.interL RJ).specialSet Kb with hX
  have hXfin : X.Finite := hfin.subset hcomp.2.1
  have h0 : (0 : Fin G.n → Kb) ∈ X := G.zero_mem_specialSet Kb _
  obtain ⟨x, hx, hXx⟩ := QuotientProof.subset_of_subset_biUnion_irred hcomp.1 X hXfin
    (fun x => ({x} : Set (Fin G.n → Kb))) (fun x _ => (Anomalous.isIrred_singleton x).1)
    (fun y hy => Set.mem_biUnion hy (Set.mem_singleton y))
  have hdim : ((R.interL RJ).dim : WithBot ℕ∞) ≤ 0 := by
    rw [← (special_isConnAlgSubgroup_proof G (C := Kb) (R.interL RJ)).2,
      ← OptimalProofs.varDim_singleton (x : Fin G.n → Kb)]
    exact varDim_mono hXx
  have hd0 : (R.interL RJ).dim = 0 := by exact_mod_cast le_antisymm hdim (by positivity)
  have hcard : (R.interL RJ).card = G.n := by
    have h1 := (R.interL RJ).dim_eq
    have h2 := (R.interL RJ).card_le
    omega
  -- `∑_λ |I_λ| = n`
  have hn : ∑ mu, Fintype.card (G.Idx mu) = G.n := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv G.cd.cls),
      Fintype.card_fin]
  have hle : ∀ mu ∈ Finset.univ, Module.finrank (G.E mu) ((R.interL RJ).R mu) ≤
      Fintype.card (G.Idx mu) := fun mu _ => by
    have := Submodule.finrank_le ((R.interL RJ).R mu)
    rwa [Module.finrank_pi] at this
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by
    rw [hn]; exact hcard) lam (Finset.mem_univ _)
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact heq

/-- **Uniform projection onto `J_C`** (manuscript, proof of `thm:maurin`, the block, quotient and
isogeny computation). There is a finite `S₀ ⊆ G'(k̄)` (the points with one nonzero coordinate
`j ∈ I_λ`, equal to `ψ_{λ,β}(γ_i)` for `β` in a finite `A`-basis of `B_λ` and `i ∈ I_λ`) such that
for every special subgroup `H = H_R` with `H + J_C = G'` and `H ∩ J_C` finite, `γ` decomposes as
`γ = h + j` with `h ∈ H`, `j ∈ J_C`, and `j` in the division hull of `⟨S₀⟩`. (Blockwise
`f_{N_λ}|_{J_λ}` is an isogeny for the quotient rows `N_λ` of `H_λ`, so `ψ_{λ,b}|_{J_λ} =
g_λ ∘ f_{N_λ}|_{J_λ}` with `g_λ` a matrix over `B_λ`; `j_λ` is a root of
`ψ_{λ,b}(j_λ) = g_λ f_{N_λ}(γ_λ)`, whose coordinates are in the `B_λ`-span of the coordinates of
`γ_λ`.) -/
theorem maurin_projection (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (RJ : G.RelSys) (γ : Fin G.n → Kb) :
    ∃ S₀ : Finset (Fin G.n → Kb), ∀ R : G.RelSys,
      (R.specialSet Kb ∩ RJ.specialSet Kb).Finite →
      Set.image2 (· + ·) (R.specialSet Kb) (RJ.specialSet Kb) = Set.univ →
      ∃ j ∈ RJ.specialSet Kb, γ - j ∈ R.specialSet Kb ∧ j ∈ divHull G S₀ := by
  classical
  choose m e he hrep using fun lam => exists_endo_basis G hmax lam
  let S₀ : Finset (Fin G.n → Kb) := Finset.univ.image
    (fun q : (Σ i : Fin G.n, Fin G.n × Fin (m (G.cd.cls i))) =>
      (Pi.single q.1 (evalAdd (Fintype.card Fq) (e (G.cd.cls q.1) q.2.2) (γ q.2.1)) :
        Fin G.n → Kb))
  have hDH := isAModule_divHull G S₀
  -- every `b(γ_l)` placed at coordinate `i` is in the division hull
  have hkey : ∀ (i l : Fin G.n) (b : ℕ → Kb),
      IsMorphG (G.cd.ψ (G.cd.cls i)) (G.cd.ψ (G.cd.cls i)) b →
      (Pi.single i (evalAdd (Fintype.card Fq) b (γ l)) : Fin G.n → Kb) ∈ divHull G S₀ := by
    intro i l b hb
    obtain ⟨d, hd, p, hp⟩ := hrep (G.cd.cls i) b hb
    refine mem_divHull_of_Phi G hd ?_
    rw [Phi_single, hG.2 i, hp, single_sum]
    refine aSpan_subset_divHull G S₀ (sum_mem_of_isAModule G (isAModule_aSpan G _) _ _
      fun t _ => ?_)
    have hst : (Pi.single i (evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (p t))
        (evalAdd (Fintype.card Fq) (e (G.cd.cls i) t) (γ l))) : Fin G.n → Kb) =
        G.Phi Kb (p t) (Pi.single i (evalAdd (Fintype.card Fq) (e (G.cd.cls i) t) (γ l))) := by
      rw [Phi_single, hG.2 i]
    rw [hst]
    refine (isAModule_aSpan G _).2.2 (p t) _ (subset_aSpan G _ ?_)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨i, l, t⟩, Finset.mem_univ _, rfl⟩)
  refine ⟨S₀, fun R hfin huniv => ?_⟩
  obtain ⟨h, hh, j, hjJ, hhj⟩ : γ ∈ Set.image2 (· + ·) (R.specialSet Kb) (RJ.specialSet Kb) := by
    rw [huniv]; exact Set.mem_univ γ
  have hγj : γ - j ∈ R.specialSet Kb := by
    rw [← hhj, add_sub_cancel_right]; exact hh
  refine ⟨j, hjJ, hγj, ?_⟩
  rw [← Finset.univ_sum_single j]
  refine sum_mem_of_isAModule G hDH _ _ fun i _ => ?_
  -- the coordinate `i`, of class `λ = cls i`
  let ii : G.Idx (G.cd.cls i) := ⟨i, rfl⟩
  have hβE : ∀ k : G.Idx (G.cd.cls i), G.β k.1 ∈ G.E (G.cd.cls i) := fun k => by
    have h := QuotientProof.beta_mem_endDiffs G hG k.1
    rw [k.2] at h
    exact IntermediateField.subset_adjoin _ _ h
  let βE : G.Idx (G.cd.cls i) → G.E (G.cd.cls i) := fun k => ⟨G.β k.1, hβE k⟩
  let v : G.Idx (G.cd.cls i) → G.E (G.cd.cls i) := fun k => if k = ii then (βE ii)⁻¹ else 0
  have hv : v ∈ R.R (G.cd.cls i) ⊔ RJ.R (G.cd.cls i) := by
    rw [sup_eq_top_of_finite G R RJ hfin]; exact Submodule.mem_top
  obtain ⟨ρ, hρ, r, hr, hρr⟩ := Submodule.mem_sup.1 hv
  obtain ⟨D, hD, hDm⟩ := ParamConstr.exists_A_denom G hmax (fun _ : G.Idx (G.cd.cls i) => G.cd.cls i)
    (fun k => (ρ k : Kb) * G.β k.1) (fun k => (G.E _).mul_mem (ρ k).2 (hβE k))
  choose u hu hu0 using hDm
  let DE : G.E (G.cd.cls i) := algebraMap (RatFunc Fq) (G.E (G.cd.cls i))
    (algebraMap (Polynomial Fq) (RatFunc Fq) D)
  have hDE : (DE : Kb) = polyToK (Fq := Fq) (Kb := Kb) D := rfl
  have hrow1 : ∃ c ∈ R.R (G.cd.cls i), ∀ k, u k 0 = (c k : Kb) * G.β k.1 := by
    refine ⟨DE • ρ, Submodule.smul_mem _ _ hρ, fun k => ?_⟩
    rw [hu0 k, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, hDE, mul_assoc]
  let w : G.Idx (G.cd.cls i) → ℕ → Kb := fun k =>
    u k + if k = ii then phiAG (G.cd.ψ (G.cd.cls i)) (-D) else 0
  have hite : IsRow G (G.cd.cls i)
      (fun k => if k = ii then phiAG (G.cd.ψ (G.cd.cls i)) (-D) else 0) := fun k => by
    dsimp only
    split_ifs
    · exact SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s _) _
    · exact QuotientProof.isMorphG_zero' _ (G.cd.ψ_s _)
  have hw : IsRow G (G.cd.cls i) w := fun k => isMorphG_add (hu k) (hite k)
  have hrow2 : ∃ c ∈ RJ.R (G.cd.cls i), ∀ k, w k 0 = (c k : Kb) * G.β k.1 := by
    refine ⟨-(DE • r), Submodule.neg_mem _ (Submodule.smul_mem _ _ hr), fun k => ?_⟩
    have hrk : (r k : Kb) = (v k : Kb) - (ρ k : Kb) := by
      rw [← hρr]; simp
    have hβ0 := G.β_ne_zero k.1
    simp only [w, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      IntermediateField.coe_neg, IntermediateField.coe_mul, hDE, hrk, hu0 k]
    by_cases hk : k = ii
    · subst hk
      simp only [ite_true, v]
      rw [show phiAG (G.cd.ψ (G.cd.cls i)) (-D) 0 = polyToK (Fq := Fq) (Kb := Kb) (-D) from
        Invariant.phiAG_zero _ _, map_neg, IntermediateField.coe_inv]
      simp only [βE]
      field_simp
      ring
    · simp only [hk, ite_false, v, Pi.zero_apply, ZeroMemClass.coe_zero]
      ring
  -- evaluate
  have h1 : rowMap G u (γ - j) = 0 :=
    QuotientProof.rowMap_eq_zero_of_mem G hG R hu hrow1 hγj
  have h2 : rowMap G w j = 0 := QuotientProof.rowMap_eq_zero_of_mem G hG RJ hw hrow2 hjJ
  have h2' : rowMap G w j = rowMap G u j -
      evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) D) (j i) := by
    rw [PointClosureProof.rowMap_add_rows G hu hite, sub_eq_add_neg,
      ← evalAdd_phiAG_neg_left]
    congr 1
    unfold rowMap
    rw [Finset.sum_eq_single ii]
    · simp only [ite_true]; rfl
    · intro k _ hk
      simp only [hk, ite_false]
      exact QuotientProof.evalAdd_zero_left _
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : rowMap G u γ = rowMap G u j + rowMap G u (γ - j) := by
    rw [← QuotientProof.rowMap_add G hu, add_sub_cancel]
  have hcoord : evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) D) (j i) =
      ∑ k, evalAdd (Fintype.card Fq) (u k) (γ k.1) := by
    have : rowMap G u γ = ∑ k, evalAdd (Fintype.card Fq) (u k) (γ k.1) := rfl
    rw [← this, h3, h1, add_zero]
    rw [h2'] at h2
    exact (sub_eq_zero.1 h2).symm
  refine mem_divHull_of_Phi G hD ?_
  rw [Phi_single, hG.2 i, hcoord, single_sum]
  exact sum_mem_of_isAModule G hDH _ _ fun k _ => hkey i k.1 (u k) (hu k)

/-- **Core of `thm:maurin`** (manuscript, proof of `thm:maurin`, first paragraph up to the
definition of `Γ'`). Let `γ ∈ C` with `C ⊆ γ + J_C`. There is a finite set `S₀ ⊆ G'(k̄)` such that
for every `x ∈ Opt₀(C)` with `⟨x⟩ = t + H_x` and `H_x ∩ J_C` finite, some nonzero `A`-multiple of
`x - γ` lies in the `A`-span of `S₀`.

Proof in the manuscript: `H_x + J_C = G'` (as `G' = ⟨C⟩ ⊆ ⟨x⟩ + J_C`), blockwise
(`lem:normalized`(a)) `dim J_λ = codim H_λ = s_λ`; with `N_λ` from `prop:quotient` for `H_λ`,
`f_{N_λ}|_{J_λ}` is an isogeny (finite kernel, injective differential by `thm:W1`), so
`ψ_{λ,b}|_{J_λ} = g_λ ∘ f_{N_λ}|_{J_λ}` with `g_λ` a matrix over `B_λ`; `f_{N_λ}(x_λ)` is torsion,
so `ψ_{λ,ab}(y_λ) = -ψ_{λ,a}(g_λ f_{N_λ}(γ_λ))` for `a` killing the torsion part, a vector whose
coordinates are in the `B_λ`-span of the coordinates of `γ_λ`. `S₀` is the set of points with one
nonzero coordinate `j`, equal to `ψ_{λ,β}(γ_i)` with `β` in a finite `A`-basis of `B_λ` and
`i, j ∈ I_λ`. -/
theorem maurin_core (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv)
    (huniv : IsSpecialClosure G Kb Set.univ Cv) (RJ : G.RelSys) (hRJ : RJ.IsClosureOf Kb Cv)
    (γ : Fin G.n → Kb) (hγ : γ ∈ Cv) (hCγ : Cv ⊆ transl γ (RJ.specialSet Kb)) :
    ∃ S₀ : Finset (Fin G.n → Kb), ∀ x ∈ {x | x ∈ optimalPoints G Kb Cv ∧
      ∃ (t : Fin G.n → Kb) (R : G.RelSys),
        IsSpecialClosure G Kb (transl t (R.specialSet Kb)) {x} ∧
          (R.specialSet Kb ∩ RJ.specialSet Kb).Finite},
      x - γ ∈ divHull G S₀ := by
  obtain ⟨S₀, hS₀⟩ := maurin_projection G hP hT hG hmax RJ γ
  refine ⟨S₀, fun x hx => ?_⟩
  obtain ⟨hxopt, t, R, hcl, hfin⟩ := hx
  have hxC : x ∈ Cv := hxopt.2.1 (Set.mem_singleton x)
  have hH := (special_isConnAlgSubgroup_proof G (C := Kb) R).1
  have hJ := (special_isConnAlgSubgroup_proof G (C := Kb) RJ).1
  -- a torsion base point `t'` of `t + H`
  obtain ⟨t', R', ht', hEq⟩ := hcl.1
  have hxt := (Infra.AlgGroup.mem_transl_iff _ _ _).1 (hcl.2.1 (Set.mem_singleton x))
  have ht't : t' - t ∈ R.specialSet Kb := by
    have : t' ∈ transl t (R.specialSet Kb) := by
      rw [hEq]; exact ⟨0, G.zero_mem_specialSet Kb R', add_zero t'⟩
    exact (Infra.AlgGroup.mem_transl_iff _ _ _).1 this
  have hxt' : x - t' ∈ R.specialSet Kb := by
    have := hH.1.add_mem _ hxt _ (hH.1.neg_mem _ ht't)
    rwa [show x - t + -(t' - t) = x - t' by abel] at this
  have hx' : x ∈ transl t' (R.specialSet Kb) := (Infra.AlgGroup.mem_transl_iff _ _ _).2 hxt'
  have huniv' := maurin_sum_univ G Cv huniv RJ γ hCγ hxC ht' R hx'
  obtain ⟨j, hjJ, hγj, c, hc, hcj⟩ := hS₀ R hfin huniv'
  -- `u = (x - γ) + j ∈ J_C ∩ (t' + H)` is torsion
  have hy : x - γ ∈ RJ.specialSet Kb := (Infra.AlgGroup.mem_transl_iff _ _ _).1 (hCγ hxC)
  set u := x - γ + j with hu
  have huJ : u ∈ RJ.specialSet Kb := hJ.1.add_mem _ hy _ hjJ
  have huH : u - t' ∈ R.specialSet Kb := by
    have := hH.1.add_mem _ hxt' _ (hH.1.neg_mem _ hγj)
    rwa [show x - t' + -(γ - j) = u - t' by rw [hu]; abel] at this
  have hHst := ZL1.phi_mapsTo_of_phiT G (C := Kb) _ hH
    (ParamProof.specialSet_phiT_stable (C := Kb) hG R)
  have hJst := ZL1.phi_mapsTo_of_phiT G (C := Kb) _ hJ
    (ParamProof.specialSet_phiT_stable (C := Kb) hG RJ)
  obtain ⟨a, ha, hat⟩ := ht'
  have hau : G.Phi Kb a u ∈ R.specialSet Kb ∩ RJ.specialSet Kb := by
    refine ⟨?_, hJst a u huJ⟩
    have := hHst a _ huH
    rwa [ZilberPink.Infra.Phi_sub', hat, sub_zero] at this
  obtain ⟨b, hb, hbu⟩ := isTorsion_of_mem_finite G hfin
    (fun b w hw => ⟨hHst b w hw.1, hJst b w hw.2⟩) hau
  rw [← ZilberPink.Infra.Phi_mul'] at hbu
  -- `x - γ = u - j`
  refine ⟨(b * a) * c, mul_ne_zero (mul_ne_zero hb ha) hc, ?_⟩
  have hxγ : x - γ = u - j := by rw [hu]; abel
  have key : G.Phi Kb ((b * a) * c) (u - j) = G.Phi Kb (-(b * a)) (G.Phi Kb c j) := by
    rw [ZilberPink.Infra.Phi_sub', Phi_neg_left, mul_comm (b * a) c,
      ZilberPink.Infra.Phi_mul' G Kb c (b * a) u, hbu, ZilberPink.Infra.Phi_zero', zero_sub,
      mul_comm c (b * a), ZilberPink.Infra.Phi_mul']
  rw [hxγ, key]
  exact (isAModule_aSpan G _).2.2 _ _ hcj

/-- **`thm:maurin`** from `thm:finiterank`: the frozen type of `maurin` with the extra hypothesis
`hML`, the frozen type of `ml_finite_rank`. -/
theorem maurin_of_deps (hML : MLFiniteRankHyp.{v, w, z}) {Ki : Type z} [NormedField Ki]
    [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki]
    [IsScalarTower (RatFunc Fq) Kb Ki]
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (huniv : IsSpecialClosure G Kb Set.univ Cv) (RJ : G.RelSys) (hRJ : RJ.IsClosureOf Kb Cv)
    (h2 : 2 ≤ RJ.dim) :
    {x | x ∈ optimalPoints G Kb Cv ∧ ∃ (t : Fin G.n → Kb) (R : G.RelSys),
      IsSpecialClosure G Kb (transl t (R.specialSet Kb)) {x} ∧
        (R.specialSet Kb ∩ RJ.specialSet Kb).Finite}.Finite := by
  obtain ⟨γ, hγ, hCγ⟩ := hRJ.1
  obtain ⟨S₀, hS₀⟩ := maurin_core G hP hT hG hmax Cv hC huniv RJ hRJ γ hγ hCγ
  have hirr : IsIrred (transl (-γ) Cv) := Periodic.isIrred_transl hC (-γ)
  have hd' : varDim (transl (-γ) Cv) = 1 := by rw [varDim_transl]; exact hd
  have hnot := not_oneDim_transl G Cv RJ hRJ h2 (-γ)
  have hfr := isFinRankAModule_divHull G (C := Kb) S₀
  have hfin : (transl (-γ) Cv ∩ divHull G S₀).Finite :=
    hML G hP hT hPR hBG hBK hPo hZ hG hmax (transl (-γ) Cv) hirr hd' hnot (divHull G S₀) hfr
  refine (hfin.image (fun y => γ + y)).subset ?_
  intro x hx
  have hxC : x ∈ Cv := hx.1.2.1 (Set.mem_singleton x)
  refine ⟨x - γ, ⟨⟨x, hxC, ?_⟩, hS₀ x hx⟩, ?_⟩
  · show -γ + x = x - γ
    abel
  · show γ + (x - γ) = x
    abel

end ZL17

end

end ZilberPinkLowDim
