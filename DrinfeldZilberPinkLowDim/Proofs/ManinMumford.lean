module

public import DrinfeldZilberPinkLowDim.Proofs.Headline
public import DrinfeldZilberPinkLowDim.Proofs.ZL3
public import DrinfeldZilberPinkLowDim.Infra.QuotientMap

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Zilber-Pink in low dimension: Manin-Mumford (`cor:MM`, task ZL-18)

Manuscript `~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, `sec:mm`,
`cor:MM`. "Let `G'` be a normalized product with maximal orders and `V ⊆ G'` irreducible over `k̄`
with Zariski dense torsion points. Then `V` is special."

* `ManinMumfordStmt` copies the type of the frozen `maninMumford` (same binders, `G` first).
* `maninMumford_of_deps` proves it from `thm:counting`(iii) (`CountingIIIStmt`), following the
  manuscript: induction on `dim G'`. For `1 ≤ dim V < dim G'`, `thm:counting`(iii) and
  `lem:wslocus` put the torsion points of `V` in `F_0 ∪ ⋃_{J' ∈ Σ(V) \ {0}} {v : v + J' ⊆ V}`, so
  density gives `V + J = V` for a special `J ≠ 0` (`exists_stable`). The quotient
  `f = f_N : G' → G'_J` (`Infra.QuotientMap.normalized_quotient_map_max`) maps torsion to torsion, so
  `Y_1 = closure f(V)` has dense torsion (`closure_image_dense`) and is special by induction. The
  generic fibre of `f|_V` contains a translate of `J`, so `dim Y_1 + dim J ≤ dim V`
  (`dim_closure_add_le`, from `Proofs.Projection.generic_fibre`). A component `Z ⊇ V` of
  `f^{-1}(Y_1)` is special (`ZL3.preimage_component_special`) with `dim Z ≤ dim Y_1 + dim J`, so
  `V = Z`.
* `maninMumford_wired` instantiates `thm:counting`(iii) through `Headline.counting_iii_wired`.

Author: `opus-zpl-w3b` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace Headline

/-- The type of `maninMumford` (`cor:MM`). -/
def ManinMumfordStmt (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (Ki : Type*) [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
    [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki] : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb) (_hBK : H_BinyaminiKato Fq Ki)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G) (V : Set (Fin G.n → Kb)) (_hV : IsIrred V)
    (_hdense : MvPolynomial.zeroLocus Kb
      (MvPolynomial.vanishingIdeal Kb {x | x ∈ V ∧ IsTorsion G Kb x}) = V),
    IsSpecialVar G Kb V

section MM

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `I(closure S) = I(S)`. -/
theorem vanishingIdeal_closure {n : ℕ} (S : Set (Fin n → Kb)) :
    vanishingIdeal Kb (zeroLocus Kb (vanishingIdeal Kb S)) = vanishingIdeal Kb S :=
  le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _))
    (le_vanishingIdeal_zeroLocus _)

omit [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The union of two closed sets is closed. -/
theorem isZarClosed_union' {n : ℕ} {A B : Set (Fin n → Kb)} (hA : IsZarClosed A)
    (hB : IsZarClosed B) : IsZarClosed (A ∪ B) := by
  have h := OptimalProofs.isZarClosed_biUnion_finite (s := (Set.univ : Set Bool)) Set.finite_univ
    (fun b => cond b A B) (fun b _ => by cases b <;> assumption)
  have heq : (⋃ b ∈ (Set.univ : Set Bool), cond b A B) = A ∪ B := by
    ext x
    simp only [Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, Bool.exists_bool, cond_false,
      cond_true, Set.mem_union]
    tauto
  rwa [heq] at h

omit [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A finite set is closed. -/
theorem isZarClosed_of_finite {n : ℕ} {F : Set (Fin n → Kb)} (hF : F.Finite) : IsZarClosed F := by
  have h := OptimalProofs.isZarClosed_biUnion_finite hF (fun x => ({x} : Set (Fin n → Kb)))
    (fun x _ => (Anomalous.isIrred_singleton x).1)
  rwa [Set.biUnion_of_singleton] at h

omit [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A finite irreducible set has dimension `0`. -/
theorem not_one_le_varDim_of_finite {n : ℕ} {V : Set (Fin n → Kb)} (hV : IsIrred V)
    (hF : V.Finite) : ¬ (1 : WithBot ℕ∞) ≤ varDim V := by
  classical
  intro h1
  obtain ⟨x, -, hx⟩ := AdmissibleProof.irred_subset_biUnion hV hF.toFinset
    (fun x => ({x} : Set (Fin n → Kb))) (fun x _ => (Anomalous.isIrred_singleton x).1)
    (fun y hy => Set.mem_biUnion (hF.mem_toFinset.2 hy) rfl)
  have h := varDim_mono hx
  rw [OptimalProofs.varDim_singleton] at h
  have := h1.trans h
  exact absurd this (by decide)

/-- **`cor:MM`, first step.** If `1 ≤ dim V`, `V ≠ G'` and the torsion points of `V` are dense,
then `V + J = V` for a special subgroup `J = H_R` with `dim J ≥ 1`. -/
theorem exists_stable (h3 : CountingIIIStmt Fq Kb Ki) (G : ProdModule Fq Kb)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (hVne : V ≠ Set.univ)
    (hd1 : (1 : WithBot ℕ∞) ≤ varDim V)
    (hdense : zeroLocus Kb (vanishingIdeal Kb {x | x ∈ V ∧ IsTorsion G Kb x}) = V) :
    ∃ R : G.RelSys, 1 ≤ R.dim ∧ ∀ v ∈ V, transl v (R.specialSet Kb) ⊆ V := by
  classical
  set F0 := {x | x ∈ V ∧ IsTorsion G Kb x ∧ ¬ ∃ S : Set (Fin G.n → Kb), IsSpecialVar G Kb S ∧
      (1 : WithBot ℕ∞) ≤ varDim S ∧ x ∈ S ∧ S ⊆ V} with hF0
  have hF0fin : F0.Finite := h3 G hP hT hPR hBG hBK hG hmax V hV hVne hd1
  set Sig := {H | H ∈ sigmaSet G Kb V ∧ H ≠ {0}} with hSig
  have hSigfin : Sig.Finite :=
    (OptimalProofs.sigmaSet_finite' G hP hT V hV).subset fun H hH => hH.1
  set B : Set (Fin G.n → Kb) → Set (Fin G.n → Kb) := fun H => {x ∈ V | transl x H ⊆ V} with hB
  have hBcl : ∀ H, IsZarClosed (B H) := by
    intro H
    have heq3 : B H = V ∩ ⋂ h : H, transl (-(h : Fin G.n → Kb)) V := by
      ext x
      simp only [hB, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hxV, hsub⟩
        exact ⟨hxV, fun h => ⟨x + h, hsub ⟨h, h.2, rfl⟩, by simp⟩⟩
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
      (OptimalProofs.isZarClosed_iInter _ fun h => Infra.isZarClosed_transl _ hV.1)
  set W := ⋃ H ∈ Sig, B H with hW
  have hWcl : IsZarClosed W := OptimalProofs.isZarClosed_biUnion_finite hSigfin B fun H _ => hBcl H
  have hws := (wslocus_eq_proof G hP hT V hV).1
  have htors : {x | x ∈ V ∧ IsTorsion G Kb x} ⊆ F0 ∪ W := by
    rintro x ⟨hxV, hxt⟩
    by_cases hx : x ∈ F0
    · exact Or.inl hx
    · right
      have hex : ∃ S : Set (Fin G.n → Kb), IsSpecialVar G Kb S ∧
          (1 : WithBot ℕ∞) ≤ varDim S ∧ x ∈ S ∧ S ⊆ V := by
        by_contra hno
        exact hx ⟨hxV, hxt, hno⟩
      obtain ⟨S, ⟨t, R, -, rfl⟩, hS1, hxS, hSV⟩ := hex
      have hR1 : 1 ≤ R.dim := by
        rw [OptimalProofs.varDim_transl_specialSet] at hS1
        exact_mod_cast hS1
      have hxws : x ∈ wsLocus G Kb V := ⟨t, R, hR1, hxS, hSV⟩
      rw [hws] at hxws
      obtain ⟨H, hH, hx'⟩ := Set.mem_iUnion₂.1 hxws
      obtain ⟨hne, hx''⟩ := Set.mem_iUnion.1 hx'
      exact Set.mem_biUnion (show H ∈ Sig from ⟨hH, hne⟩) hx''
  have hVsub : V ⊆ F0 ∪ W := by
    have hcl := isZarClosed_union' (isZarClosed_of_finite hF0fin) hWcl
    conv_lhs => rw [← hdense]
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hcl]
    exact zeroLocus_anti_mono (vanishingIdeal_anti_mono htors)
  obtain ⟨b, -, hb⟩ := AdmissibleProof.irred_subset_biUnion hV (Finset.univ : Finset Bool)
    (fun b => cond b F0 W)
    (fun b _ => by cases b; exacts [hWcl, isZarClosed_of_finite hF0fin])
    (fun y hy => by
      rcases hVsub hy with h | h
      · exact Set.mem_biUnion (Finset.mem_univ true) h
      · exact Set.mem_biUnion (Finset.mem_univ false) h)
  cases b
  · -- `V ⊆ ⋃_{J' ∈ Σ(V) \ {0}} {v : v + J' ⊆ V}`
    obtain ⟨H, hH, hVH⟩ := AdmissibleProof.irred_subset_biUnion hV hSigfin.toFinset B
      (fun H _ => hBcl H)
      (fun y hy => by
        obtain ⟨H, hH, hyH⟩ := Set.mem_iUnion₂.1 (hb hy)
        exact Set.mem_biUnion (hSigfin.mem_toFinset.2 hH) hyH)
    obtain ⟨⟨W', R, -, -, rfl⟩, hne⟩ := hSigfin.mem_toFinset.1 hH
    refine ⟨R, ?_, fun v hv => (hVH hv).2⟩
    by_contra h0
    exact hne (OptimalProofs.specialSet_eq_zero_of_dim G (by omega))
  · exact absurd hd1 (not_one_le_varDim_of_finite hV (hF0fin.subset hb))

/-- **`cor:MM`, the image.** The closure of the image of `V` under an `A`-linear map has dense
torsion points when `V` has. -/
theorem closure_image_dense {G GJ : ProdModule Fq Kb} {f : Fin GJ.n → MvPolynomial (Fin G.n) Kb}
    (hlin : IsALinear G GJ Kb f) {V : Set (Fin G.n → Kb)}
    (hdense : zeroLocus Kb (vanishingIdeal Kb {x | x ∈ V ∧ IsTorsion G Kb x}) = V) :
    zeroLocus Kb (vanishingIdeal Kb {y | y ∈ zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V)) ∧
      IsTorsion GJ Kb y}) = zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V)) := by
  have hf0 : polyMap f Kb 0 = 0 := by
    have h := hlin.1 0 0
    rw [add_zero] at h
    simpa using h
  have htor : ∀ x, IsTorsion G Kb x → IsTorsion GJ Kb (polyMap f Kb x) := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [← hlin.2, hx, hf0]⟩
  set Vt := {x | x ∈ V ∧ IsTorsion G Kb x} with hVt
  set Y1 := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V)) with hY1
  have hsub1 : polyMap f Kb '' Vt ⊆ {y | y ∈ Y1 ∧ IsTorsion GJ Kb y} := by
    rintro _ ⟨x, ⟨hxV, hxt⟩, rfl⟩
    exact ⟨zeroLocus_vanishingIdeal_le _ ⟨x, hxV, rfl⟩, htor x hxt⟩
  have hVI : vanishingIdeal Kb V = vanishingIdeal Kb Vt := by
    have := congrArg (vanishingIdeal Kb) hdense
    rw [vanishingIdeal_closure] at this
    exact this.symm
  have hI : vanishingIdeal Kb (polyMap f Kb '' V) = vanishingIdeal Kb (polyMap f Kb '' Vt) := by
    rw [Proofs.Projection.polyMap_eq, WeakZilberPink.vanishingIdeal_image_polyMap,
      WeakZilberPink.vanishingIdeal_image_polyMap, hVI]
  apply le_antisymm
  · refine zeroLocus_anti_mono ?_
    rw [← vanishingIdeal_closure (polyMap f Kb '' V)]
    exact vanishingIdeal_anti_mono fun y hy => hy.1
  · refine zeroLocus_anti_mono ?_
    rw [hI]
    exact vanishingIdeal_anti_mono hsub1

omit [Algebra (RatFunc Fq) Kb] in
/-- **`cor:MM`, fibre dimension.** If `f` is additive, `H` lies in `ker f`, all translates
`v + H` are irreducible of dimension `e`, and `V + H ⊆ V`, then
`dim closure f(V) + e ≤ dim V`: the generic fibre of `f|_V` contains a translate of `H`. -/
theorem dim_closure_add_le {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb)
    (hadd : ∀ x y : Fin n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y)
    {V : Set (Fin n → Kb)} (hV : IsIrred V) (H : Set (Fin n → Kb))
    (hHirr : ∀ v, IsIrred (transl v H)) (hHker : ∀ h ∈ H, polyMap f Kb h = 0)
    (hst : ∀ v ∈ V, transl v H ⊆ V) (e : ℕ) (hHdim : ∀ v, varDim (transl v H) = e) :
    varDim (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V))) + (e : WithBot ℕ∞) ≤
      varDim V := by
  obtain ⟨U, hUY, hUne, hUcl, hgen⟩ := Proofs.Projection.generic_fibre f V hV
  set Y1 := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V)) with hY1
  have hYirr : IsIrred Y1 := Proofs.Projection.isIrred_closure_image f hV
  obtain ⟨v, hv, hvU⟩ : ∃ v ∈ V, polyMap f Kb v ∈ U := by
    by_contra hno
    push_neg at hno
    have hsub : polyMap f Kb '' V ⊆ Y1 \ U := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨zeroLocus_vanishingIdeal_le _ ⟨v, hv, rfl⟩, hno v hv⟩
    have hYU : Y1 ⊆ Y1 \ U := by
      have h : zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V)) ⊆
          zeroLocus Kb (vanishingIdeal Kb (Y1 \ U)) :=
        zeroLocus_anti_mono (vanishingIdeal_anti_mono hsub)
      rwa [Intrinsic.zeroLocus_vanishingIdeal_of_closed hUcl] at h
    obtain ⟨u, hu⟩ := hUne
    exact (hYU (hUY hu)).2 hu
  have hfibcl : IsZarClosed (V ∩ polyMap f Kb ⁻¹' {polyMap f Kb v}) :=
    Infra.isZarClosed_inter hV.1
      (Proofs.Projection.isZarClosed_preimage f (Anomalous.isIrred_singleton _).1)
  have hsubF : transl v H ⊆ V ∩ polyMap f Kb ⁻¹' {polyMap f Kb v} := by
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨hst v hv ⟨h, hh, rfl⟩, ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff, hadd, hHker h hh, add_zero]
  obtain ⟨F, hF, hHF⟩ := DimCoset.exists_component_superset' (hHirr v) hfibcl hsubF
  obtain ⟨B, -, -, hBsub, hdim⟩ := hgen _ hvU F hF Y1 hYirr (hUY hvU) subset_rfl
  calc varDim Y1 + (e : WithBot ℕ∞) = varDim Y1 + varDim (transl v H) := by rw [hHdim]
    _ ≤ varDim Y1 + varDim F := add_le_add le_rfl (varDim_mono hHF)
    _ ≤ varDim B := hdim
    _ ≤ varDim V := varDim_mono (hBsub.trans Set.inter_subset_left)

/-- **`cor:MM`** by induction on `dim G'`, with the statement for all smaller normalized products
with maximal orders. -/
theorem maninMumford_aux (h3 : CountingIIIStmt Fq Kb Ki) (hP : H_Pink.{v} Fq)
    (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb)
    (hBK : H_BinyaminiKato Fq Ki) (N : ℕ) :
    ∀ (G : ProdModule Fq Kb), G.n = N → IsNormalized G → HasMaxOrders G →
      ∀ V : Set (Fin G.n → Kb), IsIrred V →
        zeroLocus Kb (vanishingIdeal Kb {x | x ∈ V ∧ IsTorsion G Kb x}) = V →
        IsSpecialVar G Kb V := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G hN hG hmax V hV hdense
  classical
  obtain ⟨d, hd, -⟩ := OptimalProofs.dimNat G hV
  -- `dim V = 0`: a torsion point
  by_cases hd0 : d = 0
  · obtain ⟨y, rfl⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hV (by
      rw [hd, hd0]; exact_mod_cast (by norm_num : ¬ (1 : ℕ) ≤ 0))
    have hyt : IsTorsion G Kb y := by
      by_contra hnt
      have hempty : {x | x ∈ ({y} : Set (Fin G.n → Kb)) ∧ IsTorsion G Kb x} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl
        exact hnt
      rw [hempty, vanishingIdeal_empty, zeroLocus_top] at hdense
      exact (Set.singleton_ne_empty y) hdense.symm
    have htop : (G.topRel).dim = 0 := by
      unfold RelSys.dim
      rw [ProdModule.topRel_subspace]
      exact finrank_bot Kb _
    refine ⟨y, G.topRel, hyt, ?_⟩
    rw [OptimalProofs.specialSet_eq_zero_of_dim G htop]
    ext x
    simp [transl]
  -- `V = G'`
  by_cases hVu : V = Set.univ
  · refine ⟨0, RelSys.lieAll, Infra.isTorsion_zero, ?_⟩
    rw [hVu, SpecialGeneric.specialSet_lieAll Kb]
    ext x
    simp [transl]
  have hd1 : (1 : WithBot ℕ∞) ≤ varDim V := by
    rw [hd]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  -- `V + J = V`
  obtain ⟨R, hR1, hst⟩ := exists_stable h3 G hP hT hPR hBG hBK hG hmax V hV hVu hd1 hdense
  -- the quotient `f = f_N : G' → G'_J`
  obtain ⟨GJ, f, hGJ, hcard, hlin, -, ⟨T, -, hker⟩, -, hdimP, hmaxJ⟩ :=
    Infra.QuotientMap.normalized_quotient_map_max G hG R
  have hf0 : polyMap f Kb 0 = 0 := by
    have h := hlin.1 0 0
    rw [add_zero] at h
    simpa using h
  -- `J ⊆ ker f`
  have hHker : ∀ h ∈ R.specialSet Kb, polyMap f Kb h = 0 := by
    have h0mem : (0 : Fin G.n → Kb) ∈ {x | polyMap f Kb x = 0} := hf0
    rw [hker] at h0mem
    obtain ⟨t, ht, h0, hh0, ht0⟩ := Set.mem_iUnion₂.1 h0mem
    intro h hh
    have hmem : h ∈ {x | polyMap f Kb x = 0} := by
      rw [hker]
      refine Set.mem_iUnion₂.2 ⟨t, ht, h + h0, SpecialGeneric.specialSet_add_mem Kb R hh hh0, ?_⟩
      have ht0' : t + h0 = 0 := ht0
      show t + (h + h0) = h
      calc t + (h + h0) = h + (t + h0) := by abel
        _ = h := by rw [ht0', add_zero]
    exact hmem
  -- `Y_1 = closure f(V)` is special by induction
  set Y1 := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' V)) with hY1def
  have hY1 : IsIrred Y1 := Proofs.Projection.isIrred_closure_image f hV
  have hY1s : IsSpecialVar GJ Kb Y1 :=
    ih GJ.n (by omega) GJ rfl hGJ (hmaxJ hmax) Y1 hY1 (closure_image_dense hlin hdense)
  -- a component `Z ⊇ V` of `f^{-1}(Y_1)` is special
  have hVsub : V ⊆ polyMap f Kb ⁻¹' Y1 := fun v hv => zeroLocus_vanishingIdeal_le _ ⟨v, hv, rfl⟩
  obtain ⟨Z, hZ, hVZ⟩ := DimCoset.exists_component_superset' hV
    (Proofs.Projection.isZarClosed_preimage f hY1.1) hVsub
  have hZs : IsSpecialVar G Kb Z :=
    ZL3.preimage_component_special G GJ hP hT hG hGJ f hlin Y1 Z hY1s hZ
  -- dimensions: `dim Z ≤ dim Y_1 + dim J ≤ dim V`
  have hZd : varDim Z ≤ varDim Y1 + (R.dim : WithBot ℕ∞) := hdimP Y1 Z hZ.1 hZ.2.1
  have hVd : varDim Y1 + (R.dim : WithBot ℕ∞) ≤ varDim V :=
    dim_closure_add_le f hlin.1 hV (R.specialSet Kb)
      (fun v => OptimalProofs.isIrred_transl_specialSet G v R) hHker hst R.dim
      (fun v => OptimalProofs.varDim_transl_specialSet G v R)
  have hVZ' : V = Z := Intrinsic.eq_of_subset_of_varDim hV hZ.1 hVZ d hd
    (le_antisymm (hZd.trans (hVd.trans hd.le)) (hd ▸ varDim_mono hVZ))
  rw [hVZ']
  exact hZs

/-- **`cor:MM`** from `thm:counting`(iii). -/
theorem maninMumford_of_deps (h3 : CountingIIIStmt Fq Kb Ki) : ManinMumfordStmt Fq Kb Ki :=
  fun G hP hT hPR hBG hBK hG hmax V hV hdense =>
    maninMumford_aux h3 hP hT hPR hBG hBK G.n G rfl hG hmax V hV hdense

/-- **`cor:MM`**, wired: the remaining hypothesis is `rigid` (ZL-20), through
`thm:counting`(iii). -/
theorem maninMumford_wired (hrig : RigidStmt Fq Kb Ki) : ManinMumfordStmt Fq Kb Ki :=
  maninMumford_of_deps (counting_iii_wired hrig)

end MM

end Headline

end

end ZilberPinkLowDim
