module

public import DrinfeldZilberPinkLowDim.Proofs.Headline
public import DrinfeldZilberPinkLowDim.Proofs.ManinMumford
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BH
public import DrinfeldZilberPinkLowDim.Proofs.Sec5BHPos
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosN1
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Continuity
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.Sec5TwoIneq
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel
public import DrinfeldZilberPinkLowDim.Proofs.OneTuple
public import DrinfeldZilberPinkLowDim.Infra.SiuHyp
public import DrinfeldZilberPinkLowDim.Proofs.Sec7Rigid
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Sec9TruncML
public import DrinfeldZilberPinkLowDim.Proofs.Sec9SigmaExt
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Intertwiner
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Uniformizer
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Stabilizer
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Row
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UniformizerFrozen

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Zilber-Pink in low dimension: the headline theorems, fully wired (`opus-zpl-w3c`)

Dependency report: `goals/zilber-pink-low-dim/HEADLINE.md`.

`Headline.lean` proves `thm:Z`, `thm:main`, `cor:main` from the frozen statements `rigid`, `bh_a`,
`bh_b`, `ml_finite_rank` (`main_deepest`). This file instantiates those four with the proofs on
the owner branch. It is a separate file because `ManinMumford.lean` (needed by `ml_finite_rank`
through `lem:fg`) imports `Headline.lean`.

* `rigid`: `Sec7Proofs.rigid_proof`.
* `bh_a`, `bh_b`: `Sec5BH.bh_a_of_deps`, `bh_b_of_deps`, with `thm:bhpos`
  (`Sec5BHPos.bhpos_of_deps`), `thm:posn1` (`Sec5PosN1.posn1_pos_of_deps`) and `prop:poscurves`
  (`Sec5PosCurves.poscurves_of_deps`), which in turn use `prop:continuity`, `lem:hahn`,
  `lem:twoineq`, `lem:approxrel` (`Sec5.*_proof`) and `prop:onetuple`
  (`Sec5OneTupleProof.onetuple_of_H_Siu`). The last one needs Siu's inequality `H_Siu`
  (`Infra/SiuHyp.lean`), an external hypothesis refereed true
  (INV-20261226-zpl-siuref-4bc31cce). Since 2026-12-26 (user approval) the frozen `bh_a`, `bh_b`,
  `counting_i`, `counting_ii`, `finite_optimal`, `main`, `cor_main` carry `hSiu : H_Siu Kb`.
* `ml_finite_rank`: `Sec9Wiring.ml_finite_rank_of_drafts`, with `cor:MM`
  (`maninMumford_of_deps` from `counting_iii`, wired through `rigid_proof`) and `prop:algind`
  (`Sec9Algind.algind_of_drafts`, with `truncML_proof`, `sigma_ext_exists_proof`,
  `stabilizer_proof`, `intertwiner_proof`, `row_proof`).
* `lem:uniformizer` (first sentence, the frozen `ZilberPinkLowDim.uniformizer`):
  `Sec9UniformizerFrozen.uniformizer_proof`, used through `uniformizer_leaf`.

Section 5 proves `bh_a_proof`, `bh_b_proof`, `counting_i_proof`, `counting_ii_proof`,
`finite_optimal_proof`, `main_proof`, `cor_main_proof` with exactly the frozen types (checked by
`type_of%` for `main`, `cor_main` in `Checks/Sec9DraftCheck.lean`, which imports `Statement.lean`;
no proof imports it, so no sorried file is in the import closure of this file). The sorried declarations they
reach are listed in `HEADLINE.md` (constant-graph trace).
-/

universe u v w z

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace Headline

section Final

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. `thm:rigid` -/

theorem rigid_holds {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki] :
    RigidStmt Fq Kb Ki :=
  fun G hP hT hBK hG hmax K hK V hV hVK d hd hd1 s hs A hA hAV hAne hanA h₀ c κ hh₀ hc hκ =>
    Sec7Proofs.rigid_proof G hP hT hBK hG hmax K hK V hV hVK d hd hd1 s hs A hA hAV hAne hanA h₀
      c κ hh₀ hc hκ

/-! ## 2. `thm:bh` -/

section BH

variable (G : ProdModule Fq Kb)

open ZilberPinkLowDim.Sec5

theorem continuityHyp_holds (hG : IsNormalized G) (hmax : HasMaxOrders G) :
    Sec5PosN1.ContinuityHyp G := by
  intro X hX hd ι _ hι blk
  exact Sec5.continuity_proof G hG hmax X hX hd hι blk

theorem hahnHyp_holds (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) : Sec5PosN1.HahnHyp G := by
  intro N β lam0 hβ F X hX hXF hdim
  exact Sec5.hahn_proof G hP hT hG hmax β lam0 hβ F X hX hXF hdim

theorem twoineqHyp_holds (hG : IsNormalized G) (hmax : HasMaxOrders G) :
    Sec5PosN1.TwoineqHyp G := by
  intro N β X hX hd
  exact Sec5.twoineq_proof G hG hmax β X hX hd

theorem approxrelHyp_holds (hG : IsNormalized G) (hmax : HasMaxOrders G) :
    Sec5BHPos.ApproxrelHyp G := by
  intro ρ hρ Nn hN hQ
  exact Sec5.approxrel_proof G hG hmax ρ hρ Nn hN hQ

theorem onetupleHyp_holds (hSiu : SiuHyp.H_Siu Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) :
    Sec5BHPos.OnetupleHyp G := by
  intro X hX hd blk m hm hΔ
  exact Sec5OneTupleProof.onetuple_of_H_Siu G hSiu hG hmax X hX hd blk m hm hΔ

/-- `thm:bhpos`, for every `X` and `s`. -/
theorem bhpos_holds (hSiu : SiuHyp.H_Siu Kb) (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) :
    ∀ (X : Set (Fin G.n → Kb)), IsIrred X → ∀ s : ℕ,
      (∀ Y : Set (Fin G.n → Kb), IsIrred Y → Y ⊆ X → 1 ≤ varDim Y → Pos G Y s) →
      ∃ B : ℝ, ∀ y ∈ X \ anLocus G Kb s X, s ≤ sTot G Kb y → hhat G y ≤ B :=
  fun X hX s hpos => Sec5BHPos.bhpos_of_deps G hP hT hG hmax (onetupleHyp_holds G hSiu hG hmax)
    (approxrelHyp_holds G hG hmax) (continuityHyp_holds G hG hmax) X hX s hpos

end BH

/-- **`bh_a`** (`thm:bh`(a)), given Siu's inequality `H_Siu`. -/
theorem bh_a_final : BhAStmt Fq Kb :=
  fun G hP hT hSiu hG hmax X hX =>
    Sec5BH.bh_a_of_deps G hP hT hG hmax (bhpos_holds G hSiu hP hT hG hmax)
      (fun Y hY hd hdn => Sec5PosN1.posn1_pos_of_deps G (hahnHyp_holds G hP hT hG hmax)
        (twoineqHyp_holds G hG hmax) (continuityHyp_holds G hG hmax) hG Y hY hd hdn) X hX

/-- **`bh_b`** (`thm:bh`(b)), given Siu's inequality `H_Siu`. -/
theorem bh_b_final : BhBStmt Fq Kb :=
  fun G hP hT hSiu hG hmax Cv hC hd s hs hJ =>
    Sec5BH.bh_b_of_deps G hP hT hG hmax (bhpos_holds G hSiu hP hT hG hmax)
      (fun Y hY hdY t ht => Sec5PosCurves.poscurves_of_deps G hP hT hG hmax Y hY hdY t ht)
      Cv hC hd s hs hJ

/-! ## 3. `cor:MM` and `thm:finiterank` -/

/-- `cor:MM` in the form `ZL16.MMHyp` (all `Fq`, `Kb`, `Ki` at the given universes). -/
theorem mmHyp_holds : ZL16.MMHyp.{v, w, z} := by
  intro Fq _ _ Kb _ _ _ _ G Ki _ _ _ _ _ _ hP hT hPR hBG hBK hG hmax V hV hdense
  exact maninMumford_of_deps (counting_iii_wired rigid_holds) G hP hT hPR hBG hBK hG hmax V hV
    hdense

/-- **`lem:uniformizer`, first sentence** (the frozen `ZilberPinkLowDim.uniformizer`, restated
because proof files do not import `Statement.lean`), from
`Sec9UniformizerFrozen.uniformizer_proof`. -/
theorem uniformizer_leaf : Sec9Algind.UniformizerHyp Fq Kb :=
  fun G hG K hK lam => Sec9UniformizerFrozen.uniformizer_proof G hG K hK lam

/-- **`prop:algind`**, from the proofs of `lem:truncML`, the linear disjointness claim,
`lem:stabilizer`, `lem:intertwiner`, `lem:row`, and `uniformizer_leaf`. -/
theorem algind_holds : Sec9Wiring.AlgindHyp Fq Kb :=
  Sec9Algind.algind_of_drafts
    (fun p _ _ w => Sec9Proofs.TruncMLParts.truncML_proof p w)
    (fun p _ _ w => Sec9Proofs.sigma_ext_exists_proof p w)
    (fun p _ _ w => Sec9Stabilizer.stabilizer_proof p w)
    (fun p _ _ w => Sec9Intertwiner.intertwiner_proof p w)
    (fun p _ _ w => Sec9Row.row_proof p w)
    uniformizer_leaf

/-- **`thm:finiterank`** in the form `ZL17.MLFiniteRankHyp`. -/
theorem mlFiniteRank_holds : ZL17.MLFiniteRankHyp.{v, w, z} := by
  intro Fq _ _ Kb _ _ _ _ G Ki _ _ _ _ _ _ hP hT hPR hBG hBK hPo hZ hG hmax Cv hC hd hnot Γ' hΓ'
  exact Sec9Wiring.ml_finite_rank_of_drafts G mmHyp_holds algind_holds hP hT hPR hBG hBK hPo hZ
    hG hmax Cv hC hd hnot Γ' hΓ'

/-! ## 4. The headline theorems -/

variable {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **`thm:counting`(i)**, given `H_Siu`. -/
theorem counting_i_final : CountingIStmt Fq Kb Ki :=
  counting_i_wired rigid_holds bh_a_final

/-- **`thm:counting`(ii)**, given `H_Siu`. -/
theorem counting_ii_final : CountingIIStmt Fq Kb Ki :=
  counting_ii_wired rigid_holds bh_b_final

/-- **`thm:counting`(iii)** (no `H_Siu`). -/
theorem counting_iii_final : CountingIIIStmt Fq Kb Ki :=
  counting_iii_wired rigid_holds

/-- **`cor:MM`** (no `H_Siu`). -/
theorem maninMumford_final : ManinMumfordStmt Fq Kb Ki :=
  maninMumford_wired rigid_holds

/-- **`thm:maurin`** (no `H_Siu`). -/
theorem maurin_final : MaurinStmt Fq Kb Ki :=
  maurin_holds_of_ML mlFiniteRank_holds

/-- **`thm:Z`**, given `H_Siu`. -/
theorem finite_optimal_final : FiniteOptimalStmt.{u} Fq Kb Ki :=
  finite_optimal_wired counting_i_final counting_ii_final maurin_final

/-- **`thm:main`**, given `H_Siu`. -/
theorem main_final : MainStmt.{u} Fq Kb Ki :=
  main_deepest rigid_holds bh_a_final bh_b_final mlFiniteRank_holds

/-- **`cor:main`**, given `H_Siu`. -/
theorem cor_main_final : CorMainStmt.{u} Fq Kb Ki :=
  cor_main_of_deps main_final

end Final

/-! ## 5. The frozen statements, with their exact types

The binders and the section structure copy `ZilberPinkLowDim.Statement` (sections `Height`,
`Counting`, `Main`), so that `type_of% @foo` and `type_of% @foo_proof` agree. -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section FrozenHeight

variable (G : ProdModule Fq Kb)

/-- The frozen `bh_a` (`thm:bh`(a)). -/
theorem bh_a_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (X : Set (Fin G.n → Kb)) (hX : IsIrred X) :
    ∃ B : ℝ, ∀ x ∈ X \ wsLocus G Kb X, specialDim G Kb {x} ≤ 1 → hhat G x ≤ B :=
  bh_a_final G hP hT hSiu hG hmax X hX

/-- The frozen `bh_b` (`thm:bh`(b)). -/
theorem bh_b_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv)
    (hd : varDim Cv = 1) (s : ℕ) (hs : 1 ≤ s) (hJ : G.n + 1 ≤ G.closureDim Kb Cv + s) :
    ∃ B : ℝ, ∀ x ∈ Cv, specialDim G Kb {x} + s ≤ G.n → hhat G x ≤ B :=
  bh_b_final G hP hT hSiu hG hmax Cv hC hd s hs hJ

end FrozenHeight

section FrozenCounting

variable (G : ProdModule Fq Kb)
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- The frozen `counting_i` (`thm:counting`(i)). -/
theorem counting_i_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y)
    (hYne : Y ≠ Set.univ) (hd1 : (1 : WithBot ℕ∞) ≤ varDim Y) :
    {x | x ∈ optimalPoints G Kb Y ∧ specialDim G Kb {x} ≤ 1}.Finite :=
  counting_i_final G hP hT hSiu hPR hBG hBK hG hmax Y hY hYne hd1

/-- The frozen `counting_ii` (`thm:counting`(ii)). -/
theorem counting_ii_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv)
    (hd : varDim Cv = 1) (s : ℕ) (hs : 2 ≤ s) (hJ : G.n + 1 ≤ G.closureDim Kb Cv + s) :
    {x | x ∈ optimalPoints G Kb Cv ∧ specialDim G Kb {x} + s ≤ G.n}.Finite :=
  counting_ii_final G hP hT hSiu hPR hBG hBK hG hmax Cv hC hd s hs hJ

end FrozenCounting

section FrozenMain

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- The frozen `finite_optimal` (`thm:Z`). -/
theorem finite_optimal_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (V : Set (Fin G.n → C)) (hV : IsIrred V) (h4 : specialDim G C V ≤ 4) :
    (optimalSet G C V).Finite :=
  finite_optimal_final hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C V hV h4

/-- The frozen `main` (`thm:main`). -/
theorem main_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (V : Set (Fin G.n → C)) (hV : IsIrred V) (h4 : specialDim G C V ≤ 4)
    (Q : Set (Fin G.n → C)) (hQ : IsSpecialVar G C Q) (hVQ : V ⊆ Q) :
    {W | IsMaxAtypical G C Q V W}.Finite :=
  main_final hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C V hV h4 Q hQ hVQ

/-- The frozen `cor_main` (`cor:main`). -/
theorem cor_main_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (hn : G.n ≤ 4) : ZPConj.{u} G :=
  cor_main_final hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G hn

end FrozenMain

end Headline

end

end ZilberPinkLowDim
