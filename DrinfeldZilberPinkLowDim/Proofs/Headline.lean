module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SiuDef
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.Proofs.Projection
public import DrinfeldZilberPinkLowDim.Proofs.Descent
public import DrinfeldZilberPinkLowDim.Proofs.ZL2Final
public import DrinfeldZilberPinkLowDim.Proofs.Galois
public import DrinfeldZilberPinkLowDim.Proofs.ZL17
public import DrinfeldZilberPinkLowDim.Proofs.ZL6
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SpecialStructure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Periodic
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.Unified.Varieties.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Zilber-Pink in low dimension: the headline theorems (tasks ZL-18 and ZL-22)

Goal document `goals/zilber-pink-low-dim/README.md`, task split `STATEMENTS.md` section 4.
Manuscript `~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, sections
`sec:mm` (`thm:counting`, `cor:MM`) and `sec:proof` (`thm:Z`, `thm:main`, `cor:main`).
Dependency report: `goals/zilber-pink-low-dim/HEADLINE.md`.

## Structure

* Section 1 copies the types of the frozen statements of `ZilberPinkLowDim.Statement` that the
  wiring uses, as `Prop`-valued definitions `*Stmt` (same binders, same order). This file does not
  import `Statement.lean`; the type equality is checked in an uncommitted scratch file by
  `example : FooStmt Fq Kb := @foo` and `example (h : FooStmt Fq Kb) : type_of% @foo := h`.
* Sections 2-4 prove `*_of_deps`: each headline statement from the statement types of its direct
  upstream dependencies, taken as explicit hypotheses. These proofs contain no `sorry`.
* Section 5 (`*_wired`) instantiates every hypothesis whose statement has a `*_proof` theorem on the
  owner branch with that proof. The remaining hypotheses of the `*_wired` theorems are the frozen
  statements that are not yet proved; `#print axioms` on them lists `sorryAx` exactly when some
  `*_proof` used still depends on a sorried helper (see `HEADLINE.md`).
* `Proofs/HeadlineFinal.lean` instantiates the remaining hypotheses `rigid`, `bh_a`, `bh_b`,
  `ml_finite_rank` (`main_final`, `cor_main_final`, `finite_optimal_final`, given `H_Siu`). It is
  a separate file because `ManinMumford.lean`, used by `ml_finite_rank`, imports this one.
-/

universe u v w z

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace Headline

/-! ## 1. Statement types -/

section Stmts

variable (Fq : Type w) [Field Fq] [Fintype Fq]
variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (Ki : Type*) [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- The type of `special_closure_exists` (after `lem:pi`). -/
def SpecialClosureExistsStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (W : Set (Fin G.n → C)) (_hW : IsIrred W),
    ∃ S : Set (Fin G.n → C), IsSpecialClosure G C S W

/-- The type of `admissible_invariants` (`lem:invariants`, first part). -/
def AdmissibleInvariantsStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (G₁ : ProdModule Fq Kb)
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (_hf : IsAdmissible G G₁ C P)
    (W : Set (Fin G.n → C)) (_hW : IsIrred W),
    varDim (polyMap P C '' W) = varDim W ∧
      (∀ S, IsSpecialClosure G C S W →
        IsSpecialClosure G₁ C (polyMap P C '' S) (polyMap P C '' W)) ∧
      (∀ R : G.RelSys, R.IsClosureOf C W → ∃ R₁ : G₁.RelSys,
        R₁.IsClosureOf C (polyMap P C '' W) ∧ polyMap P C '' R.specialSet C = R₁.specialSet C) ∧
      specialDim G₁ C (polyMap P C '' W) = specialDim G C W

/-- The type of `witness` (`thm:witness`). -/
def WitnessStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (G₁ : ProdModule Fq Kb)
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (_hf : IsAdmissible G G₁ C P)
    (V : Set (Fin G.n → C)) (_hV : IsIrred V),
    (witnessSet G G₁ C P V).Finite ∧ (∀ Y ∈ witnessSet G G₁ C P V, IsIrred Y ∧ Y ⊆ V) ∧
      optimalPoints G C V ⊆ ⋃ Y ∈ witnessSet G G₁ C P V,
        Y ∩ polyMap P C ⁻¹' optimalPoints G₁ C (polyMap P C '' Y)

/-- The type of `maximal_admissible` (`lem:maximal`, second part). -/
def MaximalAdmissibleStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq),
    ∃ (G' : ProdModule Fq Kb) (h : Fin G'.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized G' ∧ HasMaxOrders G' ∧
        ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], IsAdmissible G G' C h

/-- The type of `param` (`lem:param`). -/
def ParamStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) (t : Fin G.n → C) (_ht : IsTorsion G C t) (R : G.RelSys),
    ∃ (GH : ProdModule Fq Kb) (g : Fin G.n → MvPolynomial (Fin GH.n) Kb),
      IsNormalized GH ∧ HasMaxOrders GH ∧ GH.n = R.dim ∧ (∀ j, ∃ lam, GH.φ j = G.cd.ψ lam) ∧
      IsALinear GH G C g ∧ {w : Fin GH.n → C | polyMap g C w = 0}.Finite ∧
      Set.range (polyMap g C) = R.specialSet C ∧
      (∀ S, IsSpecialVar GH C S → IsSpecialVar G C (polyMap g C '' S)) ∧
      (∀ (S : Set (Fin G.n → C)) (Z : Set (Fin GH.n → C)), IsSpecialVar G C S →
        S ⊆ R.specialSet C → IsComponentOf Z (polyMap g C ⁻¹' S) → IsSpecialVar GH C Z) ∧
      (∀ W : Set (Fin GH.n → C), IsIrred W → varDim (polyMap g C '' W) = varDim W ∧
        specialDim G C (polyMap g C '' W) = specialDim GH C W ∧
        G.closureDim C (polyMap g C '' W) = GH.closureDim C W) ∧
      ∀ Y : Set (Fin G.n → C), IsIrred Y →
        IsSpecialClosure G C (transl t (R.specialSet C)) Y →
        ∃ Y' : Set (Fin GH.n → C), IsComponentOf Y' (polyMap g C ⁻¹' transl (-t) Y) ∧
          polyMap g C '' Y' = transl (-t) Y ∧ IsSpecialClosure GH C Set.univ Y' ∧
          optimalSet G C Y ⊆ (fun W' => transl t (polyMap g C '' W')) '' optimalSet GH C Y' ∧
          optimalPoints G C Y ⊆ (fun w => t + polyMap g C w) '' optimalPoints GH C Y'

/-- The type of `atypical_finite` (`lem:atypical`, last sentence). -/
def AtypicalFiniteStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (_hV : IsIrred V) (_hfin : (optimalSet G C V).Finite) (Q : Set (Fin G.n → C))
    (_hQ : IsSpecialVar G C Q) (_hVQ : V ⊆ Q), {W | IsMaxAtypical G C Q V W}.Finite

/-- The type of `wslocus_optimal` (`lem:wslocus`, first sentence). -/
def WslocusOptimalStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (_hV : IsIrred V), Disjoint (optimalPoints G C V) (wsLocus G C V)

/-- The type of `wslocus_eq` (`lem:wslocus`, second sentence). -/
def WslocusEqStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq) (V : Set (Fin G.n → Kb))
    (_hV : IsIrred V),
    wsLocus G Kb V = (⋃ H ∈ sigmaSet G Kb V, ⋃ (_ : H ≠ {0}), {x ∈ V | transl x H ⊆ V}) ∧
      IsZarClosed (wsLocus G Kb V)

/-- The type of `anLocus_closed` (`lem:anclosed`). -/
def AnLocusClosedStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (_hY : IsIrred Y) (s : ℕ),
    IsZarClosed (anLocus G Kb s Y)

/-- The type of `reduction_to_points` (`lem:points`). -/
def ReductionToPointsStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq) (t : ℕ) (_ht : 1 ≤ t)
    (_hind : ∀ (G' : ProdModule Fq Kb) (Y' : Set (Fin G'.n → Kb)), IsIrred Y' →
      specialDim G' Kb Y' < t → (optimalSet G' Kb Y').Finite)
    (Y : Set (Fin G.n → Kb)) (_hY : IsIrred Y) (_hYt : specialDim G Kb Y = t),
    {W ∈ optimalSet G Kb Y | (1 : WithBot ℕ∞) ≤ varDim W}.Finite ∧
      ((optimalSet G Kb Y).Finite ↔ (optimalPoints G Kb Y).Finite)

/-- The type of `descent` (`prop:descent`). -/
def DescentStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (_hPv : H_Pink.{v} Fq)
    (_hTv : H_Tate.{v} Fq) (t : ℕ)
    (_h : ∀ Y : Set (Fin G.n → Kb), IsIrred Y → specialDim G Kb Y ≤ t →
      (optimalSet G Kb Y).Finite)
    (V : Set (Fin G.n → C)) (_hV : IsIrred V) (_hVt : specialDim G C V ≤ t),
    (optimalSet G C V).Finite

/-- The type of `bh_a` (`thm:bh`(a)). -/
def BhAStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hSiu : SiuHyp.H_Siu Kb) (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb)) (_hX : IsIrred X),
    ∃ B : ℝ, ∀ x ∈ X \ wsLocus G Kb X, specialDim G Kb {x} ≤ 1 → hhat G x ≤ B

/-- The type of `bh_b` (`thm:bh`(b)). -/
def BhBStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hSiu : SiuHyp.H_Siu Kb) (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (Cv : Set (Fin G.n → Kb)) (_hC : IsIrred Cv) (_hd : varDim Cv = 1)
    (s : ℕ) (_hs : 1 ≤ s) (_hJ : G.n + 1 ≤ G.closureDim Kb Cv + s),
    ∃ B : ℝ, ∀ x ∈ Cv, specialDim G Kb {x} + s ≤ G.n → hhat G x ≤ B

/-- The type of `galois` (`thm:galois`). -/
def GaloisStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (_hK : IsGoodField G K)
    (V : Set (Fin G.n → Kb)) (_hV : IsIrred V) (_hVK : IsDefinedOver K V),
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (x : Fin G.n → Kb), x ∈ optimalPoints G Kb V →
      0 ≤ h₀ → hhat G x ≤ h₀ → cx G Kb x ≤ c * (1 + h₀) ^ κ * (sepDeg K x : ℝ) ^ κ

/-- The type of `rigid` (`thm:rigid`). -/
def RigidStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hBK : H_BinyaminiKato Fq Ki) (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (_hK : IsGoodField G K) (V : Set (Fin G.n → Kb))
    (_hV : IsIrred V) (_hVK : IsDefinedOver K V) (d : ℕ) (_hd : varDim V = d) (_hd1 : 1 ≤ d)
    (s : ℕ) (_hs : d ≤ s) (A : Set (Fin G.n → Kb)) (_hA : IsZarClosed A) (_hAV : A ⊆ V)
    (_hAne : A ≠ V) (_hanA : anLocus G Kb s V ⊆ A) (h₀ c κ : ℝ) (_hh₀ : 0 < h₀) (_hc : 0 < c)
    (_hκ : 0 < κ),
    {x | x ∈ optimalPoints G Kb V ∧ x ∉ A ∧ specialDim G Kb {x} + s ≤ G.n ∧ hhat G x ≤ h₀ ∧
      cx G Kb x ≤ c * (sepDeg K x : ℝ) ^ κ}.Finite

/-- The type of `counting` (`thm:counting`, main assertion). -/
def CountingStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb) (_hBK : H_BinyaminiKato Fq Ki)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (_hY : IsIrred Y)
    (_hYne : Y ≠ Set.univ) (d : ℕ) (_hd : varDim Y = d) (_hd1 : 1 ≤ d) (s : ℕ) (_hs : d ≤ s)
    (_hYan : anLocus G Kb s Y ≠ Y)
    (_hbd : ∃ B : ℝ, ∀ x ∈ optimalPoints G Kb Y, x ∉ anLocus G Kb s Y →
      specialDim G Kb {x} + s ≤ G.n → hhat G x ≤ B),
    {x | x ∈ optimalPoints G Kb Y ∧ x ∉ anLocus G Kb s Y ∧
      specialDim G Kb {x} + s ≤ G.n}.Finite

/-- The type of `counting_i` (`thm:counting`(i)). -/
def CountingIStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hSiu : SiuHyp.H_Siu Kb) (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb)
    (_hBK : H_BinyaminiKato Fq Ki)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (_hY : IsIrred Y)
    (_hYne : Y ≠ Set.univ) (_hd1 : (1 : WithBot ℕ∞) ≤ varDim Y),
    {x | x ∈ optimalPoints G Kb Y ∧ specialDim G Kb {x} ≤ 1}.Finite

/-- The type of `counting_ii` (`thm:counting`(ii)). -/
def CountingIIStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hSiu : SiuHyp.H_Siu Kb) (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb)
    (_hBK : H_BinyaminiKato Fq Ki)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (_hC : IsIrred Cv)
    (_hd : varDim Cv = 1) (s : ℕ) (_hs : 2 ≤ s) (_hJ : G.n + 1 ≤ G.closureDim Kb Cv + s),
    {x | x ∈ optimalPoints G Kb Cv ∧ specialDim G Kb {x} + s ≤ G.n}.Finite

/-- The type of `counting_iii` (`thm:counting`(iii)). -/
def CountingIIIStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb) (_hBK : H_BinyaminiKato Fq Ki)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (_hY : IsIrred Y)
    (_hYne : Y ≠ Set.univ) (_hd1 : (1 : WithBot ℕ∞) ≤ varDim Y),
    {x | x ∈ Y ∧ IsTorsion G Kb x ∧ ¬ ∃ S : Set (Fin G.n → Kb), IsSpecialVar G Kb S ∧
      (1 : WithBot ℕ∞) ≤ varDim S ∧ x ∈ S ∧ S ⊆ Y}.Finite

/-- The type of `maurin` (`thm:maurin`). -/
def MaurinStmt : Prop :=
  ∀ (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq)
    (_hPR : H_PinkRutsche Fq Kb) (_hBG : H_BosserGalateau Fq Kb) (_hBK : H_BinyaminiKato Fq Ki)
    (_hPo : H_Poonen Fq Kb) (_hZ : H_Zywina Fq Kb) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) (Cv : Set (Fin G.n → Kb)) (_hC : IsIrred Cv) (_hd : varDim Cv = 1)
    (_huniv : IsSpecialClosure G Kb Set.univ Cv) (RJ : G.RelSys) (_hRJ : RJ.IsClosureOf Kb Cv)
    (_h2 : 2 ≤ RJ.dim),
    {x | x ∈ optimalPoints G Kb Cv ∧ ∃ (t : Fin G.n → Kb) (R : G.RelSys),
      IsSpecialClosure G Kb (transl t (R.specialSet Kb)) {x} ∧
        (R.specialSet Kb ∩ RJ.specialSet Kb).Finite}.Finite

/-- The type of `finite_optimal` (`thm:Z`). -/
def FiniteOptimalStmt : Prop :=
  ∀ (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (_hPv : H_Pink.{v} Fq)
    (_hTv : H_Tate.{v} Fq) (_hSiu : SiuHyp.H_Siu Kb) (_hPR : H_PinkRutsche Fq Kb)
    (_hBG : H_BosserGalateau Fq Kb)
    (_hBK : H_BinyaminiKato Fq Ki) (_hPo : H_Poonen Fq Kb) (_hZ : H_Zywina Fq Kb)
    (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (V : Set (Fin G.n → C)) (_hV : IsIrred V) (_h4 : specialDim G C V ≤ 4),
    (optimalSet G C V).Finite

/-- The type of `main` (`thm:main`). -/
def MainStmt : Prop :=
  ∀ (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (_hPv : H_Pink.{v} Fq)
    (_hTv : H_Tate.{v} Fq) (_hSiu : SiuHyp.H_Siu Kb) (_hPR : H_PinkRutsche Fq Kb)
    (_hBG : H_BosserGalateau Fq Kb)
    (_hBK : H_BinyaminiKato Fq Ki) (_hPo : H_Poonen Fq Kb) (_hZ : H_Zywina Fq Kb)
    (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (V : Set (Fin G.n → C)) (_hV : IsIrred V) (_h4 : specialDim G C V ≤ 4)
    (Q : Set (Fin G.n → C)) (_hQ : IsSpecialVar G C Q) (_hVQ : V ⊆ Q),
    {W | IsMaxAtypical G C Q V W}.Finite

/-- The type of `cor_main` (`cor:main`). -/
def CorMainStmt : Prop :=
  ∀ (_hP : H_Pink.{u} Fq) (_hT : H_Tate.{u} Fq) (_hPv : H_Pink.{v} Fq)
    (_hTv : H_Tate.{v} Fq) (_hSiu : SiuHyp.H_Siu Kb) (_hPR : H_PinkRutsche Fq Kb)
    (_hBG : H_BosserGalateau Fq Kb)
    (_hBK : H_BinyaminiKato Fq Ki) (_hPo : H_Poonen Fq Kb) (_hZ : H_Zywina Fq Kb)
    (G : ProdModule Fq Kb) (_hn : G.n ≤ 4), ZPConj.{u} G

end Stmts

/-! ## 2. Geometric lemmas used by the wiring -/

section Lemmas

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- If `dim (L ∩ L') = 0`, the intersection `H_L ∩ H_{L'}` is finite: every irreducible
component of the closed subgroup `H_L ∩ H_{L'}`, translated to `0`, lies in
`H_{L ∩ L'} = {0}` (`subset_specialSet_interL`), so it is a point. -/
theorem inter_finite_of_interL_dim (R R' : G.RelSys) (h : (R.interL R').dim = 0) :
    (R.specialSet C ∩ R'.specialSet C).Finite := by
  classical
  set M := R.specialSet C ∩ R'.specialSet C with hMdef
  have hMcl : IsZarClosed M :=
    DimCoset.isZarClosed_inter' (SpecialGeneric.specialSet_isZarClosed C R)
      (SpecialGeneric.specialSet_isZarClosed C R')
  have hMcl' : Var.IsClosedOver C C M := hMcl
  obtain ⟨hfin, hcover⟩ := Var.components_finite hMcl'
  have h0 : (R.interL R').specialSet C = {0} := OptimalProofs.specialSet_eq_zero_of_dim G h
  have hcomp : ∀ Z ∈ Var.components M, Z.Finite := by
    intro Z hZ
    obtain ⟨hZM, ⟨hZcl, ⟨c, hc⟩, hZp⟩, -⟩ := hZ
    have hZirr : IsIrred Z := ⟨hZcl, hZp⟩
    have hT : IsIrred (transl (-c) Z) := Periodic.isIrred_transl hZirr (-c)
    have h0T : (0 : Fin G.n → C) ∈ transl (-c) Z := ⟨c, hc, by simp⟩
    have hTM : transl (-c) Z ⊆ R.specialSet C ∩ R'.specialSet C := by
      rintro _ ⟨z, hz, rfl⟩
      have hzM := hZM hz
      have hcM := hZM hc
      exact ⟨SpecialGeneric.specialSet_add_mem C R (SpecialGeneric.specialSet_neg_mem C R hcM.1)
          hzM.1,
        SpecialGeneric.specialSet_add_mem C R' (SpecialGeneric.specialSet_neg_mem C R' hcM.2)
          hzM.2⟩
    have hsub := SpecialGeneric.subset_specialSet_interL C R R' _ hT.2 h0T hTM
    rw [h0] at hsub
    refine (Set.finite_singleton c).subset fun z hz => ?_
    have : -c + z = 0 := hsub ⟨z, hz, rfl⟩
    rw [Set.mem_singleton_iff]
    rw [neg_add_eq_zero] at this
    exact this.symm
  rw [hcover]
  exact hfin.sUnion hcomp

/-- `dim ⟨V⟩ ≤ n`. -/
theorem specialDim_le_n (V : Set (Fin G.n → C)) : specialDim G C V ≤ G.n := by
  have h := OptimalProofs.specialDim_le G (W := V) (t := 0) (R := RelSys.lieAll)
    Infra.isTorsion_zero (by
      rw [SpecialGeneric.specialSet_lieAll C]
      intro x _
      exact ⟨x, Set.mem_univ _, zero_add x⟩)
  rwa [WeakCIT.lieAll_dim] at h

/-- A polynomial map with finite kernel that is additive has finite preimages of finite sets. -/
theorem finite_preimage_of_add {G₁ : ProdModule Fq Kb} {P : Fin G₁.n → MvPolynomial (Fin G.n) Kb}
    (hf : IsAdmissible G G₁ C P) {F : Set (Fin G₁.n → C)} (hF : F.Finite) :
    (polyMap P C ⁻¹' F).Finite := by
  refine hF.preimage' fun b _ => ?_
  by_cases hne : (polyMap P C ⁻¹' {b}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    refine (hf.finite_ker.image fun k => x₀ + k).subset fun x hx => ?_
    refine ⟨x - x₀, ?_, by simp⟩
    show polyMap P C (x - x₀) = 0
    rw [AdmissibleProof.map_sub hf]
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hx₀
    rw [hx, hx₀, sub_self]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- The image of an irreducible set under an admissible map is irreducible. -/
theorem isIrred_image {G₁ : ProdModule Fq Kb} {P : Fin G₁.n → MvPolynomial (Fin G.n) Kb}
    (hf : IsAdmissible G G₁ C P) {Y : Set (Fin G.n → C)} (hY : IsIrred Y) :
    IsIrred (polyMap P C '' Y) := by
  refine ⟨AdmissibleProof.isZarClosed_image hf hY.1, ?_⟩
  rw [AdmissibleProof.polyMap_eq]
  exact DimCoset.isPrime_image_polyMap _ hY.2

/-- `dim ⟨Y⟩ = n` when `⟨Y⟩ = G`. -/
theorem specialDim_of_univ {Y : Set (Fin G.n → C)} (h : IsSpecialClosure G C Set.univ Y) :
    specialDim G C Y = G.n := by
  have h1 := OptimalProofs.varDim_specialClosure G h
  rw [ParamConstr.varDim_univ] at h1
  exact_mod_cast h1.symm

end Lemmas

/-! ## 3. `sec:proof`: `thm:Z`, `thm:main`, `cor:main` (task ZL-22) -/

section ZL22

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **`sec:proof`, final case analysis.** In a normalized product `G'` with maximal orders of
dimension `n ≤ 4`, an irreducible `Y` over `k̄` with `⟨Y⟩ = G'` has finitely many optimal points.
Optimal `x` with `dim ⟨x⟩ ≤ 1` are counted by `thm:counting`(i). Otherwise `n = 4`, `Y = C` is a
curve and `dim ⟨x⟩ = 2`; with `J = J_C` and `⟨x⟩ = t + H_x`, the special `t + H_x + J ⊇ C` forces
`dim (H_x + J) = 4`, hence `dim J ≥ 2`; `dim J ≥ 3` is `thm:counting`(ii) with `s = 2`, and
`dim J = 2` gives `dim (H_x ∩ J) = 0` (`thm:W1`), so `thm:maurin` applies. -/
theorem points_of_univ
    (hsc : SpecialClosureExistsStmt.{v} Fq Kb) (hci : CountingIStmt Fq Kb Ki)
    (hcii : CountingIIStmt Fq Kb Ki) (hmaurin : MaurinStmt Fq Kb Ki)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hPo : H_Poonen Fq Kb) (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (hn : G.n ≤ 4) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y)
    (huniv : IsSpecialClosure G Kb Set.univ Y) : (optimalPoints G Kb Y).Finite := by
  classical
  have hsdY : specialDim G Kb Y = G.n := specialDim_of_univ G huniv
  obtain ⟨d, hd, -⟩ := OptimalProofs.dimNat G hY
  -- the inequality `dim ⟨x⟩ + dim Y < n` for optimal `x` with `{x} ≠ Y`
  have hineq : ∀ x ∈ optimalPoints G Kb Y, {x} ≠ Y → specialDim G Kb {x} + d < G.n := by
    intro x hx hne
    have hxY : x ∈ Y := hx.2.1 rfl
    have h := hx.2.2 Y hY (Set.singleton_subset_iff.2 hxY) subset_rfl (Ne.symm hne)
    rw [hd, OptimalProofs.varDim_singleton, hsdY, add_zero] at h
    exact_mod_cast h
  have hsing : {x : Fin G.n → Kb | ({x} : Set (Fin G.n → Kb)) = Y}.Finite := by
    refine Set.Subsingleton.finite fun a ha b hb => ?_
    have : ({a} : Set (Fin G.n → Kb)) = {b} := ha.trans hb.symm
    exact Set.singleton_eq_singleton_iff.1 this
  -- trivial cases: `dim Y = 0` or `Y = G'`
  by_cases hd0 : d = 0
  · obtain ⟨y, rfl⟩ := Proofs.Projection.eq_singleton_of_varDim_lt_one hY (by
      rw [hd, hd0]; exact_mod_cast (by norm_num : ¬ (1 : ℕ) ≤ 0))
    exact (Set.finite_singleton y).subset fun x hx => hx.2.1 rfl
  by_cases hYu : Y = Set.univ
  · refine hsing.subset fun x hx => ?_
    by_contra hne
    have h := hineq x hx hne
    have hdn : d = G.n := by
      have h2 : (d : WithBot ℕ∞) = G.n := by rw [← hd, hYu, ParamConstr.varDim_univ]
      exact_mod_cast h2
    omega
  have hd1 : (1 : WithBot ℕ∞) ≤ varDim Y := by
    rw [hd]; exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  have hA := hci G hP hT hSiu hPR hBG hBK hG hmax Y hY hYu hd1
  -- the remaining points: `dim ⟨x⟩ ≥ 2`
  set Rest := {x | x ∈ optimalPoints G Kb Y ∧ ({x} : Set (Fin G.n → Kb)) ≠ Y ∧
    2 ≤ specialDim G Kb {x}} with hRest
  have hcover : optimalPoints G Kb Y ⊆
      {x | ({x} : Set (Fin G.n → Kb)) = Y} ∪
        {x | x ∈ optimalPoints G Kb Y ∧ specialDim G Kb {x} ≤ 1} ∪ Rest := by
    intro x hx
    by_cases hne : ({x} : Set (Fin G.n → Kb)) = Y
    · exact Or.inl (Or.inl hne)
    by_cases h1 : specialDim G Kb {x} ≤ 1
    · exact Or.inl (Or.inr ⟨hx, h1⟩)
    · exact Or.inr ⟨hx, hne, by omega⟩
  refine ((hsing.union hA).union ?_).subset hcover
  -- the main case: `n = 4`, `d = 1`, `dim ⟨x⟩ = 2`
  by_cases hcase : d = 1 ∧ G.n = 4
  swap
  · refine Set.finite_empty.subset fun x hx => ?_
    have h := hineq x hx.1 hx.2.1
    have := hx.2.2
    exact absurd ⟨by omega, by omega⟩ hcase
  obtain ⟨hd1', hn4⟩ := hcase
  have hdY : varDim Y = 1 := by rw [hd, hd1']; rfl
  obtain ⟨RJ, hRJ, hRJx, hcd⟩ := OptimalProofs.closureDim_spec G Y hY
  -- dimension count for a point of `Rest`
  have hcount : ∀ x ∈ Rest, ∃ (t : Fin G.n → Kb) (R : G.RelSys),
      IsSpecialClosure G Kb (transl t (R.specialSet Kb)) {x} ∧ R.dim = 2 ∧
        4 + (R.interL RJ).dim ≤ 2 + RJ.dim := by
    intro x hx
    have h := hineq x hx.1 hx.2.1
    obtain ⟨S, hS⟩ := hsc G hP hT {x} (Anomalous.isIrred_singleton x)
    obtain ⟨t, R, ht, rfl, hRd⟩ := OptimalProofs.specialClosure_spec G hS
    have hR2 : R.dim = 2 := by have := hx.2.2; omega
    refine ⟨t, R, hS, hR2, ?_⟩
    have hxY : x ∈ Y := hx.1.2.1 rfl
    have hxt : x ∈ transl t (R.specialSet Kb) := hS.2.1 rfl
    have hYsub : Y ⊆ transl t ((R.sumL RJ).specialSet Kb) := by
      intro y hy
      obtain ⟨h, hh, rfl⟩ := hRJx x hxY hy
      exact OptimalProofs.add_mem_transl_sumL G hxt hh
    have hle := OptimalProofs.specialDim_le G ht hYsub
    have hsum := OptimalProofs.dim_sumL_add_dim_interL G R RJ
    omega
  by_cases hJ3 : 3 ≤ RJ.dim
  · -- `thm:counting`(ii) with `s = 2`
    have hB := hcii G hP hT hSiu hPR hBG hBK hG hmax Y hY hdY 2 le_rfl (by rw [hcd]; omega)
    refine hB.subset fun x hx => ⟨hx.1, ?_⟩
    have h := hineq x hx.1 hx.2.1
    omega
  by_cases hJ2 : 2 ≤ RJ.dim
  · -- `dim J = 2`: `thm:maurin`
    have hM := hmaurin G hP hT hPR hBG hBK hPo hZ hG hmax Y hY hdY huniv RJ hRJ hJ2
    refine hM.subset fun x hx => ⟨hx.1, ?_⟩
    obtain ⟨t, R, hS, -, hc⟩ := hcount x hx
    exact ⟨t, R, hS, inter_finite_of_interL_dim G R RJ (by omega)⟩
  · -- `dim J ≤ 1`: no such points
    refine Set.finite_empty.subset fun x hx => ?_
    obtain ⟨t, R, -, -, hc⟩ := hcount x hx
    omega

/-- **`sec:proof`, `lem:param` step.** In a normalized product with maximal orders, an
irreducible `Y` over `k̄` with `dim ⟨Y⟩ ≤ 4` has finitely many optimal points: `lem:param` with
`S = ⟨Y⟩` replaces `Y` by `Y'` with `⟨Y'⟩ = G'_H` and `dim G'_H = dim ⟨Y⟩ ≤ 4`. -/
theorem points_of_normalized
    (hsc : SpecialClosureExistsStmt.{v} Fq Kb) (hparam : ParamStmt.{v} Fq Kb)
    (hci : CountingIStmt Fq Kb Ki) (hcii : CountingIIStmt Fq Kb Ki)
    (hmaurin : MaurinStmt Fq Kb Ki)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hPo : H_Poonen Fq Kb) (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) (h4 : specialDim G Kb Y ≤ 4) :
    (optimalPoints G Kb Y).Finite := by
  obtain ⟨S, hS⟩ := hsc G hP hT Y hY
  obtain ⟨t, R, ht, rfl, hRd⟩ := OptimalProofs.specialClosure_spec G hS
  obtain ⟨GH, g, hGH, hmaxH, hdimH, -, -, -, -, -, -, -, hlast⟩ :=
    hparam G hP hT hG hmax t ht R
  obtain ⟨Y', hY', -, huniv, -, hpts⟩ := hlast Y hY hS
  have hfin := points_of_univ hsc hci hcii hmaurin hP hT hSiu hPR hBG hBK hPo hZ GH hGH
    hmaxH (by omega) Y' hY'.1 huniv
  exact (hfin.image _).subset hpts

/-- **`sec:proof`, `lem:maximal` and `thm:witness` step.** In any product, an irreducible `Y`
over `k̄` with `dim ⟨Y⟩ ≤ 4` has finitely many optimal points. -/
theorem points_of_any
    (hmaxad : MaximalAdmissibleStmt.{v} Fq Kb) (hwit : WitnessStmt.{v} Fq Kb)
    (hinv : AdmissibleInvariantsStmt.{v} Fq Kb)
    (hsc : SpecialClosureExistsStmt.{v} Fq Kb) (hparam : ParamStmt.{v} Fq Kb)
    (hci : CountingIStmt Fq Kb Ki) (hcii : CountingIIStmt Fq Kb Ki)
    (hmaurin : MaurinStmt Fq Kb Ki)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hPo : H_Poonen Fq Kb) (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb)
    (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) (h4 : specialDim G Kb Y ≤ 4) :
    (optimalPoints G Kb Y).Finite := by
  obtain ⟨G', h, hG', hmax', hadm⟩ := hmaxad G hP hT
  have hf := hadm Kb
  obtain ⟨hwfin, hwirr, hcov⟩ := hwit G hP hT G' h hf Y hY
  refine (hwfin.biUnion fun Y'' hY'' => ?_).subset hcov
  obtain ⟨hirr, hsub⟩ := hwirr Y'' hY''
  have hsd : specialDim G' Kb (polyMap h Kb '' Y'') ≤ 4 := by
    rw [(hinv G hP hT G' h hf Y'' hirr).2.2.2]
    exact (Proofs.Projection.specialDim_mono G hsub).trans h4
  have hfin := points_of_normalized hsc hparam hci hcii hmaurin hP hT hSiu hPR hBG hBK hPo hZ
    G' hG' hmax' _ (isIrred_image G hf hirr) hsd
  exact (finite_preimage_of_add G hf hfin).subset Set.inter_subset_right

/-- **`sec:proof`, induction on `dim ⟨Y⟩`.** Over `k̄`, every irreducible `Y` in every product
with `dim ⟨Y⟩ = t ≤ 4` has finite `Opt(Y)`: `t = 0` is a torsion point, and for `t ≥ 1`
`lem:points` reduces to optimal points. -/
theorem optimal_kb
    (hred : ReductionToPointsStmt Fq Kb)
    (hmaxad : MaximalAdmissibleStmt.{v} Fq Kb) (hwit : WitnessStmt.{v} Fq Kb)
    (hinv : AdmissibleInvariantsStmt.{v} Fq Kb)
    (hsc : SpecialClosureExistsStmt.{v} Fq Kb) (hparam : ParamStmt.{v} Fq Kb)
    (hci : CountingIStmt Fq Kb Ki) (hcii : CountingIIStmt Fq Kb Ki)
    (hmaurin : MaurinStmt Fq Kb Ki)
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki)
    (hPo : H_Poonen Fq Kb) (hZ : H_Zywina Fq Kb) (t : ℕ) (ht : t ≤ 4) :
    ∀ (G : ProdModule Fq Kb) (Y : Set (Fin G.n → Kb)), IsIrred Y → specialDim G Kb Y = t →
      (optimalSet G Kb Y).Finite := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro G Y hY hYt
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · -- `t = 0`: `Y` is a torsion point
    obtain ⟨t₀, R, -, hRd, hYsub⟩ := OptimalProofs.specialDim_spec G Y
    rw [hYt, h0] at hRd
    rw [OptimalProofs.specialSet_eq_zero_of_dim G hRd] at hYsub
    have hYfin : Y.Finite := (Set.finite_singleton t₀).subset fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hYsub hy
      rw [Set.mem_singleton_iff] at hz ⊢
      simp [hz]
    exact (hYfin.finite_subsets).subset fun W hW => hW.2.1
  · have hind : ∀ (G' : ProdModule Fq Kb) (Y' : Set (Fin G'.n → Kb)), IsIrred Y' →
        specialDim G' Kb Y' < t → (optimalSet G' Kb Y').Finite := fun G' Y' hY' hlt =>
      ih _ hlt (by omega) G' Y' hY' rfl
    refine (hred G hP hT t hpos hind Y hY hYt).2.2 ?_
    exact points_of_any hmaxad hwit hinv hsc hparam hci hcii hmaurin hP hT hSiu hPR hBG hBK hPo
      hZ G Y hY (by omega)

/-- **`thm:Z`** from its upstream statements: `prop:descent`, `lem:points`, `lem:maximal`,
`thm:witness`, `lem:invariants`, the special closure, `lem:param`, `thm:counting`(i), (ii) and
`thm:maurin`. -/
theorem finite_optimal_of_deps
    (hdesc : DescentStmt.{u} Fq Kb) (hred : ReductionToPointsStmt Fq Kb)
    (hmaxad : MaximalAdmissibleStmt.{v} Fq Kb) (hwit : WitnessStmt.{v} Fq Kb)
    (hinv : AdmissibleInvariantsStmt.{v} Fq Kb)
    (hsc : SpecialClosureExistsStmt.{v} Fq Kb) (hparam : ParamStmt.{v} Fq Kb)
    (hci : CountingIStmt Fq Kb Ki) (hcii : CountingIIStmt Fq Kb Ki)
    (hmaurin : MaurinStmt Fq Kb Ki) :
    FiniteOptimalStmt.{u} Fq Kb Ki := by
  intro hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C _ _ _ V hV h4
  refine hdesc G hP hT hPv hTv 4 (fun Y hY hY4 => ?_) V hV h4
  exact optimal_kb hred hmaxad hwit hinv hsc hparam hci hcii hmaurin hPv hTv hSiu hPR hBG hBK hPo
    hZ _ hY4 G Y hY rfl

/-- **`thm:main`** from `thm:Z` and `lem:atypical` (last sentence). -/
theorem main_of_deps (hfo : FiniteOptimalStmt.{u} Fq Kb Ki)
    (hatf : AtypicalFiniteStmt.{u} Fq Kb) : MainStmt.{u} Fq Kb Ki := by
  intro hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C _ _ _ V hV h4 Q hQ hVQ
  exact hatf G hP hT V hV (hfo hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C V hV h4) Q hQ hVQ

/-- **`cor:main`** from `thm:main`: the case `Q = T`, since `dim ⟨V⟩ ≤ dim G ≤ 4`. -/
theorem cor_main_of_deps (hmain : MainStmt.{u} Fq Kb Ki) : CorMainStmt.{u} Fq Kb Ki := by
  intro hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G hn C _ _ _ T V hTs hV hVT
  exact hmain hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C V hV ((specialDim_le_n G V).trans hn) T hTs
    hVT

end ZL22

/-! ## 4. `sec:mm`: `thm:counting` and its consequences (task ZL-18) -/

section ZL18

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **Existence of a good field** (`sec:galois`, first paragraph; proof of `thm:counting`: "Choose
`K` as in Section 6 with `Y` defined over `K`"). Not a frozen statement. Proved in section 5 as
`goodFieldHyp_holds` (finite generation of the coefficient field of `Y`, of the `ψ_λ` and of
`End ψ_λ`). -/
def GoodFieldHyp (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb]
    [Algebra (RatFunc Fq) Kb] : Prop :=
  ∀ (G : ProdModule Fq Kb) (Y : Set (Fin G.n → Kb)), IsNormalized G → HasMaxOrders G →
    IsIrred Y → ∃ K : IntermediateField (RatFunc Fq) Kb, IsGoodField G K ∧ IsDefinedOver K Y

/-- `Opt_0(G) ` is finite (at most the point `G` itself if `n = 0`). -/
theorem optimalPoints_univ_finite (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] : (optimalPoints G C Set.univ).Finite := by
  classical
  refine (Set.Subsingleton.finite (s := {x : Fin G.n → C | ({x} : Set _) = Set.univ})
    fun a ha b hb => Set.singleton_eq_singleton_iff.1 (ha.trans hb.symm)).subset fun x hx => ?_
  by_contra hne
  have hU : IsIrred (Set.univ : Set (Fin G.n → C)) := by
    have := OptimalProofs.isIrred_specialSet G (C := C) RelSys.lieAll
    rwa [SpecialGeneric.specialSet_lieAll C] at this
  have h := hx.2.2 Set.univ hU (Set.subset_univ _) subset_rfl (Ne.symm hne)
  rw [ParamConstr.varDim_univ, OptimalProofs.varDim_singleton, add_zero] at h
  have h' : specialDim G C {x} + G.n < specialDim G C Set.univ := by exact_mod_cast h
  have := specialDim_le_n G (C := C) Set.univ
  omega

/-- An irreducible `Z ⊆ y + H_R` with `dim Z ≥ dim H_R` is `y + H_R`. -/
theorem eq_transl_of_le (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] {Z : Set (Fin G.n → C)} (hZ : IsIrred Z) {y : Fin G.n → C} {R : G.RelSys}
    (hsub : Z ⊆ transl y (R.specialSet C)) (hle : (R.dim : WithBot ℕ∞) ≤ varDim Z) :
    Z = transl y (R.specialSet C) := by
  have h1 := varDim_mono hsub
  rw [OptimalProofs.varDim_transl_specialSet] at h1
  exact Intrinsic.eq_of_subset_of_varDim hZ (OptimalProofs.isIrred_transl_specialSet G y R) hsub
    R.dim (le_antisymm h1 hle) (OptimalProofs.varDim_transl_specialSet G y R)

/-- A torsion point has canonical height `0` (from the functional equation `canHeight_phi` of
`ZilberPink.Infra.FFHeight`, currently sorried there). -/
theorem hhat_torsion (G : ProdModule Fq Kb) {x : Fin G.n → Kb} (hx : IsTorsion G Kb x) :
    hhat G x = 0 := by
  obtain ⟨a, ha, hax⟩ := hx
  unfold hhat Infra.FFHeight.canHeightProd
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := Infra.FFHeight.canHeight_phi (G.φ i) ha (x i)
  have h0 : Infra.FFHeight.phiEval (G.φ i) a (x i) = 0 := congrFun hax i
  rw [h0, Infra.FFHeight.canHeight_zero] at h
  have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ ((G.φ i).r * a.natDegree) :=
    pow_pos (by exact_mod_cast Fintype.card_pos) _
  exact (mul_eq_zero.1 h.symm).resolve_left hq.ne'

/-- **`thm:counting`, main assertion**, from `thm:galois`, `thm:rigid` and `lem:anclosed` (and the
existence of a good field `K`). -/
theorem counting_of_deps (hK : GoodFieldHyp Fq Kb) (hgal : GaloisStmt Fq Kb)
    (hrig : RigidStmt Fq Kb Ki) (hanc : AnLocusClosedStmt Fq Kb) : CountingStmt Fq Kb Ki := by
  intro G hP hT hPR hBG hBK hG hmax Y hY hYne d hd hd1 s hs hYan hbd
  obtain ⟨K, hKg, hYK⟩ := hK G Y hG hmax hY
  obtain ⟨B, hB⟩ := hbd
  set h₀ : ℝ := max B 1 with hh₀
  have hh₀pos : 0 < h₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨c, κ, hc, hκ, hgalx⟩ := hgal G hP hT hPR hBG hG hmax K hKg Y hY hYK
  have hc' : 0 < c * (1 + h₀) ^ κ := mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  have hAY : anLocus G Kb s Y ⊆ Y := fun v ⟨Z, _, hZY, hvZ⟩ => hZY hvZ
  refine (hrig G hP hT hBK hG hmax K hKg Y hY hYK d hd hd1 s hs _ (hanc G hP hT hG hmax Y hY s)
    hAY hYan subset_rfl h₀ (c * (1 + h₀) ^ κ) κ hh₀pos hc' hκ).subset ?_
  rintro x ⟨hx, hxA, hxs⟩
  have hxB : hhat G x ≤ h₀ := (hB x hx hxA hxs).trans (le_max_left _ _)
  exact ⟨hx, hxA, hxs, hxB, hgalx h₀ x hx hh₀pos.le hxB⟩

/-- **`thm:counting`(i)** from the main assertion, `thm:bh`(a) and `lem:wslocus`: with
`s = n - 1`, `Y^{an,n-1} ⊆ Y^ws`. -/
theorem counting_i_of_deps (hcount : CountingStmt Fq Kb Ki) (hbha : BhAStmt Fq Kb)
    (hws : WslocusOptimalStmt.{v} Fq Kb) : CountingIStmt Fq Kb Ki := by
  intro G hP hT hSiu hPR hBG hBK hG hmax Y hY hYne hd1
  obtain ⟨d, hd, hdn⟩ := OptimalProofs.dimNat G hY
  have hU : IsIrred (Set.univ : Set (Fin G.n → Kb)) := by
    have := OptimalProofs.isIrred_specialSet G (C := Kb) RelSys.lieAll
    rwa [SpecialGeneric.specialSet_lieAll Kb] at this
  have hdlt : d < G.n := by
    have h := Anomalous.varDim_lt_of_ssubset hY hU (Set.subset_univ _) hYne
    rw [hd, ParamConstr.varDim_univ] at h
    exact_mod_cast h
  have hd1' : 1 ≤ d := by rw [hd] at hd1; exact_mod_cast hd1
  have hdisj := hws G hP hT Y hY
  -- `Y^{an,n-1} ⊆ Y^ws`
  have han : anLocus G Kb (G.n - 1) Y ⊆ wsLocus G Kb Y := by
    rintro v ⟨Z, ⟨hZ, y, R, hZsub, hZ1, hZn⟩, hZY, hvZ⟩
    have hle : (R.dim : WithBot ℕ∞) ≤ varDim Z := by
      obtain ⟨e, he, -⟩ := OptimalProofs.dimNat G hZ
      rw [he] at hZn ⊢
      have : G.n - 1 + R.dim + 1 ≤ e + G.n := by exact_mod_cast hZn
      exact_mod_cast (by omega : R.dim ≤ e)
    have hEq := eq_transl_of_le G hZ hZsub hle
    have hR1 : 1 ≤ R.dim := by
      have := hZ1
      rw [hEq, OptimalProofs.varDim_transl_specialSet] at this
      exact_mod_cast this
    exact ⟨y, R, hR1, hEq ▸ hvZ, hEq ▸ hZY⟩
  by_cases hYan : anLocus G Kb (G.n - 1) Y = Y
  · refine Set.finite_empty.subset fun x hx => ?_
    have hxY : x ∈ Y := hx.1.2.1 rfl
    rw [← hYan] at hxY
    exact (Set.disjoint_left.1 hdisj hx.1 (han hxY)).elim
  obtain ⟨B, hB⟩ := hbha G hP hT hSiu hG hmax Y hY
  refine (hcount G hP hT hPR hBG hBK hG hmax Y hY hYne d hd hd1' (G.n - 1) (by omega) hYan
    ⟨B, fun x hx _ hxs => hB x ⟨hx.2.1 rfl, Set.disjoint_left.1 hdisj hx⟩ (by omega)⟩).subset ?_
  rintro x ⟨hx, hx1⟩
  exact ⟨hx, fun h => Set.disjoint_left.1 hdisj hx (han h), by omega⟩

/-- **`thm:counting`(ii)** from the main assertion and `thm:bh`(b): `C^{an,s} = ∅`. -/
theorem counting_ii_of_deps (hcount : CountingStmt Fq Kb Ki) (hbhb : BhBStmt Fq Kb) :
    CountingIIStmt Fq Kb Ki := by
  intro G hP hT hSiu hPR hBG hBK hG hmax Cv hC hd s hs hJ
  by_cases hCu : Cv = Set.univ
  · subst hCu
    exact (optimalPoints_univ_finite G).subset fun x hx => hx.1
  have hempty : anLocus G Kb s Cv = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨Z, ⟨hZ, y, R, hZsub, hZ1, hZn⟩, hZY, hvZ⟩
    have hZC : Z = Cv := by
      have h1 := varDim_mono hZY
      rw [hd] at h1
      obtain ⟨e, he, -⟩ := OptimalProofs.dimNat G hZ
      rw [he] at h1 hZ1
      have : e = 1 := le_antisymm (by exact_mod_cast h1) (by exact_mod_cast hZ1)
      exact Intrinsic.eq_of_subset_of_varDim hZ hC hZY 1 (by rw [he, this]) hd
    subst hZC
    rw [hd] at hZn
    have hsR : s + R.dim ≤ G.n := by
      have : s + R.dim + 1 ≤ 1 + G.n := by exact_mod_cast hZn
      omega
    -- `dim J_C ≤ dim H_R`
    have hcd : G.closureDim Kb Z ≤ R.dim := by
      refine Nat.sInf_le ⟨R, rfl, v, hvZ, ?_⟩
      exact SpecialGeneric.subset_transl_of_mem Kb R hZsub hvZ
    omega
  obtain ⟨B, hB⟩ := hbhb G hP hT hSiu hG hmax Cv hC hd s (by omega) hJ
  have hne : anLocus G Kb s Cv ≠ Cv := by
    rw [hempty]
    exact fun h => (Optimal.irred_nonempty hC).ne_empty h.symm
  refine (hcount G hP hT hPR hBG hBK hG hmax Cv hC hCu 1 hd le_rfl s (by omega) hne
    ⟨B, fun x hx _ hxs => hB x (hx.2.1 rfl) hxs⟩).subset ?_
  rintro x ⟨hx, hxs⟩
  refine ⟨hx, ?_, hxs⟩
  rw [hempty]
  exact Set.notMem_empty x

/-- **`thm:counting`(iii)** from the main assertion: with `s = n`, `Y^{an,n} = ∅`, the torsion
points on no positive-dimensional special subvariety of `Y` are optimal, and torsion points have
height `0`. -/
theorem counting_iii_of_deps (hcount : CountingStmt Fq Kb Ki)
    (hht : ∀ (G : ProdModule Fq Kb) (x : Fin G.n → Kb), IsTorsion G Kb x → hhat G x = 0) :
    CountingIIIStmt Fq Kb Ki := by
  intro G hP hT hPR hBG hBK hG hmax Y hY hYne hd1
  classical
  obtain ⟨d, hd, hdn⟩ := OptimalProofs.dimNat G hY
  have hd1' : 1 ≤ d := by rw [hd] at hd1; exact_mod_cast hd1
  have hempty : anLocus G Kb G.n Y = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨Z, ⟨hZ, y, R, hZsub, hZ1, hZn⟩, hZY, hvZ⟩
    have h1 := varDim_mono hZsub
    rw [OptimalProofs.varDim_transl_specialSet] at h1
    obtain ⟨e, he, -⟩ := OptimalProofs.dimNat G hZ
    rw [he] at h1 hZn
    have : G.n + R.dim + 1 ≤ e + G.n := by exact_mod_cast hZn
    have : e ≤ R.dim := by exact_mod_cast h1
    omega
  have hne : anLocus G Kb G.n Y ≠ Y := by
    rw [hempty]
    exact fun h => (Optimal.irred_nonempty hY).ne_empty h.symm
  -- `dim ⟨x⟩ = 0` for torsion points, and conversely
  have htop : (G.topRel).dim = 0 := by
    unfold RelSys.dim
    rw [ProdModule.topRel_subspace]
    exact finrank_bot Kb _
  have hsd0 : ∀ x : Fin G.n → Kb, IsTorsion G Kb x → specialDim G Kb {x} = 0 := by
    intro x hx
    have h := OptimalProofs.specialDim_le G hx (W := {x}) (R := G.topRel) (by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      exact ⟨0, G.zero_mem_specialSet Kb _, by simp [hz]⟩)
    omega
  have htor : ∀ x : Fin G.n → Kb, specialDim G Kb {x} = 0 → IsTorsion G Kb x := by
    intro x hx
    obtain ⟨t, R, ht, hRd, hsub⟩ := OptimalProofs.specialDim_spec G {x}
    rw [hx] at hRd
    rw [OptimalProofs.specialSet_eq_zero_of_dim G hRd] at hsub
    obtain ⟨z, hz, hxz⟩ := hsub rfl
    rw [Set.mem_singleton_iff] at hz
    simp only [hz, add_zero] at hxz
    rwa [← hxz]
  refine (hcount G hP hT hPR hBG hBK hG hmax Y hY hYne d hd hd1' G.n hdn hne
    ⟨0, fun x _ _ hxs => (hht G x (htor x (by omega))).le⟩).subset ?_
  rintro x ⟨hxY, hxt, hnot⟩
  have hx0 := hsd0 x hxt
  refine ⟨⟨Anomalous.isIrred_singleton x, Set.singleton_subset_iff.2 hxY, ?_⟩, ?_, by omega⟩
  · intro W' hW' hxW' hW'Y hne
    rw [hx0, OptimalProofs.varDim_singleton, add_zero]
    obtain ⟨t, R, ht, hRd, hsub⟩ := OptimalProofs.specialDim_spec G W'
    obtain ⟨e, he, -⟩ := OptimalProofs.dimNat G hW'
    have hpos := Anomalous.varDim_lt_of_ssubset (Anomalous.isIrred_singleton x) hW' hxW'
      (Ne.symm hne)
    rw [OptimalProofs.varDim_singleton, he] at hpos
    have hle := varDim_mono hsub
    rw [OptimalProofs.varDim_transl_specialSet, he] at hle
    rw [he, ← hRd]
    have hle' : e ≤ R.dim := by exact_mod_cast hle
    rcases Nat.lt_or_ge e R.dim with hlt | hge
    · simp only [Nat.cast_zero, zero_add]
      exact_mod_cast hlt
    · exfalso
      have hEq := eq_transl_of_le G hW' hsub (by rw [he]; exact_mod_cast hge)
      refine hnot ⟨W', ⟨t, R, ht, hEq⟩, ?_, hxW' rfl, hW'Y⟩
      rw [he]
      have : (0 : ℕ) < e := by exact_mod_cast hpos
      exact_mod_cast this
  · rw [hempty]
    exact Set.notMem_empty x

end ZL18

/-! ## 5. Wiring with the proofs on the owner branch -/

section Wired

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

theorem specialClosureExists_holds : SpecialClosureExistsStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT W hW => special_closure_exists_proof G hP hT W hW

theorem admissibleInvariants_holds : AdmissibleInvariantsStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT G₁ P hf W hW => admissible_invariants_proof G hP hT G₁ P hf W hW

theorem witness_holds : WitnessStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT G₁ P hf V hV => witness_proof G hP hT G₁ P hf V hV

theorem maximalAdmissible_holds : MaximalAdmissibleStmt.{u} Fq Kb :=
  fun G hP hT => ZL6.maximal_admissible_proof G hP hT

theorem atypicalFinite_holds : AtypicalFiniteStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT V hV hfin Q hQ hVQ => atypical_finite_proof G hP hT V hV hfin Q hQ hVQ

theorem wslocusOptimal_holds : WslocusOptimalStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT V hV => wslocus_optimal_proof G hP hT V hV

theorem anLocusClosed_holds : AnLocusClosedStmt Fq Kb :=
  fun G hP hT hG hmax Y hY s => anLocus_closed_proof G hP hT hG hmax Y hY s

theorem reductionToPoints_holds : ReductionToPointsStmt Fq Kb :=
  fun G hP hT t ht hind Y hY hYt =>
    Proofs.Projection.reduction_to_points_proof G hP hT t ht hind Y hY hYt

theorem descent_holds : DescentStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT hPv hTv t h V hV hVt =>
    Proofs.Descent.descent_proof G hP hT hPv hTv t h V hV hVt

theorem param_holds : ParamStmt.{u} Fq Kb :=
  fun G _ _ _ _ hP hT hG hmax t ht R => param_proof G hP hT hG hmax t ht R

theorem galois_holds : GaloisStmt Fq Kb :=
  fun G hP hT hPR hBG hG hmax K hK V hV hVK => galois_proof G hP hT hPR hBG hG hmax K hK V hV hVK

/-- **`GoodFieldHyp` holds** (`Sec9Wiring.exists_goodField_defined`): a good field containing the
coefficients of finitely many generators of `I(Y)` (Hilbert's basis theorem), of the `ψ_λ` and of
their endomorphisms. Normalization and maximal orders are not needed. -/
theorem goodFieldHyp_holds : GoodFieldHyp Fq Kb := fun G Y _ _ hY => by
  obtain ⟨K, hK, hYK, -⟩ := Sec9Wiring.exists_goodField_defined G Y hY.1 ∅
  exact ⟨K, hK, hYK⟩

/-- **`thm:Z`**, with every upstream statement that has a `*_proof` on the owner branch
instantiated. Remaining hypotheses: `counting_i`, `counting_ii`, `maurin`. -/
theorem finite_optimal_wired (hci : CountingIStmt Fq Kb Ki)
    (hcii : CountingIIStmt Fq Kb Ki) (hmaurin : MaurinStmt Fq Kb Ki) :
    FiniteOptimalStmt.{u} Fq Kb Ki :=
  finite_optimal_of_deps descent_holds reductionToPoints_holds maximalAdmissible_holds
    witness_holds admissibleInvariants_holds specialClosureExists_holds param_holds hci hcii
    hmaurin

/-- **`thm:main`**, wired. -/
theorem main_wired (hci : CountingIStmt Fq Kb Ki) (hcii : CountingIIStmt Fq Kb Ki)
    (hmaurin : MaurinStmt Fq Kb Ki) : MainStmt.{u} Fq Kb Ki :=
  main_of_deps (finite_optimal_wired hci hcii hmaurin) atypicalFinite_holds

/-- **`cor:main`**, wired. -/
theorem cor_main_wired (hci : CountingIStmt Fq Kb Ki) (hcii : CountingIIStmt Fq Kb Ki)
    (hmaurin : MaurinStmt Fq Kb Ki) : CorMainStmt.{u} Fq Kb Ki :=
  cor_main_of_deps (main_wired hci hcii hmaurin)

/-- **`thm:counting`(i), (ii), (iii)**, wired through the main assertion. -/
theorem counting_i_wired (hrig : RigidStmt Fq Kb Ki)
    (hbha : BhAStmt Fq Kb) : CountingIStmt Fq Kb Ki :=
  counting_i_of_deps (counting_of_deps goodFieldHyp_holds galois_holds hrig anLocusClosed_holds) hbha
    wslocusOptimal_holds

theorem counting_ii_wired (hrig : RigidStmt Fq Kb Ki)
    (hbhb : BhBStmt Fq Kb) : CountingIIStmt Fq Kb Ki :=
  counting_ii_of_deps (counting_of_deps goodFieldHyp_holds galois_holds hrig anLocusClosed_holds) hbhb

theorem counting_iii_wired (hrig : RigidStmt Fq Kb Ki) :
    CountingIIIStmt Fq Kb Ki :=
  counting_iii_of_deps (counting_of_deps goodFieldHyp_holds galois_holds hrig anLocusClosed_holds)
    (fun G _ hx => hhat_torsion G hx)

/-- **`thm:main`**, down to the deepest frozen statements: the remaining hypotheses are `rigid`
(ZL-20), `bh_a`, `bh_b` (ZL-19), `maurin` (ZL-17). -/
theorem main_deep (hrig : RigidStmt Fq Kb Ki) (hbha : BhAStmt Fq Kb)
    (hbhb : BhBStmt Fq Kb) (hmaurin : MaurinStmt Fq Kb Ki) : MainStmt.{u} Fq Kb Ki :=
  main_wired (counting_i_wired hrig hbha) (counting_ii_wired hrig hbhb) hmaurin

theorem cor_main_deep (hrig : RigidStmt Fq Kb Ki)
    (hbha : BhAStmt Fq Kb) (hbhb : BhBStmt Fq Kb) (hmaurin : MaurinStmt Fq Kb Ki) :
    CorMainStmt.{u} Fq Kb Ki :=
  cor_main_of_deps (main_deep hrig hbha hbhb hmaurin)

/-- `maurin` from `ml_finite_rank` (`ZL17.maurin_of_deps`, owner branch). -/
theorem maurin_holds_of_ML {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hML : ZL17.MLFiniteRankHyp.{v, w, z}) : MaurinStmt Fq Kb Ki :=
  fun G hP hT hPR hBG hBK hPo hZ hG hmax Cv hC hd huniv RJ hRJ h2 =>
    ZL17.maurin_of_deps G hML hP hT hPR hBG hBK hPo hZ hG hmax Cv hC hd huniv RJ hRJ h2

/-- **`thm:main`**, deepest form: `rigid`, `bh_a`, `bh_b`, `ml_finite_rank` (all universes, as in
`ZL17.MLFiniteRankHyp`). -/
theorem main_deepest {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hrig : RigidStmt Fq Kb Ki) (hbha : BhAStmt Fq Kb)
    (hbhb : BhBStmt Fq Kb) (hML : ZL17.MLFiniteRankHyp.{v, w, z}) : MainStmt.{u} Fq Kb Ki :=
  main_deep hrig hbha hbhb (maurin_holds_of_ML hML)

theorem cor_main_deepest {Ki : Type z} [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]
    (hrig : RigidStmt Fq Kb Ki) (hbha : BhAStmt Fq Kb)
    (hbhb : BhBStmt Fq Kb) (hML : ZL17.MLFiniteRankHyp.{v, w, z}) : CorMainStmt.{u} Fq Kb Ki :=
  cor_main_of_deps (main_deepest hrig hbha hbhb hML)

end Wired

end Headline

end

end ZilberPinkLowDim
