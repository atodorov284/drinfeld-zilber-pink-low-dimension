module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SiuDef
public import DrinfeldZilberPinkLowDim.Proofs.HeadlineFinal

@[expose] public section

/-!
# Main theorems

Theorem 1.1 and Corollary 1.2 of the paper, proved from the development. `Challenge.lean` states
them with `sorry`, and Comparator checks that this file proves exactly those statements.
-/

set_option autoImplicit false

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Main

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **Theorem 1.1.** "Let `G` be a product of Drinfeld `A`-modules of generic characteristic with
coefficients in `k̄`, of any dimension, and let `Ω ⊇ k̄` be an algebraically closed field. Let
`V ⊆ G_Ω` be an irreducible subvariety with `dim ⟨V⟩ ≤ 4`. Then for every special subvariety
`Q ⊇ V`, the subvariety `V` has only finitely many maximal atypical subvarieties in `Q`." -/
theorem main (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (V : Set (Fin G.n → C)) (hV : IsIrred V) (h4 : specialDim G C V ≤ 4)
    (Q : Set (Fin G.n → C)) (hQ : IsSpecialVar G C Q) (hVQ : V ⊆ Q) :
    {W | IsMaxAtypical G C Q V W}.Finite :=
  Headline.main_proof hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G C V hV h4 Q hQ hVQ

/-- **Corollary 1.2.** "The Zilber-Pink conjecture holds for every product `G` of Drinfeld `A`-modules
of generic characteristic with coefficients in `k̄` and `dim G ≤ 4`." The conjecture is
`ZilberPink.ZPConj`, in the relative form (every special `T ⊇ V`). -/
theorem cor_main (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hPv : H_Pink.{v} Fq)
    (hTv : H_Tate.{v} Fq) (hSiu : SiuHyp.H_Siu Kb) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hBK : H_BinyaminiKato Fq Ki) (hPo : H_Poonen Fq Kb)
    (hZ : H_Zywina Fq Kb) (G : ProdModule Fq Kb) (hn : G.n ≤ 4) : ZPConj.{u} G :=
  Headline.cor_main_proof hP hT hPv hTv hSiu hPR hBG hBK hPo hZ G hn

end Main

end

end ZilberPinkLowDim
