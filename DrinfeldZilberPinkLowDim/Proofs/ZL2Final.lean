module

public import DrinfeldZilberPinkLowDim.Proofs.ZL2
public import DrinfeldZilberPinkLowDim.Proofs.ZL6

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:pi`(c) and the special closure for arbitrary products

`special_inter_proof` and `special_closure_exists_proof` have the types of the draft statements
`ZilberPinkLowDim.special_inter` and `special_closure_exists`. They are the ZL-2 results
`special_inter_proof_of_pi` and `special_closure_exists_proof_of_pi` with the normalization
hypothesis `ZL2.PiHyp` discharged by `ZL6.exists_normalization_admissible` (task ZL-6).
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The normalization hypothesis of ZL-2, from `lem:pi` (ZL-6). -/
theorem piHyp_of_normalization (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) : ZL2.PiHyp G C := by
  obtain ⟨Gn, π, hGn, hπ⟩ := ZL6.exists_normalization_admissible G hP hT
  exact ⟨Gn, π, hGn, hπ C⟩

/-- **`lem:pi`(c)**, the draft `special_inter`. -/
theorem special_inter_proof (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {ι : Type*} [Finite ι]
    (S : ι → Set (Fin G.n → C)) (hS : ∀ j, IsSpecialVar G C (S j)) (Z : Set (Fin G.n → C))
    (hZ : IsComponentOf Z (⋂ j, S j)) : IsSpecialVar G C Z :=
  special_inter_proof_of_pi G (piHyp_of_normalization G C hP hT) hP hT S hS Z hZ

/-- **After `lem:pi`**, the draft `special_closure_exists`. -/
theorem special_closure_exists_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    ∃ S : Set (Fin G.n → C), IsSpecialClosure G C S W :=
  special_closure_exists_proof_of_pi G (piHyp_of_normalization G C hP hT) hP hT W hW

end

end ZilberPinkLowDim
