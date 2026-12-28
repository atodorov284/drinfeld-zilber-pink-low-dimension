module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SmallLog
public import DrinfeldZilberPinkLowDim.Unified.SupportingV2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:smalllog`, first two sentences (task ZL-15)

Goal document: `goals/zilber-pink-low-dim/STATEMENTS.md` section 4, task ZL-15. Manuscript:
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, Lemma `lem:smalllog`.

Proves `smalllog_reduced` and `smalllog_exists` of `ZilberPinkLowDim.Statement` as
`smalllog_reduced_proof`, `smalllog_exists_proof`. Coordinate `i` of `e_G(z, …, z)` is the
exponential of the Drinfeld data `φ_i` transported to `Ki` (`expPt_eq_expVal`), and the claims are
`ZilberPinkLowDim.SmallLog.norm_le_norm_expVal_of_reduced` and
`ZilberPinkLowDim.SmallLog.exists_reduced_preimage` (Newton polygon of `e(Z) - w`, in place of the
product formula used in the manuscript).
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Rigid

variable (G : ProdModule Fq Kb)
variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki]
  [CinfField Fq Ki] in
/-- Coordinate `i` of `e_G(z, …, z)` is `e_{φ_i}(z)` for `φ_i` transported to `Ki`. -/
theorem expPt_eq_expVal (i : Fin G.n) (z : Ki) :
    G.expPt Ki (fun _ => z) i =
      ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal z := by
  simp only [ProdModule.expPt, DrinfeldData.expVal, DrinfeldData.mapAlgHom_Q0]
  unfold addConst
  congr 1
  funext m
  rw [DrinfeldData.expCoeff_mapAlgHom]
  rfl

/-- **`lem:smalllog`, first sentence.** -/
theorem smalllog_reduced_proof (i : Fin G.n) (z : Ki)
    (hz : ∀ ω : Ki, G.expPt Ki (fun _ => ω) i = 0 → ‖z‖ ≤ ‖z - ω‖) :
    ‖z‖ ≤ ‖G.expPt Ki (fun _ => z) i‖ := by
  let : KinfAlg Fq Ki := CinfField.toKinfAlg (Fq := Fq) (K := Ki)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  rw [expPt_eq_expVal]
  refine SmallLog.norm_le_norm_expVal_of_reduced _ (G.s_eq i) z fun ω hω => hz ω ?_
  rw [expPt_eq_expVal]
  exact hω

/-- **`lem:smalllog`, second sentence.** -/
theorem smalllog_exists_proof (i : Fin G.n) (w : Ki) :
    ∃ z : Ki, G.expPt Ki (fun _ => z) i = w ∧ ‖z‖ ≤ ‖w‖ ∧
      ∀ ω : Ki, G.expPt Ki (fun _ => ω) i = 0 → ‖z‖ ≤ ‖z - ω‖ := by
  let : KinfAlg Fq Ki := CinfField.toKinfAlg (Fq := Fq) (K := Ki)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  obtain ⟨z, hz, hzw, hred⟩ := SmallLog.exists_reduced_preimage
    ((G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)) (G.s_eq i) w
  refine ⟨z, by rw [expPt_eq_expVal]; exact hz, hzw, fun ω hω => hred ω ?_⟩
  rw [← expPt_eq_expVal]
  exact hω

end Rigid

end

end ZilberPinkLowDim
