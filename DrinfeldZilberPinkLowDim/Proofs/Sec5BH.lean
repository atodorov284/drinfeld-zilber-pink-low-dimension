module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `thm:bh` from `thm:bhpos`, `thm:posn1` and `prop:poscurves` (task ZL-19, `opus-zpl-s5d`)

Statements: `ZilberPinkLowDim.bh_a`, `ZilberPinkLowDim.bh_b` (`Statement.lean`, frozen) and the
Section 5 drafts `ZilberPinkLowDim.Sec5Draft.bhpos`, `posn1`, `poscurves`
(`StatementSec5Draft.lean`). This file does not import either statement file. The draft
statements used are taken as hypotheses with their exact draft types, specialised to the product
`G` and to `hP hT hG hmax` (`bh_a_of_deps`, `bh_b_of_deps`).

Manuscript proof of `thm:bh` (preprint v1, `0363a53`):

* `codim ⟨x⟩ = s(x)` (`lem:normalized`(e), `normalized_point_closure_proof`).
* (a) An `(n-1)`-anomalous `Z ⊆ y + H` has `dim Z ≥ dim H`, so `Z = y + H` is a positive
  dimensional weakly special subvariety (`anLocus_subset_wsLocus`). `Pos(Y, n-1)` holds for every
  positive dimensional `Y ⊆ X`: by `thm:posn1` if `dim Y ≤ n - 1`, and with `H = G'` if
  `dim Y = n` (`pos_of_full`, alternative `(i)_{n-1}` with `R = lieAll`).
* (b) A positive dimensional `s`-anomalous subvariety of `C` is `C` itself and requires
  `C ⊆ y + H` with `dim H ≤ n - s`, impossible because `J_C ⊆ H` (`anLocus_curve_eq_empty`).

No `sorry` in this file.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

namespace Sec5BH

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)

/-! ## 1. Dimension bookkeeping -/

/-- For irreducible `X`, `varDim X = vdim X`. -/
theorem varDim_eq_vdim {N : ℕ} {X : Set (Fin N → Kb)} (hX : IsIrred X) :
    varDim X = (vdim X : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := Infra.varDim_irred_nat hX
  rw [hd, vdim, hd]
  rfl

/-- An irreducible set is nonempty. -/
theorem nonempty_of_irred {N : ℕ} {X : Set (Fin N → Kb)} (hX : IsIrred X) : X.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := hX.2
  rw [h, MvPolynomial.vanishingIdeal_empty] at this
  exact this.ne_top rfl

/-- An irreducible `Z` inside an irreducible `Y` of at most the same dimension equals `Y`. -/
theorem eq_of_subset_of_varDim_le {N : ℕ} {Z Y : Set (Fin N → Kb)} (hZ : IsIrred Z)
    (hY : IsIrred Y) (hZY : Z ⊆ Y) (hdim : varDim Y ≤ varDim Z) : Z = Y := by
  by_contra hne
  have := Infra.varDim_lt_of_ssubset hZ hY (ssubset_of_subset_of_ne hZY hne)
  exact absurd hdim (not_le.mpr this)

/-- `y + H_R` is a translate of `x₀ + H_R` for every `x₀ ∈ y + H_R`. -/
theorem transl_subset_transl_of_mem (R : G.RelSys) {y x₀ : Fin G.n → Kb}
    (hx₀ : x₀ ∈ transl y (R.specialSet Kb)) :
    transl y (R.specialSet Kb) ⊆ transl x₀ (R.specialSet Kb) := by
  obtain ⟨h₀, hh₀, rfl⟩ := hx₀
  rintro _ ⟨h, hh, rfl⟩
  refine ⟨-h₀ + h, SpecialGeneric.specialSet_add_mem Kb R
    (SpecialGeneric.specialSet_neg_mem Kb R hh₀) hh, ?_⟩
  simp only [add_assoc, add_neg_cancel_left]

/-! ## 2. Anomalous loci -/

/-- An `s`-anomalous `Z ⊆ y + H_R` has `dim Z ≤ dim H_R`. -/
theorem varDim_le_of_subset_transl {Z : Set (Fin G.n → Kb)} {y : Fin G.n → Kb} {R : G.RelSys}
    (hZ : Z ⊆ transl y (R.specialSet Kb)) : varDim Z ≤ (R.dim : WithBot ℕ∞) := by
  rw [← OptimalProofs.varDim_transl_specialSet G y R]
  exact varDim_mono hZ

/-- **`thm:bh`(a), first step.** `X^{an,n-1} ⊆ X^ws`: an `(n-1)`-anomalous `Z ⊆ y + H` has
`dim Z ≥ dim H`, so `Z = y + H`. -/
theorem anLocus_subset_wsLocus (X : Set (Fin G.n → Kb)) :
    anLocus G Kb (G.n - 1) X ⊆ wsLocus G Kb X := by
  rintro x ⟨Z, ⟨hZirr, y, R, hZsub, hZ1, hZineq⟩, hZX, hxZ⟩
  obtain ⟨dZ, hdZ⟩ := Infra.varDim_irred_nat hZirr
  have hle := varDim_le_of_subset_transl G hZsub
  rw [hdZ] at hle hZ1 hZineq
  have hle' : dZ ≤ R.dim := by exact_mod_cast hle
  have h1 : 1 ≤ dZ := by exact_mod_cast hZ1
  have hineq : G.n - 1 + R.dim + 1 ≤ dZ + G.n := by exact_mod_cast hZineq
  have hn : 1 ≤ G.n := by
    by_contra hn
    have h0 : G.n = 0 := by omega
    have := Infra.varDim_le_card (C := Kb) Z
    rw [hdZ, Nat.card_eq_fintype_card, Fintype.card_fin, h0] at this
    have : dZ ≤ 0 := by exact_mod_cast this
    omega
  have hRZ : R.dim ≤ dZ := by omega
  have heq : Z = transl y (R.specialSet Kb) :=
    eq_of_subset_of_varDim_le hZirr (OptimalProofs.isIrred_transl_specialSet G y R) hZsub (by
      rw [OptimalProofs.varDim_transl_specialSet, hdZ]; exact_mod_cast hRZ)
  refine ⟨y, R, by omega, heq ▸ hxZ, heq ▸ hZX⟩

/-- **`thm:bh`(b), first step.** For a curve `C` with `n + 1 ≤ dim J_C + s`, no subvariety of `C`
is `s`-anomalous. -/
theorem anLocus_curve_eq_empty (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (s : ℕ) (hJ : G.n + 1 ≤ G.closureDim Kb Cv + s) : anLocus G Kb s Cv = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨Z, ⟨hZirr, y, R, hZsub, hZ1, hZineq⟩, hZC, hxZ⟩
  have hZeq : Z = Cv := eq_of_subset_of_varDim_le hZirr hC hZC (by rw [hd]; exact hZ1)
  subst hZeq
  rw [hd] at hZineq
  have hineq : s + R.dim + 1 ≤ 1 + G.n := by exact_mod_cast hZineq
  obtain ⟨x₀, hx₀⟩ := nonempty_of_irred hC
  have hJR : G.closureDim Kb Z ≤ R.dim :=
    Nat.sInf_le ⟨R, rfl, x₀, hx₀, hZsub.trans (transl_subset_transl_of_mem G R (hZsub hx₀))⟩
  omega

/-- If `dim Y = n` then `Y` satisfies `(i)_{n-1}` with `H = G'`. -/
theorem pos_of_full (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) (hd1 : 1 ≤ varDim Y)
    (hfull : ¬ vdim Y + 1 ≤ G.n) : Pos G Y (G.n - 1) := by
  left
  refine ⟨RelSys.lieAll, fun p hp => ⟨Y, hY, hp, fun z hz => ⟨hz, ?_⟩, hd1, ?_⟩⟩
  · rw [SpecialGeneric.specialSet_lieAll Kb]
    exact ⟨-p + z, trivial, add_neg_cancel_left p z⟩
  · rw [WeakCIT.lieAll_dim, varDim_eq_vdim hY]
    have hle : vdim Y ≤ G.n := by
      have := Infra.varDim_le_card (C := Kb) Y
      rw [varDim_eq_vdim hY, Nat.card_eq_fintype_card, Fintype.card_fin] at this
      exact_mod_cast this
    have hY1 : 1 ≤ vdim Y := by rw [varDim_eq_vdim hY] at hd1; exact_mod_cast hd1
    have : vdim Y = G.n := by omega
    rw [this]
    exact_mod_cast (show G.n - 1 + G.n + 1 ≤ G.n + G.n by omega)

/-! ## 3. `thm:bh` -/

/-- **`thm:bh`(a)** from `thm:bhpos` and `thm:posn1` (draft types, specialised to `G`). -/
theorem bh_a_of_deps (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G)
    (hbhpos : ∀ (X : Set (Fin G.n → Kb)), IsIrred X → ∀ s : ℕ,
      (∀ Y : Set (Fin G.n → Kb), IsIrred Y → Y ⊆ X → 1 ≤ varDim Y → Pos G Y s) →
      ∃ B : ℝ, ∀ y ∈ X \ anLocus G Kb s X, s ≤ sTot G Kb y → hhat G y ≤ B)
    (hposn1 : ∀ (X : Set (Fin G.n → Kb)), IsIrred X → 1 ≤ vdim X → vdim X + 1 ≤ G.n →
      Pos G X (G.n - 1))
    (X : Set (Fin G.n → Kb)) (hX : IsIrred X) :
    ∃ B : ℝ, ∀ x ∈ X \ wsLocus G Kb X, specialDim G Kb {x} ≤ 1 → hhat G x ≤ B := by
  obtain ⟨B, hB⟩ := hbhpos X hX (G.n - 1) fun Y hY _ hd1 => by
    by_cases hfull : vdim Y + 1 ≤ G.n
    · exact hposn1 Y hY (by rw [varDim_eq_vdim hY] at hd1; exact_mod_cast hd1) hfull
    · exact pos_of_full G Y hY hd1 hfull
  refine ⟨B, fun x hx hsd => hB x ⟨hx.1, fun han => hx.2 (anLocus_subset_wsLocus G X han)⟩ ?_⟩
  have := (PointClosureProof.normalized_point_closure_proof G hP hT hG hmax x).2.1
  omega

/-- **`thm:bh`(b)** from `thm:bhpos` and `prop:poscurves` (draft types, specialised to `G`). -/
theorem bh_b_of_deps (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G)
    (hbhpos : ∀ (X : Set (Fin G.n → Kb)), IsIrred X → ∀ s : ℕ,
      (∀ Y : Set (Fin G.n → Kb), IsIrred Y → Y ⊆ X → 1 ≤ varDim Y → Pos G Y s) →
      ∃ B : ℝ, ∀ y ∈ X \ anLocus G Kb s X, s ≤ sTot G Kb y → hhat G y ≤ B)
    (hposcurves : ∀ (Cv : Set (Fin G.n → Kb)), IsIrred Cv → varDim Cv = 1 → ∀ s : ℕ, 1 ≤ s →
      Pos G Cv s)
    (Cv : Set (Fin G.n → Kb)) (hC : IsIrred Cv) (hd : varDim Cv = 1)
    (s : ℕ) (hs : 1 ≤ s) (hJ : G.n + 1 ≤ G.closureDim Kb Cv + s) :
    ∃ B : ℝ, ∀ x ∈ Cv, specialDim G Kb {x} + s ≤ G.n → hhat G x ≤ B := by
  obtain ⟨B, hB⟩ := hbhpos Cv hC s fun Y hY hYC hd1 => hposcurves Y hY
    (le_antisymm (hd ▸ varDim_mono hYC) hd1) s hs
  refine ⟨B, fun x hx hsd => hB x ⟨hx, by rw [anLocus_curve_eq_empty G Cv hC hd s hJ]; simp⟩ ?_⟩
  have := (PointClosureProof.normalized_point_closure_proof G hP hT hG hmax x).2.1
  omega

end Sec5BH

end

end ZilberPinkLowDim
