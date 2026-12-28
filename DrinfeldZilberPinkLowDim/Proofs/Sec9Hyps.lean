module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# The Section 9 draft lemmas as propositions

The types of the frozen draft statements `Sec9Draft.truncML`, `Sec9Draft.sigma_ext_exists`,
`Sec9Draft.stabilizer`, `Sec9Draft.intertwiner`, `Sec9Draft.row` (`StatementSec9Draft.lean`), written
out with every binder generalized at given `Fq`, `Kb`. They are the explicit hypotheses of
`Sec9Algind.algind_of_drafts` and `Sec9RowsStable.rows_stable_proof`, discharged in
`Proofs/HeadlineFinal.lean` by `truncML_proof`, `sigma_ext_exists_proof`, `stabilizer_proof`,
`intertwiner_proof`, `row_proof`.

Until 2026-12-28 they were stated as `type_of% @Sec9Draft.foo`, which imported the sorried draft
file. They are now written out (same binders, same order, the draft text copied verbatim), so the
proofs import only the definitions (`Infra/Sec9Defs.lean`). That each proposition is the type of
the corresponding draft is checked in `Checks/Sec9DraftCheck.lean`, which is not imported by any
proof.
-/

universe v w

namespace ZilberPinkLowDim.Sec9Algind

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
open scoped ENNReal

variable (Fq : Type w) [Field Fq] [Fintype Fq]
variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The type of the frozen draft `Sec9Draft.truncML` (`lem:truncML`). -/
def TruncMLHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (G : ProdModule Fq Kb)
    (_hq : Fintype.card Fq = p ^ w) (_hU : UltraSetting U M)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (_hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (_hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (_hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (_hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (_hx : ∀ j, x j ∈ upowOf U (Λ j))
    (_hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤),
    ∃ Y c, TruncML p w U M G K D Zc x Y c

/-- The type of the frozen draft `Sec9Draft.sigma_ext_exists`. -/
def SigmaExtHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (_hq : Fintype.card Fq = p ^ w) (_hU : UltraSetting U M)
    (K : IntermediateField (RatFunc Fq) Kb) (_hKf : FiniteDimensional (RatFunc Fq) K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (_hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (σ : Kb ≃ₐ[K] Kb) (_hσ : IsWeilDeg Fq σ 0),
    ∃ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL

/-- The type of the frozen draft `Sec9Draft.stabilizer` (`lem:stabilizer`). -/
def StabilizerHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (G : ProdModule Fq Kb)
    (_hq : Fintype.card Fq = p ^ w) (_hU : UltraSetting U M)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (_hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (_hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (_hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (_hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (_hx : ∀ j, x j ∈ upowOf U (Λ j))
    (_hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (_hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (_hα : ∀ k, (α k).degree ≤ d₀)
    (_hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (_ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (_ha0 : a ≠ 0)
    (_hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0),
    let I := idealW U (frakL U K D) (d₀ + 1) x a
    let IK : Submodule (Kst (Kb := Kb) U) (MvPolynomial (Fin G.n ⊕ Fin t) (Kst (Kb := Kb) U)) :=
      Submodule.span _ (MvPolynomial.map (frakL U K D).subtype ''
        (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))))
    let SI : Set (Fin G.n → Kst (Kb := Kb) U) := {v | IK.map (translV U v).toLinearMap = IK}
    (SI ≠ Set.univ ∧ (0 ∈ SI ∧ (∀ v ∈ SI, ∀ v' ∈ SI, v + v' ∈ SI) ∧ ∀ v ∈ SI, -v ∈ SI) ∧
      ∃ T : Set (MvPolynomial (Fin G.n) (Kst (Kb := Kb) U)),
        (∀ f ∈ T, ∀ m, f.coeff m ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧
        SI = {v | ∀ f ∈ T, MvPolynomial.eval v f = 0}) ∧
    ∀ Q : Fin G.n → LL p U (Kb := Kb), (∀ j, (Q j).IsPoly) →
      (∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) → Q ≠ 0 →
      (∀ v ∈ SI, ∑ j, addEval p U (Q j) (v j) = 0) →
      ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
      ∀ σL : frakL U K D ≃+* frakL U K D, IsSigmaExt U K D σ σL →
      MvPolynomial.map (σL : frakL U K D →+* frakL U K D) ''
          (I : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) = I →
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => Q j * (embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (G.cd.cls j)) σ 0) - 1)) x

/-- The type of the frozen draft `Sec9Draft.intertwiner` (`lem:intertwiner`), with the auxiliary
perfect field `F` in the universe of `Kb` (the case `F = 𝒦` is the one used). -/
def IntertwinerHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)
    (_hZ : H_Zywina Fq Kb) (_hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (_hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (_hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (_hKK : K ≤ K'')
    (_hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type v) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (R : LF p F) (_hR : R ≠ 0)
    (_hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R),
    (G.cd.ψ (G.cd.cls i)).r = (G.cd.ψ (G.cd.cls j)).r ∧
      R * embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) =
        embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X) * R

/-- The type of the frozen draft `Sec9Draft.row` (`lem:row`). -/
def RowHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)
    (G : ProdModule Fq Kb)
    (_hq : Fintype.card Fq = p ^ w) (_hU : UltraSetting U M)
    (_hG : IsNormalized G) (_hmax : HasMaxOrders G)
    (x : Fin G.n → Kst (Kb := Kb) U) (_hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Q : Fin G.n → LL p U (Kb := Kb)) (_hQp : ∀ j, (Q j).IsPoly)
    (_hQ0 : ∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U)
    (_hQ : Q ≠ 0)
    (_hQT : ∀ m : ℕ, IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun j => Q j * embedL p w (Kst (Kb := Kb) U)
        (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) ^ m) x),
    ∃ (h : Fin G.n) (P : Fin G.n → ℕ → Kb) (b : Polynomial Fq),
      (∀ j, IsMorphG (G.cd.ψ (G.cd.cls j)) (G.cd.ψ (G.cd.cls h)) (P j)) ∧ b ≠ 0 ∧
      P h = phiAG (G.cd.ψ (G.cd.cls h)) b ∧
      IsZeroInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun j => embedL p w (Kst (Kb := Kb) U) (addSkew p w (P j))) x ∧
      ∀ j, G.cd.cls j ≠ G.cd.cls h → P j = 0

end ZilberPinkLowDim.Sec9Algind
