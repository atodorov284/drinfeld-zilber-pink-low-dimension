module

public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.Infra.IntClosureFinite

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `B = End ψ` as the integral closure of `A` in `E`

Moved verbatim from `Proofs/Sec9Intertwiner.lean` (section `SimDivisor`, before
`charpoly_factor`) so that `Infra/FrobCharPolyCore.lean` can use it without an import cycle;
names (namespace `ZilberPinkLowDim.Sec9Intertwiner`) and statements are unchanged.

Author: `opus-zpl-f9g` (2026-12-26); moved by `opus-zpl-f9l` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Intertwiner

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim.Infra.EndoDegree

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `B = ∂ End ψ ⊆ E_ψ`. -/
def endDiffToE (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) : endDiffSubring ψ hs →+* endField ψ :=
  (endDiffSubring ψ hs).subtype.codRestrict (endField ψ)
    fun b => IntermediateField.subset_adjoin _ _ b.2

/-- `B` as an `E`-subalgebra (structure for `IsIntegralClosure`). -/
def algBE (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) : Algebra (endDiffSubring ψ hs) (endField ψ) :=
  (endDiffToE ψ hs).toAlgebra

/-- `A → B`. -/
def algAB (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) : Algebra (Polynomial Fq) (endDiffSubring ψ hs) :=
  (polyD ψ hs).toAlgebra

/-- `A → E`. -/
def algAE (ψ : DrinfeldData Fq Kb) : Algebra (Polynomial Fq) (endField ψ) :=
  ((algebraMap (RatFunc Fq) (endField ψ)).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra

section EndDiffAlg

attribute [local instance] algBE algAB algAE

theorem endDiff_tower_AKE (ψ : DrinfeldData Fq Kb) :
    IsScalarTower (Polynomial Fq) (RatFunc Fq) (endField ψ) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem endDiff_tower_ABE (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) :
    IsScalarTower (Polynomial Fq) (endDiffSubring ψ hs) (endField ψ) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

attribute [local instance] endDiff_tower_AKE endDiff_tower_ABE

/-- **`B` is the integral closure of `A` in `E`** (`IsMaxOrder`, `endDiff_isIntegral`). -/
theorem endDiff_isIntegralClosure (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ) :
    IsIntegralClosure (endDiffSubring ψ hs) (Polynomial Fq) (endField ψ) := by
  classical
  have hval : ∀ x : endField ψ, ∀ q : Polynomial (Polynomial Fq),
      ((Polynomial.eval₂ (algebraMap (Polynomial Fq) (endField ψ)) x q : endField ψ) : Kb) =
        Polynomial.eval₂ (polyToK (Fq := Fq) (Kb := Kb)) (x : Kb) q := fun x q =>
    Polynomial.hom_eval₂ q (algebraMap (Polynomial Fq) (endField ψ)) (endField ψ).val.toRingHom x
  exact
    { algebraMap_injective := fun a b hab =>
        Subtype.ext (congrArg (fun z : endField ψ => (z : Kb)) hab)
      isIntegral_iff := fun {x} => by
        constructor
        · rintro ⟨q, hqm, hq0⟩
          have hx : (x : Kb) ∈ endDiffs ψ := hmψ _ x.2 ⟨q, hqm, by
            rw [← hval, hq0]; rfl⟩
          exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩
        · rintro ⟨y, rfl⟩
          obtain ⟨b, hb, hb0⟩ := y.2
          obtain ⟨q, hqm, hq0⟩ := endDiff_isIntegral ψ hs hb
          refine ⟨q, hqm, Subtype.ext ?_⟩
          rw [hval]
          change Polynomial.eval₂ polyToK (y : Kb) q = 0
          rw [← hb0]
          exact hq0 }

/-- **`B = End ψ` is a Dedekind domain**: `B` is the integral closure of `A` in the finite
separable extension `E/k`, so `IsIntegralClosure.isDedekindDomain`. -/
theorem endDiff_isDedekind (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    [Algebra.IsSeparable (RatFunc Fq) (endField ψ)]
    [FiniteDimensional (RatFunc Fq) (endField ψ)] :
    IsDedekindDomain (endDiffSubring ψ hs) := by
  haveI := endDiff_isIntegralClosure ψ hs hmψ
  exact IsIntegralClosure.isDedekindDomain (Polynomial Fq) (RatFunc Fq) (endField ψ)
    (endDiffSubring ψ hs)

/-- `Frac B = E`. -/
theorem endDiff_isFractionRing (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    [FiniteDimensional (RatFunc Fq) (endField ψ)] :
    IsFractionRing (endDiffSubring ψ hs) (endField ψ) := by
  haveI := endDiff_isIntegralClosure ψ hs hmψ
  exact IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial Fq) (RatFunc Fq)
    (endField ψ) (endDiffSubring ψ hs)

end EndDiffAlg

section EndDiffDedekind

attribute [local instance] algBE algAB algAE endDiff_tower_AKE endDiff_tower_ABE

/-- **`B = End ψ` is a Dedekind domain**, without separability of `E/k`
(`Infra/IntClosureFinite.isDedekindDomain`, `opus-zpl-icfin`;
for separable `E/k` this is `endDiff_isDedekind`). -/
theorem endDiff_isDedekind' (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    [FiniteDimensional (RatFunc Fq) (endField ψ)] :
    IsDedekindDomain (endDiffSubring ψ hs) := by
  haveI := endDiff_isIntegralClosure ψ hs hmψ
  exact ZilberPinkLowDim.Infra.IntClosureFinite.isDedekindDomain Fq (endField ψ) (endDiffSubring ψ hs)

end EndDiffDedekind

end

end ZilberPinkLowDim.Sec9Intertwiner
