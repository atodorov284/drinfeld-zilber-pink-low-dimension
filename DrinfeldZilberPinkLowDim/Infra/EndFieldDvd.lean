module

public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.BaseChange

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `[E_ψ : k]` divides the rank

For a Drinfeld module `ψ` over `k̄` (`ψ.s = 1`), `e = [E_ψ : k]` divides `r = rank ψ`
(`r = d e`, `d` the rank of `ψ` as a Drinfeld module over the integral closure of `A` in `E_ψ`).
Used in `lem:intertwiner` (`Proofs/Sec9Intertwiner.lean`, `comparison`, to apply the rank clause of
`H_ZywinaNorm` with `d = r / e`).

Proof: embed `k̄` into the concrete `C_∞` (`Cinf Fq`, `IsAlgClosed.lift`); the endomorphism field
is unchanged up to `k`-isomorphism (`endFieldEquivBC`, `lem:separable` of the companion paper), and
over `C_∞` the `k`-span of the period lattice is an `E_ψ`-space of `k`-dimension `r`
(`DenisAxSchanuel.endField_period_dim`: `dim_E (kΛ) * [E : k] = r`).

Author: `opus-zpl-s9p` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Infra.EndFieldDvd

open DenisAxSchanuel WeakZilberPink

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `r = d [E_ψ : k]` for some `d`. -/
theorem exists_rank_eq_mul (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) :
    ∃ d : ℕ, d * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r := by
  have : IsAlgClosed (Cinf Fq) := CinfField.algClosed (Fq := Fq)
  let σ : Kb →ₐ[RatFunc Fq] Cinf Fq := IsAlgClosed.lift
  letI : Algebra Kb (Cinf Fq) := σ.toRingHom.toAlgebra
  haveI : IsScalarTower (RatFunc Fq) Kb (Cinf Fq) :=
    IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)
  have h := endField_period_dim (ψ.mapAlgHom (fKb (Cinf Fq))) hs
  rw [← (endFieldEquivBC (C := Cinf Fq) ψ).toLinearEquiv.finrank_eq] at h
  exact ⟨_, h⟩

/-- **`[E_ψ : k] ∣ r`.** -/
theorem finrank_endField_dvd (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) :
    Module.finrank (RatFunc Fq) (endField ψ) ∣ ψ.r := by
  obtain ⟨d, hd⟩ := exists_rank_eq_mul ψ hs
  exact ⟨d, by rw [← hd, mul_comm]⟩

end ZilberPinkLowDim.Infra.EndFieldDvd
