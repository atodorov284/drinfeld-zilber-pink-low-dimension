module

public import DrinfeldZilberPinkLowDim.Spec
public import Mathlib
public import DrinfeldZilberPinkLowDim.Unified.MixedRank.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Unified Denis–Ax–Schanuel: frozen definitions

Goal document: `goals/denis-ax-schanuel/README.md` (§3). Manuscript:
`artifacts/Denis-Carlitz-Ax-Schanuel/Schanuel.tex` ("Frobenius lifting and Schanuel inequalities
for Drinfeld modules"), Theorem `main` (Theorem A) and the Denis corollary (`front`, `introden`).
Do not change anything in this file without a review entry in the goal document (§8).

Conventions.
* `Fq` is a finite field, `q = |Fq|`, `k = RatFunc Fq`, `θ = RatFunc.X`.
* A Drinfeld module is given by `Q₀ = q^s` and `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` with
  `κ_j ∈ C` algebraic over `k` and `κ_r ≠ 0` (`DrinfeldData`).
* An *additive series* is a coefficient sequence `a : ℕ → C`, read as `∑_m a_m Z^{Q^m}`.
  All observations of Theorem A are additive series evaluated at the inputs
  `ξ_i = c_i + x_i`, where `x_i = X_i mod 𝔭` in `S = C⟦X⟧/𝔭` is substituted *formally*
  (`addX`) and the constant `c_i ∈ C` contributes `∑ a_m c_i^{Q^m}` (`addConst`, a `tsum`,
  arithmetic convention only; in the relative convention all `c_i = 0`).
* The constant parts are supplied by a function `ev : ℕ → (ℕ → C) → Fin n → C`
  (`ev Q a i` = constant contribution of the additive series `a` with base `Q` at input `i`).
  `arithEv` is the arithmetic choice and `relEv = 0` the relative one.
-/

namespace DenisAxSchanuel

open Classical

variable (Fq : Type*) [Field Fq] [Fintype Fq]

namespace DrinfeldData

variable {Fq} {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- D3a. The additive series of the input itself: `Z = Z^{Q^0}`. -/
def inputCoeff : ℕ → C := fun m => if m = 0 then 1 else 0

/-- D3b. Entry `j+1` (`0 ≤ j < r`) of the evaluated Taylor column `𝒟_t^{[a]} G_{φ,u}(θ)`:
the additive series `∑_n c_n^{Q₀^{j+1}} Z^{Q₀^{n+j+1}} / (θ^{Q₀^{n+j+1}} - θ)^{a+1}`,
indexed by the exponent `m = n + j + 1`. -/
noncomputable def colCoeff (φ : DrinfeldData Fq C) (a j : ℕ) : ℕ → C := fun m =>
  if j + 1 ≤ m then
    φ.expCoeff (m - (j + 1)) ^ (φ.Q0 ^ (j + 1)) /
      (theta Fq C ^ (φ.Q0 ^ m) - theta Fq C) ^ (a + 1)
  else 0

/-- D3c. The additive series `u ↦ e_φ(u / θ^{b+1})`, the coefficient of `t^b` in
`f_{φ,u}(t) = ∑_b e_φ(u/θ^{b+1}) t^b`. -/
noncomputable def funCoeff (φ : DrinfeldData Fq C) (b : ℕ) : ℕ → C := fun m =>
  φ.expCoeff m * (theta Fq C)⁻¹ ^ ((b + 1) * φ.Q0 ^ m)

end DrinfeldData

variable {Fq}

/-- D4b. Constant part (arithmetic convention): `∑' m, a_m c^{Q^m}`. -/
noncomputable def addConst {C : Type*} [Field C] [TopologicalSpace C] (Q : ℕ) (a : ℕ → C)
    (c : C) : C :=
  ∑' m, a m * c ^ (Q ^ m)

/-- The arithmetic choice of constant parts, for centres `c : Fin n → C`. -/
noncomputable def arithEv {C : Type*} [Field C] [TopologicalSpace C] {n : ℕ} (c : Fin n → C) :
    ℕ → (ℕ → C) → Fin n → C :=
  fun Q a i => addConst Q a (c i)

/-- The relative choice of constant parts: all centres are zero. -/
def relEv {C : Type*} [Field C] {n : ℕ} : ℕ → (ℕ → C) → Fin n → C := fun _ _ _ => 0

namespace Family

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C] (F : Family Fq C)

/-- Observation indices at input `i`: `inl ()` is `ξ_i`, `inr (inl ())` is `e_φ(ξ_i)`, and
`inr (inr (a, j))` is entry `j+1` of `𝒟_t^{[a]} G_{φ_i,ξ_i}(θ)` (`a < l i`, `j < r_i`). -/
abbrev ObsIdx := Σ i : Fin F.n, Unit ⊕ (Unit ⊕ (Fin (F.l i) × Fin (F.φ i).r))

/-- Functional indices: `(i, a, j)` is entry `j+1` of `𝒟_t^{[a]} G_{φ_i,ξ_i}(t)`. -/
abbrev FunIdx := Σ i : Fin F.n, Fin (F.l i) × Fin (F.φ i).r

/-- `S = C⟦X_1,…,X_n⟧ ⧸ 𝔭`. -/
abbrev S (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) := MvPowerSeries (Fin F.n) C ⧸ 𝔭

/-- `L = Frac(S)`. -/
abbrev L (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) := FractionRing (F.S 𝔭)

/-- D6. Value of an additive series (base `Q`) at `ξ_i = c_i + x_i`, in `L`. -/
noncomputable def addVal (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) (Q : ℕ) (a : ℕ → C) (i : Fin F.n) : F.L 𝔭 :=
  algebraMap (F.S 𝔭) (F.L 𝔭)
    (algebraMap C (F.S 𝔭) (ev Q a i) + Ideal.Quotient.mk 𝔭 (addX Q a i))

/-- D7. The observations `𝒴_{φ_i,l_i}(ξ_i)` of Theorem A. -/
noncomputable def obs (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : F.ObsIdx → F.L 𝔭
  | ⟨i, Sum.inl _⟩ => F.addVal ev 𝔭 (F.φ i).Q0 DrinfeldData.inputCoeff i
  | ⟨i, Sum.inr (Sum.inl _)⟩ => F.addVal ev 𝔭 (F.φ i).Q0 (F.φ i).expCoeff i
  | ⟨i, Sum.inr (Sum.inr (a, j))⟩ =>
      F.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).colCoeff a.1 j.1) i

/-- D8. The functional columns `𝒢_{φ_i,l_i}(ξ_i)`: entry `(i,a,j)` is
`𝒟_t^{[a]} σ^{j+1} f_{φ_i,ξ_i}(t) ∈ L⟦t⟧`, whose coefficient of `t^b` is
`binom(b+a, a) · e_φ(ξ_i/θ^{b+a+1})^{Q₀^{j+1}}`. -/
noncomputable def funCol (ev : ℕ → (ℕ → C) → Fin F.n → C)
    (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : F.FunIdx → PowerSeries (F.L 𝔭)
  | ⟨i, (a, j)⟩ => PowerSeries.mk fun b =>
      ((b + a).choose a : F.L 𝔭) *
        F.addVal ev 𝔭 (F.φ i).Q0 ((F.φ i).funCoeff (b + a)) i ^ ((F.φ i).Q0 ^ (j.1 + 1))

end Family

/-- D10. The Carlitz hyperderivative exponential `e_C^{[a]}(u) = ∑_m (∂^{[a]} D_m^{-1}) u^{q^m}`
at a point `u` of a `C_∞`-like field (coefficients from Phase B: `expRankCoeff 1 a`). -/
noncomputable def carlitzHyperExp {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (a : ℕ) (u : K) : K :=
  ∑' m, algebraMap (RatFunc Fq) K (CarlitzAxSchanuelB.expRankCoeff (Fq := Fq) 1 a m) * u ^ m

end DenisAxSchanuel
