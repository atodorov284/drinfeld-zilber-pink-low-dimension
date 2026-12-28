module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.Unified.Defs
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

/-!
# Definitions for the Phase C statement (`thm:main`(a))

The definitions used by the frozen statements `mainA_drinfeld_arith` and `mainA_drinfeld_rel` of
`StatementC.lean` (the hypotheses `H_Pink`, `H_Tate`, normalization data, isogeny classes and the
counting terms), split off so that proofs can import them without importing the sorried statement
file. The formalization choices are documented in `StatementC.lean`.
-/

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

/-! ### Generic algebra over a field `C ⊇ k` -/

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The generic definitions agree with those of `Drinfeld/Basic.lean` over a normed field. -/
theorem isMorphG_iff {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    (φ ψ : DrinfeldData Fq K) (b : ℕ → K) : IsMorphG φ ψ b ↔ IsMorphism φ ψ b := Iff.rfl

end Generic

/-! ### The two deep external inputs: Pink's open image theorem and the Tate conjecture -/

section Galois

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω]

end Galois

section Galois2

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

end Galois2

/-! ### Formal arguments, observations and columns at a general argument -/

section Args

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `L = Frac S`. (Definitionally `Family.L`.) -/
abbrev LL (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  FractionRing (SS C n 𝔭)

/-- Formal substitution of a series `f` without constant term into the additive series
`∑ a_m Z^{Q^m}`, coefficient by coefficient (a finite sum since `Q^m > deg μ` kills the term). -/
def addSubst {σ : Type*} (Q : ℕ) (a : ℕ → C) (f : MvPowerSeries σ C) : MvPowerSeries σ C :=
  fun μ => ∑ m ∈ Finset.range (μ.degree + 1), a m * MvPowerSeries.coeff μ (f ^ (Q ^ m))

/-- An argument `ξ = c + x`: a centre `c ∈ C` and a formal part `x = f mod 𝔭` with `f(0) = 0`. -/
structure FormalArg (C : Type*) [Field C] (n : ℕ) where
  c : C
  f : MvPowerSeries (Fin n) C
  f_zero : MvPowerSeries.constantCoeff f = 0

namespace FormalArg

variable {n : ℕ}

/-- `e · ξ` for `e ∈ C`. -/
def smul (e : C) (x : FormalArg C n) : FormalArg C n :=
  ⟨e * x.c, algebraMap C (MvPowerSeries (Fin n) C) e * x.f, by simp [x.f_zero]⟩

/-- `ξ^m` for a power `m` of the characteristic (so that `(c + x)^m = c^m + x^m`). -/
def pow (x : FormalArg C n) (m : ℕ) (hm : m ≠ 0) : FormalArg C n :=
  ⟨x.c ^ m, x.f ^ m, by simp [x.f_zero, hm]⟩

/-- `∑ e_i ξ_i`. -/
def lin {k : ℕ} (e : Fin k → C) (x : Fin k → FormalArg C n) : FormalArg C n :=
  ⟨∑ i, e i * (x i).c, ∑ i, algebraMap C (MvPowerSeries (Fin n) C) (e i) * (x i).f,
    by simp [map_sum, (x _).f_zero]⟩

/-- The element `c + f mod 𝔭` of `S`. -/
def toS (x : FormalArg C n) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) : SS C n 𝔭 :=
  algebraMap C (SS C n 𝔭) x.c + Ideal.Quotient.mk 𝔭 x.f

end FormalArg

variable (ev1 : ℕ → (ℕ → C) → C → C)

/-- Value in `L` of the additive series `∑ a_m Z^{Q^m}` at `ξ = c + x`: the constant part
`ev1 Q a c` (`= ∑' a_m c^{Q^m}` in setting (N), `0` in setting (F)) plus the formal part. -/
def valAt {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (Q : ℕ) (a : ℕ → C)
    (x : FormalArg C n) : LL C n 𝔭 :=
  algebraMap (SS C n 𝔭) (LL C n 𝔭)
    (algebraMap C (SS C n 𝔭) (ev1 Q a x.c) + Ideal.Quotient.mk 𝔭 (addSubst Q a x.f))

/-- Observation indices of one module at length `len` (same shape as `Family.ObsIdx`, one `i`). -/
abbrev ObsIdxAt (φ : DrinfeldData Fq C) (len : ℕ) := Unit ⊕ (Unit ⊕ (Fin len × Fin φ.r))

/-- `𝒴_{φ,len}(ξ)` at a general formal argument (`ξ`, `e_φ(ξ)`, `γ_{φ,j,a}(ξ)`). -/
def obsAt {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (φ : DrinfeldData Fq C) (len : ℕ)
    (x : FormalArg C n) : ObsIdxAt φ len → LL C n 𝔭
  | Sum.inl _ => valAt ev1 𝔭 φ.Q0 DrinfeldData.inputCoeff x
  | Sum.inr (Sum.inl _) => valAt ev1 𝔭 φ.Q0 φ.expCoeff x
  | Sum.inr (Sum.inr (a, j)) => valAt ev1 𝔭 φ.Q0 (φ.colCoeff a.1 j.1) x

/-- The functional columns `𝒢_{φ,len}(ξ)` at a general formal argument, as power series in `t`. -/
def funColAt {n : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin n) C)) (φ : DrinfeldData Fq C) (len : ℕ)
    (x : FormalArg C n) : Fin len × Fin φ.r → PowerSeries (LL C n 𝔭)
  | (a, j) => PowerSeries.mk fun b =>
      ((b + a).choose a : LL C n 𝔭) * valAt ev1 𝔭 φ.Q0 (φ.funCoeff (b + a)) x ^ (φ.Q0 ^ (j.1 + 1))

/-- Algebraic equivalence of two families inside a common field: each element of one is
algebraic over the field generated by the other (so the fields generated have equal
transcendence degree over `F`). -/
def AlgEquivalent (F : Type*) {E ι κ : Type*} [Field F] [Field E] [Algebra F E]
    (A : ι → E) (B : κ → E) : Prop :=
  (∀ i, IsAlgebraic (IntermediateField.adjoin F (Set.range B)) (A i)) ∧
  (∀ k, IsAlgebraic (IntermediateField.adjoin F (Set.range A)) (B k))

end Args

/-! ### The classes, the vectors `u_i`, the spaces `W_{λj}` and the counts `d_{λj}` -/

section Counting

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The argument `ξ_i = c_i + x_i` of the `i`-th input of a family, `x_i = X_i mod 𝔭`
(`c = 0` in setting (F)). -/
def Family.arg (F : Family Fq C) (c : Fin F.n → C) (i : Fin F.n) : FormalArg C F.n :=
  ⟨c i, MvPowerSeries.X i, by simp⟩

/-- The same as an element of `S`. -/
def Family.xi (F : Family Fq C) (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))
    (i : Fin F.n) : F.S 𝔭 := (F.arg c i).toS 𝔭

namespace ClassData

variable {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
variable (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))

/-- `b_i = m_i l_i`. -/
def b (_cd : ClassData F N) (i : Fin F.n) : ℕ := (N i).m * F.l i

/-- `u_i = β_i ξ_i^{m_i} ∈ S`. -/
def u (i : Fin F.n) : F.S 𝔭 :=
  algebraMap C (F.S 𝔭) (cd.iso i 0) * (F.xi c 𝔭 i) ^ (N i).m

/-- `W_{λj}`: the `E_λ`-span in `S` of the `u_i` with `i` in class `λ` and `b_i ≥ j`. -/
def W (lam : Fin cd.ℓ) (j : ℕ) : Submodule (endField (cd.ψ lam)) (F.S 𝔭) :=
  Submodule.span (endField (cd.ψ lam))
    {y | ∃ i, cd.cls i = lam ∧ j ≤ cd.b i ∧ y = cd.u c 𝔭 i}

end ClassData

/-- `d = dim_E (W / (W ∩ P))`, `Module.finrank` of the quotient of `W` by `W ∩ P`. -/
def dCount {E M : Type*} [Field E] [AddCommGroup M] [Module E M] (W P : Submodule E M) : ℕ :=
  Module.finrank E (↥W ⧸ P.comap W.subtype)

/-- `∑_λ n_λ ∑_{j ≥ 1} d_{λj}` for given period spaces `P_λ ⊆ S` (`n_λ = (ψ_λ).r`). -/
def sumD {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C))
    (P : ∀ lam : Fin cd.ℓ, Submodule (endField (cd.ψ lam)) (F.S 𝔭)) : ℕ :=
  ∑ lam, (cd.ψ lam).r *
    ∑ j ∈ Finset.Icc 1 (Finset.univ.sup cd.b), dCount (cd.W c 𝔭 lam j) (P lam)

/-- `Δ` in setting (F): `g = 0` and `P_λ = 0`. -/
def ClassData.DeltaF {F : Family Fq C} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
    (c : Fin F.n → C) (𝔭 : Ideal (MvPowerSeries (Fin F.n) C)) : ℕ :=
  sumD cd c 𝔭 (fun _ => ⊥)

end Counting

section Arith

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]

/-- `𝒴_{ψ,len}(x)` at a constant `x ∈ K` (setting (N)). -/
def obsConst (ψ : DrinfeldData Fq K) (len : ℕ) (x : K) : ObsIdxAt ψ len → K
  | Sum.inl _ => addConst ψ.Q0 DrinfeldData.inputCoeff x
  | Sum.inr (Sum.inl _) => addConst ψ.Q0 ψ.expCoeff x
  | Sum.inr (Sum.inr (a, j)) => addConst ψ.Q0 (ψ.colCoeff a.1 j.1) x

variable {F : Family Fq K} {N : ∀ i, NormData (F.φ i)} (cd : ClassData F N)
variable (c : Fin F.n → K) (𝔭 : Ideal (MvPowerSeries (Fin F.n) K))

/-- `P_λ = k Λ_{ψ_λ}`, as the `E_λ`-span in `S` of the period lattice. -/
def ClassData.periodSpace (lam : Fin cd.ℓ) : Submodule (endField (cd.ψ lam)) (F.S 𝔭) :=
  Submodule.span (endField (cd.ψ lam)) (algebraMap K (F.S 𝔭) '' (cd.ψ lam).kerExp)

/-- The constants `c ∈ K` with `c ∈ C_{λj} = W_{λj} ∩ P_λ` (viewed in `S`). -/
def ClassData.periodConsts (lam : Fin cd.ℓ) (j : ℕ) : Set K :=
  {x | x ∈ Submodule.span (endField (cd.ψ lam)) (cd.ψ lam).kerExp ∧
    algebraMap K (F.S 𝔭) x ∈ cd.W c 𝔭 lam j}

/-- The field generated over `k` by the observations `𝒴_{ψ_λ,j}(c)`, `c ∈ C_{λj}`, `j ≥ 1`. -/
def ClassData.periodField : IntermediateField (RatFunc Fq) K :=
  IntermediateField.adjoin (RatFunc Fq)
    {y | ∃ (lam : Fin cd.ℓ) (j : ℕ) (x : K), 1 ≤ j ∧ x ∈ cd.periodConsts c 𝔭 lam j ∧
      ∃ idx, y = obsConst (cd.ψ lam) j x idx}

/-- `g = trdeg_{k̄} (that field)` (equal to the degree over `k`). Finite by `g_finite`. -/
def ClassData.gPeriod : ℕ := (Algebra.trdeg (RatFunc Fq) (cd.periodField c 𝔭)).toNat

/-- `Δ = g + ∑_λ n_λ ∑_j d_{λj}` in setting (N). -/
def ClassData.DeltaN : ℕ := cd.gPeriod c 𝔭 + sumD cd c 𝔭 (cd.periodSpace 𝔭)

end Arith

end

end DenisAxSchanuel
