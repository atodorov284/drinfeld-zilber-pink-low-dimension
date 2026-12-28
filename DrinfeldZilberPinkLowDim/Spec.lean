module

public import Mathlib
public import TauCeti.Algebra.Polynomial.CommonXPower
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.Data.Nat.MulSucc
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.RingTheory.Algebraic.LinearIndependent
public import TauCeti.RingTheory.Valuation.AbsoluteValue
public import TauCeti.RingTheory.Valuation.Approximation
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.Polynomial

@[expose] public section

-- From `DrinfeldZilberPinkLowDim.Unified.Defs`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

namespace DenisAxSchanuel

open Classical

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- `θ` inside a `k`-algebra `C`. -/
noncomputable def theta (C : Type*) [Field C] [Algebra (RatFunc Fq) C] : C :=
  algebraMap (RatFunc Fq) C RatFunc.X

/-- A Drinfeld module `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` over `𝔽_{Q₀}[T]`, `Q₀ = q^s`, with `κ_j
∈ C` algebraic over `k`, `κ_r ≠ 0` and `κ_j = 0` for `j ∉ [1, r]`. -/
structure DrinfeldData (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  s : ℕ
  s_pos : 0 < s
  r : ℕ
  r_pos : 0 < r
  κ : ℕ → C
  κ_alg : ∀ j, IsAlgebraic (RatFunc Fq) (κ j)
  κ_top : κ r ≠ 0
  κ_supp : ∀ j, (j = 0 ∨ r < j) → κ j = 0

namespace DrinfeldData

variable {Fq} {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `Q₀ = q^s`. -/
def Q0 (φ : DrinfeldData Fq C) : ℕ := Fintype.card Fq ^ φ.s

/-- The coefficients of `e_φ(Z) = ∑ c_n Z^{Q₀^n}`: `c_0 = 1` and `(θ^{Q₀^n} - θ) c_n =
∑_{j=1}^{min(n,r)} κ_j c_{n-j}^{Q₀^j}`. -/
noncomputable def expCoeff (φ : DrinfeldData Fq C) : ℕ → C
  | 0 => 1
  | n + 1 => (theta Fq C ^ (φ.Q0 ^ (n + 1)) - theta Fq C)⁻¹ *
      ∑ j ∈ Finset.range (min (n + 1) φ.r),
        φ.κ (j + 1) * expCoeff φ (n - j) ^ (φ.Q0 ^ (j + 1))
  decreasing_by omega

end DrinfeldData

variable {Fq}

/-- D4a. -/
noncomputable def addX {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (a : ℕ → C) (i : Fin n) :
    MvPowerSeries (Fin n) C := fun m =>
  if h : ∃ k, m = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0

variable (Fq) in
/-- A finite family of Drinfeld modules `φ i` with a length `l i ≥ 1` for each member. -/
structure Family (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  n : ℕ
  φ : Fin n → DrinfeldData Fq C
  l : Fin n → ℕ
  l_pos : ∀ i, 0 < l i

/-- `C_∞`-like fields: complete, algebraically closed, ultrametric, with a `k`-algebra structure
such that `‖θ‖ = q` and nonzero constants have norm one. -/
class CinfField (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] : Prop where
  ultrametric : IsUltrametricDist K
  complete : CompleteSpace K
  algClosed : IsAlgClosed K
  norm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ)
  norm_const : ∀ c : Fq, c ≠ 0 → ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)‖ = 1

end DenisAxSchanuel

end

-- From `DrinfeldZilberPinkLowDim.Unified.DefsC`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

section Generic

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Composition of additive series `(a ∘ b)_n = ∑_{i ≤ n} a_i b_{n-i}^{Q^i}` over any field. -/
def addCompG (Q : ℕ) (a b : ℕ → C) : ℕ → C := fun n =>
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i) ^ (Q ^ i)

/-- The identity series `Z`. -/
def addIdG : ℕ → C := fun n => if n = 0 then 1 else 0

/-- The `m`-fold composite `D ∘ ⋯ ∘ D` (`m = 0` gives `Z`). -/
def addCompPowG (Q : ℕ) (D : ℕ → C) : ℕ → ℕ → C
  | 0 => addIdG
  | m + 1 => addCompG Q D (addCompPowG Q D m)

/-- Coefficients of `φ_T = θ Z + ∑ κ_j Z^{Q₀^j}`. -/
def DrinfeldData.phiCoeffsG (φ : DrinfeldData Fq C) : ℕ → C :=
  fun j => if j = 0 then theta Fq C else φ.κ j

/-- `b` intertwines the coefficient sequences `c` and `c'`: finite support and `b ∘ c = c' ∘ b`. -/
def IsInterSeq (Q : ℕ) (c c' b : ℕ → C) : Prop :=
  (∃ N, ∀ i, N < i → b i = 0) ∧ addCompG Q b c = addCompG Q c' b

/-- Morphism `φ → ψ` of Drinfeld modules over `𝔽_q[T]` (`P ∘ φ_T = ψ_T ∘ P`), over any field. -/
def IsMorphG (φ ψ : DrinfeldData Fq C) (b : ℕ → C) : Prop :=
  φ.s = 1 ∧ ψ.s = 1 ∧ IsInterSeq (Fintype.card Fq) φ.phiCoeffsG ψ.phiCoeffsG b

/-- Set of differentials `dP = b 0` of endomorphisms (the ring `R_φ`). -/
def endDiffs (φ : DrinfeldData Fq C) : Set C := {d | ∃ b, IsMorphG φ φ b ∧ b 0 = d}

/-- The endomorphism field `E_φ = k R_φ ⊆ C`. -/
def endField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (endDiffs φ)

/-- Normalization of one module, as in the weak Zilber-Pink paper. -/
structure NormData (φ : DrinfeldData Fq C) where
  m : ℕ
  m_eq : m = Field.finInsepDegree (RatFunc Fq) (endField φ)
  φ' : DrinfeldData Fq C
  P : ℕ → C
  P_morph : IsMorphG φ φ' P
  P_zero : P 0 = 1
  D : ℕ → C
  D_morph : IsMorphG φ' φ' D
  D_pow : addCompPowG (Fintype.card Fq) D m = φ'.phiCoeffsG
  φnat : DrinfeldData Fq C
  φnat_s : φnat.s = 1
  φnat_coeff : ∀ j, φnat.phiCoeffsG j = D j ^ m

end Generic

section Galois

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- Value at `x ∈ Ω` of the additive polynomial `∑ a_i Z^{Q^i}` (finite support) with coefficients
in `K₀ ⊆ Ω`. -/
def evalAdd {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] (Q : ℕ) (a : ℕ → K₀) (x : Ω) : Ω :=
  ∑ᶠ i, algebraMap K₀ Ω (a i) * x ^ (Q ^ i)

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω]

/-- Componentwise action of an additive polynomial `a` with coefficients in `K₀` on sequences in
`Ω`. -/
def mapPoly (a : ℕ → K₀) (x : ℕ → Ω) : ℕ → Ω := fun b => evalAdd (Fintype.card Fq) a (x b)

/-- The `T`-adic Tate module `T_T ψ ⊆ ∏_b Ω` of `ψ` (with `s = 1`) as the set of compatible towers
`x = (x_b)` with `ψ_T(x_0) = 0` and `ψ_T(x_{b+1}) = x_b`. -/
def TateTower (ψ : DrinfeldData Fq K₀) : Set (ℕ → Ω) :=
  {x | evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x 0) = (0 : Ω) ∧
    ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffsG (x (b + 1)) = x b}

/-- `g` is an automorphism of the `𝔽_q[T]`-module `T_T ψ` commuting with every endomorphism of `ψ`
defined over `K₀`, i.e. an element of the centralizer of `End_{K₀}(ψ)` in `Aut(T_T ψ)`. -/
structure IsTowerAut (ψ : DrinfeldData Fq K₀) (g : (ℕ → Ω) → (ℕ → Ω)) : Prop where
  bij : Set.BijOn g (TateTower Ω ψ) (TateTower Ω ψ)
  add : ∀ x ∈ TateTower Ω ψ, ∀ y ∈ TateTower Ω ψ, g (x + y) = g x + g y
  comm : ∀ e : ℕ → K₀, IsMorphG ψ ψ e → ∀ x ∈ TateTower Ω ψ,
    g (mapPoly (Fq := Fq) Ω e x) = mapPoly (Fq := Fq) Ω e (g x)

end Galois

/-- **`H_Pink`: Pink's open image theorem** (R. Pink, *The Mumford-Tate conjecture for
Drinfeld-modules*, Publ. RIMS Kyoto Univ. 33 (1997), no. 3, 393-425, **Theorem 0.2**; used in the
unified Schanuel preprint). -/
def H_Pink (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ ψ : DrinfeldData Fq K₀, ψ.s = 1 →
      (∀ e : ℕ → AlgebraicClosure K₀,
        IsInterSeq (Fintype.card Fq)
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
        ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) →
      ∃ b : ℕ, ∀ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        IsTowerAut (AlgebraicClosure K₀) ψ g →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ c < b, g x c = x c) →
        ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, g x = fun c => σ (x c)

section Galois2

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-- The `𝔽_q⟦T⟧`-module structure of `T_T ψ`: `(α · y)_b = ∑_{j ≤ b} α_j ψ_T^j(y_b)` (well defined
since `ψ_T^{b+1} y_b = 0`). -/
def actPS (ψ : DrinfeldData Fq K₀) (α : PowerSeries Fq) (y : ℕ → Ω) : ℕ → Ω := fun b =>
  ∑ j ∈ Finset.range (b + 1),
    algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j α)) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)^[j] (y b)

/-- Multiplication of a tower by a constant `c ∈ 𝔽_q`. -/
def towerConst (c : Fq) (x : ℕ → Ω) : ℕ → Ω := fun b =>
  algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * x b

end Galois2

/-- **`H_Tate`: the Tate conjecture for Drinfeld modules** (surjectivity half). -/
def H_Tate (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ φ ψ : DrinfeldData Fq K₀, φ.s = 1 → ψ.s = 1 →
      ∀ f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
          f (x + y) = f x + f y) →
        (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (towerConst _ c x) = towerConst _ c (f x)) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffsG x) =
            mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG (f x)) →
        (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b)) →
        ∃ (k : ℕ) (e : Fin k → ℕ → K₀) (α : Fin k → PowerSeries Fq),
          (∀ i, IsMorphG φ ψ (e i)) ∧
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
            f x = ∑ i, actPS (AlgebraicClosure K₀) ψ (α i)
              (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e i) x)

section Args

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `S = C⟦X_1..X_n⟧ / 𝔭`. -/
abbrev SS (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  MvPowerSeries (Fin n) C ⧸ 𝔭

variable (ev1 : ℕ → (ℕ → C) → C → C)

end Args

section Counting

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Choice of isogeny classes: `ℓ` classes `λ ∈ Fin ℓ`, `cls i` the class of the
normalized module `φ_i^♮`, a representative `ψ_λ` of each class (pairwise non-isogenous), and for
each `i` an isogeny `iso i : φ_i^♮ → ψ_{cls i}`. -/
structure ClassData (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) where
  ℓ : ℕ
  cls : Fin F.n → Fin ℓ
  cls_surj : Function.Surjective cls
  ψ : Fin ℓ → DrinfeldData Fq C
  ψ_s : ∀ lam, (ψ lam).s = 1
  iso : ∀ i, ℕ → C
  iso_morph : ∀ i, IsMorphG (N i).φnat (ψ (cls i)) (iso i)
  iso_ne : ∀ i, iso i ≠ 0
  sep : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0

end Counting

end

end DenisAxSchanuel

end

-- From `DrinfeldZilberPinkLowDim.Unified.DefsE`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

universe w

namespace DenisAxSchanuel

open Classical
open scoped RatFunc

noncomputable section

section Intersections

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The affinoid algebra `K⟨U/ρ⟩` of the closed polydisc of radii `ρ`. -/
abbrev polydiscRing (K : Type*) [NormedField K] [IsUltrametricDist K] {n : ℕ} (ρ : Fin n → ℝ) :=
  ↥(MvPowerSeries.IsRestricted.subring (R := K) ρ)

end Intersections

end

end DenisAxSchanuel

end

-- From `DrinfeldZilberPinkLowDim.WeakZilberPink.Defs`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

namespace WeakZilberPink

open DenisAxSchanuel
open scoped RatFunc

noncomputable section

section Varieties

variable {σ : Type*} {C : Type*} [Field C]

/-- `X ⊆ C^σ` is Zariski closed. -/
def IsZarClosed (X : Set (σ → C)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ C), X = MvPolynomial.zeroLocus C I

/-- `X` is an irreducible subvariety: closed with prime vanishing ideal (hence nonempty). -/
def IsIrred (X : Set (σ → C)) : Prop :=
  IsZarClosed X ∧ (MvPolynomial.vanishingIdeal C X).IsPrime

/-- Dimension of (the Zariski closure of) `X`: Krull dimension of `C[Y] / I(X)`. -/
def varDim (X : Set (σ → C)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C X)

/-- `X` is an irreducible component of `Y`: a maximal irreducible subvariety contained in `Y`. -/
def IsComponentOf (X Y : Set (σ → C)) : Prop :=
  IsIrred X ∧ X ⊆ Y ∧ ∀ X' : Set (σ → C), IsIrred X' → X ⊆ X' → X' ⊆ Y → X' = X

/-- The translate `γ + X`. -/
def transl (γ : σ → C) (X : Set (σ → C)) : Set (σ → C) := (fun x => γ + x) '' X

end Varieties

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The family of Theorem A of the earlier preprint with all lengths `1`. -/
abbrev prodFamily {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] {n : ℕ}
    (φ : Fin n → DrinfeldData Fq Kb) : Family Fq Kb :=
  ⟨n, φ, fun _ => 1, fun _ => Nat.one_pos⟩

variable (Fq) in
/-- `G = φ_1 × ⋯ × φ_n` over `Kb = k̄`, with a choice of normalization data (`NormData`: `m_i`,
`φ_i^*`, `D_i`, `φ_i^♮`) and of isogeny classes (`ClassData`: classes `λ`, representatives `ψ_λ`,
isogenies `Q_i : φ_i^♮ → ψ_{λ(i)}`, `β_i = dQ_i`). -/
structure ProdModule (Kb : Type*) [Field Kb] [Algebra (RatFunc Fq) Kb] where
  n : ℕ
  φ : Fin n → DrinfeldData Fq Kb
  s_eq : ∀ i, (φ i).s = 1
  N : ∀ i, NormData (φ i)
  cd : ClassData (prodFamily φ) N

namespace ProdModule

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-- The inseparable degree `m_i` of `E_{φ_i}/k`. -/
def m (i : Fin G.n) : ℕ := (G.N i).m

/-- `β_i = dQ_i`. -/
def β (i : Fin G.n) : Kb := G.cd.iso i 0

/-- The endomorphism field `E_λ` of the representative `ψ_λ`. -/
abbrev E (lam : Fin G.cd.ℓ) : IntermediateField (RatFunc Fq) Kb := endField (G.cd.ψ lam)

/-- The index set `I_λ` of a class. -/
abbrev Idx (lam : Fin G.cd.ℓ) : Type := {i : Fin G.n // G.cd.cls i = lam}

/-- `ν(x)_i = β_i x_i^{m_i}` (as in the weak Zilber-Pink paper), for `x` in any `Kb`-algebra. -/
def nu {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : Fin G.n → A :=
  fun i => algebraMap Kb A (G.β i) * x i ^ G.m i

/-- The linear form `v ↦ ∑_{i ∈ I_λ} c_i v_i` on `A^n`, for `c ∈ E_λ^{I_λ}`. -/
def form (A : Type*) [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    (Fin G.n → A) →ₗ[A] A :=
  ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) • LinearMap.proj (R := A) (φ := fun _ => A) i.1

/-- A relation system `R = (R_λ)`, `R_λ` an `E_λ`-subspace of `E_λ^{I_λ}`. -/
structure RelSys where
  R : ∀ lam : Fin G.cd.ℓ, Submodule (G.E lam) (G.Idx lam → G.E lam)

variable {G}

namespace RelSys

/-- `L ⊗ A ⊆ A^n` for `L = R^⊥`: the common kernel of the forms `c ∈ R_λ`. -/
def subspace (R : G.RelSys) (A : Type*) [CommRing A] [Algebra Kb A] : Submodule A (Fin G.n → A) :=
  ⨅ lam, ⨅ c ∈ R.R lam, LinearMap.ker (G.form A lam c)

/-- `dim L` (over `Kb`; it equals `n - |R|` and is invariant under base change). -/
def dim (R : G.RelSys) : ℕ := Module.finrank Kb (R.subspace Kb)

/-- `x` satisfies `R`, i.e. `ν(x) ∈ L ⊗ A` (for `A` a domain this is `ν(x) ∈ L ⊗ Frac A`). -/
def Sat (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : Prop :=
  G.nu x ∈ R.subspace A

end RelSys

variable (G)

section Formal

variable (C : Type*) [Field C] [Algebra Kb C]

/-- Coefficients of `e_{φ_i}` in `C`. -/
def expCoeffC (i : Fin G.n) : ℕ → C := fun j => algebraMap Kb C ((G.φ i).expCoeff j)

/-- `e_{φ_i}(X_i) ∈ C⟦X_1,…,X_n⟧`. -/
def expSeries (i : Fin G.n) : MvPowerSeries (Fin G.n) C :=
  addX (G.φ i).Q0 (G.expCoeffC C i) i

/-- `x = (X_i mod 𝔭)_i ∈ S^n`, `S = C⟦X⟧ ⧸ 𝔭`. -/
def xS (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Fin G.n → SS C G.n 𝔭 :=
  fun i => Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i)

/-- `e_G(x) ∈ S^n`. -/
def eS (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Fin G.n → SS C G.n 𝔭 :=
  fun i => Ideal.Quotient.mk 𝔭 (G.expSeries C i)

end Formal

section Special

variable {G}
variable (C : Type*) [Field C] [Algebra Kb C]

/-- The ideal of the special subgroup `H_L` over `C`: polynomials `f` with `f(e_G(x)) = 0` for every
formal family `(S, x)` over `C` with `ν(x) ∈ L ⊗ Frac S`. -/
def RelSys.specialIdeal (R : G.RelSys) : Ideal (MvPolynomial (Fin G.n) C) :=
  ⨅ 𝔭 : {𝔭 : Ideal (MvPowerSeries (Fin G.n) C) // 𝔭.IsPrime ∧ R.Sat (G.xS C 𝔭)},
    RingHom.ker (MvPolynomial.eval₂Hom (algebraMap C (SS C G.n 𝔭.1)) (G.eS C 𝔭.1))

/-- The special subgroup `H_L ⊆ G_C` (Definition 3.2 of the weak Zilber-Pink paper), as a set of `C`-points. -/
def RelSys.specialSet (R : G.RelSys) : Set (Fin G.n → C) :=
  MvPolynomial.zeroLocus C (R.specialIdeal C)

variable (G)

variable {G}

variable (G)

end Special

/-- `φ_a` for `a ∈ 𝔽_q[T]` over any field: `∑_k a_k φ_{T^k}`. -/
def _root_.WeakZilberPink.phiAG {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (φ : DrinfeldData Fq K) (a : Polynomial Fq) : ℕ → K := fun j =>
  ∑ k ∈ a.support, algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
    addCompPowG (Fintype.card Fq) φ.phiCoeffsG k j

/-- `Φ_a = (φ_{1,a}, …, φ_{n,a})` on `G(C)`. -/
def Phi (C : Type*) [Field C] [Algebra Kb C] (a : Polynomial Fq) (y : Fin G.n → C) :
    Fin G.n → C :=
  fun i => evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (y i)

end ProdModule

end

end WeakZilberPink

end

-- From `DrinfeldZilberPinkLowDim.ZilberPink.Defs`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

universe u v w

namespace ZilberPink

open WeakZilberPink WeakZilberPink.ProdModule

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Points

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `x ∈ G(C)` is a torsion point: `Φ_a(x) = 0` for some `a ∈ A = 𝔽_q[T]`, `a ≠ 0`. -/
def IsTorsion (x : Fin G.n → C) : Prop :=
  ∃ a : Polynomial Fq, a ≠ 0 ∧ G.Phi C a x = 0

/-- `S ⊆ G_C` is a **special subvariety**: a torsion translate `t + H_R` of a special
subgroup. -/
def IsSpecialVar (S : Set (Fin G.n → C)) : Prop :=
  ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ S = transl t (R.specialSet C)

/-- `W` is **atypical** in `V` relative to `T` (after Habegger-Pila, Conjecture 2.2): `W` is an
irreducible component of `V ∩ S` for a special subvariety `S = t + H_R` with `dim W > dim V + dim S
- dim T`, written `dim V + dim S < dim W + dim T`. -/
def IsAtypical (T V W : Set (Fin G.n → C)) : Prop :=
  ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧
    IsComponentOf W (V ∩ transl t (R.specialSet C)) ∧
    varDim V + (R.dim : WithBot ℕ∞) < varDim W + varDim T

/-- `W` is a **maximal atypical** subvariety of `V` relative to `T`: atypical, and not properly
contained in another atypical subvariety. -/
def IsMaxAtypical (T V W : Set (Fin G.n → C)) : Prop :=
  IsAtypical G C T V W ∧ ∀ W' : Set (Fin G.n → C), IsAtypical G C T V W' → W ⊆ W' → W' = W

end Points

/-- **Conjecture ZP(`G`)** (the relative form of Habegger-Pila, Conjecture 2.2): for every algebraically closed `C ⊇ k̄`, every special subvariety `T ⊆ G_C` and every
irreducible `V ⊆ T`, `V` has only finitely many maximal atypical subvarieties relative to `T`. -/
def ZPConj (G : ProdModule Fq Kb) : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (T V : Set (Fin G.n → C)),
    IsSpecialVar G C T → IsIrred V → V ⊆ T → {W | IsMaxAtypical G C T V W}.Finite

end

end ZilberPink

end

-- From `DrinfeldZilberPinkLowDim.ZilberPink.GeometricDefs`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

universe u v w

namespace ZilberPink

open WeakZilberPink WeakZilberPink.ProdModule

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Points

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `dim ⟨W⟩`: the least `dim H_R` over the special subvarieties `t + H_R` containing `W`. -/
def specialDim (W : Set (Fin G.n → C)) : ℕ :=
  sInf {d | ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = d ∧
    W ⊆ transl t (R.specialSet C)}

end Points

end

end ZilberPink

end

-- From `DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.FunctionField`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

namespace ZilberPink.Infra.FFHeight

open TauCeti Height IntermediateField AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

open Classical in
/-- The function `x ↦ c ^ (-(deg P · ord_P x))` (and `0 ↦ 0`) underlying `placeAbsVal`. -/
noncomputable def placeFun (c : ℝ) (P : Place k F) (x : F) : ℝ :=
  if x = 0 then 0 else c ^ (-((P.degree : ℝ) * P.ord x))

theorem placeFun_zero (c : ℝ) (P : Place k F) : placeFun c P 0 = 0 := by
  simp [placeFun]

theorem placeFun_of_ne_zero (c : ℝ) (P : Place k F) {x : F} (hx : x ≠ 0) :
    placeFun c P x = c ^ (-((P.degree : ℝ) * P.ord x)) := by
  simp [placeFun, hx]

theorem placeFun_nonneg {c : ℝ} (hc : 0 ≤ c) (P : Place k F) (x : F) : 0 ≤ placeFun c P x := by
  by_cases hx : x = 0
  · simp [hx, placeFun_zero]
  · rw [placeFun_of_ne_zero c P hx]; exact Real.rpow_nonneg hc _

theorem placeFun_mul {c : ℝ} (hc : 0 < c) (P : Place k F) (x y : F) :
    placeFun c P (x * y) = placeFun c P x * placeFun c P y := by
  by_cases hx : x = 0
  · simp [hx, placeFun_zero]
  by_cases hy : y = 0
  · simp [hy, placeFun_zero]
  rw [placeFun_of_ne_zero c P hx, placeFun_of_ne_zero c P hy,
    placeFun_of_ne_zero c P (mul_ne_zero hx hy), P.ord_mul hx hy, ← Real.rpow_add hc]
  push_cast
  ring_nf

theorem placeFun_eq_zero {c : ℝ} (hc : 0 < c) (P : Place k F) (x : F) :
    placeFun c P x = 0 ↔ x = 0 := by
  by_cases hx : x = 0
  · simp [hx, placeFun_zero]
  · rw [placeFun_of_ne_zero c P hx]
    simp only [hx, iff_false]
    exact (Real.rpow_pos_of_pos hc _).ne'

theorem placeFun_add_le_max {c : ℝ} (hc : 1 ≤ c) (P : Place k F) (x y : F) :
    placeFun c P (x + y) ≤ max (placeFun c P x) (placeFun c P y) := by
  have hc0 : (0 : ℝ) ≤ c := zero_le_one.trans hc
  by_cases hxy : x + y = 0
  · rw [hxy, placeFun_zero]
    exact (placeFun_nonneg hc0 P x).trans (le_max_left _ _)
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [placeFun_of_ne_zero c P hxy, placeFun_of_ne_zero c P hx, placeFun_of_ne_zero c P hy]
  have hmin := P.min_ord_le_ord_add hxy
  have hd : (0 : ℝ) ≤ P.degree := Nat.cast_nonneg _
  rcases le_total (P.ord x) (P.ord y) with h | h
  · rw [min_eq_left h] at hmin
    refine le_trans ?_ (le_max_left _ _)
    apply Real.rpow_le_rpow_of_exponent_le hc
    have : (P.ord x : ℝ) ≤ P.ord (x + y) := by exact_mod_cast hmin
    nlinarith
  · rw [min_eq_right h] at hmin
    refine le_trans ?_ (le_max_right _ _)
    apply Real.rpow_le_rpow_of_exponent_le hc
    have : (P.ord y : ℝ) ≤ P.ord (x + y) := by exact_mod_cast hmin
    nlinarith

/-- The absolute value `|x|_P = c ^ (-(deg P · ord_P x))` of a place `P` of `F / k`, for a real
number `c ≥ 1`. -/
noncomputable def placeAbsVal (c : ℝ) (hc : 1 ≤ c) (P : Place k F) : AbsoluteValue F ℝ where
  toFun := placeFun c P
  map_mul' := placeFun_mul (zero_lt_one.trans_le hc) P
  nonneg' := placeFun_nonneg (zero_le_one.trans hc) P
  eq_zero' := placeFun_eq_zero (zero_lt_one.trans_le hc) P
  add_le' x y := (placeFun_add_le_max hc P x y).trans
    (max_le_add_of_nonneg (placeFun_nonneg (zero_le_one.trans hc) P x)
      (placeFun_nonneg (zero_le_one.trans hc) P y))

theorem placeAbsVal_apply (c : ℝ) (hc : 1 ≤ c) (P : Place k F) {x : F} (hx : x ≠ 0) :
    placeAbsVal c hc P x = c ^ (-((P.degree : ℝ) * P.ord x)) :=
  placeFun_of_ne_zero c P hx

/-- The absolute value of a place is nonarchimedean. -/
theorem isNonarchimedean_placeAbsVal (c : ℝ) (hc : 1 ≤ c) (P : Place k F) :
    IsNonarchimedean (placeAbsVal c hc P) :=
  fun x y ↦ placeFun_add_le_max hc P x y

/-- For `c > 1` and a place of positive degree, `|x|_P ≤ 1` exactly on the valuation ring. -/
theorem placeAbsVal_le_one_iff (c : ℝ) (hc : 1 < c) (P : Place k F) (hP : 0 < P.degree) (x : F) :
    placeAbsVal c hc.le P x ≤ 1 ↔ x ∈ P.integers := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, zero_le_one, true_iff]
    exact P.integers.zero_mem
  rw [placeAbsVal_apply c hc.le P hx, P.mem_integers_iff_ord_nonneg]
  conv_lhs => rw [← Real.rpow_zero c]
  rw [Real.rpow_le_rpow_left_iff hc]
  have hd : (0 : ℝ) < P.degree := by exact_mod_cast hP
  constructor
  · intro h
    have : (0 : ℝ) ≤ P.ord x := by
      by_contra h'
      have h'' := not_le.mp h'
      nlinarith
    exact_mod_cast this
  · intro h
    have : (0 : ℝ) ≤ P.ord x := by exact_mod_cast h
    nlinarith

/-- Distinct places of an algebraic function field give distinct absolute values. -/
theorem placeAbsVal_injective (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) :
    Function.Injective (placeAbsVal (k := k) (F := F) c hc.le) := by
  intro P Q h
  have hP : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
  have hQ : 0 < Q.degree := Q.one_le_degree_of_isFunctionField hF
  refine Place.eq_of_integers_le fun x hx ↦ ?_
  rw [← placeAbsVal_le_one_iff c hc Q hQ, ← h, placeAbsVal_le_one_iff c hc P hP]
  exact hx

/-- `|x|_P = 1` when `x ≠ 0` has order zero at `P`. -/
theorem placeAbsVal_eq_one (c : ℝ) (hc : 1 ≤ c) (P : Place k F) {x : F} (hx : x ≠ 0)
    (h : P.ord x = 0) : placeAbsVal c hc P x = 1 := by
  rw [placeAbsVal_apply c hc P hx, h]
  simp

/-- For `x ≠ 0`, `|x|_P = 1` for all but finitely many places. -/
theorem finite_mulSupport_placeAbsVal (hF : IsFunctionField k F) (c : ℝ) (hc : 1 ≤ c) {x : F}
    (hx : x ≠ 0) : (Function.mulSupport fun P : Place k F ↦ placeAbsVal c hc P x).Finite := by
  refine (Place.finite_setOf_ord_ne_zero hF x).subset fun P hP ↦ ?_
  simp only [Function.mem_mulSupport] at hP
  simp only [Set.mem_ofPred_eq]
  exact fun h ↦ hP (placeAbsVal_eq_one c hc P hx h)

/-- `∏_P c ^ (deg P · D(P)) = c ^ deg D` for every divisor `D`. -/
theorem finprod_rpow_degree (c : ℝ) (hc : 0 < c) (D : Divisor k F) :
    ∏ᶠ P : Place k F, c ^ ((P.degree : ℝ) * WeilDivisor.coeff D P) =
      c ^ (Divisor.degree D : ℝ) := by
  have hsub : Function.mulSupport (fun P : Place k F ↦ c ^ ((P.degree : ℝ) *
      WeilDivisor.coeff D P)) ⊆ (D.support : Set (Place k F)) := by
    intro P hP
    simp only [Function.mem_mulSupport] at hP
    simp only [Finset.mem_coe, WeilDivisor.mem_support_iff]
    intro h
    exact hP (by simp [h])
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, ← Real.rpow_sum_of_pos hc,
    Divisor.degree_apply]
  congr 1
  simp only [Finsupp.sum]
  push_cast
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  simp only [WeilDivisor.coeff]
  ring

/-- **The product formula** `∏_P |x|_P = 1` for `x ≠ 0`. -/
theorem finprod_placeAbsVal (hF : IsFunctionField k F) (c : ℝ) (hc : 1 ≤ c) {x : F}
    (hx : x ≠ 0) : ∏ᶠ P : Place k F, placeAbsVal c hc P x = 1 := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have h : ∀ P : Place k F, placeAbsVal c hc P x =
      (c ^ ((P.degree : ℝ) * WeilDivisor.coeff (Divisor.principal hF (Units.mk0 x hx)) P))⁻¹ := by
    intro P
    rw [placeAbsVal_apply c hc P hx, Divisor.coeff_principal, Units.val_mk0,
      ← Real.rpow_neg hc0.le]
  simp_rw [h]
  rw [finprod_inv_distrib, finprod_rpow_degree c hc0, Divisor.degree_principal]
  simp

/-- The admissible family of absolute values of an algebraic function field `F / k`: no archimedean
absolute values and one nonarchimedean absolute value `c ^ (-(deg P · ord_P x))` for each place `P`.
-/
@[instance_reducible]
noncomputable def admissibleAbsValues (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) :
    AdmissibleAbsValues F where
  archAbsVal := 0
  nonarchAbsVal := Set.range (placeAbsVal (k := k) (F := F) c hc.le)
  isNonarchimedean := by
    rintro v ⟨P, rfl⟩
    exact isNonarchimedean_placeAbsVal c hc.le P
  hasFiniteMulSupport {x} hx := by
    refine Set.Finite.of_preimage ?_ (Set.rangeFactorization_surjective
      (f := placeAbsVal (k := k) (F := F) c hc.le))
    exact finite_mulSupport_placeAbsVal hF c hc.le hx
  product_formula {x} hx := by
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul]
    rw [finprod_set_coe_eq_finprod_mem (f := fun v : AbsoluteValue F ℝ ↦ v x),
      finprod_mem_range (placeAbsVal_injective hF c hc)]
    exact finprod_placeAbsVal hF c hc.le hx

section RatFunc

variable (Fq K : Type*) [Field Fq] [Field K] [Algebra Fq K]
  [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]

theorem one_lt_card [Fintype Fq] : (1 : ℝ) < Fintype.card Fq := by
  exact_mod_cast Fintype.one_lt_card

end RatFunc

end ZilberPink.Infra.FFHeight

end

-- From `DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Absolute`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

namespace ZilberPink.Infra.FFHeight

open TauCeti Height IntermediateField Module

variable {k : Type*} [Field k]

section FF

variable {F : Type*} [Field F] [Algebra k F]

/-- The (unnormalized) height `h_F(x) = log c · deg (x)_∞` on an algebraic function field `F / k`,
that is `Height.logHeight₁` for the admissible family `admissibleAbsValues hF c hc`. -/
noncomputable abbrev ffLogHeight (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) (x : F) : ℝ :=
  @logHeight₁ F _ (admissibleAbsValues hF c hc) x

end FF

section Absolute

variable {F Kb : Type*} [Field F] [Field Kb] [Algebra k F] [Algebra k Kb] [Algebra F Kb]
  [IsScalarTower k F Kb]

open Classical in
/-- The absolute logarithmic height of `x ∈ Kb` relative to the function field `F / k` and the base
`c`: `h_{F(x)}(x) / [F(x) : F]` if `x` is algebraic over `F`, and `0` otherwise. -/
noncomputable def absLogHeight (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) (x : Kb) : ℝ :=
  if h : IsAlgebraic F x then
    haveI : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional h.isIntegral
    ffLogHeight (hF.finite_extension (E := F⟮x⟯)) c hc (AdjoinSimple.gen F x) /
      finrank F F⟮x⟯
  else 0

variable (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)

variable [Algebra.IsAlgebraic F Kb]

end Absolute

section RatFunc

variable (Fq Kb : Type*) [Field Fq] [Fintype Fq] [Field Kb] [Algebra Fq Kb]
  [Algebra (RatFunc Fq) Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

/-- The standard absolute logarithmic height on an algebraic extension `Kb` of `𝔽_q(T)`: for `x` in
a finite extension `K` of `𝔽_q(T)`, `h(x) = log q · deg (x)_∞ / [K : 𝔽_q(T)]`. -/
noncomputable abbrev ratFuncAbsLogHeight (x : Kb) : ℝ :=
  absLogHeight (IsFunctionField.ratFunc Fq) (Fintype.card Fq) (one_lt_card Fq) x

end RatFunc

end ZilberPink.Infra.FFHeight

end

-- From `DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

open Filter Topology

namespace ZilberPink.Infra

namespace TateLimit

variable {X : Type*} (f : X → X) (h : X → ℝ) (d : ℝ)

/-- The Tate limit `lim_{n → ∞} h(f^n x) / d^n` (junk value if the limit does not exist). -/
noncomputable def tateLimit (x : X) : ℝ :=
  limUnder atTop fun n : ℕ => h (f^[n] x) / d ^ n

variable {f h d}

end TateLimit

namespace FFHeight

open Height AdmissibleAbsValues

section Drinfeld

open DenisAxSchanuel WeakZilberPink

variable (Fq : Type*) [Field Fq] [Fintype Fq] (Kb : Type*) [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- The standard absolute logarithmic height on `Kb ⊇ 𝔽_q(T)` (`ratFuncAbsLogHeight`, with `𝔽_q`
acting through `𝔽_q(T)`), normalized by `h(T) = log q`. -/
noncomputable def stdHeight (x : Kb) : ℝ :=
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  ratFuncAbsLogHeight Fq Kb x

variable {Fq Kb}

/-- `φ_a(z)` for `a ∈ 𝔽_q[T]` (the coordinate action of `WeakZilberPink.ProdModule.Phi`). -/
noncomputable abbrev phiEval (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) (z : Kb) : Kb :=
  DenisAxSchanuel.evalAdd (Fintype.card Fq) (phiAG φ a) z

/-- **Denis's canonical height** `ĥ_φ(z) = lim q^{-rn} h(φ_{T^n} z)`. -/
noncomputable def canHeight (φ : DrinfeldData Fq Kb) (z : Kb) : ℝ :=
  TateLimit.tateLimit (phiEval φ Polynomial.X) (stdHeight Fq Kb)
    ((Fintype.card Fq : ℝ) ^ φ.r) z

variable [Algebra.IsAlgebraic (RatFunc Fq) Kb]

end Drinfeld

end FFHeight

end ZilberPink.Infra

end

-- From `DrinfeldZilberPinkLowDim.Infra.SkewLaurent`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

namespace ZilberPinkLowDim

noncomputable section

open Finset

variable {K : Type*} [CommRing K]

/-- A skew Laurent series `∑_{k ≤ N} a_k τ^k` over `K` with twist `s` (`τ a = s(a) τ`). -/
@[ext]
structure SkewLaurent (s : RingAut K) where
  /-- The coefficient of `τ^k`. -/
  coeff : ℤ → K
  /-- Coefficients vanish in large degree. -/
  bdd : ∃ B : ℤ, ∀ k, B < k → coeff k = 0

namespace SkewLaurent

variable {s : RingAut K}

theorem bdd_nonneg (f : SkewLaurent s) : ∃ B : ℤ, 0 ≤ B ∧ ∀ k, B < k → f.coeff k = 0 := by
  obtain ⟨B, hB⟩ := f.bdd
  exact ⟨max B 0, le_max_right _ _, fun k hk => hB k (lt_of_le_of_lt (le_max_left _ _) hk)⟩

/-- Build a series from a coefficient function with bounded-above support. -/
def ofBddAbove (f : ℤ → K) (hf : BddAbove (Function.support f)) : SkewLaurent s :=
  ⟨f, by
    obtain ⟨B, hB⟩ := hf
    exact ⟨B, fun k hk => by
      by_contra h
      exact absurd (hB (Function.mem_support.2 h)) (not_le.2 hk)⟩⟩

@[simp] theorem coeff_ofBddAbove (f : ℤ → K) (hf : BddAbove (Function.support f)) :
    (ofBddAbove (s := s) f hf).coeff = f := rfl

/-- The coefficient of `τ^m` in a product: `∑_{k} a_k s^k(b_{m-k})`. -/
def mulCoeff (s : RingAut K) (f g : ℤ → K) (m : ℤ) : K := ∑ᶠ k : ℤ, f k * (s ^ k) (g (m - k))

/-- The product coefficient is the sum over any box containing the finitely many nonzero terms. -/
theorem mulCoeff_eq_sum {f g : ℤ → K} {Bf Bg : ℤ} (hf : ∀ k, Bf < k → f k = 0)
    (hg : ∀ k, Bg < k → g k = 0) (m : ℤ) {a b : ℤ} (ha : a ≤ m - Bg) (hb : Bf ≤ b) :
    mulCoeff s f g m = ∑ k ∈ Icc a b, f k * (s ^ k) (g (m - k)) := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  simp only [coe_Icc, Set.mem_Icc]
  by_contra h
  rcases not_and_or.1 h with h | h
  · exact hk (by rw [hg (m - k) (by omega), map_zero, mul_zero])
  · exact hk (by rw [hf k (by omega), zero_mul])

/-- A finitely supported `G` sums to the same value over any two boxes containing its support, up to
a shift. -/
theorem sum_Icc_shift_eq {M : Type*} [AddCommMonoid M] {G : ℤ → M} {lo hi : ℤ}
    (hG : ∀ l, l < lo ∨ hi < l → G l = 0) (j a b c d : ℤ) (ha : a - j ≤ lo) (hb : hi ≤ b - j)
    (hc : c ≤ lo) (hd : hi ≤ d) :
    ∑ k ∈ Icc a b, G (k - j) = ∑ l ∈ Icc c d, G l := by
  have h1 : ∑ k ∈ Icc a b, G (k - j) = ∑ᶠ k : ℤ, G (k - j) := by
    symm
    apply finsum_eq_sum_of_support_subset
    intro k hk
    rw [Function.mem_support] at hk
    simp only [coe_Icc, Set.mem_Icc]
    by_contra h
    exact hk (hG _ (by omega))
  have h2 : ∑ l ∈ Icc c d, G l = ∑ᶠ l : ℤ, G l := by
    symm
    apply finsum_eq_sum_of_support_subset
    intro k hk
    rw [Function.mem_support] at hk
    simp only [coe_Icc, Set.mem_Icc]
    by_contra h
    exact hk (hG _ (by omega))
  rw [h1, h2]
  exact finsum_comp_equiv (Equiv.subRight j)

instance : Zero (SkewLaurent s) := ⟨⟨0, ⟨0, fun _ _ => rfl⟩⟩⟩

instance : Add (SkewLaurent s) :=
  ⟨fun f g => ⟨f.coeff + g.coeff, by
    obtain ⟨B, hB⟩ := f.bdd
    obtain ⟨B', hB'⟩ := g.bdd
    exact ⟨max B B', fun k hk => by
      simp [hB k (lt_of_le_of_lt (le_max_left _ _) hk),
        hB' k (lt_of_le_of_lt (le_max_right _ _) hk)]⟩⟩⟩

instance : Neg (SkewLaurent s) :=
  ⟨fun f => ⟨-f.coeff, by
    obtain ⟨B, hB⟩ := f.bdd
    exact ⟨B, fun k hk => by simp [hB k hk]⟩⟩⟩

instance : Sub (SkewLaurent s) :=
  ⟨fun f g => ⟨f.coeff - g.coeff, by
    obtain ⟨B, hB⟩ := f.bdd
    obtain ⟨B', hB'⟩ := g.bdd
    exact ⟨max B B', fun k hk => by
      simp [hB k (lt_of_le_of_lt (le_max_left _ _) hk),
        hB' k (lt_of_le_of_lt (le_max_right _ _) hk)]⟩⟩⟩

instance : SMul ℕ (SkewLaurent s) :=
  ⟨fun n f => ⟨n • f.coeff, by
    obtain ⟨B, hB⟩ := f.bdd
    exact ⟨B, fun k hk => by simp [hB k hk]⟩⟩⟩

instance : SMul ℤ (SkewLaurent s) :=
  ⟨fun n f => ⟨n • f.coeff, by
    obtain ⟨B, hB⟩ := f.bdd
    exact ⟨B, fun k hk => by simp [hB k hk]⟩⟩⟩

@[simp] theorem coeff_zero : (0 : SkewLaurent s).coeff = 0 := rfl
@[simp] theorem coeff_add (f g : SkewLaurent s) : (f + g).coeff = f.coeff + g.coeff := rfl
@[simp] theorem coeff_neg (f : SkewLaurent s) : (-f).coeff = -f.coeff := rfl
@[simp] theorem coeff_sub (f g : SkewLaurent s) : (f - g).coeff = f.coeff - g.coeff := rfl
@[simp] theorem coeff_nsmul (n : ℕ) (f : SkewLaurent s) : (n • f).coeff = n • f.coeff := rfl
@[simp] theorem coeff_zsmul (n : ℤ) (f : SkewLaurent s) : (n • f).coeff = n • f.coeff := rfl

theorem coeff_injective : Function.Injective (coeff : SkewLaurent s → ℤ → K) :=
  fun _ _ h => SkewLaurent.ext h

instance : AddCommGroup (SkewLaurent s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : One (SkewLaurent s) :=
  ⟨⟨fun k => if k = 0 then 1 else 0, ⟨0, fun k hk => by simp [ne_of_gt hk]⟩⟩⟩

theorem coeff_one : (1 : SkewLaurent s).coeff = fun k => if k = 0 then 1 else 0 := rfl

/-- The product coefficients vanish in large degree. -/
theorem mulCoeff_bdd (f g : SkewLaurent s) :
    ∃ B : ℤ, ∀ k, B < k → mulCoeff s f.coeff g.coeff k = 0 := by
  obtain ⟨Bf, hBf0, hBf⟩ := f.bdd_nonneg
  obtain ⟨Bg, hBg0, hBg⟩ := g.bdd_nonneg
  refine ⟨Bf + Bg, fun m hm => ?_⟩
  rw [mulCoeff_eq_sum hBf hBg m (a := m - Bg) (b := Bf) le_rfl le_rfl]
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

instance : Mul (SkewLaurent s) :=
  ⟨fun f g => ⟨mulCoeff s f.coeff g.coeff, mulCoeff_bdd f g⟩⟩

theorem coeff_mul (f g : SkewLaurent s) : (f * g).coeff = mulCoeff s f.coeff g.coeff := rfl

/-- The coefficient of a product as a finite sum over a box. -/
theorem coeff_mul_eq_sum (f g : SkewLaurent s) {Bf Bg : ℤ} (hf : ∀ k, Bf < k → f.coeff k = 0)
    (hg : ∀ k, Bg < k → g.coeff k = 0) (m : ℤ) {a b : ℤ} (ha : a ≤ m - Bg) (hb : Bf ≤ b) :
    (f * g).coeff m = ∑ k ∈ Icc a b, f.coeff k * (s ^ k) (g.coeff (m - k)) :=
  mulCoeff_eq_sum hf hg m ha hb

theorem one_mul' (f : SkewLaurent s) : 1 * f = f := by
  ext m
  rw [coeff_mul, mulCoeff, finsum_eq_single _ 0]
  · simp [coeff_one]
  · intro k hk
    simp [coeff_one, hk]

theorem mul_one' (f : SkewLaurent s) : f * 1 = f := by
  ext m
  rw [coeff_mul, mulCoeff, finsum_eq_single _ m]
  · simp [coeff_one]
  · intro k hk
    have : m - k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
    simp [coeff_one, this]

theorem mul_add' (f g h : SkewLaurent s) : f * (g + h) = f * g + f * h := by
  obtain ⟨Bf, -, hBf⟩ := f.bdd_nonneg
  obtain ⟨Bg, -, hBg⟩ := g.bdd_nonneg
  obtain ⟨Bh, -, hBh⟩ := h.bdd_nonneg
  have hgh : ∀ k, max Bg Bh < k → (g + h).coeff k = 0 := fun k hk => by
    simp [hBg k (lt_of_le_of_lt (le_max_left _ _) hk), hBh k (lt_of_le_of_lt (le_max_right _ _) hk)]
  ext m
  rw [coeff_add, Pi.add_apply,
    coeff_mul_eq_sum f (g + h) hBf hgh m (a := m - max Bg Bh) (b := Bf) le_rfl le_rfl,
    coeff_mul_eq_sum f g hBf hBg m (a := m - max Bg Bh) (b := Bf) (by omega) le_rfl,
    coeff_mul_eq_sum f h hBf hBh m (a := m - max Bg Bh) (b := Bf) (by omega) le_rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_add]

theorem add_mul' (f g h : SkewLaurent s) : (f + g) * h = f * h + g * h := by
  obtain ⟨Bf, -, hBf⟩ := f.bdd_nonneg
  obtain ⟨Bg, -, hBg⟩ := g.bdd_nonneg
  obtain ⟨Bh, -, hBh⟩ := h.bdd_nonneg
  have hfg : ∀ k, max Bf Bg < k → (f + g).coeff k = 0 := fun k hk => by
    simp [hBf k (lt_of_le_of_lt (le_max_left _ _) hk), hBg k (lt_of_le_of_lt (le_max_right _ _) hk)]
  ext m
  rw [coeff_add, Pi.add_apply,
    coeff_mul_eq_sum (f + g) h hfg hBh m (a := m - Bh) (b := max Bf Bg) le_rfl le_rfl,
    coeff_mul_eq_sum f h hBf hBh m (a := m - Bh) (b := max Bf Bg) le_rfl (le_max_left _ _),
    coeff_mul_eq_sum g h hBg hBh m (a := m - Bh) (b := max Bf Bg) le_rfl (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [add_mul]

theorem zero_mul' (f : SkewLaurent s) : 0 * f = 0 := by
  ext m
  simp [coeff_mul, mulCoeff]

theorem mul_zero' (f : SkewLaurent s) : f * 0 = 0 := by
  ext m
  simp [coeff_mul, mulCoeff]

theorem mul_assoc' (f g h : SkewLaurent s) : f * g * h = f * (g * h) := by
  obtain ⟨Bf, hBf0, hBf⟩ := f.bdd_nonneg
  obtain ⟨Bg, hBg0, hBg⟩ := g.bdd_nonneg
  obtain ⟨Bh, hBh0, hBh⟩ := h.bdd_nonneg
  have hfg : ∀ k, Bf + Bg < k → (f * g).coeff k = 0 := fun k hk => by
    rw [coeff_mul_eq_sum f g hBf hBg k (a := k - Bg) (b := Bf) le_rfl le_rfl,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hgh : ∀ k, Bg + Bh < k → (g * h).coeff k = 0 := fun k hk => by
    rw [coeff_mul_eq_sum g h hBg hBh k (a := k - Bh) (b := Bg) le_rfl le_rfl,
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  ext m
  rw [coeff_mul_eq_sum (f * g) h hfg hBh m (a := m - Bh) (b := Bf + Bg) le_rfl le_rfl]
  have hL : ∀ k ∈ Icc (m - Bh) (Bf + Bg), (f * g).coeff k * (s ^ k) (h.coeff (m - k)) =
      ∑ j ∈ Icc (m - Bh - Bg) Bf, f.coeff j * (s ^ j) (g.coeff (k - j)) *
        (s ^ k) (h.coeff (m - k)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [coeff_mul_eq_sum f g hBf hBg k (a := m - Bh - Bg) (b := Bf) (by omega) le_rfl,
      Finset.sum_mul]
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  rw [coeff_mul_eq_sum f (g * h) hBf hgh m (a := m - Bh - Bg) (b := Bf) (by omega) le_rfl]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  rw [coeff_mul_eq_sum g h hBg hBh (m - j) (a := m - Bf - Bh) (b := Bg) (by omega) le_rfl,
    map_sum, Finset.mul_sum]
  set G : ℤ → K := fun l => f.coeff j * (s ^ j) (g.coeff l) *
    (s ^ (j + l)) (h.coeff (m - j - l)) with hGdef
  have hG : ∀ l, l < m - j - Bh ∨ Bg < l → G l = 0 := by
    intro l hl
    rcases hl with hl | hl
    · simp [hGdef, hBh (m - j - l) (by omega)]
    · simp [hGdef, hBg l hl]
  have hlhs : ∀ k ∈ Icc (m - Bh) (Bf + Bg),
      f.coeff j * (s ^ j) (g.coeff (k - j)) * (s ^ k) (h.coeff (m - k)) = G (k - j) := by
    intro k _
    simp only [hGdef]
    congr 3 <;> omega
  have hrhs : ∀ l ∈ Icc (m - Bf - Bh) Bg,
      f.coeff j * (s ^ j) (g.coeff l * (s ^ l) (h.coeff (m - j - l))) = G l := by
    intro l _
    simp only [hGdef, map_mul, zpow_add, RingAut.mul_apply ..]
    ring
  rw [Finset.sum_congr rfl hlhs, Finset.sum_congr rfl hrhs]
  exact sum_Icc_shift_eq hG j _ _ _ _ (by omega) (by omega) (by omega) le_rfl

instance : Ring (SkewLaurent s) :=
  { (inferInstance : AddCommGroup (SkewLaurent s)) with
    mul := (· * ·)
    one := 1
    mul_assoc := mul_assoc'
    one_mul := one_mul'
    mul_one := mul_one'
    left_distrib := mul_add'
    right_distrib := add_mul'
    zero_mul := zero_mul'
    mul_zero := mul_zero' }

/-- The monomial `a τ^n`. -/
def single (n : ℤ) (a : K) : SkewLaurent s :=
  ⟨fun k => if k = n then a else 0, ⟨n, fun k hk => by simp [ne_of_gt hk]⟩⟩

/-- `f` has `ord_{τ^{-1}} f ≥ n`: all coefficients of `τ^k` with `-n < k` vanish. -/
def OrdGe (n : ℤ) (f : SkewLaurent s) : Prop := ∀ k, -n < k → f.coeff k = 0

end SkewLaurent

end

end ZilberPinkLowDim

end

-- From `DrinfeldZilberPinkLowDim.Defs`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Normalized

variable (G : ProdModule Fq Kb)

/-- `A = 𝔽_q[T] → k̄`, `a ↦ a(θ)`. -/
def polyToK : Polynomial Fq →+* Kb :=
  (algebraMap (RatFunc Fq) Kb).comp (algebraMap (Polynomial Fq) (RatFunc Fq))

/-- `End_{k̄} ψ` is the maximal order: every element of `E_ψ` integral over `A` is the differential
of an endomorphism (`R_ψ = B_ψ`, the integral closure of `A` in `E_ψ`). -/
def IsMaxOrder (ψ : DrinfeldData Fq Kb) : Prop :=
  ∀ x ∈ endField ψ, (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem x → x ∈ endDiffs ψ

/-- `x` is a torsion point of the single module `ψ`: `ψ_a(x) = 0` for some `a ≠ 0`. -/
def IsTorsionPt {C : Type u} [Field C] [Algebra Kb C] (ψ : DrinfeldData Fq Kb) (x : C) : Prop :=
  ∃ a : Polynomial Fq, a ≠ 0 ∧ evalAdd (Fintype.card Fq) (phiAG ψ a) x = 0

end Normalized

section Fields

variable (G : ProdModule Fq Kb)

/-- The degree `[k(z) : k]` of `z ∈ k̄`. -/
def degK (z : Kb) : ℕ := Module.finrank (RatFunc Fq) (IntermediateField.adjoin (RatFunc Fq) {z})

end Fields

section Modules

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `ψ_a(x)` on `k̄`. -/
def psiAct (ψ : DrinfeldData Fq Kb) (a : Polynomial Fq) (x : Kb) : Kb :=
  evalAdd (Fintype.card Fq) (phiAG ψ a) x

/-- An `A`-submodule of `ψ(k̄)`. -/
def IsPsiModule (ψ : DrinfeldData Fq Kb) (M : Set Kb) : Prop :=
  (0 : Kb) ∈ M ∧ (∀ x ∈ M, ∀ y ∈ M, x + y ∈ M) ∧ ∀ (a : Polynomial Fq), ∀ x ∈ M, psiAct ψ a x ∈ M

/-- The `A`-submodule of `ψ(k̄)` generated by `S`. -/
def psiSpan (ψ : DrinfeldData Fq Kb) (S : Set Kb) : Set Kb :=
  ⋂₀ {M | IsPsiModule ψ M ∧ S ⊆ M}

end Modules

section Twisted

variable (Fq) in
/-- `a^{q^k}` for `k ∈ ℤ` (for `k < 0` a `q^{-k}`-th root, unique in the perfect field `k̄`). -/
def twistPow (k : ℤ) (a : Kb) : Kb :=
  if 0 ≤ k then a ^ (Fintype.card Fq ^ k.toNat)
  else Classical.epsilon (fun y : Kb => y ^ (Fintype.card Fq ^ (-k).toNat) = a)

/-- A twisted Laurent series `∑_{k ≤ k_0} a_k τ^k ∈ k̄((τ^{-1}))`, as its coefficient function. -/
def IsTwSeries (f : ℤ → Kb) : Prop := BddAbove (Function.support f)

variable (Fq) in
/-- The product in `k̄((τ^{-1}))`, `τ a = a^q τ`: `(∑ a_k τ^k)(∑ b_l τ^l) = ∑_m (∑_{k+l=m} a_k
b_l^{q^k}) τ^m`. -/
def twMul (f g : ℤ → Kb) : ℤ → Kb := fun m => ∑ᶠ k : ℤ, f k * twistPow Fq k (g (m - k))

/-- The series of an additive polynomial `∑_{i ≥ 0} a_i τ^i`. -/
def twOfAdd (a : ℕ → Kb) : ℤ → Kb := fun m => if 0 ≤ m then a m.toNat else 0

/-- `τ^r`. -/
def twTauPow (r : ℕ) : ℤ → Kb := fun m => if m = (r : ℤ) then 1 else 0

/-- `Z = ∑_{m ≤ 0} z_m τ^m` is an admissible series for `ψ` over `K` (Lemma 9.1, the
condition on `u` in Zywina §1.2): `z_m` separable over `K`, `z_0 ≠ 0`, `ψ_T Z = Z τ^r`. -/
def IsAdmissibleSeries (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb)
    (Z : ℤ → Kb) : Prop :=
  (∀ m, 0 < m → Z m = 0) ∧ Z 0 ≠ 0 ∧ (∀ m, IsSeparable K (Z m)) ∧
    twMul Fq (twOfAdd ψ.phiCoeffsG) Z = twMul Fq Z (twTauPow ψ.r)

end Twisted

section ZywinaHelpers

/-- The `q`-Frobenius `a ↦ a^{p^w}` as a ring automorphism of a perfect field `Kb`. -/
def qFrob {Kb : Type*} [Field Kb] (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p]
    (w : ℕ) : RingAut Kb :=
  (frobeniusEquiv Kb p) ^ w

/-- A coefficient function as a skew Laurent series (`0` if its support is not bounded above). -/
def skewOf {K : Type*} [CommRing K] {s : RingAut K} (f : ℤ → K) : SkewLaurent s := by
  classical
  exact if h : BddAbove (Function.support f) then SkewLaurent.ofBddAbove f h else 0

/-- The endomorphism of `ψ` with differential `c` (for `c ∈ endDiffs ψ` it is unique). -/
def endOf (ψ : DrinfeldData Fq Kb) (c : Kb) : ℕ → Kb :=
  Classical.epsilon fun e : ℕ → Kb => IsMorphG ψ ψ e ∧ e 0 = c

/-- A total residue map `Kb → κ_O` (`0` outside `O`). -/
def resO (O : ValuationSubring Kb) (y : Kb) : IsLocalRing.ResidueField O := by
  classical
  exact if h : y ∈ O then IsLocalRing.residue O ⟨y, h⟩ else 0

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-- `k̄((τ^{-1}))`, `τ` the `q`-Frobenius, `q = p^w`. -/
abbrev Lk : Type v := SkewLaurent (qFrob (Kb := Kb) p w)

/-- An additive polynomial (coefficient sequence, e.g. an endomorphism) in `k̄((τ^{-1}))`. -/
def addSkew (e : ℕ → Kb) : Lk (Kb := Kb) p w := skewOf (twOfAdd e)

/-- **Zywina's representation** `ρ(σ) = σ(Z) τ^{d} Z^{-1}` for `σ` of Weil degree `d` (Section 9,
after Lemma 9.1; Zywina p. 9). -/
def rho (Z : ℤ → Kb) {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (d : ℤ) :
    Lk (Kb := Kb) p w :=
  skewOf (fun m => σ (Z m)) * SkewLaurent.single d 1 * Ring.inverse (skewOf Z)

/-- `𝔇_ψ`: the centralizer of `ψ(B)` (equivalently of `ψ(E_∞)`) in `k̄((τ^{-1}))`. -/
def frakD (ψ : DrinfeldData Fq Kb) : Subring (Lk (Kb := Kb) p w) :=
  Subring.centralizer {f | ∃ e : ℕ → Kb, IsMorphG ψ ψ e ∧ f = addSkew p w e}

end ZywinaHelpers

section External

variable (Fq Kb)

/-- The finite set `ψ[a] = ker ψ_a ⊆ k̄`. -/
def torsSub (ψ : DrinfeldData Fq Kb) (a : Polynomial Fq) : Set Kb := {z | psiAct ψ a z = 0}

/-- Extend a map on `T` by the identity outside `T`. -/
def restrictOn (T : Set Kb) (g : Kb → Kb) : Kb → Kb :=
  fun x => by classical exact if x ∈ T then g x else x

/-- **Pink-Rütsche, adelic openness** (\cite[Theorem~0.2]{pink-rutsche-2009-adelic-openness}, J.
Number Theory 129 (2009); used in Proposition 6.3). -/
def H_PinkRutsche : Prop :=
  ∀ (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb), ψ.s = 1 → IsMaxOrder ψ →
    FiniteDimensional (RatFunc Fq) K → (∀ j, ψ.κ j ∈ K) →
    (∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) →
    ∃ c : ℕ, 0 < c ∧ ∀ a : Polynomial Fq, a ≠ 0 →
      Nat.card {g : Kb → Kb // restrictOn Kb (torsSub Fq Kb ψ a) g = g ∧
          Set.BijOn g (torsSub Fq Kb ψ a) (torsSub Fq Kb ψ a) ∧
          (∀ x ∈ torsSub Fq Kb ψ a, ∀ y ∈ torsSub Fq Kb ψ a, g (x + y) = g x + g y) ∧
          ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ x ∈ torsSub Fq Kb ψ a,
            g (evalAdd (Fintype.card Fq) b x) = evalAdd (Fintype.card Fq) b (g x)} ≤
        c * Nat.card (Set.range fun σ : Kb ≃ₐ[K] Kb =>
          restrictOn Kb (torsSub Fq Kb ψ a) (σ : Kb → Kb))

/-- **Bosser-Galateau, Lehmer-type lower bound**
(\cite[Theorem~1.8]{bosser-galateau-2019-lower-bounds}, IMRN 2019, no extra hypothesis, with `κ =
4r^2 + 5` for `ψ` of rank `r`; used in Proposition 6.3). -/
def H_BosserGalateau : Prop :=
  ∀ ψ : DrinfeldData Fq Kb, ψ.s = 1 → ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧
    ∀ z : Kb, ¬ IsTorsionPt (C := Kb) ψ z →
      c * (degK (Fq := Fq) z : ℝ) ^ (-κ) ≤ ZilberPink.Infra.FFHeight.canHeight ψ z

/-- **Poonen, finite rank submodules** (\cite[Lemma~4, p.~358]{poonen-1995-local-heights}, used in
Lemma 9.13). -/
def H_Poonen : Prop :=
  ∀ (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb), ψ.s = 1 →
    FiniteDimensional (RatFunc Fq) K → (∀ j, ψ.κ j ∈ K) → ∀ M : Set Kb, M ⊆ (K : Set Kb) →
      IsPsiModule ψ M →
      (∃ S : Finset Kb, ∀ x ∈ M, ∃ a : Polynomial Fq, a ≠ 0 ∧ psiAct ψ a x ∈ psiSpan ψ S) →
      ∃ S : Finset Kb, M = psiSpan ψ S

/-- **Zywina, open image at infinity** (\cite[Theorem~1.1 (for `ψ` as a Drinfeld `B`-module) or
Theorem~1.2 (for `ψ` itself), and Lemma~2.2(i)-(vi)]{zywina-2016-sato-tate-drinfeld},
arXiv:1110.4098v1, p. 3 and p. 9-10; used in Section 9 before Lemma 9.2, in Lemma 9.3
and Proposition 9.10). -/
def H_ZywinaOpen : Prop :=
  ∀ (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb), ψ.s = 1 → IsMaxOrder ψ →
    FiniteDimensional (RatFunc Fq) K → (∀ j, ψ.κ j ∈ K) →
    (∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) →
    ∀ Z : ℤ → Kb, IsAdmissibleSeries ψ K Z →
    ∀ K'' : IntermediateField (RatFunc Fq) Kb, K ≤ K'' → FiniteDimensional (RatFunc Fq) K'' →
      ∃ m : ℕ, ∀ b : ℤ → Kb, IsTwSeries b → (∀ k, 0 < k → b k = 0) →
        (∀ e : ℕ → Kb, IsMorphG ψ ψ e → twMul Fq b (twOfAdd e) = twMul Fq (twOfAdd e) b) →
        ∃ σ : Kb ≃ₐ[K''] Kb,
          (∀ x : Kb, (∃ j : ℕ, 0 < j ∧ x ^ (Fintype.card Fq ^ j) = x) → σ x = x) ∧
          twMul Fq b Z =
            twMul Fq (twOfAdd (phiAG ψ (Polynomial.X ^ m))) (fun k => σ (Z k) - Z k)

/-- **Zywina, Frobenius norms** (\cite[Lemma~2.2(ii) and Lemma~2.3]{zywina-2016-sato-tate-drinfeld},
arXiv:1110.4098v1, §2, p. 9-10, with Example 2.4 and [Dri77, Prop. 2.1] for the identification of
`P_{ψ',x}`; used in Section 9 before Lemma 9.2 and in the proof of Lemma 9.3). -/
def H_ZywinaNorm : Prop :=
  ∀ (p w : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p], Fintype.card Fq = p ^ w →
  ∀ (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb), ψ.s = 1 → IsMaxOrder ψ →
    FiniteDimensional (RatFunc Fq) K → (∀ j, ψ.κ j ∈ K) →
    (∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) →
    (∀ z : Lk (Kb := Kb) p w, (z ∈ frakD p w ψ ∧ ∀ y ∈ frakD p w ψ, z * y = y * z) ↔
      ∀ N : ℤ, ∃ f g : ℕ → Kb, IsMorphG ψ ψ f ∧ IsMorphG ψ ψ g ∧ g ≠ 0 ∧
        SkewLaurent.OrdGe N (z - addSkew p w f * Ring.inverse (addSkew p w g))) ∧
    ∀ Z : ℤ → Kb, IsAdmissibleSeries ψ K Z →
    ∀ K'' : IntermediateField (RatFunc Fq) Kb, K ≤ K'' → FiniteDimensional (RatFunc Fq) K'' →
    ∀ d : ℕ, d * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r →
    (Module.Free (Subring.center (frakD p w ψ)) (frakD p w ψ) ∧
      Module.finrank (Subring.center (frakD p w ψ)) (frakD p w ψ) = d ^ 2) ∧
    ∀ (O : ValuationSubring Kb),
      algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O → (∀ j, ψ.κ j ∈ O) →
      (ψ.κ ψ.r)⁻¹ ∈ O →
      (∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) →
    ∀ h : ℕ, Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) = Fintype.card Fq ^ h →
    ∀ σ : Kb ≃ₐ[K''] Kb, (∀ y ∈ O, σ y ∈ O ∧ σ y - y ^ (Fintype.card Fq ^ h) ∈ O.nonunits) →
    ∀ P : Polynomial Kb, P.Monic → P.natDegree = d → (∀ i, P.coeff i ∈ endDiffs ψ) →
      (∃ (m : Polynomial (endField ψ)) (k : ℕ), Irreducible m ∧ m.Monic ∧
        P = (m.map (endField ψ).val.toRingHom) ^ k) →
      (∀ y : IsLocalRing.ResidueField O, ∑ i ∈ Finset.range (d + 1),
        evalAdd (Fintype.card Fq) (fun j => resO O (endOf ψ (P.coeff i) j))
          (y ^ (Fintype.card Fq ^ (h * i))) = 0) →
    ∀ (y : frakD p w ψ) (z : Subring.center (frakD p w ψ)),
      (y : Lk (Kb := Kb) p w) = rho p w Z σ h →
      ((z : frakD p w ψ) : Lk (Kb := Kb) p w) = addSkew p w (endOf ψ (P.coeff 0)) →
      Algebra.norm (Subring.center (frakD p w ψ)) y = ((-1) ^ d * z) ^ d

/-- **Zywina's representation at infinity**: the open image statement `H_ZywinaOpen` (Theorem 1.1 or
1.2 with Lemma 2.2) and the Frobenius norm statement `H_ZywinaNorm` (Zywina arXiv:1110.4098v1, Lemma
2.2(ii) and Lemma 2.3, p. 9-10). -/
def H_Zywina : Prop := H_ZywinaOpen Fq Kb ∧ H_ZywinaNorm Fq Kb

variable {Kb}

/-- The closure `k_∞` of `k` in a complete field `Ki`. -/
def kinf (Ki : Type*) [NormedField Ki] [Algebra (RatFunc Fq) Ki] : Subfield Ki :=
  (algebraMap (RatFunc Fq) Ki).fieldRange.topologicalClosure

/-- Value of a power series at a point (as a `tsum`; for a restricted series on the closed unit
polydisc and a point of that polydisc over an ultrametric complete field the sum converges). -/
def evalPS {Ki : Type*} [NormedField Ki] {σ : Type*} (f : MvPowerSeries σ Ki) (x : σ → Ki) : Ki :=
  ∑' e : σ →₀ ℕ, MvPowerSeries.coeff e f * e.prod (fun i k => x i ^ k)

/-- The set `S ⊆ Ki` lies in a finite extension of `k_∞`. -/
def IsOverFiniteKinf (Ki : Type*) [NormedField Ki] [Algebra (RatFunc Fq) Ki] (S : Set Ki) :
    Prop :=
  ∃ s : Finset Ki, (∀ x ∈ s, IsAlgebraic (kinf Fq Ki) x) ∧
    S ⊆ Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (s : Set Ki))

/-- The coefficients of a set of power series. -/
def coeffSet {Ki : Type*} [NormedField Ki] {σ : Type*} (gs : Set (MvPowerSeries σ Ki)) :
    Set Ki :=
  {c | ∃ g ∈ gs, ∃ e, MvPowerSeries.coeff e g = c}

/-- The multiplicative height `H(a/b) = q^{max(deg a, deg b)}` on `k = 𝔽_q(θ)` (Binyamini-Kato's
height with `t = 1/θ`), and `H(y) = max_i H(y_i)` on `k^m` (`1` for `m = 0`). -/
def multHeight {m : ℕ} (y : Fin m → RatFunc Fq) : ℝ :=
  max 1 (⨆ i, (Fintype.card Fq : ℝ) ^ max (y i).num.natDegree (y i).denom.natDegree)

/-- The analytic zero set `V(𝔔)` of an ideal `𝔔` of the affinoid algebra of the closed unit polydisc
of `Ki^m`, inside that polydisc. -/
def anZero {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki] {m : ℕ}
    (𝔔 : Ideal (polydiscRing Ki (fun _ : Fin m => (1 : ℝ)))) : Set (Fin m → Ki) :=
  {f | (∀ i, ‖f i‖ ≤ 1) ∧ ∀ g ∈ 𝔔, evalPS (g : MvPowerSeries (Fin m) Ki) f = 0}

/-- **Binyamini-Kato, rigid analytic counting** (\cite{binyamini-kato-2025-rigid-pila-wilkie},
Algebra Number Theory 19:8 (2025) 1581-1619 = arXiv:2203.10530v2, same numbering; locators arXiv
page / ANT page: §5.1 (setting, `X_α(V_F, H; f)`), Definitions 5.1.1, 5.1.2, **Theorem 5.1.3**,
Remark 5.1.4 (p. 30-31 / p. 1616); Proposition 3.3.1(b) (p. 20 / p. 1603); Lemma 2.12.2 (p. 16 / p.
1598); §5.2.1-5.2.2 (p. 32-33 / p. 1617); used in Theorem 7.11 through Proposition 7.10). -/
def H_BinyaminiKato (Ki : Type*) [NormedField Ki] [IsUltrametricDist Ki]
    [Algebra (RatFunc Fq) Ki] : Prop :=
  ∀ (N m : ℕ) (gs : Set (MvPowerSeries (Fin N ⊕ Fin m) Ki)), gs.Finite →
    (∀ g ∈ gs, MvPowerSeries.IsRestricted (fun _ => (1 : ℝ)) g) →
    IsOverFiniteKinf Fq Ki (coeffSet gs) →
    ∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (c₀ Nl : ℕ), ∀ α : Fin N → Ki, (∀ i, α i ∈ kinf Fq Ki) →
      (∀ i, ‖α i‖ ≤ 1) → ∀ Ht : ℝ, 1 ≤ Ht →
      ∃ pieces : Finset (Set (Fin m → Ki)), (pieces.card : ℝ) ≤ C * Ht ^ ε ∧
        {f : Fin m → Ki | (∀ i, ‖f i‖ ≤ 1) ∧ (∀ g ∈ gs, evalPS g (Sum.elim α f) = 0) ∧
          ∃ y : Fin m → RatFunc Fq, (∀ i, f i = algebraMap (RatFunc Fq) Ki (y i)) ∧
            multHeight Fq y ≤ Ht} ⊆ ⋃₀ (pieces : Set (Set (Fin m → Ki))) ∧
        ∀ P ∈ pieces, (P.Finite ∧ P.ncard ≤ c₀) ∨
          ∃ (b : ℕ) (Zs : Fin Nl → Set (Fin m → Ki)), 1 ≤ b ∧
            (∀ a, IsZarClosed (Zs a) ∧ varDim (Zs a) = (b : WithBot ℕ∞)) ∧
            ∀ p ∈ P, ∃ (a : Fin Nl) (𝔔 : Ideal (polydiscRing Ki (fun _ : Fin m => (1 : ℝ)))),
              𝔔.IsPrime ∧
              ringKrullDim (polydiscRing Ki (fun _ : Fin m => (1 : ℝ)) ⧸ 𝔔) = b ∧
              p ∈ anZero 𝔔 ∧
              anZero 𝔔 ⊆ {f | (∀ i, ‖f i‖ ≤ 1) ∧ ∀ g ∈ gs, evalPS g (Sum.elim α f) = 0} ∧
              MvPolynomial.zeroLocus Ki (MvPolynomial.vanishingIdeal Ki (anZero 𝔔)) = Zs a

end External

end

end ZilberPinkLowDim

end

-- From `DrinfeldZilberPinkLowDim.Infra.Sec5Basic`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

universe u v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Degree

variable (G : ProdModule Fq Kb)

/-- The coordinate ring `k̄[X] = k̄[y] / I(X)`. -/
abbrev coordRing {N : ℕ} (X : Set (Fin N → Kb)) : Type v :=
  MvPolynomial (Fin N) Kb ⧸ MvPolynomial.vanishingIdeal Kb X

/-- The function field `k̄(X)` (a field when `X` is irreducible). -/
abbrev funField {N : ℕ} (X : Set (Fin N → Kb)) : Type v := FractionRing (coordRing X)

/-- For irreducible `X` (recorded as a `Fact`), `k̄[X]` is a domain and `k̄(X)` a field. -/
instance coordRing_isDomain {N : ℕ} (X : Set (Fin N → Kb))
    [hX : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] : IsDomain (coordRing X) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr hX.out

/-- The image of a polynomial in `k̄(X)`. -/
def toFun {N : ℕ} (X : Set (Fin N → Kb)) (f : MvPolynomial (Fin N) Kb) : funField X :=
  algebraMap (coordRing X) (funField X) (Ideal.Quotient.mk _ f)

open Classical in
/-- The degree of the field extension `k̄(X) / k̄(f_i : i ∈ ι)`, inseparable part included, and `0`
if it is infinite (for `#ι = dim X` this is exactly the case where `f|_X : X → 𝔸^ι` is not
dominant), or if `X` is not irreducible. -/
def genDeg {N : ℕ} (X : Set (Fin N → Kb)) {ι : Type*} (f : ι → MvPolynomial (Fin N) Kb) : ℕ :=
  if h : (MvPolynomial.vanishingIdeal Kb X).IsPrime then
    haveI : IsDomain (coordRing X) := Ideal.Quotient.isDomain_iff_prime _ |>.mpr h
    Module.finrank (IntermediateField.adjoin Kb (Set.range fun i => toFun X (f i))) (funField X)
  else 0

/-- `dim X` as a natural number (`0` for the empty set). -/
def vdim {N : ℕ} (X : Set (Fin N → Kb)) : ℕ := ENat.toNat (WithBot.unbotD 0 (varDim X))

end Degree

section Divisors

variable {N : ℕ}

/-- The order `max(0, -v(f))` of the polar divisor `f^*(∞)` along a valuation `v`. -/
def ordP {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (f : K) : ℕ :=
  match v f with
  | ⊤ => 0
  | (z : ℤ) => (-z).toNat

/-- The order of `H` (the pullback of `𝒪_{ℙ^N}(1)`, represented by the hyperplane at infinity `y_0 =
0`) along `v`: `max(0, max_i -v(y_i))`. -/
def ordH (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (v : AddValuation (funField X) (WithTop ℤ)) : ℕ :=
  ⨆ i, ordP v (toFun X (MvPolynomial.X i))

/-- `v` is a discrete valuation of `k̄(X) / k̄`, normalized (value group `ℤ`). -/
def IsDiscVal (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (v : AddValuation (funField X) (WithTop ℤ)) : Prop :=
  (∀ c : Kb, c ≠ 0 → v (algebraMap Kb (funField X) c) = 0) ∧
    ∃ π : funField X, v π = ((1 : ℤ) : WithTop ℤ)

/-- The chart coordinates of the centre of `v` on the closure of the graph of `F` in `ℙ^N ×
(ℙ^1)^k`: the ratios `y_i / y_j` (with `y_0 = 1`) for an index `j` of minimal value, and for each
`k` whichever of `F_k`, `F_k^{-1}` has nonnegative value. -/
def chartSet (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {κ : Type*} (F : κ → funField X)
    (v : AddValuation (funField X) (WithTop ℤ)) : Set (funField X) :=
  {z | ∃ i j : Option (Fin N),
      (∀ l : Option (Fin N), v (l.elim 1 fun l => toFun X (MvPolynomial.X l)) ≥
        v (j.elim 1 fun j => toFun X (MvPolynomial.X j))) ∧
      z = (i.elim 1 fun i => toFun X (MvPolynomial.X i)) /
        (j.elim 1 fun j => toFun X (MvPolynomial.X j))} ∪
  {z | ∃ k, (z = F k ∨ z = (F k)⁻¹) ∧ 0 ≤ v z}

/-- **Prime divisors of the graph model** of `F : κ → k̄(X)`: normalized discrete valuations of
`k̄(X)/k̄` whose centre on the closure of the graph in `ℙ^N × (ℙ^1)^κ` has codimension one, i.e.
`dim X - 1` chart coordinates have algebraically independent residues. -/
def IsGraphDivisor (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {κ : Type*} (F : κ → funField X)
    (v : AddValuation (funField X) (WithTop ℤ)) : Prop :=
  IsDiscVal X v ∧ ∃ z : Fin (vdim X - 1) → funField X, (∀ i, z i ∈ chartSet X F v) ∧
    ∀ P : MvPolynomial (Fin (vdim X - 1)) Kb, P ≠ 0 →
      v (MvPolynomial.aeval z P) = 0

/-- `h^0(Y, 𝒪_Y(D))` for a Weil divisor `D` on the graph model of `F`, given by its orders `D v` at
the prime divisors: the dimension of `{f : div f + D ≥ 0}`. -/
def graphH0 (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {κ : Type*} (F : κ → funField X)
    (D : AddValuation (funField X) (WithTop ℤ) → ℤ) : ℕ :=
  Module.finrank Kb (Submodule.span Kb {f : funField X | ∀ v, IsGraphDivisor X F v →
    (((-D v : ℤ)) : WithTop ℤ) ≤ v f})

/-- **`∏_{j ∈ S} P_{m_j} · H^{d-|S|}`** on a graph model: the largest degree of `(f_{m_j})_{j ∈ S} ×
ℓ : X ⇢ 𝔸^{S} × 𝔸^{d - |S|}` over affine linear forms `ℓ = (ℓ_1, …)` (`ℓ_i(y) = ∑_k a_{ik} y_k +
a_{i0}`); this is the generic value, i.e. the intersection number (projection formula). -/
def interPH (X : Set (Fin N → Kb)) {ι : Type*} (f : ι → MvPolynomial (Fin N) Kb)
    (S : Set ι) : ℕ∞ :=
  ⨆ (ℓ : Fin (vdim X - Nat.card S) → Option (Fin N) → Kb),
    (genDeg X (Sum.elim (fun j : S => f j) fun i =>
      MvPolynomial.C (ℓ i none) + ∑ k, MvPolynomial.C (ℓ i (some k)) * MvPolynomial.X k) : ℕ∞)

end Divisors

end

end ZilberPinkLowDim.Sec5

end

-- From `DrinfeldZilberPinkLowDim.Infra.SiuDef`.

section

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

universe v

namespace ZilberPinkLowDim

namespace SiuHyp

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5

noncomputable section

variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb]

/-- **Siu's inequality on graph models** (Cutkosky, J. Algebra Appl. 14 (2015), Proposition 5.4,
with the volume a limit; specialised as in the module docstring). -/
def H_Siu : Prop :=
  ∀ (N : ℕ) (X : Set (Fin N → Kb)) [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime],
    IsIrred X → 1 ≤ vdim X →
    ∀ (f : Fin (vdim X) → MvPolynomial (Fin N) Kb), (∀ j, interPH X f {j}ᶜ ≠ ⊤) →
    ∀ (a b : ℕ), 1 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ((a : ℝ) ^ vdim X * genDeg X f -
          (a : ℝ) ^ (vdim X - 1) * b * ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) - δ) *
          (m : ℝ) ^ vdim X ≤
        graphH0 X (fun j => toFun X (f j))
          (fun v => (m : ℤ) * ((a : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
            (b : ℤ) * (ordH X v : ℤ)))

end

end SiuHyp

end ZilberPinkLowDim

end
