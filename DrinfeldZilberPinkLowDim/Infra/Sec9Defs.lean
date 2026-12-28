module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Infra.Hasse
public import DrinfeldZilberPinkLowDim.Infra.UltraHeight
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 9 (Mordell-Lang for curves): definitions of the draft statements

The definitions used by the frozen Section 9 draft statements (`StatementSec9Draft.lean`), moved
here unchanged (same namespace `ZilberPinkLowDim.Sec9Draft`, same names, same variable lines) on
2026-12-28 so that the proofs can use them without importing the sorried draft statements. The
encoding decisions are documented in `StatementSec9Draft.lean`, which imports this file and keeps
only the frozen statements.
-/

universe u v w

namespace ZilberPinkLowDim.Sec9Draft

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink Filter
open scoped ENNReal Topology

noncomputable section

/-! ## A. Objects of `sec:ML` -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)

/-- `ψ_a ∈ k̄{τ} ⊆ k̄((τ^{-1}))`. -/
def psiSkew (ψ : DrinfeldData Fq Kb) (a : Polynomial Fq) : Lk (Kb := Kb) p w :=
  skewOf (twOfAdd (phiAG ψ a))

variable (Fq) in
/-- `σ` has Weil degree `d`: it acts on `𝔽̄_q` as `x ↦ x^{q^d}`. -/
def IsWeilDeg {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (d : ℤ) : Prop :=
  ∀ x : Kb, (∃ j : ℕ, 0 < j ∧ x ^ (Fintype.card Fq ^ j) = x) → σ x = twistPow Fq d x

section Embed

variable (F : Type*) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]

/-- `F((τ_0^{-1}))`, `τ_0` the `p`-Frobenius. -/
abbrev LF : Type _ := SkewLaurent (frobeniusEquiv F p : RingAut F)

/-- The embedding `k̄((τ^{-1})) → F((τ_0^{-1}))`, `a τ^m ↦ a τ_0^{wm}` ("exponents of `τ` are `w`
times exponents of `τ_0`"). -/
def embedL (f : Lk (Kb := Kb) p w) : LF p F :=
  skewOf fun n : ℤ => if (w : ℤ) ∣ n then algebraMap Kb F (f.coeff (n / w)) else 0

end Embed

/-! ### Hasse derivatives (`lem:hasse`, `lem:hasseheight`) -/

section Hasse

variable (K : IntermediateField (RatFunc Fq) Kb)

/-- `K^sep`, the separable closure of `K` in `k̄`. -/
abbrev Ksep : IntermediateField K Kb := separableClosure K Kb

variable (Fq) in
/-- `t_0 ∈ K` is a separating transcendental element: transcendental over `𝔽_q` and `K` separable
algebraic over `𝔽_q(t_0)`. -/
def IsSeparating (t₀ : Kb) : Prop :=
  t₀ ∈ K ∧ Transcendental (Subfield.closure (Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x

/-- `x ∈ K` has poles only in the finite set `S` of places of `K` (places = valuation subrings
`≠ ⊤`). -/
def PolesIn (S : Finset (ValuationSubring K)) (x : K) : Prop :=
  ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → x ∈ O

/-- `D^{(ν)}` of an element of `K`, as an element of `k̄`. -/
def hasseK (D : HasseStr ℤ (Ksep K)) (ν : ℕ) (x : K) : Kb :=
  (D.hasse ν (algebraMap K (Ksep K) x) : Kb)

end Hasse

/-! ### The ultrapower (`ssec:ultra`) -/

section Ultra

variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- `𝒦 = (k̄)^*`. -/
abbrev Kst : Type v := UPow Kb U

/-- `𝔥` on `𝒦`, built from the absolute height. -/
def hgt (x : Kst (Kb := Kb) U) : ℝ≥0∞ := frakH (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U x

/-- `𝕃`-type series over `𝒦` (`τ_0` the `p`-Frobenius). -/
abbrev LL : Type v := LF p (Kst (Kb := Kb) U)

/-- `x^{q^k}` in `𝒦`, `k ∈ ℤ`. -/
def qz (k : ℤ) (x : Kst (Kb := Kb) U) : Kst (Kb := Kb) U := ((qFrob (Kb := Kst (Kb := Kb) U) p w) ^ k) x

/-- The diagonal embedding. -/
abbrev dg (c : Kb) : Kst (Kb := Kb) U := diag U c

/-- The standing assumptions on `U`, `M_n`: `U` nonprincipal, `M_n > 0`, `M_n → ∞`. -/
def UltraSetting : Prop :=
  (U : Filter ℕ) ≤ cofinite ∧ (∀ n, 0 < M n) ∧ Tendsto M atTop atTop

/-- Hasse derivatives of elements of `k̄` lying in `K^sep` (`0` elsewhere). -/
def hasseKb (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K)) (ν : ℕ) (y : Kb) :
    Kb := by
  classical
  exact if h : y ∈ Ksep K then (D.hasse ν ⟨y, h⟩ : Kb) else 0

/-- `C^*`: elements of `(K^sep)^*` killed by every fixed `D^{(ν)}`, `ν > 0`, componentwise. -/
def Cstar (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K)) :
    Set (Kst (Kb := Kb) U) :=
  {x | ∃ a : ℕ → Kb, x = Ultraproduct.mk U _ a ∧ (∀ᶠ n in (U : Filter ℕ), a n ∈ Ksep K) ∧
    ∀ ν : ℕ, 0 < ν → ∀ᶠ n in (U : Filter ℕ), hasseKb K D ν (a n) = 0}

/-- `𝓛 = K^sep C^*` (diagonal `K^sep`). -/
def frakL (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K)) :
    Subfield (Kst (Kb := Kb) U) :=
  Subfield.closure ((dg U '' (Ksep K : Set Kb)) ∪ Cstar U K D)

/-- `σL` is the extension `σ ⊗ 1` of `σ ∈ Gal(K^sep/K)` to `𝓛`: it fixes `C^*` and acts as `σ` on
the diagonal `K^sep`. -/
def IsSigmaExt (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))
    (σ : Kb ≃ₐ[K] Kb) (σL : frakL U K D ≃+* frakL U K D) : Prop :=
  (∀ y : frakL U K D, (y : Kst (Kb := Kb) U) ∈ Cstar U K D → σL y = y) ∧
    ∀ y : frakL U K D, ∀ c ∈ Ksep K, (y : Kst (Kb := Kb) U) = dg U c →
      (σL y : Kst (Kb := Kb) U) = dg U (σ c)

variable (G : ProdModule Fq Kb)

/-- `u_{j,N} = ∑_{a,i ≥ 0, a+i ≤ N} z_{j,-i} c_{j,a}^{q^{-i}} Y_j^{q^{-a-i}}`, and with
`z_{j,-i}` replaced by `σ(z_{j,-i})` (`σ ⊗ 1` applied to `u_{j,N}`). -/
def uTrunc {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (z : Fin G.n → ℤ → Kb)
    (c : Fin G.n → ℕ → Kst (Kb := Kb) U) (Y : Fin G.n → Kst (Kb := Kb) U) (j : Fin G.n) (N : ℕ) :
    Kst (Kb := Kb) U :=
  ∑ a ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (N + 1 - a),
    dg U (σ (z j (-(i : ℤ)))) * qz p w U (-(i : ℤ)) (c j a) * qz p w U (-((a + i : ℕ) : ℤ)) (Y j)

/-- The conclusions (i)-(iii) of `lem:truncML` for data `Y_j`, `c_{j,a}`, as a predicate (so that
`lem:smallheight` and `lem:stabilizer` can assume them). `z = (Z_{λ(j)})_j`, `x_j ∈ Λ_j^*`. -/
def TruncML (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (x : Fin G.n → Kst (Kb := Kb) U)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U) : Prop :=
  let z : Fin G.n → ℤ → Kb := fun j => Zc (G.cd.cls j)
  let u : Fin G.n → ℕ → Kst (Kb := Kb) U := fun j N => uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) z c Y j N
  -- data
  (∀ j, Y j ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (Y j) < ⊤) ∧
  (∀ j a, c j a ∈ upowOf U (Ksep K : Set Kb) ∧ hgt (Fq := Fq) U M (c j a) = 0) ∧
  -- (i)
  (∀ j N, u j N ∈ upowOf U (K : Set Kb) ∧ x j - u j N ∈ upowOf U (K : Set Kb)) ∧
  (∃ S : Finset (ValuationSubring K),
    (∀ O : ValuationSubring K, O ≠ ⊤ →
      (⟨algebraMap (RatFunc Fq) Kb RatFunc.X, K.algebraMap_mem RatFunc.X⟩ : K) ∉ O → O ∈ S) ∧
    ∀ j N, x j - u j N ∈ upowOf U {y : Kb | ∃ hy : y ∈ K, PolesIn K S ⟨y, hy⟩}) ∧
  (∀ j N, hgt (Fq := Fq) U M (x j - u j N) ≤
    hgt (Fq := Fq) U M (Y j) * ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ / ((Fintype.card Fq : ℝ≥0∞) - 1)) ∧
  -- (ii)
  (∀ j a i, qz p w U (-(i : ℤ)) (c j a) ∈ Cstar U K D) ∧
  (∀ j (e : ℕ), qz p w U (-(e : ℤ)) (Y j) ∈ Cstar U K D) ∧
  (∀ j N, ∃ γ : ℕ → Kst (Kb := Kb) U, (∀ i, γ i ∈ Cstar U K D) ∧
    u j N = ∑ i ∈ Finset.range (N + 1), γ i * dg U (z j (-(i : ℤ)))) ∧
  -- (iii)
  ∀ σ : Kb ≃ₐ[K] Kb, IsWeilDeg Fq σ 0 →
    (∀ j N, hgt (Fq := Fq) U M (uTrunc p w U G σ z c Y j N) < ⊤) ∧
    ∀ j, TendstoInCompletion (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
      (fun N => uTrunc p w U G σ z c Y j N)
      (fun _ : Fin 1 => embedL p w (Kst (Kb := Kb) U) (rho p w (z j) σ 0)) (fun _ => x j)

/-- `Λ ⊆ K` is a finitely generated `A`-module for the action of `ψ`. -/
def IsFGPsiModuleIn (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) (Λ : Set Kb) :
    Prop :=
  Λ ⊆ K ∧ IsPsiModule ψ Λ ∧ ∃ S : Finset Kb, Λ = psiSpan ψ S

/-! #### Polynomial spaces (`lem:smallheight`, `lem:stabilizer`) -/

/-- `P(X, 𝒜) ↦ P(X + v, 𝒜)` on `𝒲(𝒦)`. -/
def translV {g t : ℕ} (v : Fin g → Kst (Kb := Kb) U) :
    MvPolynomial (Fin g ⊕ Fin t) (Kst (Kb := Kb) U) →ₐ[Kst (Kb := Kb) U]
      MvPolynomial (Fin g ⊕ Fin t) (Kst (Kb := Kb) U) :=
  MvPolynomial.aeval (Sum.elim (fun j => MvPolynomial.X (Sum.inl j) + MvPolynomial.C (v j))
    (fun k => MvPolynomial.X (Sum.inr k)))

/-- `{P ∈ 𝒲(L) : P(y, a) = 0}`, `𝒲` = polynomials of total degree `≤ d'` in `(X, 𝒜)`, for a
subfield `L ⊆ 𝒦`. With `y = x` this is `I`, with `y = s_N` it is `I_N = T_{u_N} I`. -/
def idealW {g t : ℕ} (L : Subfield (Kst (Kb := Kb) U)) (d' : ℕ) (y : Fin g → Kst (Kb := Kb) U)
    (a : Fin t → Kst (Kb := Kb) U) : Submodule L (MvPolynomial (Fin g ⊕ Fin t) L) :=
  MvPolynomial.restrictTotalDegree (Fin g ⊕ Fin t) L d' ⊓
    LinearMap.ker (MvPolynomial.aeval (R := L) (Sum.elim y a)).toLinearMap

/-- `B` is the reduced echelon basis of the `L`-span of `S` for the monomial numbering `num`: the
pivot of `b` is its first monomial, with coefficient `1`, and the other basis vectors vanish at
it. -/
def IsRedEchelon {σv : Type*} (L : Subfield (Kst (Kb := Kb) U)) (num : (σv →₀ ℕ) → ℕ)
    (S : Set (MvPolynomial σv L)) (B : Finset (MvPolynomial σv L)) : Prop :=
  Submodule.span L (B : Set (MvPolynomial σv L)) = Submodule.span L S ∧
  ∃ piv : MvPolynomial σv L → (σv →₀ ℕ), Set.InjOn piv B ∧ ∀ b ∈ B,
    b.coeff (piv b) = 1 ∧ (∀ b' ∈ B, b' ≠ b → b'.coeff (piv b) = 0) ∧
    ∀ m ∈ b.support, num (piv b) ≤ num m

/-- The echelon coordinates of the span of `S`. -/
def echelonCoords {σv : Type*} (L : Subfield (Kst (Kb := Kb) U)) (num : (σv →₀ ℕ) → ℕ)
    (S : Set (MvPolynomial σv L)) : Set (Kst (Kb := Kb) U) :=
  {e | ∃ B, IsRedEchelon U L num S B ∧ ∃ b ∈ B, ∃ m, e = (b.coeff m : Kst (Kb := Kb) U)}

/-- `Q(v) = ∑_k Q_k v^{p^k}` for `Q ∈ 𝒦{τ_0}` (finitely many terms). -/
def addEval (Q : LL p U (Kb := Kb)) (y : Kst (Kb := Kb) U) : Kst (Kb := Kb) U :=
  ∑ᶠ k : ℕ, Q.coeff k * y ^ (p ^ k)

end Ultra

end

end ZilberPinkLowDim.Sec9Draft
