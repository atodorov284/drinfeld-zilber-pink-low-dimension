module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.Infra.Sec5AbsE
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.NumberTheory.Height.Basic
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Section 5 infrastructure: completions, normalized degree, positivity, graph divisors

Task ZL-19 preparation (`goals/zilber-pink-low-dim/STATEMENTS.md`, section 3 and wave 3). This file
provides the objects that the deferred statements of manuscript Section 5 (*Bounded height*) need,
in the lightest setting that supports the manuscript's arguments. The draft statements are in
`ZilberPinkLowDim.StatementSec5Draft`.

## Choice of setting

* **Completions `E_{λ,∞}`.** `absE` (Defs) is the absolute value `|N_{E/k}(x)|^{1/[E:k]}` of the
  unique place `∞_λ` of `E_λ` above `∞`. It is bundled as an `AbsoluteValue` (`absEAbv`) and
  `E_{λ,∞}` is Mathlib's completion `AbsoluteValue.Completion` (`Einf`). The ultrametric
  inequality `absE_add_le` of `absE` (it needs that `∞` has a unique place above it in `E_λ`,
  \cite[Section~4.7]{goss-1996-basic-structures}) is proved in `ZilberPinkLowDim.Infra.Sec5AbsE`. `O_{λ,∞}` is the closed unit ball. A matrix
  over `O_{λ,∞}` has reduction of rank `s` over `𝔽_λ` iff one of its `s × s` minors is a unit of
  `O_{λ,∞}`, i.e. has norm `1`; this is how `Reg_s(λ)` is written (`IsRegMat`), with no residue
  fields.
* **Block data.** Section 5 works on `G'` and on sub-products and images `X_B ⊆ G''`
  (`lem:twoineq`(b), `lem:hahn`, `thm:posn1`). All degree notions are therefore defined for a
  subvariety `X ⊆ 𝔸^N` together with a block map `β : Fin N → Fin ℓ` (coordinate `i` carries the
  module `ψ_{β i}`). For `G'` itself `β = G.cd.cls`.
* **Normalized degree.** `Δ(𝐦)` is the degree of `k̄(X)` over `k̄(f_{m_1}, …, f_{m_d})`
  (`genDeg`, a `finrank`, which is `0` exactly when the map is not dominant, since then the
  extension is transcendental). Rows over `B_λ` are vectors of differentials in `R_λ = B_λ`; the
  endomorphism with a given differential is `endoOf` (unique in generic characteristic).
  `δ_X` on rows over `E_λ` clears denominators by `a_j ∈ A ∖ 0` (`deltaE`), and its continuous
  extension to rows over `E_{λ,∞}` is the limit along the dense embedding (`deltaExt`); that the
  limit exists and is continuous is `prop:continuity`.
* **Divisors on graph models.** A graph model `Y` is normal and projective with function field
  `k̄(X)`, so a Cartier divisor pulled back from `ℙ^n × (ℙ^1)^k` is determined by its orders along
  the discrete valuations of `k̄(X)/k̄`; effectivity of such a divisor is nonnegativity of these
  orders at every valuation (an effective Cartier divisor has nonnegative order at every valuation
  centred on `Y`, and every valuation has a centre on the projective `Y`). `ordP v f_b =
  max(0, -v(f_b))` and `ordH v = max(0, max_i -v(y_i))` are the orders of `P_b` and `H`
  (`H` represented by the hyperplane at infinity). The prime divisors of `Y` are the discrete
  valuations whose centre on the closure of the graph has codimension one (Krull-Akizuki),
  written without residue fields in `IsGraphDivisor`. Riemann-Roch spaces and bigness are
  `graphH0`, `IsBigGraph`.
* **Intersection numbers with `H`.** All divisors in Section 5 are base point free and pulled
  back from `ℙ^n × (ℙ^1)^k`, so `∏_{j ∈ S} P_{m_j} · H^{d-|S|}` is the degree of
  `(f_{m_S}, ℓ) : X ⇢ 𝔸^d` for `d - |S|` general affine linear forms `ℓ` (projection formula).
  `interPH` takes the supremum over all `ℓ`, which equals the generic value (a special choice can
  only lose points at infinity or become non-dominant). This identification is the proof
  obligation `interPH_eq_generic` of the intersection-theory leaf, not a definition.
* **Heights.** `projHeight` is the absolute logarithmic height `h_{ℙ^n}(1 : y_1 : ⋯ : y_N)`
  with the normalization of `ZilberPink.Infra.FFHeight.stdHeight` (`h(T) = log q`), so that
  `stdHeight x = projHeight ![x]` up to the convention `h(y) = h_{ℙ^1}(1 : y)`.

## Status

Definitions only; the absolute value lemmas (`absE_nonneg`, `absE_eq_zero_iff`, `absE_mul`,
`absE_add_le`) are in `ZilberPinkLowDim.Infra.Sec5AbsE`. No `sorry`.
-/

universe u v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## 1. The absolute value of `E_λ` and the completion `E_{λ,∞}` (`ssec:normalized`) -/

section Completion

variable (G : ProdModule Fq Kb)

/-- The absolute value `|·|` of `E_λ` (`ssec:normalized`), extending `|·|_∞` with `|θ| = q`. -/
def absEAbv (lam : Fin G.cd.ℓ) : AbsoluteValue (G.E lam) ℝ where
  toFun x := absE (G.E lam) (x : Kb)
  map_mul' x y := absE_mul (G.E lam) x y
  nonneg' x := absE_nonneg _ _
  eq_zero' x := absE_eq_zero_iff _ x
  add_le' x y := (absE_add_le G lam x y).trans
    (max_le_add_of_nonneg (absE_nonneg _ _) (absE_nonneg _ _))

/-- The completion `E_{λ,∞}` of `E_λ` at `∞_λ`. -/
abbrev Einf (lam : Fin G.cd.ℓ) : Type v := (absEAbv G lam).Completion

/-- The dense embedding `E_λ → E_{λ,∞}`. -/
def coeE {lam : Fin G.cd.ℓ} (x : G.E lam) : Einf G lam :=
  ((WithAbs.toAbs (absEAbv G lam) x : WithAbs (absEAbv G lam)) : (absEAbv G lam).Completion)

/-- `x ∈ O_{λ,∞}`, the valuation ring of `E_{λ,∞}` (closed unit ball). -/
def InO {lam : Fin G.cd.ℓ} (x : Einf G lam) : Prop := ‖x‖ ≤ 1

/-- The integral closure `B_λ` of `A` in `E_λ`. -/
def intE (lam : Fin G.cd.ℓ) : Set (G.E lam) :=
  {x | (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem (x : Kb)}

/-- **`Reg_s(λ)`** (`sec:height`, "Regular matrices and positivity"): `Ψ ∈ Mat_{s × I}(O_{λ,∞})`
whose reduction modulo the maximal ideal has rank `s` over `𝔽_λ`; equivalently all entries lie in
`O_{λ,∞}` and some `s × s` minor is a unit of `O_{λ,∞}` (norm `1`). -/
def IsRegMat {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type*} [Fintype ι] (Ψ : Fin s → ι → Einf G lam) :
    Prop :=
  (∀ i j, ‖Ψ i j‖ ≤ 1) ∧ ∃ e : Fin s ↪ ι, ‖(Matrix.of fun a b => Ψ a (e b)).det‖ = 1

end Completion

/-! ## 2. Block data, rows and splits -/

section Blocks

variable (G : ProdModule Fq Kb)

/-- The coordinates of block `λ` for the block map `β`. -/
abbrev BIdx {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam : Fin G.cd.ℓ) : Type := {i : Fin N // β i = lam}

/-- A split of `s` (`sec:height`): `S = (s_λ)` with `∑ s_λ = s` and `s_λ ≤ n_λ`. -/
def IsSplit {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (s : ℕ) (S : Fin G.cd.ℓ → ℕ) : Prop :=
  ∑ lam, S lam = s ∧ ∀ lam, S lam ≤ Fintype.card (BIdx G β lam)

/-- A blockwise matrix of type `S` over the `E_{λ,∞}`: `s_λ` rows of length `n_λ` in block `λ`. -/
abbrev BMat {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (S : Fin G.cd.ℓ → ℕ) : Type v :=
  ∀ lam, Fin (S lam) → BIdx G β lam → Einf G lam

/-- `Ψ ∈ Reg_S = ∏_λ Reg_{s_λ}(λ)`. -/
def IsReg {N : ℕ} {β : Fin N → Fin G.cd.ℓ} {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G β S) : Prop :=
  ∀ lam, IsRegMat G (Ψ lam)

/-- The endomorphism `ψ_{λ,x}` of `ψ_λ` with differential `x ∈ R_λ` (unique, since the
characteristic is generic). Junk if `x ∉ R_λ`. -/
def endoOf (lam : Fin G.cd.ℓ) (x : Kb) : ℕ → Kb :=
  Classical.epsilon fun b => IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b ∧ b 0 = x

/-- The additive polynomial `f_c = ∑_{j ∈ λ} ψ_{λ, c_j}(y_j)` of a row `c ∈ R_λ^{n_λ}`, given
by its differentials. -/
def rowPolyB {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ} (c : BIdx G β lam → Kb) :
    MvPolynomial (Fin N) Kb :=
  ∑ j, ∑ᶠ e : ℕ, MvPolynomial.C (endoOf G lam (c j) e) * MvPolynomial.X j.1 ^ (Fintype.card Fq ^ e)

/-- `f_c(y)` for a row given by differentials. -/
def rowEvalB {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ} (c : BIdx G β lam → Kb)
    (y : Fin N → Kb) : Kb :=
  MvPolynomial.eval y (rowPolyB G β c)

/-- `w(b) = |b|^{r_λ} = deg f_b` for a row `b` with entries in `R_λ`: `q` to the largest
`τ`-degree of the endomorphisms `ψ_{λ, b_j}`. -/
def rowW {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ} (c : BIdx G β lam → Kb) : ℕ :=
  Fintype.card Fq ^ (⨆ j, sSup {e : ℕ | endoOf G lam (c j) e ≠ 0})

/-- `|a|^{r_λ} = q^{r_λ deg a}` for `a ∈ A`. -/
def absApow (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : ℝ :=
  (Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * a.natDegree)

/-- `|b| = max_j |b_j|` for a row over `E_{λ,∞}`. -/
def rowNorm {ι : Type*} [Fintype ι] {lam : Fin G.cd.ℓ} (b : ι → Einf G lam) : ℝ := ⨆ j, ‖b j‖

end Blocks

/-! ## 3. Function fields and the normalized degree (`sec:height`, "The normalized degree") -/

section Degree

variable (G : ProdModule Fq Kb)

/-- **`Δ(𝐦)`** (`sec:height`): for rows `m_j ∈ R_{λ(j)}^{n_{λ(j)}}` (given by differentials), the
degree of `k̄(X) / k̄(f_{m_1}, …, f_{m_d})`, and `0` if `f_𝐦|_X` is not dominant. -/
def normDeg {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {ι : Type*}
    (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → Kb) : ℕ :=
  genDeg X fun j => rowPolyB G β (m j)

/-- `a = (a_j)` clears the denominators of the rows `m_j` over `E_λ`: `a_j ∈ A ∖ 0` and
`a_j m_j ∈ R_{λ(j)}^{n_{λ(j)}}`. -/
def IsClearing {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {ι : Type*} (blk : ι → Fin G.cd.ℓ)
    (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) (a : ι → Polynomial Fq) : Prop :=
  ∀ j, a j ≠ 0 ∧ ∀ i, polyToK (a j) * (m j i : Kb) ∈ endDiffs (G.cd.ψ (blk j))

/-- **`δ_X(𝐦)`** for rows over the fields `E_λ` (`sec:height`, after `lem:polar`):
`Δ((a_j m_j)_j) / ∏_j |a_j|^{r_{λ(j)}}` for any clearing `a`; independent of `a` by
`lem:polar`. -/
def deltaE {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {ι : Type*} [Fintype ι]
    (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) : ℝ :=
  let a := Classical.epsilon (IsClearing G β blk m)
  (normDeg G β X blk (fun j i => polyToK (a j) * (m j i : Kb)) : ℝ) /
    ∏ j, absApow G (blk j) (a j)

/-- Rows over `E_λ` as rows over `E_{λ,∞}`. -/
def coeRows {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {ι : Type*} (blk : ι → Fin G.cd.ℓ)
    (m : ∀ j, BIdx G β (blk j) → G.E (blk j)) : ∀ j, BIdx G β (blk j) → Einf G (blk j) :=
  fun j i => coeE G (m j i)

/-- **`δ_X` on rows over the `E_{λ,∞}`**: the limit of `δ_X` along rows over the `E_λ`
(`prop:continuity` shows that it exists, is continuous and extends `deltaE`). -/
def deltaExt {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {ι : Type*} [Fintype ι]
    (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → Einf G (blk j)) : ℝ :=
  Filter.limUnder (Filter.comap (coeRows G β blk) (nhds m)) (deltaE G β X blk)

/-- **`δ^{(S)}_X(Ψ)`** (`sec:height`): the maximum of `δ_X` over the choices of `d` of the `s`
rows of `Ψ`. -/
def deltaS {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (d : ℕ)
    {S : Fin G.cd.ℓ → ℕ} (Ψ : BMat G β S) : ℝ :=
  ⨆ J : {J : Finset (Σ lam, Fin (S lam)) // J.card = d},
    deltaExt G β X (ι := J.1) (fun j => j.1.1) (fun j => Ψ j.1.1 j.1.2)

/-- `δ^{(S)}_X` with `d = dim X`. -/
def deltaSX {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) {S : Fin G.cd.ℓ → ℕ}
    (Ψ : BMat G β S) : ℝ :=
  deltaS G β X (vdim X) Ψ

end Degree

/-! ## 4. Alternative (i)_s and `Pos(X, s)` (`sec:height`) -/

section Pos

variable (G : ProdModule Fq Kb)

/-- **Alternative (i)_s** with the special subgroup `H = H_R`:
`dim_p (X ∩ (p + H)) ≥ max(1, s + dim H - n + 1)` for every `p ∈ X` (the local dimension at `p`
is the largest dimension of an irreducible `W` with `p ∈ W ⊆ X ∩ (p + H)`). -/
def AltIWith (X : Set (Fin G.n → Kb)) (s : ℕ) (R : G.RelSys) : Prop :=
  ∀ p ∈ X, ∃ W : Set (Fin G.n → Kb), IsIrred W ∧ p ∈ W ∧
    W ⊆ X ∩ transl p (R.specialSet Kb) ∧ 1 ≤ varDim W ∧
    (((s + R.dim + 1 : ℕ) : WithBot ℕ∞) ≤ varDim W + (G.n : WithBot ℕ∞))

/-- Alternative (i)_s for some special subgroup. -/
def AltI (X : Set (Fin G.n → Kb)) (s : ℕ) : Prop := ∃ R : G.RelSys, AltIWith G X s R

/-- **`Pos(X, s)`**: `X` satisfies (i)_s, or `δ^{(S)}_X > 0` on `Reg_S` for every split `S` of
`s`. -/
def Pos (X : Set (Fin G.n → Kb)) (s : ℕ) : Prop :=
  AltI G X s ∨ ∀ S : Fin G.cd.ℓ → ℕ, IsSplit G G.cd.cls s S →
    ∀ Ψ : BMat G G.cd.cls S, IsReg G Ψ → 0 < deltaSX G G.cd.cls X Ψ

end Pos

/-! ## 5. Divisors on graph models (`sec:height`, `lem:polar`, `lem:siu`) -/

section Divisors

variable {N : ℕ}

/-- `D` is big on the graph model of `F`: `h^0(m D) ≥ c m^{dim X}` for all sufficiently large
multiples `m = k m₀`, `k ≥ k₀`, of some `m₀ ≥ 1`
(\cite[Lemma~2.2.3 and Definition~2.2.1]{lazarsfeld-2004-positivity-i}; eventual form since the
second freeze, AUDIT2 §1.2: Siu's criterion gives only large multiples). For a
`ℚ`-divisor the multiples are taken with `m₀ D` integral; here `D` is given as `D₀ / m₀`
through `Dm : ℕ → divisor`, `Dm m = m D` for `m₀ ∣ m`. -/
def IsBigGraph (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {κ : Type*} (F : κ → funField X) (m₀ : ℕ)
    (Dm : ℕ → AddValuation (funField X) (WithTop ℤ) → ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    c * ((k * m₀ : ℕ) : ℝ) ^ vdim X ≤ graphH0 X F (Dm (k * m₀))

end Divisors

/-! ## 6. The projective height (`ssec:heights`) -/

section ProjHeight

open TauCeti Height IntermediateField Module ZilberPink.Infra.FFHeight

variable {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K]
  [IsScalarTower k F K]

open Classical in
/-- The absolute logarithmic projective height `h_{ℙ^N}(1 : y_1 : ⋯ : y_N)` relative to the
function field `F / k` and the base `c`: `h_{L}((1, y)) / [L : F]` for `L = F(y)`, and `0` if some
`y_i` is not algebraic over `F`. -/
def absProjHeight (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c) {N : ℕ} (y : Fin N → K) : ℝ :=
  if h : ∀ i, IsAlgebraic F (y i) then
    haveI : FiniteDimensional F (adjoin F (Set.range y)) :=
      finiteDimensional_adjoin (fun x ⟨i, hi⟩ => hi ▸ (h i).isIntegral)
    @logHeight (adjoin F (Set.range y)) _
        (admissibleAbsValues (hF.finite_extension (E := adjoin F (Set.range y))) c hc)
        (Option (Fin N))
        (fun o => o.elim 1 fun i => ⟨y i, subset_adjoin F _ ⟨i, rfl⟩⟩) /
      finrank F (adjoin F (Set.range y))
  else 0

variable (Fq) in
/-- `h_{ℙ^N}(1 : y)` on `k̄`, with the normalization of `stdHeight` (`h(T) = log q`). -/
def projHeight {N : ℕ} (y : Fin N → Kb) : ℝ :=
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  absProjHeight (IsFunctionField.ratFunc Fq) (Fintype.card Fq) (one_lt_card Fq) y

end ProjHeight

end

end ZilberPinkLowDim.Sec5
