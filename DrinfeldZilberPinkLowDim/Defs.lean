module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.ZilberPink.GeometricDefs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Zilber-Pink for Drinfeld modules in low dimension: definitions (FROZEN 2026-12-25)

Goal document: `goals/zilber-pink-low-dim/README.md`; label table, dependencies and task split:
`goals/zilber-pink-low-dim/STATEMENTS.md`. Manuscript: *The Zilber-Pink Conjecture for Drinfeld
Modules in Low Dimension* (`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`,
preprint v1, commit `0363a53`). Statements: `ZilberPinkLowDim.Statement`.

**FROZEN** (interface freeze 2026-12-25, after `goals/zilber-pink-low-dim/AUDIT1.md`; changes need an
owner row in the README review log). Freeze changes: `H_BinyaminiKato` replaced by the audit's form
(AUDIT1 §2.4, with `anZero`), `H_Zywina = H_ZywinaOpen ∧ H_ZywinaFrob` (AUDIT1 §3.5, with
`intClosure`, `IsIntegralPrime`, `IsIntAt`, `IsZeroAt`, `IsArithFrobAt`), locators completed.
Second freeze 2026-12-26 (owner decisions on `goals/zilber-pink-low-dim/AUDIT2.md` §4):
`H_Zywina = H_ZywinaOpen ∧ H_ZywinaFrob ∧ H_ZywinaNorm`, with `H_ZywinaNorm` and its helpers
(`qFrob`, `skewOf`, `Lk`, `addSkew`, `rho`, `frakD`, `endOf`, `resO`, section 6b) moved here from
`StatementSec9Draft.lean` and `Infra/TwistedBridge.lean`.
2026-12-26 (owner authorization, opus-zpl-s9p): `H_ZywinaNorm` gains a first conjunct, the centre
part of Zywina Lemma 2.2(ii) (`Z(𝔇) = ψ'(E_∞)`, as the `τ^{-1}`-adic closure of `ψ'(E)`), verified
against arXiv:1110.4098v1, p. 9.
2026-12-26 (user-approved, opus-zpl-dropfrob): the conjunct `H_ZywinaFrob`, unused by every proof
(audit `research/investigations/INV-20261226-zpl-hypaudit-4e83d7fb`), is dropped, so
`H_Zywina = H_ZywinaOpen ∧ H_ZywinaNorm` and all statements become strictly stronger. Its helpers
`intClosure`, `IsIntegralPrime`, `IsIntAt`, `IsZeroAt`, `IsArithFrobAt` had no other use and are
deleted.

## Reused definitions (not redefined here)

* `WeakZilberPink.ProdModule` (products `G = φ_1 × ⋯ × φ_n` over `Kb = k̄` with normalization and
  class data), `RelSys` (`E`-rational subspaces), `RelSys.specialSet` (special subgroups `H_L`),
  `IsZarClosed`, `IsIrred`, `varDim`, `IsComponentOf`, `transl`, `IsAlgSubgroup`,
  `IsConnAlgSubgroup`, `IsSubModule`, `Phi` (the action `Φ_a`), `IsWeaklySpecial`,
  `RelSys.IsClosureOf` (`J_W`), `closureDim` (`dim J_W`), `IsWeaklyOptimal`, `expPt` (`e_G`).
* `ZilberPink.IsTorsion`, `IsSpecialVar` (special subvarieties `t + H`), `IsAtypical`,
  `IsMaxAtypical` (relative to a special `Q ⊇ V`, exactly as in `sec:intro`), `ZPConj` (all frozen),
  and the `ZilberPink.specialDim` (`dim ⟨W⟩`), `IsOptimal`, `optimalSet` (`Opt(V)`),
  `optimalPoints` (`Opt_0(V)`) of `ZilberPink.GeometricDefs` (these four are frozen in place).
* `ZilberPink.Infra.FFHeight.canHeight`, `canHeightProd` (Denis's canonical height, sorry-free
  definitions). The manuscript's `h` is the absolute logarithmic Weil height; `stdHeight` differs
  from it by a positive constant factor, which does not affect any statement here (all height
  statements are boundedness statements).
* `DenisAxSchanuel.DrinfeldData`, `IsMorphG`, `endDiffs` (`R_φ = End_{k̄} φ` via differentials),
  `endField` (`E_φ`), `evalAdd`, `H_Pink`, `H_Tate`, `CinfField`, `WeakZilberPink.phiAG`.

## Defined here

1. Section 1: `sigmaSet` (`Σ(V)`), `wsLocus` (`V^ws`), `IsAnomalous` (`s`-anomalous), `anLocus`
   (`V^{an,s}`), `IsSpecialClosure` (`S = ⟨W⟩`), `idComp` (identity component).
2. Section 2: polynomial maps between products and admissible maps (`def:admissible`).
3. Section 3: normalized products, maximal orders, rows `b` and `f_b`, the relation modules
   `R_{y,λ}` and `s_λ(y)`, absolute values on `E_λ`, complexity `cx(x)`.
4. Section 4: fields of definition, separable and inseparable degrees of points, local
   intersection multiplicities, the canonical height `ĥ` of a product.
5. Section 5: `A`-submodules of `G(C)`, finitely generated and of finite rank.
6. Section 6: twisted Laurent series in `τ^{-1}` (for Zywina's representation at infinity).
7. Section 6b: the ring `k̄((τ^{-1}))` (`Lk`), `ρ(σ)`, `𝔇_ψ`, residue maps (for `H_ZywinaNorm`).
8. Section 7: the external hypotheses `H_PinkRutsche`, `H_BosserGalateau`, `H_Poonen`,
   `H_Zywina` (`H_ZywinaOpen ∧ H_ZywinaNorm`), `H_BinyaminiKato` (see README, section "External
   hypotheses").
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## 1. Special closures, weakly special and anomalous loci (`ssec:optimal`) -/

section General

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `Σ(V)` (`ssec:companion`): the set of the special subgroups `J_W` of the weakly optimal
`W ⊆ V`. -/
def sigmaSet (V : Set (Fin G.n → C)) : Set (Set (Fin G.n → C)) :=
  {H | ∃ (W : Set (Fin G.n → C)) (R : G.RelSys), G.IsWeaklyOptimal C W V ∧ R.IsClosureOf C W ∧
    H = R.specialSet C}

/-- `V^ws` (`ssec:optimal`): the union of the positive-dimensional weakly special subvarieties
`y + H_R` (`dim H_R = R.dim ≥ 1`) contained in `V`. -/
def wsLocus (V : Set (Fin G.n → C)) : Set (Fin G.n → C) :=
  {v | ∃ (y : Fin G.n → C) (R : G.RelSys), 1 ≤ R.dim ∧ v ∈ transl y (R.specialSet C) ∧
    transl y (R.specialSet C) ⊆ V}

/-- `Z` is `s`-anomalous (`ssec:optimal`): `Z` is irreducible and `Z ⊆ y + H` for a point `y` and a
special subgroup `H = H_R` with `dim Z ≥ max(1, s + dim H - n + 1)`. The second inequality is
written `s + dim H + 1 ≤ dim Z + n`. The manuscript allows any integer `s`; for `s ≤ 0` the
condition is `dim Z ≥ 1`, the same as for `s = 0`, so `s : ℕ` loses nothing. -/
def IsAnomalous (s : ℕ) (Z : Set (Fin G.n → C)) : Prop :=
  IsIrred Z ∧ ∃ (y : Fin G.n → C) (R : G.RelSys), Z ⊆ transl y (R.specialSet C) ∧
    1 ≤ varDim Z ∧ (((s + R.dim + 1 : ℕ) : WithBot ℕ∞) ≤ varDim Z + (G.n : WithBot ℕ∞))

/-- `V^{an,s}`: the union of the `s`-anomalous subvarieties contained in `V`. -/
def anLocus (s : ℕ) (V : Set (Fin G.n → C)) : Set (Fin G.n → C) :=
  {v | ∃ Z : Set (Fin G.n → C), IsAnomalous G C s Z ∧ Z ⊆ V ∧ v ∈ Z}

/-- `S = ⟨W⟩`: `S` is the smallest special subvariety containing `W`. -/
def IsSpecialClosure (S W : Set (Fin G.n → C)) : Prop :=
  IsSpecialVar G C S ∧ W ⊆ S ∧ ∀ S' : Set (Fin G.n → C), IsSpecialVar G C S' → W ⊆ S' → S ⊆ S'

/-- `x` is an isolated point of `X`: no irreducible `Z` with `x ∈ Z ⊆ X` other than `{x}`. -/
def IsIsolatedIn (x : Fin G.n → C) (X : Set (Fin G.n → C)) : Prop :=
  x ∈ X ∧ ∀ Z : Set (Fin G.n → C), IsIrred Z → x ∈ Z → Z ⊆ X → Z = {x}

end General

/-- The identity component `M^0` of a closed subgroup `M ⊆ 𝔾_a^σ`: the union of the irreducible
closed subsets of `M` through `0` (for an algebraic group this is the irreducible component through
`0`). -/
def idComp {σ : Type*} {C : Type*} [Field C] (M : Set (σ → C)) : Set (σ → C) :=
  ⋃₀ {Y | IsIrred Y ∧ (0 : σ → C) ∈ Y ∧ Y ⊆ M}

/-! ## 2. Polynomial maps and admissible maps (`def:admissible`) -/

section Maps

/-- The map `C^n → C^m` given by polynomials `P_i` over `Kb`. -/
def polyMap {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) Kb) (C : Type u) [Field C]
    [Algebra Kb C] (x : Fin n → C) : Fin m → C :=
  fun i => MvPolynomial.aeval x (P i)

variable (G G₁ : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `f = polyMap P : G → G₁` is a homomorphism of the underlying vector groups (additive) that
commutes with the actions of `A` (`f ∘ Φ_a = Φ_a ∘ f`). -/
def IsALinear (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) : Prop :=
  (∀ x y : Fin G.n → C, polyMap P C (x + y) = polyMap P C x + polyMap P C y) ∧
    ∀ (a : Polynomial Fq) (x : Fin G.n → C), polyMap P C (G.Phi C a x) = G₁.Phi C a (polyMap P C x)

/-- **`def:admissible`.** A homomorphism `f : G → G₁` between products of the same dimension is
admissible if it is finite and surjective, `ker f` consists of torsion points, and `f` maps special
subvarieties onto special subvarieties while every irreducible component of the preimage of a
special subvariety is special. Here `f = polyMap P` on `C`-points, with `P` over `k̄`; a
homomorphism of algebraic groups is finite if and only if its kernel is finite, which is the form
used. -/
structure IsAdmissible (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) : Prop where
  dim_eq : G.n = G₁.n
  add : ∀ x y : Fin G.n → C, polyMap P C (x + y) = polyMap P C x + polyMap P C y
  finite_ker : {x : Fin G.n → C | polyMap P C x = 0}.Finite
  surj : Function.Surjective (polyMap P C)
  ker_torsion : ∀ x : Fin G.n → C, polyMap P C x = 0 → IsTorsion G C x
  image_special : ∀ S : Set (Fin G.n → C), IsSpecialVar G C S → IsSpecialVar G₁ C (polyMap P C '' S)
  preimage_special : ∀ (S' : Set (Fin G₁.n → C)) (Z : Set (Fin G.n → C)), IsSpecialVar G₁ C S' →
    IsComponentOf Z (polyMap P C ⁻¹' S') → IsSpecialVar G C Z

/-- The finite family `𝒴_f(V)` of `thm:witness`: the smallest family of subsets containing `V`
such that for every member `Y`, every `t ∈ ker f` with `Y + t ≠ Y` and every irreducible component
`Z` of `Y ∩ (Y + t)`, `Z` is a member. (This is the manuscript's inductive definition: `𝒴_f(V)`
contains `V` and the members of `𝒴_f(Y)` for the components `Y` of `V ∩ (V + t)`.) -/
def witnessSet (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (V : Set (Fin G.n → C)) :
    Set (Set (Fin G.n → C)) :=
  ⋂₀ {𝒴 | V ∈ 𝒴 ∧ ∀ Y ∈ 𝒴, ∀ t : Fin G.n → C, polyMap P C t = 0 → transl t Y ≠ Y →
    ∀ Z : Set (Fin G.n → C), IsComponentOf Z (Y ∩ transl t Y) → Z ∈ 𝒴}

end Maps

/-! ## 3. Normalized products, rows and complexity (`ssec:normalized`, `sec:galois`) -/

section Normalized

variable (G : ProdModule Fq Kb)

/-- **Normalized product** (`ssec:normalized`): every factor equals the representative `ψ_{λ(i)}`
of its class and every `m_i = 1`. Then `G = ∏_λ ψ_λ^{n_λ}` up to the order of the coordinates, the
`ψ_λ` are pairwise non-isogenous (`ClassData.sep`), and the endomorphism fields
`E_λ = endField ψ_λ` are separable over `k` (`m_i` is the inseparable degree of `E_{φ_i}`). -/
def IsNormalized : Prop :=
  (∀ i, G.m i = 1) ∧ ∀ i, G.φ i = G.cd.ψ (G.cd.cls i)

/-- A normalized product **with maximal orders** has `R_λ = B_λ` for every class (this predicate
is used together with `IsNormalized`). -/
def HasMaxOrders : Prop := ∀ lam, IsMaxOrder (G.cd.ψ lam)

/-- A **row** of block `λ`: a tuple `b = (b_j)_{j ∈ I_λ}` of endomorphisms of `ψ_λ` (coefficient
sequences of additive polynomials). Its vector of differentials `ι(b) = (b_j 0)_j` is the
manuscript's row `b ∈ R_λ^{n_λ}`. -/
def IsRow (lam : Fin G.cd.ℓ) (b : G.Idx lam → ℕ → Kb) : Prop :=
  ∀ j, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (b j)

/-- `ι(b) = (b_j 0)_j`. -/
def rowDiff {lam : Fin G.cd.ℓ} (b : G.Idx lam → ℕ → Kb) : G.Idx lam → Kb := fun j => b j 0

/-- `f_b(y) = ∑_{j ∈ λ} ψ_{λ, b_j}(y_j)`. -/
def rowMap {lam : Fin G.cd.ℓ} (b : G.Idx lam → ℕ → Kb) {C : Type u} [Field C] [Algebra Kb C]
    (y : Fin G.n → C) : C :=
  ∑ j, evalAdd (Fintype.card Fq) (b j) (y j.1)

/-- `R_{y,λ} = {b ∈ B_λ^{n_λ} : f_b(y) torsion}` (`lem:normalized`(e)), as a set of differential
vectors in `k̄^{I_λ}`. -/
def torsRel (C : Type u) [Field C] [Algebra Kb C] (lam : Fin G.cd.ℓ) (y : Fin G.n → C) :
    Set (G.Idx lam → Kb) :=
  {c | ∃ b : G.Idx lam → ℕ → Kb, IsRow G lam b ∧ rowDiff G b = c ∧
    IsTorsionPt (G.cd.ψ lam) (rowMap G b y)}

/-- `s_λ(y) = dim_{E_λ} (R_{y,λ} ⊗ E_λ)`. -/
def sDeg (C : Type u) [Field C] [Algebra Kb C] (lam : Fin G.cd.ℓ) (y : Fin G.n → C) : ℕ :=
  Module.finrank (G.E lam) (Submodule.span (G.E lam) (torsRel G C lam y))

/-- `s(y) = ∑_λ s_λ(y)`. -/
def sTot (C : Type u) [Field C] [Algebra Kb C] (y : Fin G.n → C) : ℕ :=
  ∑ lam, sDeg G C lam y

/-- The common kernel `ker f_N = {y : f_b(y) = 0 for every row b of N}` of a blockwise matrix
`N = (N_λ)` with `k λ` rows in block `λ`. -/
def kerRows (C : Type u) [Field C] [Algebra Kb C] {k : Fin G.cd.ℓ → ℕ}
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) : Set (Fin G.n → C) :=
  {y | ∀ lam i, rowMap G (N lam i) y = 0}

/-- `N` is blockwise with rows in the `R_{y,λ}` that form `E_λ`-bases of the spaces
`R_{y,λ} ⊗ E_λ` (`lem:normalized`(e)). -/
def IsTorsRelBasis (C : Type u) [Field C] [Algebra Kb C] (y : Fin G.n → C) (k : Fin G.cd.ℓ → ℕ)
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) : Prop :=
  ∀ lam, (∀ i, IsRow G lam (N lam i)) ∧ (∀ i, IsTorsionPt (G.cd.ψ lam) (rowMap G (N lam i) y)) ∧
    LinearIndependent (G.E lam) (fun i => rowDiff G (N lam i)) ∧
    Submodule.span (G.E lam) (Set.range fun i => rowDiff G (N lam i)) =
      Submodule.span (G.E lam) (torsRel G C lam y)

/-- The additive polynomial `f_b` as a polynomial (finite support of each `b_j`). -/
def rowPoly {lam : Fin G.cd.ℓ} (b : G.Idx lam → ℕ → Kb) : MvPolynomial (Fin G.n) Kb :=
  ∑ j, ∑ᶠ e : ℕ, MvPolynomial.C (b j e) * MvPolynomial.X j.1 ^ (Fintype.card Fq ^ e)

open Classical in
/-- The absolute value `|c|` on `E_λ` extending `|·|_∞` (`|θ| = q`), via the unique place above
`∞`: `|c| = |N_{E/k}(c)|^{1/[E:k]} = q^{deg N(c) / [E:k]}`, and `|0| = 0`. Defined on `k̄` (it is
`0` outside `E`). -/
def absE (E : IntermediateField (RatFunc Fq) Kb) (x : Kb) : ℝ :=
  if h : x ∈ E ∧ x ≠ 0 then
    (Fintype.card Fq : ℝ) ^ ((RatFunc.intDegree (Algebra.norm (RatFunc Fq) (⟨x, h.1⟩ : E)) : ℝ) /
      (Module.finrank (RatFunc Fq) E : ℝ))
  else 0

/-- `|N| = max` of the absolute values of the entries `ι(N_{λ,i,j})` of a blockwise matrix. -/
def rowsNorm {k : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) : ℝ :=
  ⨆ (lam : Fin G.cd.ℓ) (i : Fin (k lam)) (j : G.Idx lam), absE (G.E lam) (N lam i j 0)

/-- **Complexity** `cx(x)` (`sec:galois`): the minimum of `max(|N|, |a|)` (`|a| = q^{deg a}`) over
all blockwise matrices `N` whose rows lie in the `R_{x,λ}` and form `E_λ`-bases of
`R_{x,λ} ⊗ E_λ`, and all `a ∈ A ∖ {0}` that kill a torsion point `t` with `x ∈ t + (ker f_N)^0`. -/
def cx (C : Type u) [Field C] [Algebra Kb C] (x : Fin G.n → C) : ℝ :=
  sInf {c : ℝ | ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (a : Polynomial Fq) (t : Fin G.n → C), IsTorsRelBasis G C x k N ∧ a ≠ 0 ∧ G.Phi C a t = 0 ∧
    x ∈ transl t (idComp (kerRows G C N)) ∧
    c = max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree)}

/-- The relation system of `L ∩ (coordinates of block λ)`: keep `R_λ`, no relations elsewhere.
Used to state the block decomposition `lem:normalized`(a). -/
def blockRel {G : ProdModule Fq Kb} (R : G.RelSys) (lam : Fin G.cd.ℓ) : G.RelSys :=
  ⟨fun mu => if mu = lam then R.R mu else ⊥⟩

end Normalized

/-! ## 4. Fields of definition, degrees, multiplicities, heights -/

section Fields

variable (G : ProdModule Fq Kb)

/-- `V ⊆ 𝔸^σ(k̄)` is defined over the subfield `K`: it is the zero set of polynomials with
coefficients in `K`. -/
def IsDefinedOver (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} (V : Set (σ → Kb)) : Prop :=
  ∃ S : Set (MvPolynomial σ Kb), (∀ f ∈ S, ∀ m, f.coeff m ∈ K) ∧
    V = MvPolynomial.zeroLocus Kb (Ideal.span S)

/-- `K` is a finite extension of `k` over which all `ψ_λ` and all their endomorphisms are defined
(`sec:galois`, `sec:ML`). -/
def IsGoodField (K : IntermediateField (RatFunc Fq) Kb) : Prop :=
  FiniteDimensional (RatFunc Fq) K ∧ (∀ lam j, (G.cd.ψ lam).κ j ∈ K) ∧
    ∀ lam (b : ℕ → Kb), IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b → ∀ j, b j ∈ K

/-- `[K(x) : K]_sep`. -/
def sepDeg (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} (x : σ → Kb) : ℕ :=
  Field.finSepDegree K (IntermediateField.adjoin K (Set.range x))

/-- `[K(x) : K]_insep`. -/
def insepDeg (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} (x : σ → Kb) : ℕ :=
  Field.finInsepDegree K (IntermediateField.adjoin K (Set.range x))

/-- `[K(x) : K]`. -/
def fullDeg (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} (x : σ → Kb) : ℕ :=
  Module.finrank K (IntermediateField.adjoin K (Set.range x))

/-- The maximal ideal of the point `P` in `k̄[Y]`. -/
def pointIdeal {n : ℕ} (P : Fin n → Kb) : Ideal (MvPolynomial (Fin n) Kb) :=
  RingHom.ker (MvPolynomial.eval P)

instance pointIdeal_isPrime {n : ℕ} (P : Fin n → Kb) : (pointIdeal P).IsPrime :=
  RingHom.ker_isPrime _

/-- The local intersection multiplicity `ℓ(P) = length 𝒪_{𝔸^n, P} / (I_V + I_W)`
(`lem:multiplicity`, with `W = P + H`). -/
def localMult {n : ℕ} (V W : Set (Fin n → Kb)) (P : Fin n → Kb) : ℕ∞ :=
  Module.length (Localization.AtPrime (pointIdeal P))
    (Localization.AtPrime (pointIdeal P) ⧸ Ideal.map (algebraMap (MvPolynomial (Fin n) Kb)
      (Localization.AtPrime (pointIdeal P)))
      (MvPolynomial.vanishingIdeal Kb V ⊔ MvPolynomial.vanishingIdeal Kb W))

/-- The canonical height `ĥ(y) = ∑_j ĥ_{φ_j}(y_j)` of a point of `G(k̄)` (`ssec:heights`; on a
normalized product `φ_j = ψ_{λ(j)}`). -/
def hhat (y : Fin G.n → Kb) : ℝ := ZilberPink.Infra.FFHeight.canHeightProd G.φ y

end Fields

/-! ## 5. `A`-submodules of `G(C)` (`sec:ML`) -/

section Modules

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- An `A`-submodule of `G(C)` (for the action `Φ`). -/
def IsAModule (Γ : Set (Fin G.n → C)) : Prop :=
  (0 : Fin G.n → C) ∈ Γ ∧ (∀ x ∈ Γ, ∀ y ∈ Γ, x + y ∈ Γ) ∧ ∀ (a : Polynomial Fq), ∀ x ∈ Γ,
    G.Phi C a x ∈ Γ

/-- The `A`-submodule generated by `S`. -/
def aSpan (S : Set (Fin G.n → C)) : Set (Fin G.n → C) :=
  ⋂₀ {Γ | IsAModule G C Γ ∧ S ⊆ Γ}

/-- A finitely generated `A`-submodule. -/
def IsFinGenAModule (Γ : Set (Fin G.n → C)) : Prop :=
  IsAModule G C Γ ∧ ∃ S : Finset (Fin G.n → C), Γ = aSpan G C S

/-- An `A`-submodule of finite rank: `Γ ⊗_A F` is finite dimensional, i.e. there is a finite `S`
such that every `y ∈ Γ` has a nonzero multiple `Φ_a(y)` in the span of `S`. -/
def IsFinRankAModule (Γ : Set (Fin G.n → C)) : Prop :=
  IsAModule G C Γ ∧ ∃ S : Finset (Fin G.n → C), ∀ y ∈ Γ, ∃ a : Polynomial Fq, a ≠ 0 ∧
    G.Phi C a y ∈ aSpan G C S

/-- `X` is a translate of a one-dimensional special subgroup. -/
def IsOneDimSpecialTranslate (X : Set (Fin G.n → C)) : Prop :=
  ∃ (y : Fin G.n → C) (R : G.RelSys), R.dim = 1 ∧ X = transl y (R.specialSet C)

end Modules

/-! ## 6. Twisted Laurent series in `τ^{-1}` (`sec:ML`, representations at infinity) -/

section Twisted

end Twisted

/-! ## 6b. Helpers for `H_ZywinaNorm`: the ring `k̄((τ^{-1}))`

Moved here from `StatementSec9Draft.lean` (and `qFrob` from `Infra/TwistedBridge.lean`) at the
second freeze (AUDIT2 §4), so that `H_Zywina` contains `H_ZywinaNorm`. -/

section ZywinaHelpers

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

end ZywinaHelpers


/-! ## 7. External hypotheses

Deep external theorems used by the manuscript, carried as explicit hypotheses (user decision
2026-12-26). Each docstring cites the source locator given in the manuscript. -/

section External

variable (Fq Kb)

variable {Kb}

end External

end

end ZilberPinkLowDim
