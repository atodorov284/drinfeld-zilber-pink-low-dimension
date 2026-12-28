module

public import DrinfeldZilberPinkLowDim.Infra.RigidGerm

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 7 infrastructure, part 2: periods, charts, parameters and the incidence set

Task ZL-20 preparation. Objects of manuscript Section 7 (`sec:count`, "Charts and parameters",
"The incidence set and its fibres") for a product `G' = G` over `k̄ = Kb` and a `C_∞`-like field
`Ki` containing `k̄`. Analytic sets and germs: `ZilberPinkLowDim.Infra.RigidGerm`.

## Choices made here

* **The place `v` and embeddings.** The fixed embedding `k̄ → Ki` restricts to an embedding of `K`
  into `C_∞` and so fixes the place `v` of `K` above `∞`. The `K`-embeddings of `K(x)` into `C_∞`
  through `v` (those inducing the fixed embedding on `K`) are `ι ∘ τ` for `τ ∈ Aut(k̄/K)`; they
  correspond to the conjugates `τ x` (`conjSet`), and there are `[K(x) : K]_sep` of them. A
  statement "at least `θ D` of the `D` embeddings" is written with `(conjSet K x).ncard`.
* **Periods.** `e_{ψ_λ}` on `Ki` is `expPsi`; `Λ_λ` is its zero set; an `A`-basis
  `ω_{λ,1}, …, ω_{λ,r_λ}` is `IsPeriodBasis` (`r_λ = (G.cd.ψ λ).r`, the rank). A `k`-basis of
  `E_λ` inside `B_λ` is `IsEndBasis` (indexed by `Fin (eDeg G λ)`, `eDeg = [E_λ : k]`).
* **Charts.** A chart is `s_λ` and an injective choice of pivot columns `piv λ : Fin s_λ ↪ I_λ`
  (`Chart`); the other columns are `NP ch λ`. The parameter coordinates are
  `PIdx ch = MIdx ch ⊕ UIdx ch`: `MIdx` indexes the entries of the `M'_{λ,j}`
  (`(λ, j, row, non-pivot column)`), `UIdx` the coordinates of `u` (`(λ, row, period index)`).
  `M'(y)_λ = ∑_j ε_{λ,j} M'_{λ,j}` is `Mof`, `[I | M] z` is `rowEq`, `Ω_Λ u` is `omegaMap`.
* **Heights.** `multHeightT` is `ZilberPinkLowDim.multHeight` (Binyamini-Kato's multiplicative
  height with `t = 1/θ`) for an arbitrary finite index type (`multHeightT_fin`: they agree on
  `Fin m`).
* **The incidence set.** `V(C_∞)` for `V ⊆ G(k̄)` is `baseExt V` (zero set of the vanishing ideal
  of `V`, mapped to `Ki`). `Z_R = {z ∈ B_R^n : e_{G'}(z) ∈ V}` is `ZR`, `Ŵ` (without the polydisc
  `Π`) is `incid`, as a subset of `Ki^{PIdx ⊕ Fin n}` (the `(y, z)`-space), and its Laurent pieces
  are `laurentPiece`. The auxiliary coordinate `w` with `w g_j(e(z)) = 1` of the manuscript is not
  added: on a Laurent piece it is the analytic function `1 / g_j(e(z))` of `z`, so the piece and its
  germs are the same in the `(y, z)`-coordinates.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## 1. Heights, conjugates, base change -/

section General

variable (Fq) in
/-- Binyamini-Kato's multiplicative height `max(1, max_i q^{max(deg a_i, deg b_i)})` of a point
`y ∈ k^ι`, `y_i = a_i/b_i` in lowest terms (`multHeight` for a finite index type). -/
def multHeightT {ι : Type*} (y : ι → RatFunc Fq) : ℝ :=
  max 1 (⨆ i, (Fintype.card Fq : ℝ) ^ max (y i).num.natDegree (y i).denom.natDegree)

theorem multHeightT_fin {m : ℕ} (y : Fin m → RatFunc Fq) : multHeightT Fq y = multHeight Fq y :=
  rfl

/-- The conjugates `τ x`, `τ ∈ Aut(k̄/K)`, of a point `x ∈ k̄^σ`; equivalently the `K`-embeddings of
`K(x)` into `k̄`. -/
def conjSet (K : IntermediateField (RatFunc Fq) Kb) {σ : Type*} (x : σ → Kb) : Set (σ → Kb) :=
  {x' | ∃ τ : Kb ≃ₐ[K] Kb, x' = fun i => τ (x i)}

variable {Ki : Type*} [Field Ki] [Algebra Kb Ki]

/-- The points over `Ki` of the variety `V ⊆ k̄^σ` (the zero set of the vanishing ideal of `V`). -/
def baseExt {σ : Type*} (V : Set (σ → Kb)) : Set (σ → Ki) :=
  MvPolynomial.zeroLocus Ki
    (Ideal.map (MvPolynomial.map (algebraMap Kb Ki)) (MvPolynomial.vanishingIdeal Kb V))

/-- The value at a point of `Ki^σ` of a polynomial over `k̄`. -/
def evalKb {σ : Type*} (g : MvPolynomial σ Kb) (x : σ → Ki) : Ki :=
  MvPolynomial.eval₂ (algebraMap Kb Ki) x g

/-- A point of `k̄^σ` as a point of `Ki^σ`. -/
abbrev embPt {σ : Type*} (x : σ → Kb) : σ → Ki := fun i => algebraMap Kb Ki (x i)

end General

/-! ## 2. Periods and bases of `E_λ` -/

section Periods

variable {Ki : Type*} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki]

/-- `e_ψ(z) = ∑_j c_j z^{q^j}` on `Ki`. -/
def expPsi (ψ : DrinfeldData Fq Kb) (z : Ki) : Ki :=
  addConst ψ.Q0 (fun j => algebraMap Kb Ki (ψ.expCoeff j)) z

/-- The period lattice `Λ_ψ = ker e_ψ ⊆ Ki`. -/
def periodLattice (ψ : DrinfeldData Fq Kb) : Set Ki := {ω | expPsi ψ ω = 0}

/-- `A = 𝔽_q[T] → Ki`, `a ↦ a(θ)`. -/
def polyToKi : Polynomial Fq →+* Ki :=
  (algebraMap (RatFunc Fq) Ki).comp (algebraMap (Polynomial Fq) (RatFunc Fq))

/-- `ω_1, …, ω_r` (`r` the rank of `ψ`) is an `A`-basis of `Λ_ψ`. -/
def IsPeriodBasis (ψ : DrinfeldData Fq Kb) (ω : Fin ψ.r → Ki) : Prop :=
  (∀ i, ω i ∈ periodLattice ψ) ∧
    ∀ ω' ∈ periodLattice ψ, ∃! a : Fin ψ.r → Polynomial Fq, ω' = ∑ i, polyToKi (a i) * ω i

variable (G : ProdModule Fq Kb)

/-- `e_λ = [E_λ : k]`. -/
def eDeg (lam : Fin G.cd.ℓ) : ℕ := Module.finrank (RatFunc Fq) (G.E lam)

/-- `ε_{λ,1}, …, ε_{λ,e_λ}` is a `k`-basis of `E_λ` contained in `B_λ` (`= R_λ` for maximal
orders, so: differentials of endomorphisms). -/
def IsEndBasis (lam : Fin G.cd.ℓ) (ε : Fin (eDeg G lam) → Kb) : Prop :=
  (∀ j, ε j ∈ endDiffs (G.cd.ψ lam)) ∧ LinearIndependent (RatFunc Fq) ε ∧
    Submodule.span (RatFunc Fq) (Set.range ε) =
      Subalgebra.toSubmodule (G.E lam).toSubalgebra

/-- The period data of `sec:count`: for each block an `A`-basis of `Λ_λ` and a `k`-basis of `E_λ`
inside `B_λ`. -/
structure PeriodData (Ki : Type*) [NormedField Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki] where
  ω : ∀ lam : Fin G.cd.ℓ, Fin (G.cd.ψ lam).r → Ki
  ε : ∀ lam : Fin G.cd.ℓ, Fin (eDeg G lam) → Kb
  hω : ∀ lam, IsPeriodBasis (G.cd.ψ lam) (ω lam)
  hε : ∀ lam, IsEndBasis G lam (ε lam)

end Periods

/-! ## 3. Charts, parameter coordinates, `[I | M']`, `Ω_Λ` -/

section Charts

variable (G : ProdModule Fq Kb)

/-- A chart (`sec:count`, "Charts and parameters"): numbers `s_λ` of rows and pivot columns in each
block. -/
structure Chart where
  s : Fin G.cd.ℓ → ℕ
  piv : ∀ lam, Fin (s lam) ↪ G.Idx lam

variable {G}

/-- The codimension `m = ∑_λ s_λ` of a chart. -/
def Chart.m (ch : Chart G) : ℕ := ∑ lam, ch.s lam

/-- The non-pivot columns of block `λ`. -/
def Chart.NP (ch : Chart G) (lam : Fin G.cd.ℓ) : Type :=
  {j : G.Idx lam // j ∉ Set.range (ch.piv lam)}

open Classical in
noncomputable instance Chart.instFintypeNP (ch : Chart G) (lam : Fin G.cd.ℓ) :
    Fintype (ch.NP lam) := by
  unfold Chart.NP; infer_instance

/-- Row indices `(λ, i)`, `i < s_λ`. -/
abbrev Chart.RIdx (ch : Chart G) : Type := Σ lam : Fin G.cd.ℓ, Fin (ch.s lam)

/-- Coordinates of the `M'_{λ,j} ∈ k^{s_λ × (n_λ - s_λ)}`: `(λ, j, row, non-pivot column)`. -/
abbrev Chart.MIdx (ch : Chart G) : Type :=
  Σ lam : Fin G.cd.ℓ, Fin (eDeg G lam) × Fin (ch.s lam) × ch.NP lam

/-- Coordinates of `u ∈ k^{∑_λ r_λ s_λ}`: `(λ, row, period index)`. -/
abbrev Chart.UIdx (ch : Chart G) : Type :=
  Σ lam : Fin G.cd.ℓ, Fin (ch.s lam) × Fin (G.cd.ψ lam).r

/-- All parameter coordinates `y = ((M'_{λ,j}), u)`; `N_1 = card (PIdx ch)`. -/
abbrev Chart.PIdx (ch : Chart G) : Type := ch.MIdx ⊕ ch.UIdx

variable {Ki : Type*} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki]

/-- `M'(y)_λ = ∑_j ε_{λ,j} M'_{λ,j}` for a parameter point `y`. -/
def Chart.Mof (ch : Chart G) (P : PeriodData G Ki) (y : ch.PIdx → Ki) :
    ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki :=
  fun lam i c => ∑ j, algebraMap Kb Ki (P.ε lam j) * y (Sum.inl ⟨lam, j, i, c⟩)

/-- The `u`-part of a parameter point. -/
def Chart.uOf (ch : Chart G) (y : ch.PIdx → Ki) : ch.UIdx → Ki := fun a => y (Sum.inr a)

/-- `[I | M] z`: row `(λ, i)` is `z_{piv(i)} + ∑_{c non-pivot} M_{λ,i,c} z_c`. -/
def Chart.rowEq (ch : Chart G) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (z : Fin G.n → Ki) : ch.RIdx → Ki :=
  fun r => z (ch.piv r.1 r.2).1 + ∑ c : ch.NP r.1, M r.1 r.2 c * z c.1.1

/-- `[I | M] z` as polynomials in `z` (the linear map `ℓ_0` of `prop:AL` for `M = M'_0`). -/
def Chart.rowPolys (ch : Chart G) (M : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) :
    ch.RIdx → MvPolynomial (Fin G.n) Ki :=
  fun r => MvPolynomial.X (ch.piv r.1 r.2).1 +
    ∑ c : ch.NP r.1, MvPolynomial.C (M r.1 r.2 c) * MvPolynomial.X c.1.1

/-- `Ω_Λ u`: row `(λ, i)` is `∑_j ω_{λ,j} u_{λ,i,j}`. -/
def Chart.omegaMap (ch : Chart G) (P : PeriodData G Ki) (u : ch.UIdx → Ki) : ch.RIdx → Ki :=
  fun r => ∑ j, P.ω r.1 j * u ⟨r.1, r.2, j⟩

/-- `Ω_Λ u - Ω_Λ u_0` as polynomials in the parameter coordinates (row `r`). -/
def Chart.omegaPoly (ch : Chart G) (P : PeriodData G Ki) (u₀ : ch.UIdx → Ki) (r : ch.RIdx) :
    MvPolynomial ch.PIdx Ki :=
  ∑ j, MvPolynomial.C (P.ω r.1 j) *
    (MvPolynomial.X (Sum.inr ⟨r.1, r.2, j⟩) - MvPolynomial.C (u₀ ⟨r.1, r.2, j⟩))

/-- A `k`-rational parameter point as a point of `Ki^{PIdx}`. -/
abbrev Chart.ptK (ch : Chart G) (y : ch.PIdx → RatFunc Fq) : ch.PIdx → Ki :=
  fun a => algebraMap (RatFunc Fq) Ki (y a)

end Charts

/-! ## 4. The incidence set and its Laurent pieces -/

section Incidence

variable (G : ProdModule Fq Kb)
variable {Ki : Type*} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [Algebra Kb Ki]

/-- `Z_R = {z ∈ B_R^n : e_{G'}(z) ∈ V}`. -/
def ZR (V : Set (Fin G.n → Kb)) (R : ℝ) : Set (Fin G.n → Ki) :=
  {z | (∀ i, ‖z i‖ ≤ R) ∧ G.expPt Ki z ∈ baseExt V}

variable {G}

/-- The incidence set `Ŵ = {(y, z) : e_{G'}(z) ∈ V, |z| ≤ R, [I | M'(y)] z = Ω_Λ u}` (without the
polydisc `Π` in `y`), in the coordinates `PIdx ⊕ Fin n`. -/
def incid (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ) :
    Set (ch.PIdx ⊕ Fin G.n → Ki) :=
  {w | (fun i => w (Sum.inr i)) ∈ ZR G V R ∧
    ch.rowEq (ch.Mof P (fun a => w (Sum.inl a))) (fun i => w (Sum.inr i)) =
      ch.omegaMap P (ch.uOf (fun a => w (Sum.inl a)))}

/-- The fibre of `Ŵ` over a parameter point `y`: `Z_R ∩ L_y`. -/
def incidFibre (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (y : ch.PIdx → Ki) : Set (Fin G.n → Ki) :=
  {z | Sum.elim y z ∈ incid ch P V R}

/-- The Laurent piece `Ŵ ∩ {|g(e_{G'}(z))| ≥ δ₀}`. -/
def laurentPiece (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (g : MvPolynomial (Fin G.n) Kb) (δ₀ : ℝ) : Set (ch.PIdx ⊕ Fin G.n → Ki) :=
  {w | w ∈ incid ch P V R ∧ δ₀ ≤ ‖evalKb g (G.expPt Ki (fun i => w (Sum.inr i)))‖}

/-- The point `(y, z)`. -/
abbrev pairPt (ch : Chart G) (y : ch.PIdx → Ki) (z : Fin G.n → Ki) : ch.PIdx ⊕ Fin G.n → Ki :=
  Sum.elim y z

theorem mem_incidFibre (ch : Chart G) (P : PeriodData G Ki) (V : Set (Fin G.n → Kb)) (R : ℝ)
    (y : ch.PIdx → Ki) (z : Fin G.n → Ki) :
    z ∈ incidFibre ch P V R y ↔
      z ∈ ZR G V R ∧ ch.rowEq (ch.Mof P y) z = ch.omegaMap P (ch.uOf y) :=
  Iff.rfl

end Incidence

/-! ## 5. Mixed equations: polynomial in the base, restricted in the fibre -/

section Mixed

variable {Ki : Type*} [NormedField Ki] [IsUltrametricDist Ki]

/-- The value at `(y, z)` of `F = ∑_α g_α(z) y^α`, a polynomial in the base coordinates `y` with
coefficients restricted series in the fibre coordinates `z` (unit polydisc). The equations of the
incidence set and of its Laurent pieces have this form (`thm:finitepres`). -/
def evalMixed {ι : Type*} {M : ℕ}
    (F : MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) (y : ι → Ki)
    (z : Fin M → Ki) : Ki :=
  ∑ α ∈ F.support, evalPS (F.coeff α : MvPowerSeries (Fin M) Ki) z * α.prod fun i k => y i ^ k

/-- The coefficients (in `Ki`) of the coefficient series of a mixed equation. -/
def mixedCoeffs {ι : Type*} {M : ℕ}
    (F : MvPolynomial ι (polydiscRing Ki (fun _ : Fin M => (1 : ℝ)))) : Set Ki :=
  {c | ∃ α e, MvPowerSeries.coeff e (F.coeff α : MvPowerSeries (Fin M) Ki) = c}

end Mixed

end

end ZilberPinkLowDim.Rigid
