module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCKummer
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC
public import DrinfeldZilberPinkLowDim.Proofs.ZL2
public import DrinfeldZilberPinkLowDim.Infra.KerComponents
public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.Infra.TorsionExponent
public import DrinfeldZilberPinkLowDim.Proofs.Multiplicity
public import DrinfeldZilberPinkLowDim.Proofs.GaloisBase
public import DrinfeldZilberPinkLowDim.Proofs.GaloisShort

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Task ZL-14: `prop:galoisblock` and `thm:galois` (statement-first split)

Goal document `goals/zilber-pink-low-dim/STATEMENTS.md` §4, task ZL-14 (`opus-zpl-w2b`). Manuscript
Section 6 (`sec:galois`), preprint v1.

The frozen `galois_block` is stated for one class (`G.cd.ℓ = 1`). The manuscript's proof of
`prop:galoisblock` works block by block, and the proof of `thm:galois` glues the blocks by
`N = diag(N_λ)`, `a = ∏_λ a_λ`. Here the gluing is done inside the proof of the proposition: the
helper `galois_all` is `prop:galoisblock` for a normalized product with maximal orders and any
number of classes (with `D = [K(y) : K]`). Then

* `galois_block_proof` is `galois_all` (the hypothesis `G.cd.ℓ = 1` is not needed), and
* `galois_of_insep` derives `thm:galois` from `galois_all` and the frozen statement of
  `cor:insep` (`insep_bound`, task ZL-13, carried as the hypothesis `InsepBoundHyp`), by
  `[K(x) : K] = [K(x) : K]_sep [K(x) : K]_insep ≤ N_0 [K(x) : K]_sep`. Once `insep_bound_proof`
  is merged, `galois_proof := galois_of_insep … insep_bound_proof`.

`galois_all` is assembled from two steps of the manuscript proof.

* `galois_short_relations` (proved as `galois_short_relations_proof`, `Proofs/GaloisShort.lean`), the **short relations** step: `R_{y,λ}` has an
  `E_λ`-basis of rows with `|N| ≤ c (1 + h_0)^κ D^κ`. Uses `H_BosserGalateau` (lower bound for
  `ĥ(f_b(y))`, `b ∉ R_y`: proved as `galois_lehmer_rowMap`, via `degK_le_of_mem_adjoin`),
  `lem:dirichlet` and the measure comparison on `E_∞^{n_λ} / (R_y ⊗ E_∞)`
  (`ZilberPink.Infra.Lattice`).
* `galois_torsion_step` (proved from the three helpers below), the **torsion** step: for such `N`
  with `|N| ≤ X`, some `a ≠ 0`, `|a| ≤ c X^κ D^κ`, kills a torsion point `t` with
  `y ∈ t + (ker f_N)^0`.
  - `galois_kernel_exponent` (proved from two helpers): `ker f_N / (ker f_N)^0` is killed by
    `e'` with `|e'| ≤ c X^κ`. Helpers: `endo_tauDeg_bound` (proved: `q^{deg_τ b} ≤ |db|^{r [E:k]}`,
    `ZilberPinkLowDim.Infra.EndoDegree`, with the integrality of `db` over `A`,
    `Infra.EndoDegree.endDiff_isIntegral`, proved from the period lattice)
    and `kerRows_exponent_of_degree` (proved: Heintz Bezout `deg_le_pow` bounds the components of
    `ker f_N` by `d^n`, cosets of `(ker f_N)^0` are components, and Cayley-Hamilton kills the finite
    `A`-module `ker f_N / (ker f_N)^0`; `ZilberPinkLowDim.Infra.KerComponents`), with
    `rowPoly_totalDegree_le` (proved).
  - `galois_torsion_exponent` (proved, `Infra.TorsionExponent.torsion_exponent`): for one
    `ψ_λ`, the torsion points of `ψ_λ` in `K(y)` are killed by one `a ≠ 0` with
    `|a| ≤ c [K(y) : K]^2`. With `H_PinkRutsche`, a point with annihilator `(m)` has
    `φ(m) = |(A/m)^×| ≤ c_ψ [K(y) : K]` (the units of `A/m` act on `ψ[m]` by `B`-linear
    automorphisms), and `q^{deg m} ≤ 2^q φ(m)^2`. Hence the torsion in `K(y)` is finite, and the
    annihilator of a suitable element kills all of it.
  - `galois_translate` (proved): from `e'` and annihilators `a_λ` of the `f_b(y)`,
    `y ∈ t + (ker f_N)^0` with `Φ_{e' ∏ a_λ}(t) = 0`. Rows commute with `ψ_a` (`rowMap_Phi`), so
    `Φ_{∏ a_λ}(y) ∈ ker f_N` and `Φ_{e' ∏ a_λ}(y) ∈ (ker f_N)^0`, and `(ker f_N)^0` is
    `Φ`-divisible (`kerRows_idComp_divisible`, proved from `kerRows_isAlgSubgroup` and
    `normalized_divisible_proof`, `ZilberPinkLowDim.Proofs.ZL1` of `opus-zpl-w1a`, merged here).
  - `rowMap_mem_adjoin` (proved): `f_b(y) ∈ K(y)` for a row `b` (coefficients in `K`).

No `sorry` in this file: `galois_short_relations` is `galois_short_relations_proof`.
`galois_proof` (frozen `galois`) is `galois_of_insep … insep_bound_proof` (ZL-13, whose own helpers
in `Proofs/Multiplicity.lean` are still partly sorried). Proved infrastructure (`galois_lehmer_rowMap`, `one_le_fullDeg`, `degK_le_of_mem_adjoin`,
`rowMap_mem_adjoin`, `evalAdd_comm_phiAG_self` live in `Proofs/GaloisBase.lean`): `rowMap_add`, `rowMap_eq_aeval`, `kerRows_isAlgSubgroup`, `totalDegree_sum_le`, `rowPoly_totalDegree_le`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Galois

variable (G : ProdModule Fq Kb)

/-- The frozen statement of `cor:insep` (`insep_bound`, task ZL-13), universally quantified. -/
def InsepBoundHyp : Prop :=
  ∀ (G : ProdModule Fq Kb), H_Pink.{v} Fq → H_Tate.{v} Fq → IsNormalized G → HasMaxOrders G →
    ∀ (K : IntermediateField (RatFunc Fq) Kb), IsGoodField G K →
    ∀ (V : Set (Fin G.n → Kb)), IsIrred V → IsDefinedOver K V →
      ∃ N₀ : ℕ, ∀ P ∈ optimalPoints G Kb V, insepDeg K P ≤ N₀

/-! ### Short relations -/

/-- **Short relations** (manuscript, proof of `prop:galoisblock`, first step, applied in every
block): every `y` with `ĥ(y) ≤ h_0` has a blockwise matrix `N` whose rows lie in the `R_{y,λ}` and
form `E_λ`-bases of `R_{y,λ} ⊗ E_λ`, with `|N| ≤ c (1 + h_0)^κ [K(y) : K]^κ`. For torsion `y` take
`N = I`. -/
theorem galois_short_relations (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (y : Fin G.n → Kb), 0 ≤ h₀ → hhat G y ≤ h₀ →
      ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb),
        IsTorsRelBasis G Kb y k N ∧ rowsNorm G N ≤ c * (1 + h₀) ^ κ * (fullDeg K y : ℝ) ^ κ :=
  galois_short_relations_proof G hP hT hBG hG hmax K hK

/-! ### Torsion -/

/-- **`τ`-degree of an endomorphism**: an endomorphism `b` of `ψ_λ` with
`|db| ≤ X` has `q^{deg_τ b} ≤ c X^κ`. (In fact `q^{deg_τ b} = |db|^{r_λ}`: `deg_τ` is `r_λ` times
the valuation of `E_λ` at its unique place above `∞`, normalized as in `absE`; for `b = ψ_a`,
`deg_τ ψ_a = r_λ deg a`.) Proved with `κ = 1 + ∑_λ r_λ [E_λ : k]` from
`Infra.EndoDegree.pow_le_absE_pow`: `ker b ⊆ ψ[a_0]` for the constant term `a_0 ∈ A` of the minimal
polynomial of `db` (integrality of `db` over `A`, `Infra.EndoDegree.endDiff_isIntegral`). -/
theorem endo_tauDeg_bound (hG : IsNormalized G) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (X : ℝ) (lam : Fin G.cd.ℓ) (b : ℕ → Kb), 1 ≤ X →
      IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b → absE (G.E lam) (b 0) ≤ X →
        ∀ e : ℕ, b e ≠ 0 → (Fintype.card Fq : ℝ) ^ e ≤ c * X ^ κ := by
  set K : Fin G.cd.ℓ → ℕ := fun lam =>
    (G.cd.ψ lam).r * Module.finrank (RatFunc Fq) (G.E lam) with hKdef
  refine ⟨1, 1 + ∑ lam, (K lam : ℝ), one_pos, by positivity, ?_⟩
  intro X lam b hX hb hbX e he
  obtain ⟨h1, h2⟩ := Infra.EndoDegree.pow_le_absE_pow (G.cd.ψ lam) (G.cd.ψ_s lam) hb he
  have hsum : (K lam : ℝ) ≤ 1 + ∑ l, (K l : ℝ) := by
    have := Finset.single_le_sum (f := fun l => (K l : ℝ)) (fun l _ => by positivity)
      (Finset.mem_univ lam)
    linarith
  rw [one_mul]
  calc (Fintype.card Fq : ℝ) ^ e ≤ absE (G.E lam) (b 0) ^ K lam := h1
    _ ≤ X ^ K lam := pow_le_pow_left₀ (by linarith) hbX _
    _ = X ^ (K lam : ℝ) := (Real.rpow_natCast X _).symm
    _ ≤ X ^ (1 + ∑ l, (K l : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX hsum

/-- **Torsion exponent in `K(y)`** (manuscript, proof of `prop:galoisblock`, torsion step, via
`H_PinkRutsche`): for one representative `ψ_λ` (maximal order, defined over `K` with its
endomorphisms), the torsion points of `ψ_λ` lying in `K(y)` are all killed by one `a ≠ 0` with
`|a| ≤ c [K(y) : K]^κ`. (The torsion of `ψ_λ` in `K(y)` is a finite `B_λ`-module, whose exponent is
the annihilator of one of its elements; the Galois orbit of an element with annihilator `𝔞` has
`≥ c_ε N(𝔞)^{1-ε} / c_ψ` and `≤ [K(y) : K]` elements, and `A ∩ 𝔞` contains `a` with
`|a| ≤ N(𝔞)`.) -/
theorem galois_torsion_exponent (hPR : H_PinkRutsche Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (lam : Fin G.cd.ℓ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (y : Fin G.n → Kb), ∃ a : Polynomial Fq, a ≠ 0 ∧
      (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c * (fullDeg K y : ℝ) ^ κ ∧
      ∀ z ∈ IntermediateField.adjoin K (Set.range y), IsTorsionPt (C := Kb) (G.cd.ψ lam) z →
        evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) a) z = 0 :=
  Infra.TorsionExponent.torsion_exponent hPR (G.cd.ψ lam) K (G.cd.ψ_s lam) (hmax lam) hK.1
    (hK.2.1 lam) (hK.2.2 lam) G.n

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- On a normalized product, `f_b ∘ Φ_a = ψ_{λ,a} ∘ f_b` for a row `b` of block `λ`. -/
theorem rowMap_Phi (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (b : G.Idx lam → ℕ → Kb)
    (hb : IsRow G lam b) (a : Polynomial Fq) (y : Fin G.n → Kb) :
    rowMap G b (G.Phi Kb a y) =
      evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) a) (rowMap G b y) := by
  unfold rowMap
  rw [← ZilberPink.Infra.phiEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ZilberPink.Infra.phiEnd_apply, ← evalAdd_comm_phiAG_self _ (G.cd.ψ_s lam) (hb j),
    ZilberPink.Infra.Phi_apply, hG.2 j.1, j.2]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A row is additive: `f_b(x + y) = f_b(x) + f_b(y)`. -/
theorem rowMap_add {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (x y : Fin G.n → Kb) : rowMap G b (x + y) = rowMap G b x + rowMap G b y := by
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  unfold rowMap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨B, hB⟩ := (hb j).2.2.1
  exact ZilberPink.Infra.evalAdd_add_of_supp (Fq := Fq) Kb hB _ _

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `f_b(y)` is the value at `y` of the polynomial `rowPoly b`. -/
theorem rowMap_eq_aeval {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (y : Fin G.n → Kb) : rowMap G b y = MvPolynomial.aeval y (rowPoly G b) := by
  unfold rowMap rowPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨B, hB⟩ := (hb j).2.2.1
  rw [Periodic.evalAdd_eq_range' _ hB, finsum_eq_sum_of_support_subset (s := Finset.range (B + 1)),
    map_sum]
  · refine Finset.sum_congr rfl fun e _ => ?_
    simp
  · intro e he
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply he
    simp [hB e (by omega)]

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `ker f_N` is an algebraic subgroup. -/
theorem kerRows_isAlgSubgroup {k : Fin G.cd.ℓ → ℕ} (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (hN : ∀ lam i, IsRow G lam (N lam i)) : IsAlgSubgroup (kerRows G Kb N) := by
  have h0 : ∀ lam i, rowMap G (N lam i) (0 : Fin G.n → Kb) = 0 := fun lam i => by
    have h := rowMap_add G (hN lam i) 0 0
    rw [add_zero] at h
    exact (left_eq_add.1 h)
  refine ⟨?_, fun lam i => h0 lam i, fun x hx y hy lam i => ?_, fun x hx lam i => ?_⟩
  · refine ⟨Ideal.span (Set.range fun p : Σ lam, Fin (k lam) => rowPoly G (N p.1 p.2)), ?_⟩
    ext y
    have key : y ∈ MvPolynomial.zeroLocus Kb
        (Ideal.span (Set.range fun p : Σ lam, Fin (k lam) => rowPoly G (N p.1 p.2))) ↔
        Ideal.span (Set.range fun p : Σ lam, Fin (k lam) => rowPoly G (N p.1 p.2)) ≤
          RingHom.ker (MvPolynomial.aeval (R := Kb) y) :=
      ⟨fun hy p hp => RingHom.mem_ker.2 (hy p hp), fun hy p hp => RingHom.mem_ker.1 (hy hp)⟩
    rw [key, Ideal.span_le, Set.range_subset_iff]
    constructor
    · intro hy p
      exact RingHom.mem_ker.2 (by rw [← rowMap_eq_aeval G (hN p.1 p.2)]; exact hy p.1 p.2)
    · intro hy lam i
      have := RingHom.mem_ker.1 (hy ⟨lam, i⟩)
      rw [← rowMap_eq_aeval G (hN lam i)] at this
      exact this
  · rw [rowMap_add G (hN lam i), hx lam i, hy lam i, add_zero]
  · have h := rowMap_add G (hN lam i) x (-x)
    rw [add_neg_cancel, h0, hx lam i, zero_add] at h
    exact h.symm

/-- **Divisibility of `(ker f_N)^0`**: for rows `N` and `b ≠ 0`, `Φ_b` maps
`(ker f_N)^0` onto itself. (`ker f_N` is a closed subgroup stable under every `Φ_a`, since rows
commute with `ψ_a` (`rowMap_Phi`); so `(ker f_N)^0` is a connected algebraic subgroup stable under
every `Φ_a`, and `normalized_divisible` applies.) -/
theorem kerRows_idComp_divisible (hG : IsNormalized G) (k : Fin G.cd.ℓ → ℕ)
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (hN : ∀ lam i, IsRow G lam (N lam i))
    (b : Polynomial Fq) (hb : b ≠ 0) :
    ∀ w ∈ idComp (kerRows G Kb N), ∃ h ∈ idComp (kerRows G Kb N), G.Phi Kb b h = w := by
  have hM := kerRows_isAlgSubgroup G N hN
  have hTM : ∀ y ∈ kerRows G Kb N, G.Phi Kb Polynomial.X y ∈ kerRows G Kb N := by
    intro y hy lam i
    rw [rowMap_Phi G hG lam _ (hN lam i), hy lam i, ZilberPink.Infra.evalAdd_phiAG_zero]
  have hc := Infra.AlgGroup.idComp_isConnAlgSubgroup hM
  have hT := ZL2.idComp_phiT G hM hTM
  have hdiv := normalized_divisible_proof G hG (idComp (kerRows G Kb N)) ⟨hc, hT⟩ b hb
  intro w hw
  rw [← hdiv] at hw
  obtain ⟨h, hh, rfl⟩ := hw
  exact ⟨h, hh, rfl⟩

/-- **Components of `ker f_N`**: if the polynomials `f_b`, `b` a row of `N`,
have degree `≤ d`, then `ker f_N / (ker f_N)^0` is killed by some `e ≠ 0` with
`|e| ≤ max(d, 1)^n`. (Heintz's Bezout inequality, `ZilberPink.Infra.Bezout`: `ker f_N` has at
most `d^n` components, so the finite `A`-module `ker f_N / (ker f_N)^0` has at most `d^n`
elements; a finite `A`-module `⊕ A/(f_i)` of order `m` is killed by `∏ f_i`, `|∏ f_i| = m`.) -/
theorem kerRows_exponent_of_degree (hG : IsNormalized G) (d : ℕ) (k : Fin G.cd.ℓ → ℕ)
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (hN : ∀ lam i, IsRow G lam (N lam i))
    (hd : ∀ lam i, (rowPoly G (N lam i)).totalDegree ≤ d) :
    ∃ e : Polynomial Fq, e ≠ 0 ∧ (Fintype.card Fq : ℝ) ^ e.natDegree ≤ (max d 1 : ℝ) ^ G.n ∧
      ∀ z ∈ kerRows G Kb N, G.Phi Kb e z ∈ idComp (kerRows G Kb N) := by
  classical
  set M := kerRows G Kb N with hMdef
  have hM : IsAlgSubgroup M := kerRows_isAlgSubgroup G N hN
  set I := idComp M with hIdef
  have hIc : IsConnAlgSubgroup I := Infra.AlgGroup.idComp_isConnAlgSubgroup hM
  have hIM : I ⊆ M := Infra.AlgGroup.idComp_subset M
  have hMPhi : ∀ (a : Polynomial Fq), ∀ y ∈ M, G.Phi Kb a y ∈ M := fun a y hy lam i => by
    rw [rowMap_Phi G hG lam _ (hN lam i), hy lam i, ZilberPink.Infra.evalAdd_phiAG_zero]
  have hIPhi : ∀ (a : Polynomial Fq), ∀ y ∈ I, G.Phi Kb a y ∈ I :=
    ZL1.phi_mapsTo_of_phiT G I hIc (ZL2.idComp_phiT G hM (hMPhi Polynomial.X))
  -- the subgroups and the quotient `Q = M / M^0`
  let Ms : AddSubgroup (Fin G.n → Kb) :=
    { carrier := M, zero_mem' := hM.zero_mem, add_mem' := fun {x y} hx hy => hM.add_mem x hx y hy,
      neg_mem' := fun {x} hx => hM.neg_mem x hx }
  let Is : AddSubgroup (Fin G.n → Kb) :=
    { carrier := I, zero_mem' := hIc.1.zero_mem,
      add_mem' := fun {x y} hx hy => hIc.1.add_mem x hx y hy,
      neg_mem' := fun {x} hx => hIc.1.neg_mem x hx }
  let J : AddSubgroup Ms := Is.addSubgroupOf Ms
  let Q := Ms ⧸ J
  -- the action of `A` on `Q`
  let phiMs : Polynomial Fq → (Ms →+ Ms) := fun a =>
    { toFun := fun y => ⟨G.Phi Kb a y, hMPhi a y y.2⟩
      map_zero' := Subtype.ext (ZilberPink.Infra.Phi_zero' G Kb a)
      map_add' := fun y z => Subtype.ext (ZilberPink.Infra.Phi_add' G Kb a y z) }
  have hJ : ∀ a, J ≤ J.comap (phiMs a) := fun a y hy => by
    show G.Phi Kb a (y : Fin G.n → Kb) ∈ I
    exact hIPhi a y hy
  let phiQ : Polynomial Fq → (Q →+ Q) := fun a => QuotientAddGroup.map J J (phiMs a) (hJ a)
  have phiQ_mk : ∀ a (y : Ms), phiQ a (QuotientAddGroup.mk y) =
      QuotientAddGroup.mk (phiMs a y) := fun a y => rfl
  have hPhi0 : ∀ y : Fin G.n → Kb, G.Phi Kb 0 y = 0 := fun y => funext fun i =>
    ZilberPink.Infra.evalAdd_phiAG_zero_left (G.φ i) Kb (y i)
  let phiR : Polynomial Fq →+* AddMonoid.End Q :=
    { toFun := phiQ
      map_one' := by
        refine AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun y => ?_
        rw [phiQ_mk]
        exact congrArg _ (Subtype.ext (ZilberPink.Infra.Phi_one G Kb (y : Fin G.n → Kb)))
      map_mul' := fun a b => by
        refine AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun y => ?_
        change phiQ (a * b) (QuotientAddGroup.mk y) =
          phiQ a (phiQ b (QuotientAddGroup.mk y))
        rw [phiQ_mk, phiQ_mk, phiQ_mk]
        exact congrArg _ (Subtype.ext (ZilberPink.Infra.Phi_mul' G Kb a b (y : Fin G.n → Kb)))
      map_zero' := by
        refine AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun y => ?_
        rw [phiQ_mk]
        show QuotientAddGroup.mk _ = (QuotientAddGroup.mk (0 : Ms) : Q)
        exact congrArg _ (Subtype.ext (hPhi0 _))
      map_add' := fun a b => by
        refine AddMonoidHom.ext fun x => QuotientAddGroup.induction_on x fun y => ?_
        show phiQ (a + b) _ = phiQ a _ + phiQ b _
        rw [phiQ_mk, phiQ_mk, phiQ_mk, ← QuotientAddGroup.mk_add]
        exact congrArg _ (Subtype.ext
          (ZilberPink.Infra.Phi_add_left G Kb a b (y : Fin G.n → Kb))) }
  letI : Module (Polynomial Fq) Q := Module.compHom Q phiR
  -- `Q` injects into the set of components of `M`
  have hcomp : ∀ y : Ms, IsComponentOf (transl (y : Fin G.n → Kb) I) M := fun y => by
    have h := Infra.AlgGroup.isComponentOf_transl_idComp (x := 0) hM
      (w := (y : Fin G.n → Kb)) (by rw [Infra.AlgGroup.transl_zero]; exact y.2)
    rwa [Infra.AlgGroup.transl_zero] at h
  have hwd : ∀ y z : Ms, (QuotientAddGroup.mk y : Q) = QuotientAddGroup.mk z ↔
      transl (y : Fin G.n → Kb) I = transl (z : Fin G.n → Kb) I := by
    intro y z
    rw [QuotientAddGroup.eq]
    show ((-y + z : Ms) : Fin G.n → Kb) ∈ I ↔ _
    rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    constructor
    · intro h
      refine (Infra.AlgGroup.transl_eq_of_mem hIc.1 ?_).symm
      rw [Infra.AlgGroup.mem_transl_iff]
      simpa [neg_add_eq_sub] using h
    · intro h
      have hz : (z : Fin G.n → Kb) ∈ transl (y : Fin G.n → Kb) I := by
        rw [h]; exact ⟨0, hIc.1.zero_mem, add_zero _⟩
      rw [Infra.AlgGroup.mem_transl_iff] at hz
      simpa [neg_add_eq_sub] using hz
  let f : Q → {W : Set (Fin G.n → Kb) // IsComponentOf W M} :=
    Quotient.lift (fun y : Ms => ⟨transl (y : Fin G.n → Kb) I, hcomp y⟩) (fun y z hyz =>
      Subtype.ext ((hwd y z).1 (Quotient.sound hyz)))
  have hf : Function.Injective f := by
    intro x x'
    refine QuotientAddGroup.induction_on x fun y => ?_
    refine QuotientAddGroup.induction_on x' fun z => ?_
    intro h
    exact (hwd y z).2 (congrArg Subtype.val h)
  have hfinC : Finite {W : Set (Fin G.n → Kb) // IsComponentOf W M} :=
    (ZilberPink.Infra.setOf_isComponentOf_finite (C := Kb) hM.closed).to_subtype
  have hfinQ : Finite Q := Finite.of_injective f hf
  -- the component count (Heintz)
  set S : Set (MvPolynomial (Fin G.n) Kb) :=
    Set.range fun p : Σ lam, Fin (k lam) => rowPoly G (N p.1 p.2) with hSdef
  have hMS : M = MvPolynomial.zeroLocus Kb (Ideal.span S) := by
    ext y
    have key : y ∈ MvPolynomial.zeroLocus Kb (Ideal.span S) ↔
        Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval (R := Kb) y) :=
      ⟨fun hy p hp => RingHom.mem_ker.2 (hy p hp), fun hy p hp => RingHom.mem_ker.1 (hy hp)⟩
    rw [key, Ideal.span_le, hSdef, Set.range_subset_iff]
    constructor
    · intro hy p
      exact RingHom.mem_ker.2 (by rw [← rowMap_eq_aeval G (hN p.1 p.2)]; exact hy p.1 p.2)
    · intro hy lam i
      have := RingHom.mem_ker.1 (hy ⟨lam, i⟩)
      rw [← rowMap_eq_aeval G (hN lam i)] at this
      exact this
  have hcard : Nat.card {W : Set (Fin G.n → Kb) // IsComponentOf W M} ≤ (max d 1) ^ G.n :=
    Infra.KerComponents.natCard_components_le_pow (le_max_right d 1) S
      (by rintro _ ⟨p, rfl⟩; exact (hd p.1 p.2).trans (le_max_left _ _)) hMS
  have hQcard : Nat.card Q ≤ (max d 1) ^ G.n :=
    (Nat.card_le_card_of_injective f hf).trans hcard
  obtain ⟨e, he, hedeg, hekill⟩ := Infra.KerComponents.exists_annihilator_of_finite (Fq := Fq) Q
  refine ⟨e, he, ?_, fun z hz => ?_⟩
  · have h1 : Fintype.card Fq ^ e.natDegree ≤ (max d 1) ^ G.n := hedeg.trans hQcard
    have h2 : ((Fintype.card Fq ^ e.natDegree : ℕ) : ℝ) ≤ (((max d 1) ^ G.n : ℕ) : ℝ) :=
      by exact_mod_cast h1
    simpa [Nat.cast_pow, Nat.cast_max] using h2
  · have h := hekill (QuotientAddGroup.mk (⟨z, hz⟩ : Ms))
    have h' : (QuotientAddGroup.mk (phiMs e ⟨z, hz⟩) : Q) = QuotientAddGroup.mk 0 := h
    rw [QuotientAddGroup.eq] at h'
    have h'' : ((-(phiMs e ⟨z, hz⟩) + 0 : Ms) : Fin G.n → Kb) ∈ I := h'
    simp only [add_zero, AddSubgroup.coe_neg] at h''
    have := hIc.1.neg_mem _ h''
    rw [neg_neg] at this
    exact this

omit [Fintype Fq] in
theorem totalDegree_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The degree of `f_b` is at most `max q^e` over the nonzero coefficients `b_{j,e}`. -/
theorem rowPoly_totalDegree_le {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (d : ℕ) (hd : ∀ j e, b j e ≠ 0 → Fintype.card Fq ^ e ≤ d) :
    (rowPoly G b).totalDegree ≤ d := by
  unfold rowPoly
  refine totalDegree_sum_le _ _ _ fun j _ => ?_
  obtain ⟨B, hB⟩ := (hb j).2.2.1
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (B + 1))]
  · refine totalDegree_sum_le _ _ _ fun e _ => ?_
    by_cases hbe : b j e = 0
    · simp [hbe]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
      exact hd j e hbe
  · intro e he
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply he
    simp [hB e (by omega)]

/-- **Kernel exponent** (manuscript, proof of `prop:galoisblock`, torsion step, first sentence):
for rows of size `|N| ≤ X`, the finite `A`-module `ker f_N / (ker f_N)^0` is killed by some
`e' ∈ A ∖ {0}` with `|e'| ≤ c X^κ`. Proved from `endo_tauDeg_bound` (the `f_b` have degree
`≤ c X^κ`) and `kerRows_exponent_of_degree` (Heintz's Bezout inequality). -/
theorem galois_kernel_exponent (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (X : ℝ) (k : Fin G.cd.ℓ → ℕ)
      (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb), 1 ≤ X → (∀ lam i, IsRow G lam (N lam i)) →
        rowsNorm G N ≤ X →
        ∃ e : Polynomial Fq, e ≠ 0 ∧ (Fintype.card Fq : ℝ) ^ e.natDegree ≤ c * X ^ κ ∧
          ∀ z ∈ kerRows G Kb N, G.Phi Kb e z ∈ idComp (kerRows G Kb N) := by
  obtain ⟨c, κ, hc, hκ, hdeg⟩ := endo_tauDeg_bound G hG
  set c' : ℝ := max c 1 with hc'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  refine ⟨c' ^ G.n, κ * G.n + 1, by positivity, by positivity, ?_⟩
  intro X k N hX hN hnorm
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  have hXk : 1 ≤ X ^ κ := Real.one_le_rpow hX hκ.le
  set d : ℕ := ⌊c * X ^ κ⌋₊ with hddef
  have hentry : ∀ lam i j, absE (G.E lam) (N lam i j 0) ≤ X := by
    intro lam i j
    refine le_trans ?_ hnorm
    unfold rowsNorm
    have hb1 : BddAbove (Set.range fun lam : Fin G.cd.ℓ =>
        ⨆ (i : Fin (k lam)) (j : G.Idx lam), absE (G.E lam) (N lam i j 0)) :=
      (Set.finite_range _).bddAbove
    have hb2 : BddAbove (Set.range fun i : Fin (k lam) =>
        ⨆ (j : G.Idx lam), absE (G.E lam) (N lam i j 0)) := (Set.finite_range _).bddAbove
    have hb3 : BddAbove (Set.range fun j : G.Idx lam => absE (G.E lam) (N lam i j 0)) :=
      (Set.finite_range _).bddAbove
    exact (le_ciSup hb3 j).trans ((le_ciSup hb2 i).trans (le_ciSup hb1 lam))
  have hdN : ∀ lam i, (rowPoly G (N lam i)).totalDegree ≤ d := by
    intro lam i
    refine rowPoly_totalDegree_le G (hN lam i) d fun j e hbe => ?_
    refine Nat.le_floor ?_
    have := hdeg X lam (N lam i j) hX (hN lam i j) (hentry lam i j) e hbe
    exact_mod_cast this
  obtain ⟨e, he, hebd, hek⟩ := kerRows_exponent_of_degree G hG d k N hN hdN
  refine ⟨e, he, le_trans hebd ?_, hek⟩
  have hmax1 : max (d : ℝ) 1 ≤ c' * X ^ κ := by
    refine max_le ?_ ?_
    · calc (d : ℝ) ≤ c * X ^ κ := Nat.floor_le (by positivity)
        _ ≤ c' * X ^ κ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · nlinarith
  have h0 : (0 : ℝ) ≤ max (d : ℝ) 1 := le_trans zero_le_one (le_max_right _ _)
  calc max (d : ℝ) 1 ^ G.n ≤ (c' * X ^ κ) ^ G.n := pow_le_pow_left₀ h0 hmax1 _
    _ = c' ^ G.n * X ^ (κ * G.n) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ κ), ← Real.rpow_mul hX0]
    _ ≤ c' ^ G.n * X ^ (κ * G.n + 1) := by
      refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)

/-- **Translate** (manuscript, end of the proof of `prop:galoisblock`, "as in
`lem:normalized`(e)"): if `e'` kills `ker f_N / (ker f_N)^0` and `a_λ` kills every `f_b(y)`, `b` a
row of `N_λ`, then `y ∈ t + (ker f_N)^0` for a `t` killed by `e' ∏_λ a_λ`. (Rows commute with
`ψ_a`, so `Φ_{∏ a_λ}(y) ∈ ker f_N` and `Φ_{e' ∏ a_λ}(y) ∈ (ker f_N)^0`; this connected subgroup is
`Φ`-stable, hence `Φ_{e' ∏ a_λ}`-divisible by `normalized_divisible`.) -/
theorem galois_translate (hG : IsNormalized G) (hmax : HasMaxOrders G) (k : Fin G.cd.ℓ → ℕ)
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (hN : ∀ lam i, IsRow G lam (N lam i))
    (y : Fin G.n → Kb) (e : Polynomial Fq) (he : e ≠ 0)
    (heN : ∀ z ∈ kerRows G Kb N, G.Phi Kb e z ∈ idComp (kerRows G Kb N))
    (a : Fin G.cd.ℓ → Polynomial Fq) (ha : ∀ lam, a lam ≠ 0)
    (hay : ∀ lam i, evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) (a lam))
      (rowMap G (N lam i) y) = 0) :
    ∃ t : Fin G.n → Kb, G.Phi Kb (e * ∏ lam, a lam) t = 0 ∧
      y ∈ transl t (idComp (kerRows G Kb N)) := by
  classical
  have hker : G.Phi Kb (∏ lam, a lam) y ∈ kerRows G Kb N := by
    intro lam i
    rw [rowMap_Phi G hG lam _ (hN lam i), ← Finset.prod_erase_mul _ _ (Finset.mem_univ lam),
      ZilberPink.Infra.evalAdd_phiAG_mul, hay lam i, ZilberPink.Infra.evalAdd_phiAG_zero]
  have hmem : G.Phi Kb (e * ∏ lam, a lam) y ∈ idComp (kerRows G Kb N) := by
    rw [ZilberPink.Infra.Phi_mul']
    exact heN _ hker
  have hprod : e * ∏ lam, a lam ≠ 0 :=
    mul_ne_zero he (Finset.prod_ne_zero_iff.2 fun lam _ => ha lam)
  obtain ⟨h, hh, hPh⟩ := kerRows_idComp_divisible G hG k N hN _ hprod _ hmem
  refine ⟨y - h, ?_, h, hh, sub_add_cancel y h⟩
  rw [ZilberPink.Infra.Phi_sub', hPh, sub_self]

/-- **Torsion step** of `prop:galoisblock`, assembled from `galois_kernel_exponent`,
`galois_torsion_exponent` and `galois_translate`. -/
theorem galois_torsion_step (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hPR : H_PinkRutsche Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (X : ℝ) (y : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ)
      (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb), 1 ≤ X → IsTorsRelBasis G Kb y k N →
        rowsNorm G N ≤ X →
        ∃ (a : Polynomial Fq) (t : Fin G.n → Kb), a ≠ 0 ∧ G.Phi Kb a t = 0 ∧
          y ∈ transl t (idComp (kerRows G Kb N)) ∧
          (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c * X ^ κ * (fullDeg K y : ℝ) ^ κ := by
  classical
  obtain ⟨c1, κ1, hc1, hκ1, hE⟩ := galois_kernel_exponent G hP hT hG hmax
  have hA0 := fun lam => galois_torsion_exponent G hPR hG hmax K hK lam
  choose cA κA hcA hκA hA using hA0
  set κ : ℝ := κ1 + ∑ lam, κA lam with hκdef
  have hsum0 : 0 ≤ ∑ lam, κA lam := Finset.sum_nonneg fun lam _ => (hκA lam).le
  refine ⟨c1 * ∏ lam, cA lam, κ, mul_pos hc1 (Finset.prod_pos fun lam _ => hcA lam),
    by positivity, ?_⟩
  intro X y k N hX hN hnorm
  obtain ⟨e, he, hedeg, heN⟩ := hE X k N hX (fun lam i => (hN lam).1 i) hnorm
  have hA1 := fun lam => hA lam y
  choose a ha hadeg hakill using hA1
  have hay : ∀ lam i, evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) (a lam))
      (rowMap G (N lam i) y) = 0 := fun lam i =>
    hakill lam _ (rowMap_mem_adjoin G K hK lam _ ((hN lam).1 i) y) ((hN lam).2.1 i)
  obtain ⟨t, ht, hyt⟩ :=
    galois_translate G hG hmax k N (fun lam i => (hN lam).1 i) y e he heN a ha hay
  have hprod : (∏ lam, a lam) ≠ 0 := Finset.prod_ne_zero_iff.2 fun lam _ => ha lam
  refine ⟨e * ∏ lam, a lam, t, mul_ne_zero he hprod, ht, hyt, ?_⟩
  set D : ℝ := (fullDeg K y : ℝ) with hDdef
  have hD : 1 ≤ D := by rw [hDdef]; exact_mod_cast one_le_fullDeg K y
  have hDpos : 0 < D := lt_of_lt_of_le one_pos hD
  have hX0 : 0 ≤ X := le_trans zero_le_one hX
  rw [Polynomial.natDegree_mul he hprod, Polynomial.natDegree_prod _ _ fun lam _ => ha lam,
    pow_add, ← Finset.prod_pow_eq_pow_sum]
  have h1 : ∏ lam, (Fintype.card Fq : ℝ) ^ (a lam).natDegree ≤
      (∏ lam, cA lam) * D ^ (∑ lam, κA lam) := by
    rw [Real.rpow_sum_of_pos hDpos, ← Finset.prod_mul_distrib]
    gcongr with lam
    exact hadeg lam
  have h2 : X ^ κ1 ≤ X ^ κ := Real.rpow_le_rpow_of_exponent_le hX (by rw [hκdef]; linarith)
  have h3 : D ^ (∑ lam, κA lam) ≤ D ^ κ :=
    Real.rpow_le_rpow_of_exponent_le hD (by rw [hκdef]; linarith)
  calc (Fintype.card Fq : ℝ) ^ e.natDegree * ∏ lam, (Fintype.card Fq : ℝ) ^ (a lam).natDegree
      ≤ (c1 * X ^ κ1) * ((∏ lam, cA lam) * D ^ (∑ lam, κA lam)) :=
        mul_le_mul hedeg h1 (by positivity) (by positivity)
    _ ≤ (c1 * X ^ κ) * ((∏ lam, cA lam) * D ^ κ) := by
        have : 0 ≤ ∏ lam, cA lam := Finset.prod_nonneg fun lam _ => (hcA lam).le
        gcongr
    _ = c1 * (∏ lam, cA lam) * X ^ κ * D ^ κ := by ring

/-! ### Assembly -/

/-- **`prop:galoisblock` for all blocks at once** (with the gluing of the proof of `thm:galois`):
a normalized product with maximal orders, any number of classes, `D = [K(y) : K]`. -/
theorem galois_all (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (y : Fin G.n → Kb), 0 ≤ h₀ → hhat G y ≤ h₀ →
      cx G Kb y ≤ c * (1 + h₀) ^ κ * (fullDeg K y : ℝ) ^ κ := by
  obtain ⟨c1, κ1, hc1, hκ1, hS⟩ := galois_short_relations G hP hT hBG hG hmax K hK
  obtain ⟨c2, κ2, hc2, hκ2, hTs⟩ := galois_torsion_step G hP hT hPR hG hmax K hK
  set c1' : ℝ := max 1 c1 with hc1'
  have hc1'1 : 1 ≤ c1' := le_max_left _ _
  have hc1'0 : 0 < c1' := lt_of_lt_of_le one_pos hc1'1
  set κ : ℝ := κ1 + κ1 * κ2 + κ2 with hκdef
  refine ⟨c1' + c2 * c1' ^ κ2, κ, by positivity, by positivity, ?_⟩
  intro h₀ y hh₀ hy
  obtain ⟨k, N, hN, hnorm⟩ := hS h₀ y hh₀ hy
  set u : ℝ := 1 + h₀ with hudef
  set D : ℝ := (fullDeg K y : ℝ) with hDdef
  have hu : 1 ≤ u := by rw [hudef]; linarith
  set X : ℝ := max 1 (c1 * u ^ κ1 * D ^ κ1) with hXdef
  obtain ⟨a, t, ha, hat, hyt, hdeg⟩ :=
    hTs X y k N (le_max_left _ _) hN (hnorm.trans (le_max_right _ _))
  rw [← hDdef] at hdeg
  have hq1 : (1 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ a.natDegree :=
    one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hD : 1 ≤ D := by
    by_contra hlt
    rw [not_le] at hlt
    have hD0 : D = 0 := by
      rw [hDdef] at hlt ⊢
      have : fullDeg K y < 1 := by exact_mod_cast hlt
      have : fullDeg K y = 0 := by omega
      rw [this, Nat.cast_zero]
    rw [hD0, Real.zero_rpow hκ2.ne', mul_zero] at hdeg
    linarith
  have hcx : cx G Kb y ≤ max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro c ⟨k', N', a', t', -, -, -, -, rfl⟩
      exact le_trans (by positivity) (le_max_right _ _)
    · exact ⟨k, N, a, t, hN, ha, hat, hyt, rfl⟩
  have hu0 : 0 ≤ u := by linarith
  have hD0 : 0 ≤ D := by linarith
  have huk1 : 1 ≤ u ^ κ1 := Real.one_le_rpow hu hκ1.le
  have hDk1 : 1 ≤ D ^ κ1 := Real.one_le_rpow hD hκ1.le
  have hW : 1 ≤ u ^ κ1 * D ^ κ1 := one_le_mul_of_one_le_of_one_le huk1 hDk1
  have hX : X ≤ c1' * (u ^ κ1 * D ^ κ1) := by
    refine max_le ?_ ?_
    · nlinarith
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hX0 : 0 ≤ X := le_trans zero_le_one (le_max_left _ _)
  have hXk : X ^ κ2 ≤ c1' ^ κ2 * (u ^ (κ1 * κ2) * D ^ (κ1 * κ2)) := by
    calc X ^ κ2 ≤ (c1' * (u ^ κ1 * D ^ κ1)) ^ κ2 := Real.rpow_le_rpow hX0 hX hκ2.le
      _ = c1' ^ κ2 * (u ^ (κ1 * κ2) * D ^ (κ1 * κ2)) := by
        rw [Real.mul_rpow hc1'0.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hu0, ← Real.rpow_mul hD0]
  have hle1 : κ1 ≤ κ := by rw [hκdef]; nlinarith
  have hle2 : κ1 * κ2 ≤ κ := by rw [hκdef]; nlinarith
  have hle3 : κ1 * κ2 + κ2 ≤ κ := by rw [hκdef]; nlinarith
  set W : ℝ := u ^ κ * D ^ κ with hWdef
  have hW0 : 0 ≤ W := by positivity
  have hR : rowsNorm G N ≤ c1' * W := by
    calc rowsNorm G N ≤ c1 * u ^ κ1 * D ^ κ1 := hnorm
      _ ≤ c1' * u ^ κ1 * D ^ κ1 := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ c1' * W := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu hle1)
            (Real.rpow_le_rpow_of_exponent_le hD hle1) (by positivity) (by positivity)) hc1'0.le
  have hA : (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c2 * c1' ^ κ2 * W := by
    calc (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c2 * X ^ κ2 * D ^ κ2 := hdeg
      _ ≤ c2 * (c1' ^ κ2 * (u ^ (κ1 * κ2) * D ^ (κ1 * κ2))) * D ^ κ2 := by
        gcongr
      _ = c2 * c1' ^ κ2 * (u ^ (κ1 * κ2) * D ^ (κ1 * κ2 + κ2)) := by
        rw [Real.rpow_add (by linarith)]; ring
      _ ≤ c2 * c1' ^ κ2 * W := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu hle2)
            (Real.rpow_le_rpow_of_exponent_le hD hle3) (by positivity) (by positivity))
          (by positivity)
  calc cx G Kb y ≤ max (rowsNorm G N) ((Fintype.card Fq : ℝ) ^ a.natDegree) := hcx
    _ ≤ (c1' + c2 * c1' ^ κ2) * W := by
      refine max_le ?_ ?_
      · nlinarith [show 0 ≤ c2 * c1' ^ κ2 * W by positivity]
      · nlinarith [show 0 ≤ c1' * W by positivity]
    _ = (c1' + c2 * c1' ^ κ2) * u ^ κ * D ^ κ := by rw [hWdef]; ring

/-- **`prop:galoisblock`** (frozen `galois_block`). -/
theorem galois_block_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hPR : H_PinkRutsche Fq Kb) (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (h1 : G.cd.ℓ = 1) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (y : Fin G.n → Kb), 0 ≤ h₀ → hhat G y ≤ h₀ →
      cx G Kb y ≤ c * (1 + h₀) ^ κ * (fullDeg K y : ℝ) ^ κ :=
  galois_all G hP hT hPR hBG hG hmax K hK

/-- **`thm:galois`** from `galois_all` and `cor:insep` (`InsepBoundHyp`). -/
theorem galois_of_insep (hins : InsepBoundHyp (Fq := Fq) (Kb := Kb))
    (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (V : Set (Fin G.n → Kb))
    (hV : IsIrred V) (hVK : IsDefinedOver K V) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (x : Fin G.n → Kb), x ∈ optimalPoints G Kb V →
      0 ≤ h₀ → hhat G x ≤ h₀ → cx G Kb x ≤ c * (1 + h₀) ^ κ * (sepDeg K x : ℝ) ^ κ := by
  obtain ⟨c, κ, hc, hκ, hb⟩ := galois_all G hP hT hPR hBG hG hmax K hK
  obtain ⟨N₀, hN₀⟩ := hins G hP hT hG hmax K hK V hV hVK
  set M : ℝ := (N₀ : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  refine ⟨c * M ^ κ, κ, by positivity, hκ, ?_⟩
  intro h₀ x hx hh₀ hhx
  have h1 := hb h₀ x hh₀ hhx
  have hmul : fullDeg K x = sepDeg K x * insepDeg K x :=
    (Field.finSepDegree_mul_finInsepDegree K (IntermediateField.adjoin K (Set.range x))).symm
  have hfull : (fullDeg K x : ℝ) ≤ M * (sepDeg K x : ℝ) := by
    rw [hmul, Nat.cast_mul, mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := hN₀ x hx
    rw [hM]
    exact_mod_cast Nat.le_succ_of_le this
  have h2 : (fullDeg K x : ℝ) ^ κ ≤ (M * (sepDeg K x : ℝ)) ^ κ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfull hκ.le
  rw [Real.mul_rpow hM0.le (Nat.cast_nonneg _)] at h2
  have h3 : 0 ≤ c * (1 + h₀) ^ κ := by positivity
  calc cx G Kb x ≤ c * (1 + h₀) ^ κ * (fullDeg K x : ℝ) ^ κ := h1
    _ ≤ c * (1 + h₀) ^ κ * (M ^ κ * (sepDeg K x : ℝ) ^ κ) := mul_le_mul_of_nonneg_left h2 h3
    _ = c * M ^ κ * (1 + h₀) ^ κ * (sepDeg K x : ℝ) ^ κ := by ring

/-- **`thm:galois`** (frozen `galois`), from `galois_of_insep` and `insep_bound_proof` (ZL-13). -/
theorem galois_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hPR : H_PinkRutsche Fq Kb)
    (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (V : Set (Fin G.n → Kb))
    (hV : IsIrred V) (hVK : IsDefinedOver K V) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (x : Fin G.n → Kb), x ∈ optimalPoints G Kb V →
      0 ≤ h₀ → hhat G x ≤ h₀ → cx G Kb x ≤ c * (1 + h₀) ^ κ * (sepDeg K x : ℝ) ^ κ :=
  galois_of_insep G (fun G' hP' hT' hG' hmax' K' hK' V' hV' hVK' =>
    insep_bound_proof G' hP' hT' hG' hmax' K' hK' V' hV' hVK') hP hT hPR hBG hG hmax K hK V hV hVK

end Galois

end

end ZilberPinkLowDim
