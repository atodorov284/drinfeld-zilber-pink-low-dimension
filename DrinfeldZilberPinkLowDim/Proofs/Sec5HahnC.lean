module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.ZL2
public import DrinfeldZilberPinkLowDim.Proofs.Quotient
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.VarDim
public import DrinfeldZilberPinkLowDim.Infra.HahnFrob
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnStab

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `lem:hahn`(c)

Task ZL-19, label `lem:hahn`(c) of `ZilberPinkLowDim.Sec5Draft`. `hahn_c_proof` has the exact type
of `ZilberPinkLowDim.Sec5.hahn_c` (`Proofs/Sec5Hahn.lean`). Author: `opus-zpl-s5r`.

## Proof route (manuscript, `lem:hahn`(c))

Let `S = {z : F(y + z) = F(y)}` be the stabilizer of `X = {F = 0}` and
`S_A = ⋂_a Φ_a^{-1}(S)` (`stabA`, on `k̄`-points). Then:

1. `S_A` is an algebraic subgroup of the sub-product `G''` with `Φ_T(S_A) ⊆ S_A`. By
   `lem:normalized`(b) (`normalized_closed_subgroup_proof`, using `H_Pink`, `H_Tate`) its identity
   component is special and `Φ_e(S_A) ⊆ S_A^0` for some `e ≠ 0`; by `prop:quotient`
   (`quotient_proof`) `S_A^0 = (ker f_N)^0` for a blockwise matrix `N` of rows of endomorphisms.
   This is `stabA_special` (rows `c_j`, with `f_{c_j} ∘ Φ_e = 0` on `S_A` and
   `(⋂_j ker f_{c_j})^0 ⊆ S_A`).
2. **Hahn step** (`hahn_key`): if an integral row `c` has `f_c ∘ Φ_e = 0` on `S_A`, then
   `c · g = 0`. Manuscript: `E_X(g) = 0` and homogeneity put `Θ(ag)(Y)` into `S(𝓗)` for all
   `a ∈ A`, so `Θ(g)(Y) ∈ S_A(𝓗)`; by the Nullstellensatz `f_c(Φ_e(Θ(g)(Y))) = 0`, that is
   `Θ(e c · g)(Y) = 0`, and `Θ` is injective.
3. So every row `c_j` is orthogonal to `g`, hence `H_{R_g} ⊆ (⋂_j ker f_{c_j})^0 ⊆ S_A ⊆ S`
   (`a = 1`), which gives `X + H_{R_g} = X`.
4. `dim H_{R_g} ≥ 1` (`hrg_dim`): `H_{R_g}` contains the special subgroup of the sub-product cut
   out by the `E`-rational forms vanishing on `β ⊙ g`, of dimension `≥ 1` since `g ≠ 0`.

## Status

Proved: `stabA_special`, `hrg_dim`, `aeval_eq_zero_of_stabA` (Nullstellensatz transfer),
`hahn_key` (from the two helpers below) and `hahn_c_proof`. Open (sorried, exact statements):
`hahnPt_stab` (`Θ(g)(Y) ∈ S_A(𝓗)`: homogeneity of `E_X` and algebraic independence of `p`) and
`theta_row_eq_zero` (`f_c(Φ_e(Θ(g)(Y))) = Θ(e c · g)(Y)` and injectivity of `Θ(·)(Y)`). Both need
the theory of `Θ = thetaCoeff` (stabilization of the coefficients, additivity, `Θ(bx) = ψ_b Θ(x)`
for `b ∈ R_λ`, `deg Θ(x) = r log_q |x|`), which does not exist yet.
-/

universe v w

namespace ZilberPinkLowDim.Sec5.HahnC

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
  [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

/-- `Φ_a` on the sub-product with block map `β`: coordinate `i` is acted on by `ψ_{β i, a}`. -/
def PhiB {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq) (y : Fin N → Kb) : Fin N → Kb :=
  fun i => evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (β i)) a) (y i)

/-- `S_A = ⋂_a Φ_a^{-1}(S)`, `S = {z : F(y + z) = F(y)}` the stabilizer of `{F = 0}`. -/
def stabA {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) : Set (Fin N → Kb) :=
  {z | ∀ (a : Polynomial Fq) (x : Fin N → Kb),
    MvPolynomial.eval (x + PhiB G β a z) F = MvPolynomial.eval x F}

/-- The set whose identity component is `H_{R_g}` (`HRgSet G β g = idComp (hrgBase G β g)`). -/
def hrgBase {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) : Set (Fin N → Kb) :=
  {y | ∀ (lam : Fin G.cd.ℓ) (c : BIdx G β lam → G.E lam),
    (∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) → ∑ i, coeEHom G lam (c i) * g lam i = 0 →
      rowEvalB G β (fun i => (c i : Kb)) y = 0}

theorem HRgSet_eq {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) :
    HRgSet G β g = idComp (hrgBase G β g) := rfl

theorem idComp_mono {σ : Type*} {C : Type*} [Field C] {M M' : Set (σ → C)} (h : M ⊆ M') :
    idComp M ⊆ idComp M' := by
  intro x hx
  obtain ⟨Y, ⟨hY, h0, hYM⟩, hxY⟩ := Set.mem_sUnion.1 hx
  exact Set.mem_sUnion.2 ⟨Y, ⟨hY, h0, hYM.trans h⟩, hxY⟩

theorem idComp_subset {σ : Type*} {C : Type*} [Field C] (M : Set (σ → C)) : idComp M ⊆ M := by
  intro x hx
  obtain ⟨Y, ⟨-, -, hYM⟩, hxY⟩ := Set.mem_sUnion.1 hx
  exact hYM hxY

/-! ## Step 1: the stabilizer `S_A` and its special identity component -/

/-! ### `Φ_a` and `S_A` as a closed `Φ_T`-stable subgroup -/

theorem PhiB_add {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq) (y y' : Fin N → Kb) :
    PhiB G β a (y + y') = PhiB G β a y + PhiB G β a y' :=
  funext fun i => ZilberPink.Infra.evalAdd_phiAG_add (G.cd.ψ (β i)) Kb a (y i) (y' i)

theorem PhiB_zero {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq) :
    PhiB G β a 0 = 0 := by
  have h := PhiB_add G β a 0 0
  rw [add_zero] at h
  exact (add_eq_left.1 h.symm)

theorem PhiB_neg {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq) (y : Fin N → Kb) :
    PhiB G β a (-y) = -PhiB G β a y := by
  have h := PhiB_add G β a y (-y)
  rw [add_neg_cancel, PhiB_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem PhiB_mul {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a b : Polynomial Fq) (y : Fin N → Kb) :
    PhiB G β a (PhiB G β b y) = PhiB G β (a * b) y :=
  funext fun i => (ZilberPink.Infra.evalAdd_phiAG_mul (G.cd.ψ (β i)) Kb a b (y i)).symm

theorem PhiB_one {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (y : Fin N → Kb) : PhiB G β 1 y = y := by
  funext i
  exact ZilberPink.Infra.evalAdd_phiAG_one (G.cd.ψ (β i)) Kb _

/-- The polynomial map `x + Φ_a`. -/
def phiPolys {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq) (x : Fin N → Kb) :
    Fin N → MvPolynomial (Fin N) Kb :=
  fun i => MvPolynomial.C (x i) +
    Polynomial.aeval (MvPolynomial.X i) (Invariant.phiAPoly (G.cd.ψ (β i)) a)

theorem eval_phiPolys {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq) (x z : Fin N → Kb)
    (i : Fin N) : MvPolynomial.eval z (phiPolys G β a x i) = x i + PhiB G β a z i := by
  simp only [phiPolys, map_add, MvPolynomial.eval_C, PhiB]
  rw [ZilberPink.Infra.evalAdd_phiAG_eq_aeval (G.cd.ψ (β i)) Kb a (z i)]
  congr 1
  rw [← MvPolynomial.coe_aeval_eq_eval,
    show z i = MvPolynomial.aeval z (MvPolynomial.X i) from (MvPolynomial.aeval_X (R := Kb) z i).symm,
    Polynomial.aeval_algHom_apply]
  rfl

/-- The equations of `S_A`: `F(x + Φ_a(y)) - F(x)` for `a ∈ A`, `x ∈ k̄^N`. -/
def stabIdeal {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) :
    Ideal (MvPolynomial (Fin N) Kb) :=
  Ideal.span (Set.range fun p : Polynomial Fq × (Fin N → Kb) =>
    MvPolynomial.aeval (phiPolys G β p.1 p.2) F - MvPolynomial.C (MvPolynomial.eval p.2 F))

theorem stabA_eq_zeroLocus {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) :
    stabA G β F = MvPolynomial.zeroLocus Kb (stabIdeal G β F) := by
  ext z
  rw [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro hz f hf
    refine Submodule.span_induction (p := fun f _ => MvPolynomial.aeval z f = 0) ?_
      (map_zero _) (fun f g _ _ hf hg => by rw [map_add, hf, hg, add_zero])
      (fun a f _ hf => by rw [smul_eq_mul, map_mul, hf, mul_zero]) hf
    rintro _ ⟨⟨a, x⟩, rfl⟩
    change MvPolynomial.eval z (MvPolynomial.aeval (phiPolys G β a x) F -
      MvPolynomial.C (MvPolynomial.eval x F)) = 0
    rw [map_sub, WeakZilberPink.eval_aeval_polyMap,
      MvPolynomial.eval_C, sub_eq_zero]
    have : WeakZilberPink.polyMap (phiPolys G β a x) z = x + PhiB G β a z :=
      funext fun i => eval_phiPolys G β a x z i
    rw [this]
    exact hz a x
  · intro hz a x
    have h := hz _ (Ideal.subset_span ⟨(a, x), rfl⟩)
    change MvPolynomial.eval z (MvPolynomial.aeval (phiPolys G β a x) F -
      MvPolynomial.C (MvPolynomial.eval x F)) = 0 at h
    rw [map_sub, WeakZilberPink.eval_aeval_polyMap,
      MvPolynomial.eval_C, sub_eq_zero] at h
    have : WeakZilberPink.polyMap (phiPolys G β a x) z = x + PhiB G β a z :=
      funext fun i => eval_phiPolys G β a x z i
    rwa [this] at h

theorem stabA_isAlgSubgroup {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) :
    IsAlgSubgroup (stabA G β F) where
  closed := ⟨_, stabA_eq_zeroLocus G β F⟩
  zero_mem a x := by rw [PhiB_zero, add_zero]
  add_mem z hz z' hz' a x := by
    rw [PhiB_add, ← add_assoc, hz' a, hz a]
  neg_mem z hz a x := by
    have h := hz a (x + -PhiB G β a z)
    rw [neg_add_cancel_right] at h
    rw [PhiB_neg, h]

theorem stabA_phiT {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb)
    (b : Polynomial Fq) {z : Fin N → Kb} (hz : z ∈ stabA G β F) : PhiB G β b z ∈ stabA G β F := by
  intro a x
  rw [PhiB_mul]
  exact hz _ x

/-! ### The sub-product `G''` with block map `β` -/

/-- A coordinate of `G` in class `β i`. -/
def eMap {N : ℕ} (β : Fin N → Fin G.cd.ℓ) : Fin N → Fin G.n :=
  fun i => Classical.choose (G.cd.cls_surj (β i))

theorem cls_eMap {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (i : Fin N) : G.cd.cls (eMap G β i) = β i :=
  Classical.choose_spec (G.cd.cls_surj (β i))

/-- The sub-product `G''` on `Fin N`, coordinate `i` a copy of `ψ_{β i}`. -/
abbrev Gs {N : ℕ} (β : Fin N → Fin G.cd.ℓ) : ProdModule Fq Kb := ParamConstr.subProd G (eMap G β)

/-- The class of `G` of a class `μ` of `G''`. -/
def Lcl {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (μ : Fin (Gs G β).cd.ℓ) : Fin G.cd.ℓ :=
  ((ParamConstr.clsEquiv G (eMap G β)).symm μ).1

theorem Gs_ψ {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (μ : Fin (Gs G β).cd.ℓ) :
    (Gs G β).cd.ψ μ = G.cd.ψ (Lcl G β μ) := rfl

theorem Gs_cls_iff {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (μ : Fin (Gs G β).cd.ℓ) (i : Fin N) :
    (Gs G β).cd.cls i = μ ↔ β i = Lcl G β μ := by
  change ParamConstr.clsEquiv G (eMap G β) ⟨G.cd.cls (eMap G β i), _⟩ = μ ↔ _
  constructor
  · intro h
    have h' := congrArg (fun μ' => ((ParamConstr.clsEquiv G (eMap G β)).symm μ').1) h
    simp only [Equiv.symm_apply_apply] at h'
    rw [← cls_eMap G β i]
    exact h'
  · intro h
    have : (⟨G.cd.cls (eMap G β i), ParamConstr.cls_mem_clsSet G _ i⟩ :
        ParamConstr.clsSet G (eMap G β)) = (ParamConstr.clsEquiv G (eMap G β)).symm μ :=
      Subtype.ext ((cls_eMap G β i).trans h)
    rw [this]
    exact Equiv.apply_symm_apply _ _

theorem Gs_Phi (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (a : Polynomial Fq)
    (y : Fin N → Kb) : (Gs G β).Phi Kb a y = PhiB G β a y := by
  funext (i : Fin N)
  have h := hG.2 (eMap G β i)
  rw [cls_eMap] at h
  change evalAdd (Fintype.card Fq) (phiAG (G.φ (eMap G β i)) a) (y i) = _
  rw [h]
  rfl

/-- The index sets of `μ` in `G''` and of `Lcl μ` for `β`. -/
def idxEquiv {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (μ : Fin (Gs G β).cd.ℓ) :
    (Gs G β).Idx μ ≃ BIdx G β (Lcl G β μ) :=
  Equiv.subtypeEquivRight fun i => Gs_cls_iff G β μ i

/-- `f_c(y) = ∑_j ψ_{c_j}(y_j)` for a row with entries in `R_λ` (block map `β`). -/
theorem rowEvalB_eq_sum' {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam : Fin G.cd.ℓ)
    (c : BIdx G β lam → Kb) (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (y : Fin N → Kb) :
    rowEvalB G β c y = ∑ j, evalAdd (Fintype.card Fq) (endoOf G lam (c j)) (y j.1) := by
  unfold rowEvalB rowPolyB
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_finsum _ (Sec5PolarProof.endoOf_support_finite G lam (hc j) j.1)]
  unfold evalAdd
  refine finsum_congr fun e => ?_
  simp

/-- The row of `G`-differentials of a row of `G''`. -/
def rowOf {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {μ : Fin (Gs G β).cd.ℓ}
    (b : (Gs G β).Idx μ → ℕ → Kb) (hb : IsRow (Gs G β) μ b) :
    BIdx G β (Lcl G β μ) → G.E (Lcl G β μ) :=
  fun i => ⟨b ((idxEquiv G β μ).symm i) 0,
    ParamConstr.endDiffs_subset_endField _ ⟨_, hb _, rfl⟩⟩

theorem rowOf_mem {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {μ : Fin (Gs G β).cd.ℓ}
    (b : (Gs G β).Idx μ → ℕ → Kb) (hb : IsRow (Gs G β) μ b) (i : BIdx G β (Lcl G β μ)) :
    ((rowOf G β b hb i : G.E (Lcl G β μ)) : Kb) ∈ endDiffs (G.cd.ψ (Lcl G β μ)) :=
  ⟨_, hb _, rfl⟩

theorem rowEvalB_rowOf {N : ℕ} (β : Fin N → Fin G.cd.ℓ) {μ : Fin (Gs G β).cd.ℓ}
    (b : (Gs G β).Idx μ → ℕ → Kb) (hb : IsRow (Gs G β) μ b) (y : Fin N → Kb) :
    rowEvalB G β (fun i => (rowOf G β b hb i : Kb)) y = rowMap (Gs G β) b y := by
  rw [rowEvalB_eq_sum' G β _ _ (rowOf_mem G β b hb)]
  unfold rowMap
  refine (Fintype.sum_equiv (idxEquiv G β μ) _ _ fun j => ?_).symm
  have hj : (idxEquiv G β μ).symm (idxEquiv G β μ j) = j := Equiv.symm_apply_apply _ _
  have hspec := Sec5PolarProof.endoOf_spec G (Lcl G β μ) (rowOf_mem G β b hb (idxEquiv G β μ j))
  have heq : endoOf G (Lcl G β μ) (rowOf G β b hb (idxEquiv G β μ j) : Kb) = b j := by
    refine Sec5PolarProof.endo_eq_of_diff' hspec.1 (hb j) ?_
    rw [hspec.2]
    change b ((idxEquiv G β μ).symm (idxEquiv G β μ j)) 0 = b j 0
    rw [hj]
  rw [heq]
  rfl

/-- **`S_A^0` is special, `Φ_e(S_A) ⊆ S_A^0`** (`lem:normalized`(b), `prop:quotient`), in terms of
rows over the `R_λ`. -/
theorem stabA_special (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) :
    ∃ e : Polynomial Fq, e ≠ 0 ∧ ∃ (ι : Type) (blk : ι → Fin G.cd.ℓ)
      (c : ∀ j, BIdx G β (blk j) → G.E (blk j)),
      (∀ j i, (c j i : Kb) ∈ endDiffs (G.cd.ψ (blk j))) ∧
      (∀ z ∈ stabA G β F, ∀ j, rowEvalB G β (fun i => (c j i : Kb)) (PhiB G β e z) = 0) ∧
      idComp {y | ∀ j, rowEvalB G β (fun i => (c j i : Kb)) y = 0} ⊆ stabA G β F := by
  have hGs : IsNormalized (Gs G β) := ParamConstr.subProd_isNormalized G (eMap G β) hG
  have hM : IsAlgSubgroup (stabA G β F : Set (Fin (Gs G β).n → Kb)) := stabA_isAlgSubgroup G β F
  have hTM : ∀ y ∈ (stabA G β F : Set (Fin (Gs G β).n → Kb)),
      (Gs G β).Phi Kb Polynomial.X y ∈ stabA G β F := fun (y : Fin N → Kb) hy => by
    have := stabA_phiT G β F Polynomial.X hy
    rw [← Gs_Phi G hG] at this
    exact this
  obtain ⟨⟨R, hR⟩, e, he, hkill⟩ :=
    normalized_closed_subgroup_proof (Gs G β) (C := Kb) hP hT hGs _ hM hTM
  obtain ⟨s, Nr, -, -, hNrow, -, -, hker, -⟩ :=
    QuotientProof.quotient_proof (Gs G β) (C := Kb) hP hT hGs R
  have hset : {y : Fin N → Kb | ∀ p : (Σ μ, Fin (s μ)),
      rowEvalB G β (fun i => (rowOf G β (Nr p.1 p.2) (hNrow p.1 p.2) i : Kb)) y = 0} =
      kerRows (Gs G β) Kb Nr := by
    ext y
    simp only [Set.mem_ofPred_eq, kerRows, rowEvalB_rowOf]
    exact ⟨fun h μ k => h ⟨μ, k⟩, fun h p => h p.1 p.2⟩
  refine ⟨e, he, (Σ μ, Fin (s μ)), fun p => Lcl G β p.1,
    fun p => rowOf G β (Nr p.1 p.2) (hNrow p.1 p.2), fun p i => rowOf_mem G β _ _ i, ?_, ?_⟩
  · intro z hz p
    have h1 := hkill z hz
    rw [hR, ← hker, Gs_Phi G hG] at h1
    have h2 := idComp_subset _ h1
    rw [rowEvalB_rowOf]
    exact h2 p.1 p.2
  · have h3 : idComp (kerRows (Gs G β) Kb Nr) ⊆
        (stabA G β F : Set (Fin (Gs G β).n → Kb)) := by
      rw [hker, ← hR]
      exact idComp_subset _
    rw [hset]
    exact h3

/-! ## Step 2: the Hahn step -/

/-! ### Points over field extensions and the Nullstellensatz -/

/-- `Φ_a` on points with coordinates in a field `L ⊇ k̄`. -/
def PhiL {L : Type*} [Field L] [Algebra Kb L] {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (a : Polynomial Fq) (w : Fin N → L) : Fin N → L :=
  fun i => evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (β i)) a) (w i)

theorem aeval_phiPolys {L : Type*} [Field L] [Algebra Kb L] {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (a : Polynomial Fq) (x : Fin N → Kb) (w : Fin N → L) (i : Fin N) :
    MvPolynomial.aeval w (phiPolys G β a x i) = algebraMap Kb L (x i) + PhiL G β a w i := by
  simp only [phiPolys, map_add, MvPolynomial.aeval_C, PhiL]
  rw [ZilberPink.Infra.evalAdd_phiAG_eq_aeval (G.cd.ψ (β i)) L a (w i)]
  congr 1
  rw [show w i = MvPolynomial.aeval w (MvPolynomial.X i) from (MvPolynomial.aeval_X (R := Kb) w i).symm,
    Polynomial.aeval_algHom_apply]

/-- **Nullstellensatz transfer**: a polynomial vanishing on `S_A(k̄)` vanishes at every point over
a field `L ⊇ k̄` satisfying the equations of `S_A`. -/
theorem aeval_eq_zero_of_stabA {L : Type*} [Field L] [Algebra Kb L] {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) (w : Fin N → L)
    (hw : ∀ (a : Polynomial Fq) (x : Fin N → Kb),
      MvPolynomial.aeval (fun i => algebraMap Kb L (x i) + PhiL G β a w i) F =
        algebraMap Kb L (MvPolynomial.eval x F))
    (P : MvPolynomial (Fin N) Kb) (hP : ∀ y ∈ stabA G β F, MvPolynomial.eval y P = 0) :
    MvPolynomial.aeval w P = 0 := by
  have hmem : P ∈ (stabIdeal G β F).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Kb) (stabIdeal G β F),
      ← stabA_eq_zeroLocus]
    exact MvPolynomial.mem_vanishingIdeal_iff.2 hP
  obtain ⟨k, hk⟩ := hmem
  have hJ : ∀ f ∈ stabIdeal G β F, MvPolynomial.aeval w f = 0 := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => MvPolynomial.aeval w f = 0) ?_
      (map_zero _) (fun f g _ _ hf hg => by rw [map_add, hf, hg, add_zero])
      (fun a f _ hf => by rw [smul_eq_mul, map_mul, hf, mul_zero]) hf
    rintro _ ⟨⟨a, x⟩, rfl⟩
    rw [map_sub, MvPolynomial.aeval_C, ← hw a x, MvPolynomial.aeval_eq_bind₁,
      MvPolynomial.aeval_bind₁]
    have : (fun i => MvPolynomial.aeval w (phiPolys G β a x i)) =
        fun i => algebraMap Kb L (x i) + PhiL G β a w i :=
      funext fun i => aeval_phiPolys G β a x w i
    rw [this, sub_self]
  have := hJ _ hk
  rw [map_pow] at this
  exact pow_eq_zero_iff'.1 this |>.1

/-! ### The Hahn point `Θ(g)(Y)` -/

/-- The Hahn field `𝓗 = κ((Y^ℚ))` of `E_X`. -/
abbrev Hk (N : ℕ) (Kb : Type v) [Field Kb] : Type v := HahnSeries ℚᵒᵈ (kappa N Kb)

/-- `Θ(g)(Y) ∈ 𝓗^N` (coordinate `i` is `Θ(g_{β i, i})(Y)`), the point of `E_X`. -/
def hahnPt {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) : Fin N → Hk N Kb :=
  fun i => thetaSeries G (kappa N Kb) (g (β i) ⟨i, rfl⟩)


/-- `f_c(w) = ∑_j ψ_{c_j}(w_j)` at a point over a field `L ⊇ k̄`. -/
theorem aeval_rowPolyB {L : Type*} [Field L] [Algebra Kb L] {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    {lam : Fin G.cd.ℓ} (c : BIdx G β lam → Kb) (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam))
    (w : Fin N → L) :
    MvPolynomial.aeval w (rowPolyB G β c) =
      ∑ j, evalAdd (Fintype.card Fq) (endoOf G lam (c j)) (w j.1) := by
  unfold rowPolyB
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_finsum _ (Sec5PolarProof.endoOf_support_finite G lam (hc j) j.1)]
  unfold evalAdd
  refine finsum_congr fun e => ?_
  rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

/-- `e ∈ A` as an element of `E_λ`. -/
def polyE (lam : Fin G.cd.ℓ) (e : Polynomial Fq) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) e)

theorem polyE_coe (lam : Fin G.cd.ℓ) (e : Polynomial Fq) :
    ((polyE G lam e : G.E lam) : Kb) = polyToK e := rfl

theorem polyE_mem (lam : Fin G.cd.ℓ) (e : Polynomial Fq) :
    ((polyE G lam e : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) ∧
      endoOf G lam (polyE G lam e : Kb) = phiAG (G.cd.ψ lam) e := by
  have hm := SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) (G.cd.ψ_s lam) e
  have h0 : phiAG (G.cd.ψ lam) e 0 = ((polyE G lam e : G.E lam) : Kb) := by
    change Invariant.phiAG (G.cd.ψ lam) e 0 = _
    rw [Invariant.phiAG_zero]; rfl
  have hmem : ((polyE G lam e : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := ⟨_, hm, h0⟩
  refine ⟨hmem, ?_⟩
  have hs := Sec5PolarProof.endoOf_spec G lam hmem
  exact Sec5PolarProof.endo_eq_of_diff' hs.1 hm (by rw [hs.2, h0])

theorem polyE_ne_zero (lam : Fin G.cd.ℓ) {e : Polynomial Fq} (he : e ≠ 0) : polyE G lam e ≠ 0 := by
  intro h
  apply he
  have h1 : algebraMap (Polynomial Fq) (RatFunc Fq) e = 0 :=
    (map_eq_zero_iff _ (algebraMap (RatFunc Fq) (G.E lam)).injective).mp h
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mp h1

/-- `b(Θ(x)(Y)) = Θ(b x)(Y)` for `b ∈ R_λ`. -/
theorem evalAdd_thetaSeries (hG : IsNormalized G) (hmax : HasMaxOrders G) (κ : Type*) [Field κ]
    [Algebra Kb κ] {lam : Fin G.cd.ℓ} (b : G.E lam) (hb : (b : Kb) ∈ endDiffs (G.cd.ψ lam))
    (x : Einf G lam) :
    evalAdd (Fintype.card Fq) (endoOf G lam (b : Kb)) (thetaSeries G κ x) =
      thetaSeries G κ (coeE G b * x) := by
  obtain ⟨B, hB⟩ := PolarScaling.endoOf_finite G lam hb
  unfold thetaSeries
  rw [HahnFrob.evalAdd_twSeriesHahn κ _ B hB _ (ThetaFacts.thetaCoeff_bddAbove G hG hmax x),
    ThetaFacts.thetaCoeff_mul_endo G hG hmax b hb x]

/-- `Θ(∑ x_j)(Y) = ∑ Θ(x_j)(Y)`. -/
theorem thetaSeries_sum (hG : IsNormalized G) (hmax : HasMaxOrders G) (κ : Type*) [Field κ]
    [Algebra Kb κ] {lam : Fin G.cd.ℓ} {ι : Type*} (s : Finset ι) (x : ι → Einf G lam) :
    thetaSeries G κ (∑ j ∈ s, x j) = ∑ j ∈ s, thetaSeries G κ (x j) := by
  let T : Einf G lam →+ HahnSeries ℚᵒᵈ κ :=
    { toFun := thetaSeries G κ
      map_zero' := ThetaFacts.thetaSeries_zero G hG hmax κ
      map_add' := ThetaFacts.thetaSeries_add G hG hmax κ }
  exact map_sum T x s

/-- **`Θ(g)(Y) ∈ S_A(𝓗)`** Manuscript, proof of `lem:hahn`(c): by homogeneity
`E_X(ag) = |a|^r E_X(g) = 0`, so `F(p + Θ(ag)(Y)) = F(p)`; since the `p_i` are algebraically
independent over the Hahn series with coefficients in `k̄`, `F(y + Θ(ag)(Y)) = F(y)` identically,
and `Θ(ag)(Y) = Φ_a(Θ(g)(Y))` (`(PQ)(x) = P(Q(x))` for `P = ψ_a`). -/
theorem hahnPt_stab (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (hβ : ∃ i, β i = lam0)
    (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) (hdim : vdim X + 1 = N)
    (g : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (hE : EX G β F g = 0) (a : Polynomial Fq) (x : Fin N → Kb) :
    MvPolynomial.aeval (fun i => algebraMap Kb (Hk N Kb) (x i) + PhiL G β a (hahnPt G β g) i) F =
      algebraMap Kb (Hk N Kb) (MvPolynomial.eval x F) := by
  have hPhi : PhiL G β a (hahnPt G β g) = fun i => thetaSeries G (kappa N Kb)
      (coeE G (polyE G (β i) a) * g (β i) ⟨i, rfl⟩) := by
    funext i
    simp only [PhiL, hahnPt]
    rw [← (polyE_mem G (β i) a).2]
    exact evalAdd_thetaSeries G hG hmax _ _ (polyE_mem G (β i) a).1 _
  rw [hPhi]
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ i, thetaSeries G (kappa N Kb) (coeE G (polyE G (β i) 0) * g (β i) ⟨i, rfl⟩) =
        0 := by
      intro i
      have : coeE G (polyE G (β i) 0) = 0 := by
        change coeEHom G (β i) (polyE G (β i) 0) = 0
        rw [polyE, map_zero, map_zero, map_zero]
      rw [this, zero_mul, HahnTheta.thetaSeries_zero G hG hmax]
    simp only [h0, add_zero]
    rw [show (fun i => algebraMap Kb (Hk N Kb) (x i)) = algebraMap Kb (Hk N Kb) ∘ x from rfl,
      MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hE' : EX G β F (fun lam i => coeE G (polyE G lam a) * g lam i) = 0 := by
      have := HahnTheta.EX_asmul_of G hG hmax β lam0 F g hg ha
      rw [hE, mul_zero] at this
      exact this
    exact HahnStab.stab_of_EX_zero G hG hmax β F _ hE' x

/-- **`f_c(Φ_e(Θ(g)(Y))) = 0` forces `c · g = 0`**. Manuscript: for a row `c` of block
`λ` over `R_λ`, `f_c(Φ_e(Θ(g)(Y))) = Θ(e c · g_λ)(Y)` (`f_b(Θ(w)(Y)) = Θ(b · w)(Y)`, additivity
of `Θ(·)(Y)`), the series `Θ(x)(Y)` vanishes only for `x = 0`, and `e ≠ 0`. -/
theorem theta_row_eq_zero (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) (e : Polynomial Fq) (he : e ≠ 0)
    (lam : Fin G.cd.ℓ) (c : BIdx G β lam → G.E lam)
    (hc : ∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam))
    (h0 : MvPolynomial.aeval (PhiL G β e (hahnPt G β g)) (rowPolyB G β (fun i => (c i : Kb))) = 0) :
    ∑ i, coeEHom G lam (c i) * g lam i = 0 := by
  classical
  have hE := polyE_mem G lam e
  have hcoord : ∀ j : BIdx G β lam, PhiL G β e (hahnPt G β g) j.1 =
      thetaSeries G (kappa N Kb) (coeE G (polyE G lam e) * g lam j) := by
    rintro ⟨j, rfl⟩
    unfold PhiL hahnPt
    rw [← hE.2]
    exact evalAdd_thetaSeries G hG hmax _ _ hE.1 _
  rw [aeval_rowPolyB G β _ hc] at h0
  simp_rw [hcoord] at h0
  rw [Finset.sum_congr rfl fun j _ => evalAdd_thetaSeries G hG hmax _ (c j) (hc j) _,
    ← thetaSeries_sum G hG hmax, ThetaFacts.thetaSeries_eq_zero_iff G hG hmax] at h0
  have h1 : coeE G (polyE G lam e) * ∑ i, coeEHom G lam (c i) * g lam i = 0 := by
    rw [← h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show coeEHom G lam (c j) = coeE G (c j) from rfl]
    ring
  have hne : coeE G (polyE G lam e) ≠ 0 := by
    change coeEHom G lam (polyE G lam e) ≠ 0
    exact (map_ne_zero _).mpr (polyE_ne_zero G lam he)
  exact (mul_eq_zero.mp h1).resolve_left hne

/-- **The Hahn step**: `E_X(g) = 0` forces every integral row `c` with `f_c ∘ Φ_e = 0` on
`S_A` (`e ≠ 0`) to be orthogonal to `g`. Manuscript: `Θ(g)(Y) ∈ S_A(𝓗)` (`hahnPt_stab`); by the
Nullstellensatz over `k̄` (`aeval_eq_zero_of_stabA`) the polynomial `f_c ∘ Φ_e` vanishes there,
and `theta_row_eq_zero`. -/
theorem hahn_key (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (hβ : ∃ i, β i = lam0)
    (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) (hdim : vdim X + 1 = N)
    (g : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (hE : EX G β F g = 0) (e : Polynomial Fq) (he : e ≠ 0) (lam : Fin G.cd.ℓ)
    (c : BIdx G β lam → G.E lam) (hc : ∀ i, (c i : Kb) ∈ endDiffs (G.cd.ψ lam))
    (hcS : ∀ z ∈ stabA G β F, rowEvalB G β (fun i => (c i : Kb)) (PhiB G β e z) = 0) :
    ∑ i, coeEHom G lam (c i) * g lam i = 0 := by
  refine theta_row_eq_zero G hG hmax β g e he lam c hc ?_
  have h := aeval_eq_zero_of_stabA G β F (hahnPt G β g)
    (hahnPt_stab G hG hmax β lam0 hβ F X hX hXF hdim g hg hg0 hE)
    (MvPolynomial.aeval (phiPolys G β e 0) (rowPolyB G β (fun i => (c i : Kb)))) (fun y hy => by
      rw [WeakZilberPink.eval_aeval_polyMap]
      have : WeakZilberPink.polyMap (phiPolys G β e 0) y = PhiB G β e y := by
        funext i; rw [WeakZilberPink.polyMap, eval_phiPolys, Pi.zero_apply, zero_add]
      rw [this]
      exact hcS y hy)
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁] at h
  have : (fun i => MvPolynomial.aeval (hahnPt G β g) (phiPolys G β e 0 i)) =
      PhiL G β e (hahnPt G β g) := by
    funext i; rw [aeval_phiPolys, Pi.zero_apply, map_zero, zero_add]
  rwa [this] at h

/-! ## Step 3: `H_{R_g} ⊆ S` -/

theorem HRgSet_subset_stabA (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (hβ : ∃ i, β i = lam0)
    (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) (hdim : vdim X + 1 = N)
    (g : BVec G β) (hg : ∀ lam, lam ≠ lam0 → g lam = 0) (hg0 : g lam0 ≠ 0)
    (hE : EX G β F g = 0) : HRgSet G β g ⊆ stabA G β F := by
  obtain ⟨e, he, ι, blk, c, hc, hcS, hsub⟩ := stabA_special G hP hT hG β F
  rw [HRgSet_eq]
  refine (idComp_mono (M' := {y | ∀ j, rowEvalB G β (fun i => (c j i : Kb)) y = 0})
    fun y hy j => ?_).trans hsub
  exact hy (blk j) (c j) (hc j) (hahn_key G hG hmax β lam0 hβ F X hX hXF hdim g hg hg0 hE e he
    (blk j) (c j) (hc j) fun z hz => hcS z hz j)

/-! ## Step 4: `dim H_{R_g} ≥ 1` -/

/-- `β''_j ∈ E` for the coordinates of the sub-product (normalized `G`). -/
def betaE (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (μ : Fin (Gs G β).cd.ℓ)
    (j : (Gs G β).Idx μ) : G.E (Lcl G β μ) :=
  ⟨(Gs G β).β j.1,
    PointClosureProof.beta_mem_E (ParamConstr.subProd_isNormalized G (eMap G β) hG) j⟩

theorem betaE_ne_zero (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (μ : Fin (Gs G β).cd.ℓ) (j : (Gs G β).Idx μ) : betaE G hG β μ j ≠ 0 := fun h =>
  (Gs G β).β_ne_zero j.1 (by simpa [betaE] using congrArg Subtype.val h)

/-- The relations of block `μ` of the sub-product orthogonal to `β ⊙ g`. -/
def relSub (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β)
    (μ : Fin (Gs G β).cd.ℓ) : Submodule (G.E (Lcl G β μ)) ((Gs G β).Idx μ → G.E (Lcl G β μ)) where
  carrier := {c | ∑ j, coeEHom G (Lcl G β μ) (c j * betaE G hG β μ j) *
    g (Lcl G β μ) (idxEquiv G β μ j) = 0}
  add_mem' {c c'} hc hc' := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib] at *
    rw [hc, hc', add_zero]
  zero_mem' := by simp
  smul_mem' a c hc := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, map_mul] at *
    rw [← Finset.mul_sum, hc, mul_zero]

/-- The relation system `R_g` on the sub-product. -/
def relG (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β) :
    (Gs G β).RelSys :=
  ⟨fun μ => relSub G hG β g μ⟩

theorem relG_dim_pos (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (g : BVec G β)
    (lam0 : Fin G.cd.ℓ) (hg0 : g lam0 ≠ 0) : 1 ≤ (relG G hG β g).dim := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, g lam0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (funext h)
  obtain ⟨j0, hj0⟩ := i0
  subst hj0
  set μ0 := (Gs G β).cd.cls j0 with hμ0
  have hL : β j0 = Lcl G β μ0 := (Gs_cls_iff G β μ0 j0).1 rfl
  -- the block `μ0` is a proper subspace
  have hprop : relSub G hG β g μ0 ≠ ⊤ := by
    intro htop
    have key : ∀ (lam' : Fin G.cd.ℓ) (h : Lcl G β μ0 = lam'), g lam' ⟨j0, by rw [← h, ← hL]⟩ ≠ 0 →
        False := by
      intro lam' h hne
      subst h
      let j0' : (Gs G β).Idx μ0 := ⟨j0, rfl⟩
      let c : (Gs G β).Idx μ0 → G.E (Lcl G β μ0) :=
        fun j => if j = j0' then (betaE G hG β μ0 j0')⁻¹ else 0
      have hc : c ∈ relSub G hG β g μ0 := htop ▸ Submodule.mem_top
      change ∑ j, coeEHom G (Lcl G β μ0) (c j * betaE G hG β μ0 j) *
        g (Lcl G β μ0) (idxEquiv G β μ0 j) = 0 at hc
      rw [Finset.sum_eq_single j0'] at hc
      · simp only [c, ite_true, inv_mul_cancel₀ (betaE_ne_zero G hG β μ0 j0'), map_one,
          one_mul] at hc
        exact hne hc
      · intro j _ hj
        simp [c, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact key (β j0) hL.symm (by convert hi0)
  have hlt : Module.finrank (G.E (Lcl G β μ0)) (relSub G hG β g μ0) <
      Fintype.card ((Gs G β).Idx μ0) := by
    have := Submodule.finrank_lt hprop
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hle : ∀ μ, Module.finrank (G.E (Lcl G β μ)) (relSub G hG β g μ) ≤
      Fintype.card ((Gs G β).Idx μ) := fun μ => by
    have := Submodule.finrank_le (relSub G hG β g μ)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have hsum : ∑ μ, Fintype.card ((Gs G β).Idx μ) = N := by
    rw [← Fintype.card_sigma]
    exact (Fintype.card_congr (Equiv.sigmaFiberEquiv (Gs G β).cd.cls)).trans (Fintype.card_fin N)
  have hcard : (relG G hG β g).card < N := by
    exact lt_of_lt_of_eq (Finset.sum_lt_sum (fun μ _ => hle μ) ⟨μ0, Finset.mem_univ _, hlt⟩) hsum
  have := (relG G hG β g).dim_add_card
  change _ + _ = N at this
  omega

theorem relG_specialSet_subset (hG : IsNormalized G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (g : BVec G β) :
    ((relG G hG β g).specialSet Kb : Set (Fin N → Kb)) ⊆ hrgBase G β g := by
  classical
  have hGs : IsNormalized (Gs G β) := ParamConstr.subProd_isNormalized G (eMap G β) hG
  intro (y : Fin N → Kb) hy lam c hc hcg
  by_cases hne : Nonempty (BIdx G β lam)
  swap
  · rw [not_nonempty_iff] at hne
    exact (rowEvalB_eq_sum' G β lam (fun i => (c i : Kb)) hc y).trans
      (Finset.sum_eq_zero fun x _ => (hne.false x).elim)
  obtain ⟨⟨i, hi⟩⟩ := hne
  set μ := (Gs G β).cd.cls i with hμ
  have hL : lam = Lcl G β μ := hi.symm.trans ((Gs_cls_iff G β μ i).1 rfl)
  subst hL
  let b : (Gs G β).Idx μ → ℕ → Kb := fun j => endoOf G (Lcl G β μ) (c (idxEquiv G β μ j))
  have hb : IsRow (Gs G β) μ b := fun j =>
    (Sec5PolarProof.endoOf_spec G (Lcl G β μ) (hc (idxEquiv G β μ j))).1
  let c' : (Gs G β).Idx μ → G.E (Lcl G β μ) :=
    fun j => c (idxEquiv G β μ j) * (betaE G hG β μ j)⁻¹
  have hc'R : c' ∈ (relG G hG β g).R μ := by
    change ∑ j, coeEHom G (Lcl G β μ) (c' j * betaE G hG β μ j) *
      g (Lcl G β μ) (idxEquiv G β μ j) = 0
    simp only [c', mul_assoc, inv_mul_cancel₀ (betaE_ne_zero G hG β μ _), mul_one]
    rw [← hcg]
    exact Fintype.sum_equiv (idxEquiv G β μ) _ _ fun j => rfl
  have hbc : ∀ j, b j 0 = (c' j : Kb) * (Gs G β).β j.1 := fun j => by
    change endoOf G (Lcl G β μ) (c (idxEquiv G β μ j) : Kb) 0 = _
    rw [(Sec5PolarProof.endoOf_spec G (Lcl G β μ) (hc (idxEquiv G β μ j))).2]
    change _ = ((c (idxEquiv G β μ j) * (betaE G hG β μ j)⁻¹ * betaE G hG β μ j :
      G.E (Lcl G β μ)) : Kb)
    rw [mul_assoc, inv_mul_cancel₀ (betaE_ne_zero G hG β μ _), mul_one]
  have h0 := QuotientProof.rowMap_eq_zero_of_mem (Gs G β) hGs (relG G hG β g) hb ⟨c', hc'R, hbc⟩ hy
  refine (rowEvalB_eq_sum' G β (Lcl G β μ) (fun i => (c i : Kb)) hc y).trans ?_
  rw [← h0]
  unfold rowMap
  exact (Fintype.sum_equiv (idxEquiv G β μ) _ _ fun j => rfl).symm

/-- **`dim H_{R_g} ≥ 1`** for `g = (g_{λ_0}, 0) ≠ 0`. -/
theorem hrg_dim (hG : IsNormalized G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ) (g : BVec G β) (hg0 : g lam0 ≠ 0) :
    1 ≤ varDim (HRgSet G β g) := by
  obtain ⟨hconn, hdim⟩ := special_isConnAlgSubgroup_proof (Gs G β) (C := Kb) (relG G hG β g)
  have hsub : ((relG G hG β g).specialSet Kb : Set (Fin N → Kb)) ⊆ HRgSet G β g :=
    Set.subset_sUnion_of_mem ⟨⟨hconn.1.closed, hconn.2⟩, hconn.1.zero_mem,
      relG_specialSet_subset G hG β g⟩
  refine le_trans ?_ (WeakZilberPink.varDim_mono hsub)
  change (1 : WithBot ℕ∞) ≤ varDim ((relG G hG β g).specialSet Kb)
  rw [hdim]
  exact_mod_cast relG_dim_pos G hG β g lam0 hg0

/-! ## `lem:hahn`(c) -/

theorem mem_of_eval_eq_zero {N : ℕ} {F : MvPolynomial (Fin N) Kb} {X : Set (Fin N → Kb)}
    (hX : IsIrred X) (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    {x : Fin N → Kb} (hx : MvPolynomial.eval x F = 0) : x ∈ X := by
  obtain ⟨I, hI⟩ := hX.1
  have hle : I ≤ MvPolynomial.vanishingIdeal Kb X := by
    rw [hI]; exact MvPolynomial.le_vanishingIdeal_zeroLocus I
  rw [hI]
  refine (MvPolynomial.zeroLocus_anti_mono hle) ?_
  rw [MvPolynomial.mem_zeroLocus_iff, hXF]
  intro f hf
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  simp [hx]

theorem eval_eq_zero_of_mem {N : ℕ} {F : MvPolynomial (Fin N) Kb} {X : Set (Fin N → Kb)}
    (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F}) {x : Fin N → Kb} (hx : x ∈ X) :
    MvPolynomial.eval x F = 0 := by
  have : F ∈ MvPolynomial.vanishingIdeal Kb X := by
    rw [hXF]; exact Ideal.mem_span_singleton_self F
  exact (MvPolynomial.mem_vanishingIdeal_iff.1 this) x hx

/-- **`lem:hahn`(c)**, with the exact type of `ZilberPinkLowDim.Sec5.hahn_c`. -/
theorem hahn_c_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (_hP : H_Pink.{v} Fq) (_hT : H_Tate.{v} Fq) (_hG : IsNormalized G)
    (_hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (lam0 : Fin G.cd.ℓ)
    (_hβ : ∃ i, β i = lam0) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb))
    (_hX : IsIrred X) (_hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    (_hdim : vdim X + 1 = N) :
    ∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 → EX G β F g = 0 →
      (∀ x ∈ X, ∀ h ∈ HRgSet G β g, x + h ∈ X) ∧ 1 ≤ varDim (HRgSet G β g) := by
  intro g hg hg0 hE
  refine ⟨fun x hx h hh => ?_, hrg_dim G _hG β lam0 g hg0⟩
  have hS := HRgSet_subset_stabA G _hP _hT _hG _hmax β lam0 _hβ F X _hX _hXF _hdim g hg hg0 hE hh
  have h1 := hS 1 x
  rw [PhiB_one] at h1
  apply mem_of_eval_eq_zero _hX _hXF
  rw [h1]
  exact eval_eq_zero_of_mem _hXF hx

end

end ZilberPinkLowDim.Sec5.HahnC
