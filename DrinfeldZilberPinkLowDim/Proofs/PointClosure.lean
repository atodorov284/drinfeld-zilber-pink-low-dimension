module

public import DrinfeldZilberPinkLowDim.Proofs.Quotient

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:normalized`(e) (task ZL-5, `opus-zpl-w1b`)

Statement: `ZilberPinkLowDim.normalized_point_closure` (`Statement.lean`), discharged by
`normalized_point_closure_proof`.

Proof. Let `G` be normalized and `y` a point.

1. *Rows.* An endomorphism of a Drinfeld module is determined by its differential
   (`endo_eq_of_diff`), commutes with every `ψ_a` (`evalAdd_comm_phiAG`), and if `e(x)` is torsion
   for an endomorphism `e` with `de ≠ 0` then `x` is torsion (`isTorsionPt_of_evalAdd`: `ker e` is a
   finite `ψ_T`-stable group). Hence `R_{y,λ}` (`torsRel`) is closed under addition and under
   multiplication by `R_λ`, and saturated (`torsRel_add`, `torsRel_smul`, `torsRel_sat`); an element
   of `R_{y,λ} ⊗ E_λ` with entries in `R_λ` lies in `R_{y,λ}` (`mem_torsRel_of_mem_span`).
2. *The relation system of `y`.* `Ry y` has `Ry_λ = {c ∈ E_λ^{I_λ} : (c_j β_j)_j ∈ R_{y,λ}} ⊗ E_λ`.
   * `y ∈ t + H_{Ry}` for a torsion point `t` (`exists_torsion_mem`): with pivot rows `N` of `Ry`
     (`QuotientProof.exists_pivot_package`) each `f_{N_q}(y)` is torsion; choose `h ∈ H_{Ry}` with the
     free coordinates of `y` (lying over); then `x = y - h` has free coordinates `0` and pivot
     coordinates `x_{pc q}` with `b_q(x_{pc q}) = f_{N_q}(y)` torsion, so `x` is torsion.
   * minimality (`relSys_le_Ry`): if `y ∈ t' + H_{R'}`, `t'` torsion, then every `c ∈ R'_λ` gives a
     row `b` with `ι(b) = D c β` vanishing on `H_{R'}`, so `f_b(y) = f_b(t')` is torsion and
     `D c ∈ Ry_λ`; hence `R' ≤ Ry` and `H_{Ry} ⊆ H_{R'}`.
   So `⟨y⟩ = t + H_{Ry}`, `dim ⟨y⟩ = dim Ry` and `codim ⟨y⟩ = |Ry| = s(y)`.
3. *An arbitrary basis* `N` of `R_{y,λ} ⊗ E_λ` inside `R_{y,λ}`: `(ker f_N)^0 = H_{Ry}`. The rows of
   `N` lie in `Ry`, so `H_{Ry} ⊆ ker f_N`. Conversely each pivot row `P_q` of `Ry` satisfies
   `d ∘ P_q = ∑_i a_i ∘ N_i` for endomorphisms `d ≠ 0`, `a_i` (common denominators), so `f_{P_q}`
   maps `ker f_N` into the finite set `ker d`; an irreducible `Y ∋ 0` in `ker f_N` therefore lies in
   `ker f_P`, whose identity component is `H_{Ry}`.
-/

universe u v w

namespace ZilberPinkLowDim

namespace PointClosureProof

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. Endomorphisms and torsion -/

section Endo

variable {ψ : DrinfeldData Fq Kb}

/-- An endomorphism is determined by its differential. -/
theorem endo_eq_of_diff {b b' : ℕ → Kb} (hb : IsMorphG ψ ψ b) (hb' : IsMorphG ψ ψ b')
    (h0 : b 0 = b' 0) : b = b' := by
  by_contra hne
  exact IsMorphG.coeff_zero_ne_zero (isMorphG_sub hb hb') (sub_ne_zero.2 hne)
    (by rw [Pi.sub_apply, h0, sub_self])

variable {C : Type u} [Field C] [Algebra Kb C]

/-- `evalAdd` of a composite (finite supports). -/
theorem evalAdd_addCompG' {a b : ℕ → Kb} (ha : ∃ A, ∀ i, A < i → a i = 0)
    (hb : ∃ B, ∀ i, B < i → b i = 0) (z : C) :
    evalAdd (Fintype.card Fq) (addCompG (Fintype.card Fq) a b) z =
      evalAdd (Fintype.card Fq) a (evalAdd (Fintype.card Fq) b z) := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  exact evalAdd_addCompG_K hA hB z

/-- Endomorphisms commute with every `ψ_a`. -/
theorem evalAdd_comm_phiAG (hs : ψ.s = 1) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) (a : Polynomial Fq)
    (z : C) :
    evalAdd (Fintype.card Fq) b (evalAdd (Fintype.card Fq) (phiAG ψ a) z) =
      evalAdd (Fintype.card Fq) (phiAG ψ a) (evalAdd (Fintype.card Fq) b z) := by
  have ha := SubmoduleLinear.isMorphG_phiAG ψ hs a
  rw [← evalAdd_addCompG' hb.2.2.1 ha.2.2.1, ← evalAdd_addCompG' ha.2.2.1 hb.2.2.1,
    isMorphG_endo_comm hb ha]

/-- `evalAdd` is additive in the coefficients (finite supports). -/
theorem evalAdd_add_coeff {a b : ℕ → Kb} (ha : ∃ A, ∀ i, A < i → a i = 0)
    (hb : ∃ B, ∀ i, B < i → b i = 0) (z : C) :
    evalAdd (Fintype.card Fq) (a + b) z =
      evalAdd (Fintype.card Fq) a z + evalAdd (Fintype.card Fq) b z := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have hAB : ∀ i, A + B < i → (a + b) i = 0 := fun i hi => by
    rw [Pi.add_apply, hA i (by omega), hB i (by omega), add_zero]
  rw [DenisAxSchanuel.evalAdd_eq_sum hAB, DenisAxSchanuel.evalAdd_eq_sum (A := A + B)
    (fun i hi => hA i (by omega)), DenisAxSchanuel.evalAdd_eq_sum (A := A + B)
    (fun i hi => hB i (by omega)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, map_add, add_mul]

theorem evalAdd_phiAG_sub_left (a b : Polynomial Fq) (z : C) :
    evalAdd (Fintype.card Fq) (phiAG ψ (a - b)) z =
      evalAdd (Fintype.card Fq) (phiAG ψ a) z - evalAdd (Fintype.card Fq) (phiAG ψ b) z := by
  rw [← ZilberPink.Infra.phiEnd_apply, ← ZilberPink.Infra.phiEnd_apply,
    ← ZilberPink.Infra.phiEnd_apply, map_sub]
  rfl

/-- The image of a torsion point under an endomorphism is torsion. -/
theorem isTorsionPt_evalAdd (hs : ψ.s = 1) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) {x : C}
    (hx : IsTorsionPt ψ x) : IsTorsionPt ψ (evalAdd (Fintype.card Fq) b x) := by
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a, ha, by rw [← evalAdd_comm_phiAG hs hb, hax, QuotientProof.evalAdd_zero_right]⟩

theorem isTorsionPt_add {x x' : C} (hx : IsTorsionPt ψ x) (hx' : IsTorsionPt ψ x') :
    IsTorsionPt ψ (x + x') := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨a', ha', hax'⟩ := hx'
  refine ⟨a * a', mul_ne_zero ha ha', ?_⟩
  rw [ZilberPink.Infra.evalAdd_phiAG_add, ZilberPink.Infra.evalAdd_phiAG_mul,
    ZilberPink.Infra.evalAdd_phiAG_mul, hax', ZilberPink.Infra.evalAdd_phiAG_comm, hax,
    ZilberPink.Infra.evalAdd_phiAG_zero, ZilberPink.Infra.evalAdd_phiAG_zero, add_zero]

theorem isTorsionPt_zero : IsTorsionPt ψ (0 : C) :=
  ⟨1, one_ne_zero, ZilberPink.Infra.evalAdd_phiAG_zero ψ C 1⟩

theorem isTorsionPt_neg {x : C} (hx : IsTorsionPt ψ x) : IsTorsionPt ψ (-x) := by
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a, ha, by rw [ZilberPink.Infra.evalAdd_phiAG_neg, hax, neg_zero]⟩

/-- If `e(x)` is torsion for an endomorphism `e` with `de ≠ 0`, then `x` is torsion. -/
theorem isTorsionPt_of_evalAdd (hs : ψ.s = 1) {e : ℕ → Kb} (he : IsMorphG ψ ψ e) (he0 : e 0 ≠ 0)
    {x : C} (hx : IsTorsionPt ψ (evalAdd (Fintype.card Fq) e x)) : IsTorsionPt ψ x := by
  obtain ⟨a, ha, hax⟩ := hx
  set z := evalAdd (Fintype.card Fq) (phiAG ψ a) x
  obtain ⟨B, hB⟩ := he.2.2.1
  have hS := QuotientProof.finite_evalAdd_eq_zero (Fq := Fq) (C := C) hB he0
  have hz : evalAdd (Fintype.card Fq) e z = 0 := by
    rw [evalAdd_comm_phiAG hs he, hax]
  have hmem : ∀ m : ℕ, evalAdd (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ m)) z ∈
      {w : C | evalAdd (Fintype.card Fq) e w = 0} := fun m => by
    simp only [Set.mem_setOf_eq]
    rw [evalAdd_comm_phiAG hs he, hz, ZilberPink.Infra.evalAdd_phiAG_zero]
  obtain ⟨m, m', hmm', heq⟩ := hS.exists_lt_map_eq_of_forall_mem hmem
  have hne : (Polynomial.X ^ m' - Polynomial.X ^ m : Polynomial Fq) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := congrArg Polynomial.natDegree h
    simp only [Polynomial.natDegree_X_pow] at this
    omega
  refine ⟨(Polynomial.X ^ m' - Polynomial.X ^ m) * a, mul_ne_zero hne ha, ?_⟩
  rw [ZilberPink.Infra.evalAdd_phiAG_mul, evalAdd_phiAG_sub_left, ← heq, sub_self]

end Endo

/-! ## 2. The relation module `R_{y,λ}` -/

section TorsRel

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [Algebra Kb C]

/-- `z ↦ b(z)` as an additive map, for a finitely supported `b`. -/
def evalAddHom {b : ℕ → Kb} (hb : ∃ B, ∀ i, B < i → b i = 0) : C →+ C where
  toFun := evalAdd (Fintype.card Fq) b
  map_zero' := QuotientProof.evalAdd_zero_right b
  map_add' := by
    have := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb C
    obtain ⟨B, hB⟩ := hb
    exact ZilberPink.Infra.evalAdd_add_of_supp C hB

/-- `f_{e ∘ b} = e ∘ f_b`. -/
theorem rowMap_comp {lam : Fin G.cd.ℓ} {e : ℕ → Kb} (he : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) e)
    {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b) (y : Fin G.n → C) :
    rowMap G (fun j => addCompG (Fintype.card Fq) e (b j)) y =
      evalAdd (Fintype.card Fq) e (rowMap G b y) := by
  unfold rowMap
  have h := map_sum (evalAddHom (Fq := Fq) (C := C) he.2.2.1) (fun j => evalAdd (Fintype.card Fq) (b j) (y j.1))
    Finset.univ
  simp only [evalAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => evalAdd_addCompG' he.2.2.1 (hb j).2.2.1 _

/-- `f_{b + b'} = f_b + f_{b'}`. -/
theorem rowMap_add_rows {lam : Fin G.cd.ℓ} {b b' : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (hb' : IsRow G lam b') (y : Fin G.n → C) :
    rowMap G (fun j => b j + b' j) y = rowMap G b y + rowMap G b' y := by
  unfold rowMap
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => evalAdd_add_coeff (hb j).2.2.1 (hb' j).2.2.1 _

/-- A row with `f_b(y)` torsion gives an element of `R_{y,λ}`; conversely a row whose
differential vector lies in `R_{y,λ}` has `f_b(y)` torsion. -/
theorem isTorsionPt_of_mem_torsRel {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb}
    (hb : IsRow G lam b) {y : Fin G.n → C} (h : rowDiff G b ∈ torsRel G C lam y) :
    IsTorsionPt (G.cd.ψ lam) (rowMap G b y) := by
  obtain ⟨b', hb', hdiff, ht⟩ := h
  have : b' = b := funext fun j => endo_eq_of_diff (hb' j) (hb j) (congrFun hdiff j)
  rwa [this] at ht

theorem torsRel_add (lam : Fin G.cd.ℓ) (y : Fin G.n → C) :
    ∀ c ∈ torsRel G C lam y, ∀ c' ∈ torsRel G C lam y, c + c' ∈ torsRel G C lam y := by
  rintro _ ⟨b, hb, rfl, ht⟩ _ ⟨b', hb', rfl, ht'⟩
  refine ⟨fun j => b j + b' j, fun j => isMorphG_add (hb j) (hb' j), rfl, ?_⟩
  rw [rowMap_add_rows G hb hb']
  exact isTorsionPt_add ht ht'

theorem torsRel_smul (lam : Fin G.cd.ℓ) (y : Fin G.n → C) :
    ∀ d ∈ endDiffs (G.cd.ψ lam), ∀ c ∈ torsRel G C lam y, (fun j => d * c j) ∈ torsRel G C lam y := by
  rintro _ ⟨e, he, rfl⟩ _ ⟨b, hb, rfl, ht⟩
  refine ⟨fun j => addCompG (Fintype.card Fq) e (b j), fun j => isMorphG_comp_any (hb j) he, ?_, ?_⟩
  · funext j
    exact addCompG_zero_apply _ _
  · rw [rowMap_comp G he hb]
    exact isTorsionPt_evalAdd (G.cd.ψ_s lam) he ht

theorem torsRel_sat (lam : Fin G.cd.ℓ) (y : Fin G.n → C) :
    ∀ c : G.Idx lam → Kb, (∀ j, c j ∈ endDiffs (G.cd.ψ lam)) →
      ∀ d ∈ endDiffs (G.cd.ψ lam), d ≠ 0 → (fun j => d * c j) ∈ torsRel G C lam y →
        c ∈ torsRel G C lam y := by
  intro c hc d hd hd0 hdc
  choose b hb hb0 using hc
  obtain ⟨e, he, rfl⟩ := hd
  obtain ⟨b', hb', hdiff, ht⟩ := hdc
  have heq : b' = fun j => addCompG (Fintype.card Fq) e (b j) := by
    funext j
    refine endo_eq_of_diff (hb' j) (isMorphG_comp_any (hb j) he) ?_
    rw [addCompG_zero_apply, hb0 j]
    exact congrFun hdiff j
  rw [heq, rowMap_comp G he hb] at ht
  exact ⟨b, hb, funext hb0, isTorsionPt_of_evalAdd (G.cd.ψ_s lam) he hd0 ht⟩

end TorsRel

/-! ## 3. The relation system `Ry` of a point -/

section Ry

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `c ↦ (c_j β_j)_j`, from relations (on `ν(x)`) to differential vectors of rows. -/
def betaMap (lam : Fin G.cd.ℓ) : (G.Idx lam → G.E lam) →ₗ[G.E lam] (G.Idx lam → Kb) where
  toFun c := fun j => (c j : Kb) * G.β j.1
  map_add' c c' := by funext j; simp [add_mul]
  map_smul' e c := by
    funext j
    show ((e * c j : G.E lam) : Kb) * G.β j.1 = e • ((c j : Kb) * G.β j.1)
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul, mul_assoc]

theorem betaMap_injective (lam : Fin G.cd.ℓ) : Function.Injective (betaMap G lam) := by
  intro c c' h
  funext j
  have := congrFun h j
  simp only [betaMap, LinearMap.coe_mk, AddHom.coe_mk] at this
  exact Subtype.ext (mul_right_cancel₀ (G.β_ne_zero j.1) this)

/-- The relation system of `⟨y⟩`: `Ry_λ = E_λ`-span of the `c` with `(c_j β_j)_j ∈ R_{y,λ}`. -/
def Ry (y : Fin G.n → C) : G.RelSys :=
  ⟨fun lam => Submodule.span (G.E lam) {c | betaMap G lam c ∈ torsRel G C lam y}⟩

variable {G C}

theorem one_mem_endDiffs (lam : Fin G.cd.ℓ) : (1 : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  ⟨addIdG, (isMorphG_id _ (G.cd.ψ_s lam)).1, by simp [addIdG]⟩

theorem zero_mem_torsRel (lam : Fin G.cd.ℓ) (y : Fin G.n → C) : (0 : G.Idx lam → Kb) ∈ torsRel G C lam y := by
  refine ⟨fun _ => 0, fun _ => QuotientProof.isMorphG_zero' _ (G.cd.ψ_s lam), rfl, ?_⟩
  have : rowMap G (fun _ : G.Idx lam => (0 : ℕ → Kb)) y = 0 :=
    Finset.sum_eq_zero fun j _ => QuotientProof.evalAdd_zero_left _
  rw [this]
  exact isTorsionPt_zero

/-- An element of `R_{y,λ} ⊗ E_λ` with entries in `R_λ` lies in `R_{y,λ}`. -/
theorem mem_torsRel_of_mem_span (lam : Fin G.cd.ℓ) (y : Fin G.n → C) {v : G.Idx lam → Kb}
    (hv : v ∈ Submodule.span (G.E lam) (torsRel G C lam y))
    (hv' : ∀ j, v j ∈ endDiffs (G.cd.ψ lam)) : v ∈ torsRel G C lam y := by
  have key : ∀ w ∈ Submodule.span (G.E lam) (torsRel G C lam y),
      ∃ D ∈ endDiffs (G.cd.ψ lam), D ≠ 0 ∧ (fun j => D * w j) ∈ torsRel G C lam y := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_mem_endDiffs lam, one_ne_zero, by simpa using hx⟩
    | zero =>
      refine ⟨1, one_mem_endDiffs lam, one_ne_zero, ?_⟩
      simp only [Pi.zero_apply, mul_zero]
      exact zero_mem_torsRel lam y
    | add x x' _ _ hx hx' =>
      obtain ⟨D, hD, hD0, hDx⟩ := hx
      obtain ⟨D', hD', hD0', hDx'⟩ := hx'
      refine ⟨D * D', endDiffs_mul hD hD', mul_ne_zero hD0 hD0', ?_⟩
      have h := torsRel_add G lam y _ (torsRel_smul G lam y D' hD' _ hDx) _
        (torsRel_smul G lam y D hD _ hDx')
      convert h using 1
      funext j
      simp only [Pi.add_apply]
      ring
    | smul e x _ hx =>
      obtain ⟨D, hD, hD0, hDx⟩ := hx
      obtain ⟨B, hB, hB0, hBe⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam)
        (fun _ : Unit => e)
      refine ⟨B * D, endDiffs_mul hB hD, mul_ne_zero hB0 hD0, ?_⟩
      have h := torsRel_smul G lam y _ (hBe ()) _ hDx
      convert h using 1
      funext j
      simp only [Pi.smul_apply]
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
      ring
  obtain ⟨D, hD, hD0, hDv⟩ := key v hv
  exact torsRel_sat G lam y v hv' D hD hD0 hDv

theorem beta_mem_E (hG : IsNormalized G) {lam : Fin G.cd.ℓ} (j : G.Idx lam) :
    G.β j.1 ∈ G.E lam := by
  have h := QuotientProof.beta_mem_endDiffs G hG j.1
  rw [j.2] at h
  exact IntermediateField.subset_adjoin _ _ h

/-- `span_E R_{y,λ}` is the image of `Ry_λ` under `betaMap`. -/
theorem span_torsRel_eq (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (y : Fin G.n → C) :
    Submodule.span (G.E lam) (torsRel G C lam y) = ((Ry G C y).R lam).map (betaMap G lam) := by
  rw [Ry, Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_mono fun v hv => ?_
    have hE : ∀ j, v j ∈ G.E lam := by
      obtain ⟨b, hb, rfl, -⟩ := hv
      intro j
      exact IntermediateField.subset_adjoin _ _ ⟨b j, hb j, rfl⟩
    let c : G.Idx lam → G.E lam := fun j =>
      ⟨v j * (G.β j.1)⁻¹, mul_mem (hE j) (inv_mem (beta_mem_E hG j))⟩
    have hc : betaMap G lam c = v := by
      funext j
      show v j * (G.β j.1)⁻¹ * G.β j.1 = v j
      rw [mul_assoc, inv_mul_cancel₀ (G.β_ne_zero j.1), mul_one]
    exact ⟨c, by simp only [Set.mem_setOf_eq, hc]; exact hv, hc⟩
  · exact Submodule.span_mono fun v ⟨c, hc, hcv⟩ => hcv ▸ hc

/-- `sDeg = dim Ry_λ`. -/
theorem sDeg_eq (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (y : Fin G.n → C) :
    sDeg G C lam y = Module.finrank (G.E lam) ((Ry G C y).R lam) := by
  rw [sDeg, span_torsRel_eq hG lam y]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (betaMap_injective G lam) _).symm

/-- A row of block `λ` whose differential vector lies in `betaMap (Ry_λ)` has `f_b(y)` torsion. -/
theorem isTorsionPt_of_rel (hG : IsNormalized G) {lam : Fin G.cd.ℓ} {y : Fin G.n → C}
    {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (hc : ∃ c ∈ (Ry G C y).R lam, ∀ j, b j 0 = (c j : Kb) * G.β j.1) :
    IsTorsionPt (G.cd.ψ lam) (rowMap G b y) := by
  obtain ⟨c, hc, hbc⟩ := hc
  refine isTorsionPt_of_mem_torsRel G hb (mem_torsRel_of_mem_span lam y ?_ fun j => ⟨b j, hb j, rfl⟩)
  rw [span_torsRel_eq hG lam y]
  refine ⟨c, hc, ?_⟩
  funext j
  exact (hbc j).symm

/-- `f_b(t)` is torsion for a torsion point `t` of a normalized product. -/
theorem isTorsionPt_rowMap_of_isTorsion (hG : IsNormalized G) {lam : Fin G.cd.ℓ}
    {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b) {t : Fin G.n → C} (ht : IsTorsion G C t) :
    IsTorsionPt (G.cd.ψ lam) (rowMap G b t) := by
  classical
  obtain ⟨a, ha, hat⟩ := ht
  have hj : ∀ j : G.Idx lam, IsTorsionPt (G.cd.ψ lam) (t j.1) := fun j => by
    refine ⟨a, ha, ?_⟩
    have h := congrFun hat j.1
    simp only [WeakZilberPink.ProdModule.Phi, Pi.zero_apply] at h
    rwa [hG.2 j.1, j.2] at h
  unfold rowMap
  induction (Finset.univ : Finset (G.Idx lam)) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isTorsionPt_zero
  | insert j S hj' ih =>
    rw [Finset.sum_insert hj']
    exact isTorsionPt_add (isTorsionPt_evalAdd (G.cd.ψ_s lam) (hb j) (hj j)) ih

/-- **Minimality.** If `y ∈ t' + H_{R'}` with `t'` torsion, then `R' ≤ Ry`. -/
theorem relSys_le_Ry [IsAlgClosed C] (hG : IsNormalized G) {y t' : Fin G.n → C} (R' : G.RelSys)
    (ht' : IsTorsion G C t') (hy : y ∈ transl t' (R'.specialSet C)) (lam : Fin G.cd.ℓ) :
    R'.R lam ≤ (Ry G C y).R lam := by
  intro c hc
  obtain ⟨h, hh, rfl⟩ := hy
  let v : G.Idx lam → G.E lam := fun j => c j * ⟨G.β j.1, beta_mem_E hG j⟩
  obtain ⟨D, hD, hD0, hDv⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) v
  choose b hb hb0 using hDv
  let Dm : G.E lam := ⟨D, IntermediateField.subset_adjoin _ _ hD⟩
  have hDm0 : Dm ≠ 0 := fun h0 => hD0 (congrArg Subtype.val h0)
  have hrel : ∀ j, b j 0 = ((Dm • c) j : Kb) * G.β j.1 := fun j => by
    rw [hb0 j]
    simp only [v, Dm, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
    ring
  have hrow : IsRow G lam b := hb
  have hvan : rowMap G b h = 0 :=
    QuotientProof.rowMap_eq_zero_of_mem G hG R' hrow ⟨Dm • c, Submodule.smul_mem _ _ hc, hrel⟩ hh
  have htor : IsTorsionPt (G.cd.ψ lam) (rowMap G b (t' + h)) := by
    rw [QuotientProof.rowMap_add G hrow, hvan, add_zero]
    exact isTorsionPt_rowMap_of_isTorsion hG hrow ht'
  have hmem : Dm • c ∈ (Ry G C (t' + h)).R lam := by
    refine Submodule.subset_span ?_
    show betaMap G lam (Dm • c) ∈ torsRel G C lam (t' + h)
    refine ⟨b, hrow, ?_, htor⟩
    funext j
    exact hrel j
  have := Submodule.smul_mem _ Dm⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hDm0, one_smul] at this

/-- **Existence.** `y ∈ t + H_{Ry}` for a torsion point `t`. -/
theorem exists_torsion_mem [IsAlgClosed C] (hG : IsNormalized G) (y : Fin G.n → C) :
    ∃ t : Fin G.n → C, IsTorsion G C t ∧ y ∈ transl t ((Ry G C y).specialSet C) := by
  classical
  obtain ⟨s, N, pc, hpc, hrow, hrel, hinj, hdiag, hoff, hfree, heval, -⟩ :=
    QuotientProof.exists_pivot_package G (C := C) hG (Ry G C y)
  obtain ⟨h, hh, hhy⟩ := QuotientProof.exists_specialSet_free G (Ry G C y) y
  set x := y - h with hx
  have hxJ : ∀ j ∈ SpecialGeneric.Jset (Ry G C y), x j = 0 := fun j hj => by
    rw [hx, Pi.sub_apply, hhy j hj, sub_self]
  have hxq : ∀ q : Σ lam, Fin (s lam), IsTorsionPt (G.cd.ψ q.1) (x (pc q)) := by
    intro q
    have h1 := isTorsionPt_of_rel hG (hrow q.1 q.2) (hrel q.1 q.2) (y := y)
    have h2 : rowMap G (N q.1 q.2) x = rowMap G (N q.1 q.2) y := by
      rw [hx, sub_eq_add_neg, QuotientProof.rowMap_add G (hrow q.1 q.2),
        QuotientProof.rowMap_neg G (hrow q.1 q.2),
        QuotientProof.rowMap_eq_zero_of_mem G hG _ (hrow q.1 q.2) (hrel q.1 q.2) hh, neg_zero,
        add_zero]
    rw [← h2, heval x hxJ q] at h1
    exact isTorsionPt_of_evalAdd (G.cd.ψ_s q.1) (hrow q.1 q.2 _) (hdiag q) h1
  refine ⟨x, ZilberPink.Infra.isTorsion_iff_forall.2 fun i => ?_, h, hh, by rw [hx]; abel⟩
  by_cases hi : i ∈ SpecialGeneric.Jset (Ry G C y)
  · exact ⟨1, one_ne_zero, by rw [hxJ i hi]; exact ZilberPink.Infra.evalAdd_phiAG_zero _ _ _⟩
  · obtain ⟨q, rfl⟩ : ∃ q, pc q = i := by
      by_contra hne
      push_neg at hne
      exact hi ((hfree i).2 hne)
    obtain ⟨a, ha, hax⟩ := hxq q
    refine ⟨a, ha, ?_⟩
    rw [hG.2 (pc q), hpc q]
    exact hax

end Ry

/-! ## 4. Assembly -/

section Assembly

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [Algebra Kb C]

theorem isMorphG_finset_sum {ψ : DrinfeldData Fq Kb} (hs : ψ.s = 1) {ι : Type*} (S : Finset ι)
    (f : ι → ℕ → Kb) (hf : ∀ i, IsMorphG ψ ψ (f i)) : IsMorphG ψ ψ (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact QuotientProof.isMorphG_zero' ψ hs
  | insert i S hi ih => rw [Finset.sum_insert hi]; exact isMorphG_add (hf i) ih

theorem evalAdd_finset_sum {ψ : DrinfeldData Fq Kb} (hs : ψ.s = 1) {ι : Type*} (S : Finset ι)
    (f : ι → ℕ → Kb) (hf : ∀ i, IsMorphG ψ ψ (f i)) (z : C) :
    evalAdd (Fintype.card Fq) (∑ i ∈ S, f i) z = ∑ i ∈ S, evalAdd (Fintype.card Fq) (f i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact QuotientProof.evalAdd_zero_left z
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      evalAdd_add_coeff (hf i).2.2.1 (isMorphG_finset_sum hs S f hf).2.2.1, ih]

theorem rowMap_zero' {lam : Fin G.cd.ℓ} (b : G.Idx lam → ℕ → Kb) :
    rowMap G b (0 : Fin G.n → C) = 0 :=
  Finset.sum_eq_zero fun _ _ => QuotientProof.evalAdd_zero_right _

theorem isZarClosed_rowMap_eq {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb} (hb : IsRow G lam b)
    (z : C) : IsZarClosed {u : Fin G.n → C | rowMap G b u = z} := by
  refine ⟨Ideal.span {MvPolynomial.map (algebraMap Kb C) (rowPoly G b) - MvPolynomial.C z}, ?_⟩
  rw [MvPolynomial.zeroLocus_span]
  ext u
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq, map_sub,
    MvPolynomial.aeval_map_algebraMap, QuotientProof.aeval_rowPoly G hb, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero]

/-- `(ker f_N)^0 = H_{Ry}` for a basis `N` of `R_{y,λ} ⊗ E_λ` inside `R_{y,λ}`. -/
theorem idComp_kerRows_eq [IsAlgClosed C] (hG : IsNormalized G) (y : Fin G.n → C)
    {k : Fin G.cd.ℓ → ℕ} {N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb}
    (hN : IsTorsRelBasis G C y k N) :
    idComp (kerRows G C N) = (Ry G C y).specialSet C := by
  classical
  have hHirr := (special_isConnAlgSubgroup_proof G (C := C) (Ry G C y)).1
  -- the rows of `N` lie in `Ry`
  have hNrel : ∀ lam i, ∃ c ∈ (Ry G C y).R lam, ∀ j, N lam i j 0 = (c j : Kb) * G.β j.1 := by
    intro lam i
    have hE : ∀ j, N lam i j 0 ∈ G.E lam := fun j =>
      IntermediateField.subset_adjoin _ _ ⟨N lam i j, (hN lam).1 i j, rfl⟩
    let c : G.Idx lam → G.E lam := fun j =>
      ⟨N lam i j 0 * (G.β j.1)⁻¹, mul_mem (hE j) (inv_mem (beta_mem_E hG j))⟩
    have hc : ∀ j, N lam i j 0 = (c j : Kb) * G.β j.1 := fun j => by
      show N lam i j 0 = N lam i j 0 * (G.β j.1)⁻¹ * G.β j.1
      rw [mul_assoc, inv_mul_cancel₀ (G.β_ne_zero j.1), mul_one]
    refine ⟨c, Submodule.subset_span ?_, hc⟩
    show betaMap G lam c ∈ torsRel G C lam y
    refine ⟨N lam i, (hN lam).1 i, ?_, (hN lam).2.1 i⟩
    funext j
    exact hc j
  have hHker : (Ry G C y).specialSet C ⊆ kerRows G C N := fun u hu lam i =>
    QuotientProof.rowMap_eq_zero_of_mem G hG _ ((hN lam).1 i) (hNrel lam i) hu
  apply Set.Subset.antisymm
  · rintro x ⟨Y, ⟨hY, hY0, hYM⟩, hxY⟩
    obtain ⟨s, P, pc, hpc, hrow, hrel, -, -, -, -, -, hid⟩ :=
      QuotientProof.exists_pivot_package G (C := C) hG (Ry G C y)
    rw [← hid]
    refine Set.mem_sUnion.2 ⟨Y, ⟨hY, hY0, fun u hu lam q => ?_⟩, hxY⟩
    -- `d ∘ P_q = ∑_i a_i ∘ N_i`
    have hspan : rowDiff G (P lam q) ∈
        Submodule.span (G.E lam) (Set.range fun i => rowDiff G (N lam i)) := by
      rw [(hN lam).2.2.2, span_torsRel_eq hG lam y]
      obtain ⟨c, hc, hcP⟩ := hrel lam q
      exact ⟨c, hc, funext fun j => (hcP j).symm⟩
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hspan
    obtain ⟨D, hD, hD0, hDe⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s lam) e
    obtain ⟨d, hd, hd0⟩ := hD
    choose a ha ha0 using hDe
    have hendo : ∀ j, addCompG (Fintype.card Fq) d (P lam q j) =
        ∑ i, addCompG (Fintype.card Fq) (a i) (N lam i j) := by
      intro j
      refine endo_eq_of_diff (isMorphG_comp_any (hrow lam q j) hd)
        (isMorphG_finset_sum (G.cd.ψ_s lam) _ _ fun i => isMorphG_comp_any ((hN lam).1 i j) (ha i))
        ?_
      rw [addCompG_zero_apply, Finset.sum_apply]
      simp_rw [addCompG_zero_apply, ha0, hd0]
      have hj := congrFun he j
      simp only [Finset.sum_apply, Pi.smul_apply] at hj
      rw [show P lam q j 0 = rowDiff G (P lam q) j from rfl, ← hj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
      simp only [rowDiff]
      ring
    have hzero : ∀ w ∈ kerRows G C N, evalAdd (Fintype.card Fq) d (rowMap G (P lam q) w) = 0 := by
      intro w hw
      rw [← rowMap_comp G hd (hrow lam q), show (fun j => addCompG (Fintype.card Fq) d (P lam q j)) =
        fun j => ∑ i, addCompG (Fintype.card Fq) (a i) (N lam i j) from funext hendo]
      unfold rowMap
      simp_rw [evalAdd_finset_sum (G.cd.ψ_s lam) _ _
        (fun i => isMorphG_comp_any ((hN lam).1 _ _) (ha i))]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h := rowMap_comp G (ha i) ((hN lam).1 i) w
      unfold rowMap at h
      rw [h]
      have hw' := hw lam i
      unfold rowMap at hw'
      rw [hw', QuotientProof.evalAdd_zero_right]
    -- an irreducible set mapping into a finite set is mapped to one point
    have hfin := QuotientProof.finite_evalAdd_eq_zero (Fq := Fq) (C := C) hd.2.2.1.choose_spec
      (by rw [hd0]; exact hD0)
    obtain ⟨z, -, hYz⟩ := QuotientProof.subset_of_subset_biUnion_irred hY _ hfin
      (fun z => {u : Fin G.n → C | rowMap G (P lam q) u = z})
      (fun z _ => isZarClosed_rowMap_eq G (hrow lam q) z)
      (fun w hw => Set.mem_iUnion₂.2 ⟨_, hzero w (hYM hw), rfl⟩)
    have hz0 : z = 0 := by
      have := hYz hY0
      simp only [Set.mem_setOf_eq] at this
      rw [← this, rowMap_zero']
    have := hYz hu
    simp only [Set.mem_setOf_eq] at this
    rw [this, hz0]
  · intro x hx
    exact Set.mem_sUnion.2 ⟨_, ⟨⟨hHirr.1.closed, hHirr.2⟩, hHirr.1.zero_mem, hHker⟩, hx⟩

theorem normalized_point_closure_proof {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hG : IsNormalized G) (hmax : HasMaxOrders G) (y : Fin G.n → C) :
    (∀ lam, (∀ c ∈ torsRel G C lam y, ∀ c' ∈ torsRel G C lam y, c + c' ∈ torsRel G C lam y) ∧
      (∀ d ∈ endDiffs (G.cd.ψ lam), ∀ c ∈ torsRel G C lam y,
        (fun j => d * c j) ∈ torsRel G C lam y) ∧
      ∀ c : G.Idx lam → Kb, (∀ j, c j ∈ endDiffs (G.cd.ψ lam)) →
        ∀ d ∈ endDiffs (G.cd.ψ lam), d ≠ 0 → (fun j => d * c j) ∈ torsRel G C lam y →
          c ∈ torsRel G C lam y) ∧
    specialDim G C {y} + sTot G C y = G.n ∧
    ∀ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb),
      IsTorsRelBasis G C y k N → ∃ t : Fin G.n → C, IsTorsion G C t ∧
        IsSpecialClosure G C (transl t (idComp (kerRows G C N))) {y} := by
  classical
  obtain ⟨t, ht, hyt⟩ := exists_torsion_mem hG y
  have hHsub := fun (t' : Fin G.n → C) (R' : G.RelSys) (ht' : IsTorsion G C t')
      (hy' : y ∈ transl t' (R'.specialSet C)) =>
    (specialSet_subset_iff_proof G (C := C) (Ry G C y) R').2
      (WeakZilberPink.ProdModule.subspace_anti G (relSys_le_Ry hG R' ht' hy') Kb)
  refine ⟨fun lam => ⟨torsRel_add G lam y, torsRel_smul G lam y, torsRel_sat G lam y⟩, ?_, ?_⟩
  · -- `dim ⟨y⟩ + s(y) = n`
    have hdim : specialDim G C {y} = (Ry G C y).dim := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨t, Ry G C y, ht, rfl, Set.singleton_subset_iff.2 hyt⟩
      · refine le_csInf ⟨_, t, Ry G C y, ht, rfl, Set.singleton_subset_iff.2 hyt⟩ ?_
        rintro d ⟨t', R', ht', rfl, hsub⟩
        exact Submodule.finrank_mono (WeakZilberPink.ProdModule.subspace_anti G
          (relSys_le_Ry hG R' ht' (Set.singleton_subset_iff.1 hsub)) Kb)
    have hs : sTot G C y = (Ry G C y).card :=
      Finset.sum_congr rfl fun lam _ => sDeg_eq hG lam y
    rw [hdim, hs]
    exact (Ry G C y).dim_add_card
  · intro k N hN
    rw [idComp_kerRows_eq G hG y hN]
    refine ⟨t, ht, ⟨t, Ry G C y, ht, rfl⟩, Set.singleton_subset_iff.2 hyt, ?_⟩
    rintro S' ⟨t', R', ht', rfl⟩ hyS'
    have hy' := Set.singleton_subset_iff.1 hyS'
    have hHH := hHsub t' R' ht' hy'
    have hH' := (special_isConnAlgSubgroup_proof G (C := C) R').1.1
    obtain ⟨h0, hh0, hy0⟩ := hyt
    obtain ⟨h0', hh0', hy0'⟩ := hy'
    rintro _ ⟨h, hh, rfl⟩
    refine ⟨h0' + -h0 + h, hH'.add_mem _ (hH'.add_mem _ hh0' _ (hH'.neg_mem _ (hHH hh0))) _
      (hHH hh), ?_⟩
    have : t' + h0' = t + h0 := hy0'.trans hy0.symm
    rw [← sub_eq_zero]
    calc t' + (h0' + -h0 + h) - (t + h) = (t' + h0') - (t + h0) := by abel
      _ = 0 := by rw [this, sub_self]

end Assembly

end

end PointClosureProof

end ZilberPinkLowDim
