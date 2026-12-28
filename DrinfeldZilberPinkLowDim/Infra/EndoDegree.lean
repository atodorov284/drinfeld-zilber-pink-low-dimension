module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCKummerRow
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The `τ`-degree of an endomorphism against the absolute value of its differential

Infrastructure for task ZL-14 (`endo_tauDeg_bound`, `ZilberPinkLowDim.Proofs.Galois`). Let `ψ` be
a Drinfeld module over `k̄` and `b` an endomorphism with `b_e ≠ 0`, `x = db = b_0 ≠ 0`.

* `evalEnd`: the ring homomorphism `R = ∂ End ψ → End(k̄, +)`, `∂b ↦ (z ↦ b(z))`.
* `phiAG_coeff_zero_vanish`: if `p ∈ A[X]` has `p(x) = 0`, then `ψ_{p(0)}` vanishes on `ker b`.
* `pow_le_natCard_ker`: `q^e ≤ |ker b|` (`b` is separable, its derivative is `x ≠ 0`).
* `endDiff_isIntegral`: `x` is integral over `A`
  (\cite[Theorem~4.7.8]{goss-1996-basic-structures}: `End ψ` is a finitely generated `A`-module).
* `endDiff_minpoly_lift`: by Gauss's lemma the minimal polynomial of `x` over `k` has coefficients
  in `A`.
* `pow_tauDeg_le_absE_pow`: `q^e ≤ |x|^{r [E:k]}` for `|x| ≥ 1`. Indeed with `P` the minimal
  polynomial of `x` and `a_0 = P(0) ∈ A`, `ker b ⊆ ψ[a_0]` gives `q^e ≤ q^{r deg a_0}`, and
  `|x| = q^{deg a_0 / deg P}`.
-/

universe v w

namespace ZilberPinkLowDim.Infra.EndoDegree

open DenisAxSchanuel WeakZilberPink Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Eval

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

theorem evalAdd_endo_add {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) (y z : Kb) :
    evalAdd (Fintype.card Fq) b (y + z) =
      evalAdd (Fintype.card Fq) b y + evalAdd (Fintype.card Fq) b z := by
  have : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  obtain ⟨B, hB⟩ := hb.2.2.1
  exact ZilberPink.Infra.evalAdd_add_of_supp (Fq := Fq) Kb hB _ _

theorem evalAdd_endo_zero {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) :
    evalAdd (Fintype.card Fq) b (0 : Kb) = 0 := by
  have h := evalAdd_endo_add ψ hb 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The additive map `z ↦ b(z)` of the endomorphism `b` with differential `d`. -/
def evalEndFun (d : endDiffSubring ψ hs) : AddMonoid.End Kb where
  toFun z := evalAdd (Fintype.card Fq) d.2.choose z
  map_zero' := evalAdd_endo_zero ψ d.2.choose_spec.1
  map_add' y z := evalAdd_endo_add ψ d.2.choose_spec.1 y z

theorem evalEndFun_eq {e : ℕ → Kb} (he : IsMorphG ψ ψ e) (d : endDiffSubring ψ hs)
    (h : e 0 = d.1) (z : Kb) : evalEndFun ψ hs d z = evalAdd (Fintype.card Fq) e z := by
  show evalAdd (Fintype.card Fq) d.2.choose z = _
  rw [morph_eq_of_diff ψ d.2.choose_spec.1 he (d.2.choose_spec.2.trans h.symm)]

/-- `R → End(k̄, +)`, `∂b ↦ b`. -/
def evalEnd : endDiffSubring ψ hs →+* AddMonoid.End Kb where
  toFun := evalEndFun ψ hs
  map_one' := by
    refine DFunLike.ext _ _ fun z => ?_
    rw [evalEndFun_eq ψ hs (isMorphG_addIdG_self ψ hs) _ (by simp [addIdG])]
    show evalAdd (Fintype.card Fq) addIdG z = z
    rw [endo_eval_sum (N := 0) (fun i hi => by simp [addIdG]; omega)]
    simp [addIdG]
  map_mul' d d' := by
    obtain ⟨he, h0⟩ := d.2.choose_spec
    obtain ⟨he', h0'⟩ := d'.2.choose_spec
    refine DFunLike.ext _ _ fun z => ?_
    rw [evalEndFun_eq ψ hs (isMorphG_addCompG_self ψ he he') _ (by simp [addCompG, h0, h0'])]
    obtain ⟨N, hN⟩ := he.2.2.1
    obtain ⟨N', hN'⟩ := he'.2.2.1
    rw [evalAdd_addCompG_K hN hN' z]
    rfl
  map_zero' := by
    refine DFunLike.ext _ _ fun z => ?_
    rw [evalEndFun_eq ψ hs (isMorphG_zero_self ψ hs) _ rfl]
    show evalAdd (Fintype.card Fq) (0 : ℕ → Kb) z = 0
    simp [evalAdd]
  map_add' d d' := by
    obtain ⟨he, h0⟩ := d.2.choose_spec
    obtain ⟨he', h0'⟩ := d'.2.choose_spec
    have h0e := isMorphG_zero_self ψ hs
    refine DFunLike.ext _ _ fun z => ?_
    rw [evalEndFun_eq ψ hs (isMorphG_sub_self ψ he (isMorphG_sub_self ψ h0e he')) _
      (by simp [h0, h0'])]
    obtain ⟨N, hN⟩ := he.2.2.1
    obtain ⟨N', hN'⟩ := he'.2.2.1
    have hN0 : ∀ i, max N N' < i → (fun n => (0 : ℕ → Kb) n - d'.2.choose n) i = 0 :=
      fun i hi => by simp [hN' i (by omega)]
    rw [evalAdd_coeff_sub (Ω := Kb) (M := max N N') (fun i hi => hN i (by omega)) hN0,
      evalAdd_coeff_sub (Ω := Kb) (M := max N N') (fun i hi => by simp) (fun i hi => hN' i
        (by omega))]
    show _ = evalAdd (Fintype.card Fq) d.2.choose z + evalAdd (Fintype.card Fq) d'.2.choose z
    simp [evalAdd]

theorem evalEnd_apply_of {e : ℕ → Kb} (he : IsMorphG ψ ψ e) (d : endDiffSubring ψ hs)
    (h : e 0 = d.1) (z : Kb) : evalEnd ψ hs d z = evalAdd (Fintype.card Fq) e z :=
  evalEndFun_eq ψ hs he d h z

/-- `A → R`, `p ↦ p(θ)`. -/
def polyD : Polynomial Fq →+* endDiffSubring ψ hs :=
  ((algebraMap (RatFunc Fq) Kb).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).codRestrict _
    (polyDiff_mem ψ hs)

theorem evalEnd_polyD (p : Polynomial Fq) (z : Kb) :
    evalEnd ψ hs (polyD ψ hs p) z = evalAdd (Fintype.card Fq) (phiAG ψ p) z := by
  refine evalEnd_apply_of ψ hs (SubmoduleLinear.isMorphG_phiAG ψ hs p) _ ?_ z
  show phiAG ψ p 0 = _
  exact Invariant.phiAG_zero ψ p

theorem addMonoidEnd_sum_apply {ι : Type*} (s : Finset ι) (g : ι → AddMonoid.End Kb) (z : Kb) :
    (∑ i ∈ s, g i) z = ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

include hs in
/-- If `p ∈ A[X]` kills `x = ∂b`, then `ψ_{p(0)}` vanishes on `ker b`. -/
theorem phiAG_coeff_zero_vanish {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    (p : Polynomial (Polynomial Fq))
    (hp : p.eval₂ ((algebraMap (RatFunc Fq) Kb).comp (algebraMap (Polynomial Fq) (RatFunc Fq)))
      (b 0) = 0)
    (z : Kb) (hz : evalAdd (Fintype.card Fq) b z = 0) :
    evalAdd (Fintype.card Fq) (phiAG ψ (p.coeff 0)) z = 0 := by
  set x' : endDiffSubring ψ hs := ⟨b 0, ⟨b, hb, rfl⟩⟩ with hx'
  have hw : p.eval₂ (polyD ψ hs) x' = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ p (polyD ψ hs) (endDiffSubring ψ hs).subtype x'
    have h2 : ((endDiffSubring ψ hs).subtype).comp (polyD ψ hs) =
        (algebraMap (RatFunc Fq) Kb).comp (algebraMap (Polynomial Fq) (RatFunc Fq)) := by
      ext a <;> rfl
    rw [h2] at h1
    exact h1.trans hp
  have h3 := Polynomial.hom_eval₂ p (polyD ψ hs) (evalEnd ψ hs) x'
  rw [hw, map_zero] at h3
  have hx'z : evalEnd ψ hs x' z = 0 := by
    rw [evalEnd_apply_of ψ hs hb x' rfl, hz]
  have h4 : (Polynomial.eval₂ ((evalEnd ψ hs).comp (polyD ψ hs)) (evalEnd ψ hs x') p) z = 0 := by
    rw [← h3, AddMonoid.End.zero_apply]
  rw [Polynomial.eval₂_eq_sum_range, addMonoidEnd_sum_apply,
    Finset.sum_eq_single 0] at h4
  · rw [pow_zero, mul_one, RingHom.comp_apply, evalEnd_polyD] at h4
    exact h4
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [pow_succ, ← mul_assoc, AddMonoid.End.coe_mul, Function.comp_apply, hx'z, map_zero]
  · intro h
    simp at h

end Eval

section Kernel

variable [IsAlgClosed Kb] (ψ : DrinfeldData Fq Kb)

/-- **`q^e ≤ |ker b|`** for an endomorphism `b` with `b_e ≠ 0` and `b_0 ≠ 0` (`b` is separable). -/
theorem pow_le_natCard_ker {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) (h0 : b 0 ≠ 0) {e : ℕ}
    (he : b e ≠ 0) :
    Fintype.card Fq ^ e ≤ Nat.card {z : Kb // evalAdd (Fintype.card Fq) b z = 0} := by
  obtain ⟨N, hN⟩ := hb.2.2.1
  have heN : e ≤ N := by
    by_contra h
    exact he (hN e (by omega))
  set P : Kb[X] := Invariant.addPoly (Fintype.card Fq) b (N + 1) with hP
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hcoeff : P.coeff (Fintype.card Fq ^ e) = b e := by
    rw [hP, Invariant.addPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single e]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro m _ hm
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h
      exact hm (Nat.pow_right_injective hq2 h).symm
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hdeg : Fintype.card Fq ^ e ≤ P.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact he)
  have hder : Polynomial.derivative P = Polynomial.C (b 0) := by
    rw [hP, Invariant.addPoly, Polynomial.derivative_sum, Finset.sum_range_succ']
    rw [Finset.sum_eq_zero fun m _ => ?_]
    · simp
    · rw [Polynomial.derivative_C_mul_X_pow]
      have : ((Fintype.card Fq ^ (m + 1) : ℕ) : Kb) = 0 := by
        rw [Nat.cast_pow, Invariant.card_eq_zero_K (Fq := Fq), zero_pow (Nat.succ_ne_zero m)]
      simp [this]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def, hder]
    simpa using (isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr (Ne.isUnit h0)) P 1).mpr
      isCoprime_one_right
  have hroots : Nat.card (P.rootSet Kb) = P.natDegree := by
    rw [Nat.card_eq_fintype_card, Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (not_le.2 (pow_pos Fintype.card_pos e))
  have heq : Nat.card {z : Kb // evalAdd (Fintype.card Fq) b z = 0} = Nat.card (P.rootSet Kb) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval, hP, Invariant.addPoly_eval,
      Periodic.evalAdd_eq_range' _ hN]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    exact ⟨fun h => ⟨hP0, h⟩, fun h => h.2⟩
  rw [heq, hroots]
  exact hdeg

/-- Integrality of differentials over a `C_∞`-like field: `∂b` preserves the period lattice
`Λ = ⊕ A ω_i`, a nonzero finitely generated `A`-submodule of `K`, so `∂b` is integral over `A`
(Cayley-Hamilton, `isIntegral_of_smul_mem_submodule`). -/
theorem endDiff_isIntegral_cinf {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [CinfField Fq K] (φ : DrinfeldData Fq K) (hs : φ.s = 1) {d : K} (hd : d ∈ endDiffs φ) :
    ((algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).IsIntegralElem
      d := by
  classical
  let _ : KinfAlg Fq K := CinfField.toKinfAlg (Fq := Fq) (K := K)
  have : IsAlgClosed K := CinfField.algClosed (Fq := Fq)
  let _ : Algebra (Polynomial Fq) K :=
    ((algebraMap (RatFunc Fq) K).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra
  obtain ⟨ω, hind, hΛ⟩ := exists_basis_kerExp φ hs
  set N : Submodule (Polynomial Fq) K := Submodule.span (Polynomial Fq) (Set.range ω)
  have hmemN : ∀ v, v ∈ N ↔ v ∈ φ.kerExp := by
    intro v
    rw [Submodule.mem_span_range_iff_exists_fun, hΛ]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def]; rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, by simp only [Algebra.smul_def]; rfl⟩
  have hN : N ≠ ⊥ := by
    intro h
    have h0 : ω ⟨0, φ.r_pos⟩ = 0 := by
      have : ω ⟨0, φ.r_pos⟩ ∈ N := Submodule.subset_span ⟨_, rfl⟩
      rw [h] at this; simpa using this
    have := hind (Pi.single ⟨0, φ.r_pos⟩ 1) (by simp [Pi.single_apply, h0])
    have := congrFun this ⟨0, φ.r_pos⟩
    simp at this
  exact isIntegral_of_smul_mem_submodule N hN (Submodule.fg_span (Set.finite_range ω)) d
    (fun n hn => (hmemN _).2 (endDiffs_mul_kerExp hd ((hmemN n).1 hn)))

/-- **Integrality of the differential**: `∂b` is integral over `A = 𝔽_q[T]` for
every endomorphism `b` (\cite[Theorem~4.7.8]{goss-1996-basic-structures}: `End ψ` is a finitely
generated projective `A`-module, so `∂ End ψ` is integral over `A`). -/
theorem endDiff_isIntegral (hs : ψ.s = 1) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) :
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).IsIntegralElem
      (b 0) := by
  set A := algebraicClosure (RatFunc Fq) Kb
  have : IsAlgClosed (Cinf Fq) := CinfField.algClosed (Fq := Fq)
  let σ : A →ₐ[RatFunc Fq] Cinf Fq := IsAlgClosed.lift
  have hσ : Function.Injective σ := σ.toRingHom.injective
  have hc := phiCoeffsG_mem_algebraicClosure ψ
  have hκ : ∀ j, ψ.κ j ∈ A := fun j => mem_algebraicClosure_iff.2 (ψ.κ_alg j)
  let φ' : DrinfeldData Fq (Cinf Fq) :=
    { s := ψ.s, s_pos := ψ.s_pos, r := ψ.r, r_pos := ψ.r_pos
      κ := fun j => σ ⟨ψ.κ j, hκ j⟩
      κ_alg := fun j => (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq)
        (⟨ψ.κ j, hκ j⟩ : A)).algHom σ
      κ_top := fun h => ψ.κ_top (by
        have := hσ (h.trans (map_zero σ).symm)
        exact congrArg Subtype.val this)
      κ_supp := fun j hj => by
        have : (⟨ψ.κ j, hκ j⟩ : A) = 0 := Subtype.ext (ψ.κ_supp j hj)
        rw [this, map_zero] }
  have hφ'c : ∀ l, φ'.phiCoeffsG l = σ ⟨ψ.phiCoeffsG l, hc l⟩ := by
    intro l
    by_cases hl : l = 0
    · subst hl
      have : (⟨ψ.phiCoeffsG 0, hc 0⟩ : A) = algebraMap (RatFunc Fq) A RatFunc.X := by
        apply Subtype.ext; simp [DrinfeldData.phiCoeffsG, theta]
      rw [this, AlgHom.commutes]
      simp [DrinfeldData.phiCoeffsG, theta]
    · simp only [DrinfeldData.phiCoeffsG, hl, ite_false]
      rfl
  have hφ's : φ'.s = 1 := hs
  have hbA := morph_coeff_mem_algebraicClosure ψ hb
  have hb' : IsMorphG φ' φ' (fun n => σ ⟨b n, hbA n⟩) := by
    refine ⟨hφ's, hφ's, ?_⟩
    obtain ⟨-, -, ⟨N, hN⟩, heq⟩ := hb
    refine ⟨⟨N, fun i hi => ?_⟩, ?_⟩
    · have : (⟨b i, hbA i⟩ : A) = 0 := Subtype.ext (hN i hi)
      simp only [this, map_zero]
    · have heqA : addCompG (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
          (fun l => ⟨ψ.phiCoeffsG l, hc l⟩) =
          addCompG (Fintype.card Fq) (fun l => ⟨ψ.phiCoeffsG l, hc l⟩)
            (fun n => (⟨b n, hbA n⟩ : A)) := by
        funext M
        apply A.val.toRingHom.injective
        have h1 := addCompG_map_hom A.val.toRingHom (Fintype.card Fq)
          (fun n => (⟨b n, hbA n⟩ : A)) (fun l => ⟨ψ.phiCoeffsG l, hc l⟩) M
        have h2 := addCompG_map_hom A.val.toRingHom (Fintype.card Fq)
          (fun l => (⟨ψ.phiCoeffsG l, hc l⟩ : A)) (fun n => (⟨b n, hbA n⟩ : A)) M
        rw [← h1, ← h2]
        exact congrFun heq M
      funext M
      have e1 := addCompG_map_hom σ.toRingHom (Fintype.card Fq) (fun n => (⟨b n, hbA n⟩ : A))
        (fun l => ⟨ψ.phiCoeffsG l, hc l⟩) M
      have e2 := addCompG_map_hom σ.toRingHom (Fintype.card Fq)
        (fun l => (⟨ψ.phiCoeffsG l, hc l⟩ : A)) (fun n => (⟨b n, hbA n⟩ : A)) M
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e1 e2
      have hfun : φ'.phiCoeffsG = fun l => σ ⟨ψ.phiCoeffsG l, hc l⟩ := funext hφ'c
      rw [hfun, e1, e2, heqA]
  obtain ⟨p, hpm, hp⟩ := endDiff_isIntegral_cinf φ' hφ's ⟨_, hb', rfl⟩
  refine ⟨p, hpm, ?_⟩
  have key : ∀ x : A, p.eval₂ ((algebraMap (RatFunc Fq) (Cinf Fq)).comp
      (algebraMap (Polynomial Fq) (RatFunc Fq))) (σ x) =
      σ (p.eval₂ ((algebraMap (RatFunc Fq) A).comp
        (algebraMap (Polynomial Fq) (RatFunc Fq))) x) := by
    intro x
    have h := Polynomial.hom_eval₂ p ((algebraMap (RatFunc Fq) A).comp
      (algebraMap (Polynomial Fq) (RatFunc Fq))) (σ : A →+* Cinf Fq) x
    simp only [RingHom.coe_coe] at h
    rw [h]
    congr 1
    ext a <;> simp
  have h1 : p.eval₂ ((algebraMap (RatFunc Fq) A).comp
      (algebraMap (Polynomial Fq) (RatFunc Fq))) (⟨b 0, hbA 0⟩ : A) = 0 := by
    apply hσ
    rw [map_zero, ← key]
    exact hp
  have h2 := congrArg (A.val : A →+* Kb) h1
  rw [map_zero, Polynomial.hom_eval₂] at h2
  convert h2 using 2
  · ext a <;> simp
  · rfl

/-- **Gauss's lemma**: the minimal polynomial over `k` of `∂b` has coefficients in `A`. -/
theorem endDiff_minpoly_lift (hs : ψ.s = 1) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    (hx : b 0 ∈ endField ψ) :
    ∃ p : Polynomial (Polynomial Fq), p.map (algebraMap (Polynomial Fq) (RatFunc Fq)) =
      minpoly (RatFunc Fq) (⟨b 0, hx⟩ : endField ψ) := by
  set E := endField ψ
  letI : Algebra (Polynomial Fq) E :=
    ((algebraMap (RatFunc Fq) E).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨p, hpm, hp⟩ := endDiff_isIntegral ψ hs hb
  have hint : IsIntegral (Polynomial Fq) (⟨b 0, hx⟩ : E) := by
    refine ⟨p, hpm, ?_⟩
    apply (algebraMap E Kb).injective
    rw [map_zero, Polynomial.hom_eval₂]
    have h2 : (algebraMap E Kb).comp (algebraMap (Polynomial Fq) E) =
        (algebraMap (RatFunc Fq) Kb).comp (algebraMap (Polynomial Fq) (RatFunc Fq)) := by
      ext a <;> rfl
    rw [h2]
    exact hp
  exact ⟨minpoly (Polynomial Fq) _,
    (minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) hint).symm⟩

end Kernel

section Bound

variable [IsAlgClosed Kb] (ψ : DrinfeldData Fq Kb)

open IntermediateField in
/-- **`q^e ≤ |∂b|^{r [E:k]}`** for an endomorphism `b` with `b_e ≠ 0`, and `|∂b| ≥ 1`. -/
theorem pow_le_absE_pow (hs : ψ.s = 1) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) {e : ℕ}
    (he : b e ≠ 0) :
    (Fintype.card Fq : ℝ) ^ e ≤
        absE (endField ψ) (b 0) ^ (ψ.r * Module.finrank (RatFunc Fq) (endField ψ)) ∧
      1 ≤ absE (endField ψ) (b 0) := by
  classical
  set k := RatFunc Fq
  set E := endField ψ with hEdef
  have h0 : b 0 ≠ 0 := fun h => he (morph_eq_zero_of_diff ψ hb h e)
  have hfd : FiniteDimensional k E := endField_finiteDimensional_rel ψ hs
  have hx : b 0 ∈ E := IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩
  set x : E := ⟨b 0, hx⟩ with hxdef
  have hx0 : x ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  have hint : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  set P := minpoly k x with hP
  set d := P.natDegree with hd
  obtain ⟨p, hpP⟩ := endDiff_minpoly_lift ψ hs hb hx
  set a0 := p.coeff 0 with ha0def
  have hP0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx0
  have ha0P : algebraMap (Polynomial Fq) k a0 = P.coeff 0 := by
    rw [hP, ← hpP, Polynomial.coeff_map]
  have ha0 : a0 ≠ 0 := by
    intro h
    rw [h, map_zero] at ha0P
    exact hP0 ha0P.symm
  -- `p(∂b) = 0`
  have hpx : p.eval₂ ((algebraMap k Kb).comp (algebraMap (Polynomial Fq) k)) (b 0) = 0 := by
    rw [← Polynomial.eval₂_map, hpP]
    have h1 := Polynomial.aeval_algebraMap_apply Kb x P
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  -- `ker b ⊆ ψ[a_0]`
  have hvan := phiAG_coeff_zero_vanish ψ hs hb p hpx
  have hcardA := ZilberPink.Infra.card_ker_phi ψ ha0
  have hfinA : Finite {z : Kb // evalAdd (Fintype.card Fq) (phiAG ψ a0) z = 0} :=
    Nat.finite_of_card_ne_zero (by rw [hcardA]; positivity)
  have hle : Nat.card {z : Kb // evalAdd (Fintype.card Fq) b z = 0} ≤
      Nat.card {z : Kb // evalAdd (Fintype.card Fq) (phiAG ψ a0) z = 0} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.1, hvan z.1 z.2⟩)
      (fun z w h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
  have hqe : Fintype.card Fq ^ e ≤ Fintype.card Fq ^ (ψ.r * a0.natDegree) :=
    ((pow_le_natCard_ker ψ hb h0 he).trans hle).trans hcardA.le
  -- `absE (∂b) = q^{deg a_0 / d}`
  have : Module.Free k⟮(x : E)⟯ E := Module.Free.of_divisionRing _ _
  have : Module.Finite k⟮(x : E)⟯ E := Module.Finite.of_restrictScalars_finite k _ _
  set m := Module.finrank k⟮(x : E)⟯ E with hm
  have hnorm : Algebra.norm k x = ((-1) ^ d * P.coeff 0) ^ m := by
    rw [Algebra.norm_eq_norm_adjoin k x]
    congr 1
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hint)
    simpa [adjoin.powerBasis, minpoly_gen] using this
  have hn : Module.finrank k E = d * m := by
    rw [← Module.finrank_mul_finrank k k⟮(x : E)⟯ E, adjoin.finrank hint]
  have hd0 : 0 < d := by rw [hd]; exact minpoly.natDegree_pos hint
  have hm0 : 0 < m := Module.finrank_pos
  have hq : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hdeg' : RatFunc.intDegree (((-1) ^ d * P.coeff 0) ^ m) =
      m * (a0.natDegree : ℤ) := by
    have h1 : ∀ j : ℕ, RatFunc.intDegree ((-1 : k) ^ j) = 0 := by
      intro j
      rcases neg_one_pow_eq_or k j with h | h <;> rw [h]
      · exact RatFunc.intDegree_one
      · rw [RatFunc.intDegree_neg, RatFunc.intDegree_one]
    have hne : ((-1 : k) ^ d * P.coeff 0) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hP0
    have hpow : ∀ (z : k), z ≠ 0 → ∀ j : ℕ, RatFunc.intDegree (z ^ j) =
        j * RatFunc.intDegree z := by
      intro z hz j
      induction j with
      | zero => simp [RatFunc.intDegree_one]
      | succ j ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hz) hz, ih]; push_cast; ring
    rw [hpow _ hne, RatFunc.intDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hP0, h1,
      zero_add, ← ha0P, RatFunc.intDegree_polynomial]
  have hxE : (b 0 : Kb) ∈ E ∧ (b 0 : Kb) ≠ 0 := ⟨hx, h0⟩
  have habs : absE E (b 0) = (Fintype.card Fq : ℝ) ^ ((a0.natDegree : ℝ) / d) := by
    unfold absE
    rw [dite_cond_eq_true (eq_true hxE)]
    have ex : (⟨(b 0 : Kb), hxE.1⟩ : E) = x := rfl
    rw [ex, hnorm, hn, hdeg']
    congr 1
    push_cast
    field_simp
  have hge : 1 ≤ absE E (b 0) := by
    rw [habs]
    exact Real.one_le_rpow hq (by positivity)
  refine ⟨?_, hge⟩
  have h1 : (Fintype.card Fq : ℝ) ^ e ≤ (Fintype.card Fq : ℝ) ^ (ψ.r * a0.natDegree) := by
    exact_mod_cast hqe
  refine h1.trans ?_
  rw [habs, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, hn]
  refine Real.rpow_le_rpow_of_exponent_le hq ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hrd : (0 : ℝ) ≤ (ψ.r : ℝ) * a0.natDegree := by positivity
  push_cast
  rw [show (a0.natDegree : ℝ) / d * (ψ.r * (d * m)) = (ψ.r * a0.natDegree) * m by
    field_simp]
  nlinarith

end Bound

end

end ZilberPinkLowDim.Infra.EndoDegree
