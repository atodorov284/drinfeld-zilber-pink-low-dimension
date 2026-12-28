module

public import DrinfeldZilberPinkLowDim.Unified.FunctionFieldChebotarev.HasseWeil.RationalParameter
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.CharP.Frobenius
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.IntermediateField.FieldRange
public import TauCeti.FieldTheory.SeparableDegree
public import TauCeti.RingTheory.Algebraic.LinearIndependent
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
import all TauCeti.FieldTheory.FunctionField.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

/-! # Primitive separable element and minimal polynomial model (`FCH B7c-1a2`)

From a `RationalParameterModel` (from `FCH B7c-1a1`), produces:
1. Over a perfect (in particular, finite) field `k`, a separating rational parameter `x : F`
   such that `F / k⟮x⟯` is finite and separable (`exists_separating_transcendental`), proved
   self-containedly without Kähler differentials via bivariate minimal polynomials and
   induction on a finite generating set.
2. Given a separable `RationalParameterModel`, a primitive element `y : F` with
   `IntermediateField.adjoin (RatFunc k) {y} = ⊤` and its monic, irreducible, separable
   minimal polynomial `m_poly : Polynomial (RatFunc k)` of degree `[F : RatFunc k]`.
3. The packaged `PrimitiveSeparableModel` structure and `exists_primitiveSeparableModel`.
-/

open scoped IntermediateField BigOperators

namespace FunctionFieldChebotarev

open TauCeti

section BivariateSeparability

variable {k : Type*} [Field k]

/-- Partial derivative with respect to the inner variable `X` of a bivariate polynomial
`P ∈ k[X][Y]`. -/
noncomputable def derivX {R : Type*} [CommRing R] (P : Polynomial (Polynomial R)) :
    Polynomial (Polynomial R) :=
  P.sum fun j f => Polynomial.monomial j f.derivative

private theorem coeff_derivX {R : Type*} [CommRing R] (P : Polynomial (Polynomial R)) (j : ℕ) :
    (derivX P).coeff j = (P.coeff j).derivative := by
  rw [derivX, Polynomial.sum_def]
  rw [show (∑ n ∈ P.support, Polynomial.monomial n (P.coeff n).derivative).coeff j =
      ∑ n ∈ P.support, (Polynomial.monomial n (P.coeff n).derivative).coeff j by
    induction P.support using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp]
  by_cases hj : j ∈ P.support
  · rw [Finset.sum_eq_single j]
    · simp [Polynomial.coeff_monomial]
    · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro h; exact (h hj).elim
  · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.derivative_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hne : i ≠ j := fun h => hj (h ▸ hi)
    simp [Polynomial.coeff_monomial, hne]

private theorem derivX_add {R : Type*} [CommRing R] (P Q : Polynomial (Polynomial R)) :
    derivX (P + Q) = derivX P + derivX Q := by
  ext j; simp [coeff_derivX]

private theorem derivX_monomial {R : Type*} [CommRing R] (j : ℕ) (f : Polynomial R) :
    derivX (Polynomial.monomial j f) = Polynomial.monomial j f.derivative := by
  ext i m
  rw [coeff_derivX, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem coeff_sum_eq {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R)
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- In positive characteristic `p`, a polynomial whose derivative vanishes has support
contained in multiples of `p`. -/
private theorem dvd_of_derivative_eq_zero {R : Type*} [CommRing R] [NoZeroDivisors R]
    {p : ℕ} [CharP R p] {f : Polynomial R} (hf : f.derivative = 0)
    {n : ℕ} (hn : f.coeff n ≠ 0) : p ∣ n := by
  have h := congrArg (fun g => g.coeff (n - 1)) hf
  cases n with
  | zero => exact dvd_zero p
  | succ m =>
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
    simp only [Nat.add_sub_cancel] at h
    have hmul : f.coeff (m + 1) * ((m + 1 : ℕ) : R) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hcast : ((m + 1 : ℕ) : R) = 0 := (mul_eq_zero.mp hmul).resolve_left hn
    exact (CharP.cast_eq_zero_iff R p (m + 1)).mp hcast

/-- An irreducible bivariate polynomial `P ∈ k[X][Y]` over a perfect field `k` cannot have
both partial derivatives equal to zero. -/
private theorem not_both_derivative_zero_of_irreducible [PerfectField k]
    {P : Polynomial (Polynomial k)} (hP : Irreducible P) :
    P.derivative ≠ 0 ∨ derivX P ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨hdY, hdX⟩ := h
  by_cases hc : ringChar k = 0
  · have : CharP k 0 := ringChar.of_eq hc
    have : CharZero k := CharP.charP_to_charZero k
    have hdeg : P.natDegree = 0 := (Polynomial.derivative_eq_zero.mp hdY)
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hd0 : (P.coeff 0).derivative = 0 := by
      have := congrArg (fun g => g.coeff 0) hdX
      simpa [coeff_derivX] using this
    have hdeg0 : (P.coeff 0).natDegree = 0 := (Polynomial.derivative_eq_zero.mp hd0)
    have hCC : P = Polynomial.C (Polynomial.C ((P.coeff 0).coeff 0)) := by
      conv_lhs => rw [hC, Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    have hne : (P.coeff 0).coeff 0 ≠ 0 := by
      intro hz; apply hP.ne_zero; rw [hCC, hz]; simp
    exact hP.not_isUnit (by
      rw [hCC]
      exact (isUnit_iff_ne_zero.mpr hne).map (Polynomial.C.comp Polynomial.C))
  · let p := ringChar k
    have : CharP k p := ringChar.charP k
    have hp : p.Prime := CharP.char_prime_of_ne_zero k hc
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (Polynomial k) p := Polynomial.charP
    have : CharP (Polynomial (Polynomial k)) p := Polynomial.charP
    have hsurj : Function.Surjective (frobenius k p) := surjective_frobenius k p
    let rootCoeff : ℕ → ℕ → k := fun j i =>
      (hsurj ((P.coeff (p * j)).coeff (p * i))).choose
    have hrootCoeff : ∀ j i, rootCoeff j i ^ p = (P.coeff (p * j)).coeff (p * i) := fun j i =>
      (hsurj ((P.coeff (p * j)).coeff (p * i))).choose_spec
    let Qj : ℕ → Polynomial k := fun j =>
      ∑ i ∈ (P.coeff (p * j)).support.image (· / p),
        Polynomial.monomial i (rootCoeff j i)
    have hQj_pow : ∀ j, Qj j ^ p = P.coeff (p * j) := by
      intro j
      dsimp only [Qj]
      rw [sum_pow_char]
      have hterm : ∀ i ∈ (P.coeff (p * j)).support.image (· / p),
          (Polynomial.monomial i (rootCoeff j i)) ^ p =
            Polynomial.monomial (p * i) ((P.coeff (p * j)).coeff (p * i)) := by
        intro i _
        rw [Polynomial.monomial_pow, hrootCoeff j i, mul_comm i p]
      rw [Finset.sum_congr rfl hterm]
      ext m
      rw [coeff_sum_eq]
      by_cases hm : (P.coeff (p * j)).coeff m = 0
      · rw [hm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases heq : p * i = m
        · rw [ite_eq_left heq, heq, hm]
        · rw [ite_eq_right heq]
      · have hdj : (P.coeff (p * j)).derivative = 0 := by
          have := congrArg (fun g => g.coeff (p * j)) hdX
          simpa [coeff_derivX] using this
        have hpm : p ∣ m := dvd_of_derivative_eq_zero hdj hm
        obtain ⟨i₀, rfl⟩ := hpm
        have hi₀_mem : i₀ ∈ (P.coeff (p * j)).support.image (· / p) := by
          refine Finset.mem_image.mpr ⟨p * i₀, Polynomial.mem_support_iff.mpr hm, ?_⟩
          exact Nat.mul_div_right i₀ hp.pos
        rw [Finset.sum_eq_single i₀]
        · simp [Polynomial.coeff_monomial]
        · intro i _ hne
          rw [Polynomial.coeff_monomial]
          have : p * i ≠ p * i₀ := fun heq => hne (Nat.eq_of_mul_eq_mul_left hp.pos heq)
          simp [this]
        · intro h; exact (h hi₀_mem).elim
    let Q : Polynomial (Polynomial k) :=
      ∑ j ∈ P.support.image (· / p), Polynomial.monomial j (Qj j)
    have hQ_pow : Q ^ p = P := by
      dsimp only [Q]
      rw [sum_pow_char]
      have hterm : ∀ j ∈ P.support.image (· / p),
          (Polynomial.monomial j (Qj j)) ^ p = Polynomial.monomial (p * j) (P.coeff (p * j)) := by
        intro j _
        rw [Polynomial.monomial_pow, hQj_pow j, mul_comm j p]
      rw [Finset.sum_congr rfl hterm]
      ext m l
      rw [coeff_sum_eq]
      by_cases hm : P.coeff m = 0
      · rw [hm]
        have hz : ∑ j ∈ P.support.image (· / p),
            (Polynomial.monomial (p * j) (P.coeff (p * j))).coeff m = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Polynomial.coeff_monomial, Finsupp.single_apply]
          by_cases heq : p * j = m
          · rw [ite_eq_left heq, heq, hm]
          · rw [ite_eq_right heq]
        have hzl : (∑ j ∈ P.support.image (· / p),
            (Polynomial.monomial (p * j) (P.coeff (p * j))).coeff m).coeff l = 0 := by
          rw [hz]; rfl
        have hzero : (0 : Polynomial k).coeff l = 0 := Polynomial.coeff_zero l
        rw [hzero]
        exact congrArg (fun p : Polynomial k => p.coeff l) hz
      · have hpm : p ∣ m := dvd_of_derivative_eq_zero hdY hm
        obtain ⟨j₀, rfl⟩ := hpm
        have hj₀_mem : j₀ ∈ P.support.image (· / p) := by
          refine Finset.mem_image.mpr ⟨p * j₀, Polynomial.mem_support_iff.mpr hm, ?_⟩
          exact Nat.mul_div_right j₀ hp.pos
        rw [Finset.sum_eq_single j₀]
        · simp [Polynomial.coeff_monomial]
        · intro j _ hne
          rw [Polynomial.coeff_monomial]
          have : p * j ≠ p * j₀ := fun heq => hne (Nat.eq_of_mul_eq_mul_left hp.pos heq)
          simp [this]
        · intro h; exact (h hj₀_mem).elim
    have hsplit : P = Q * Q ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hQ_pow]
    have hnotUnitQ : ¬ IsUnit Q := fun hU => hP.not_isUnit (hQ_pow ▸ hU.pow p)
    have hnotUnitQp : ¬ IsUnit (Q ^ (p - 1)) := fun hU => by
      have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      exact hnotUnitQ (isUnit_of_dvd_unit (dvd_pow_self Q hpos.ne') hU)
    rcases hP.isUnit_or_isUnit hsplit with hU | hU
    · exact hnotUnitQ hU
    · exact hnotUnitQp hU

/-- Clean swap ring hom `k[X][Y] →+* k[X][Y]` sending `X ↦ Y` and `Y ↦ X`. -/
noncomputable def swapPolyHom (k : Type*) [CommRing k] :
    Polynomial (Polynomial k) →+* Polynomial (Polynomial k) :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C) Polynomial.X)
    (Polynomial.C Polynomial.X)

@[simp]
private theorem swapPolyHom_C_C (a : k) :
    swapPolyHom k (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C a) := by
  simp [swapPolyHom]

@[simp]
private theorem swapPolyHom_C_X :
    swapPolyHom k (Polynomial.C Polynomial.X) = Polynomial.X := by
  simp [swapPolyHom]

@[simp]
private theorem swapPolyHom_X :
    swapPolyHom k Polynomial.X = Polynomial.C Polynomial.X := by
  simp [swapPolyHom]

private theorem swapPolyHom_apply_self (P : Polynomial (Polynomial k)) :
    swapPolyHom k (swapPolyHom k P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial j f =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, swapPolyHom_X,
      map_mul, map_pow, swapPolyHom_C_X]
    congr 1
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial i a =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, swapPolyHom_C_C, swapPolyHom_C_X, swapPolyHom_X]

/-- `swapPolyHom` is a ring equivalence (an involution on `k[X][Y]`). -/
private noncomputable def swapPolyEquiv :
    Polynomial (Polynomial k) ≃+* Polynomial (Polynomial k) :=
  { toFun := swapPolyHom k
    invFun := swapPolyHom k
    left_inv := swapPolyHom_apply_self
    right_inv := swapPolyHom_apply_self
    map_mul' := (swapPolyHom k).map_mul
    map_add' := (swapPolyHom k).map_add }

/-- Evaluating `swapPolyHom P` at `(y, x)` equals evaluating `P` at `(x, y)`. -/
private theorem eval₂_swapPolyHom {F : Type*} [CommRing F] [Algebra k F]
    (x y : F) (P : Polynomial (Polynomial k)) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k F) y) x (swapPolyHom k P) =
      Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k F) x) y P := by
  let ev_yx := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap k F) y) x
  let ev_xy := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap k F) x) y
  have heq : ev_yx.comp (swapPolyHom k) = ev_xy := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext a; simp [ev_yx, ev_xy, swapPolyHom]
      · simp [ev_yx, ev_xy, swapPolyHom]
    · simp [ev_yx, ev_xy, swapPolyHom]
  exact congrArg (fun f : Polynomial (Polynomial k) →+* F => f P) heq

private theorem derivative_swapPolyHom_C (f : Polynomial k) :
    (swapPolyHom k (Polynomial.C f)).derivative = swapPolyHom k (Polynomial.C f.derivative) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow,
      map_mul, map_pow, map_mul, map_pow, swapPolyHom_C_C, swapPolyHom_C_X,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    cases i with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      simp [map_mul, map_pow, swapPolyHom_C_C, swapPolyHom_C_X, map_natCast, mul_assoc]

/-- The derivative in `Y` of `swapPolyHom P` is `swapPolyHom` of `derivX P`. -/
private theorem derivative_swapPolyHom (P : Polynomial (Polynomial k)) :
    (swapPolyHom k P).derivative = swapPolyHom k (derivX P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivX_add, map_add, hp, hq]
  | monomial j f =>
    rw [derivX_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, swapPolyHom_X, Polynomial.derivative_mul]
    have hCX_pow_deriv : ((Polynomial.C (Polynomial.X : Polynomial k)) ^ j).derivative = 0 := by
      rw [← map_pow, Polynomial.derivative_C]
    rw [hCX_pow_deriv, mul_zero, add_zero, map_mul, map_pow, swapPolyHom_X,
      derivative_swapPolyHom_C]

/-- An irreducible polynomial over a field with nonzero derivative is separable. -/
private theorem separable_of_irreducible_deriv_ne_zero {K : Type*} [Field K]
    {f : Polynomial K} (hf : Irreducible f) (hd : f.derivative ≠ 0) : f.Separable := by
  have hndvd : ¬ f ∣ f.derivative := fun h => by
    have hle := Polynomial.natDegree_le_of_dvd h hd
    have hpos : f.natDegree ≠ 0 := fun h0 => by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
      exact hd (by rw [hC, Polynomial.derivative_C])
    have hlt := Polynomial.natDegree_derivative_lt hpos
    omega
  exact (hf.coprime_iff_not_dvd).mpr hndvd

/-- Transfer `IsSeparable k⟮x⟯ z` to `IsSeparable (RatFunc k) z` via `ratFuncEquivAdjoin`. -/
private theorem isSeparable_ratFunc_of_adjoin {F : Type*} [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) {z : F} (hz : IsSeparable k⟮x⟯ z) :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hx
    IsSeparable (RatFunc k) z := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hx
  let e : RatFunc k ≃ₐ[k] k⟮x⟯ := ratFuncEquivAdjoin hx
  have hcomp : (algebraMap k⟮x⟯ F).comp e.toRingHom = algebraMap (RatFunc k) F := by
    ext r; rfl
  have hcomp_symm : (algebraMap (RatFunc k) F).comp e.symm.toRingHom = algebraMap k⟮x⟯ F := by
    rw [← hcomp]; ext a; simp
  have heq : (minpoly k⟮x⟯ z).map e.symm.toRingHom = minpoly (RatFunc k) z := by
    apply minpoly.unique (RatFunc k) z
    · exact (minpoly.monic hz.isIntegral).map e.symm.toRingHom
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_symm]
      exact minpoly.aeval k⟮x⟯ z
    · intro q hqmonic hqeval
      have hdvd : minpoly k⟮x⟯ z ∣ q.map e.toRingHom := by
        apply minpoly.dvd k⟮x⟯ z
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
        exact hqeval
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd (hqmonic.map e.toRingHom).ne_zero
      rw [Polynomial.natDegree_map_eq_of_injective e.injective] at hdeg
      calc (Polynomial.map e.symm.toRingHom (minpoly k⟮x⟯ z)).degree
          = (Polynomial.map e.symm.toRingHom (minpoly k⟮x⟯ z)).natDegree :=
            Polynomial.degree_eq_natDegree ((minpoly.monic hz.isIntegral).map e.symm.toRingHom).ne_zero
        _ = (minpoly k⟮x⟯ z).natDegree := by
            rw [Polynomial.natDegree_map_eq_of_injective e.symm.injective]
        _ ≤ (q.natDegree : WithBot ℕ) := by exact_mod_cast hdeg
        _ = q.degree := (Polynomial.degree_eq_natDegree hqmonic.ne_zero).symm
  rw [IsSeparable, ← heq]
  exact Polynomial.Separable.map hz

/-- An irreducible polynomial in `k[X][Y]` of positive `Y`-degree is primitive over `k[X]`. -/
private theorem isPrimitive_of_irreducible_of_natDegree_pos
    {R : Polynomial (Polynomial k)} (hR : Irreducible R) (hpos : 0 < R.natDegree) :
    R.IsPrimitive := by
  classical
  have hfac := Polynomial.eq_C_content_mul_primPart R
  have hprim_not_unit : ¬ IsUnit R.primPart := fun hu => by
    have hd : R.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_primPart] at hd
    omega
  have hCu : IsUnit (Polynomial.C R.content) :=
    (hR.isUnit_or_isUnit hfac).resolve_right hprim_not_unit
  have hcu : IsUnit R.content := Polynomial.isUnit_C.mp hCu
  intro p hp
  have hdvd : p ∣ R.content := Polynomial.dvd_content_iff_C_dvd.mpr hp
  exact isUnit_of_dvd_unit hdvd hcu

/-- Key exchange lemma over a perfect field `k`: if `t` is transcendental over `k` and `w` is
algebraic over `k⟮t⟯`, then either `w` is separable over `k⟮t⟯`, or `w` is transcendental over
`k` and `t` is separable over `k⟮w⟯`. -/
private theorem separable_or_swap_separable [PerfectField k]
    {F : Type*} [Field F] [Algebra k F] {t w : F}
    (ht : Transcendental k t) (hw : IsAlgebraic k⟮t⟯ w) :
    IsSeparable k⟮t⟯ w ∨ (Transcendental k w ∧ IsSeparable k⟮w⟯ t) := by
  classical
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental ht
  let : Algebra (Polynomial k) F := algebraPolynomialOfTranscendental t
  have : IsScalarTower k (RatFunc k) F := isScalarTower_ratFunc_of_transcendental ht
  have : IsScalarTower k (Polynomial k) F := isScalarTower_k_polynomial_of_transcendental t
  have : IsScalarTower (Polynomial k) (RatFunc k) F :=
    isScalarTower_polynomial_ratFunc_of_transcendental ht
  let e : RatFunc k ≃ₐ[k] k⟮t⟯ := ratFuncEquivAdjoin ht
  have hcomp_t : (algebraMap (RatFunc k) F).comp e.symm.toRingHom = algebraMap k⟮t⟯ F := by
    ext z
    change ratFuncHomOfTranscendental ht (e.symm z) = (z : F)
    have hz : e (e.symm z) = z := e.apply_symm_apply z
    have h1 : ((e (e.symm z) : k⟮t⟯) : F) = ratFuncHomOfTranscendental ht (e.symm z) := rfl
    rw [← h1, hz]
  let mp : Polynomial (RatFunc k) := (minpoly k⟮t⟯ w).map e.symm.toRingHom
  have hmp_irred : Irreducible mp :=
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm.toRingEquiv).toMulEquiv).mpr
      (minpoly.irreducible (isAlgebraic_iff_isIntegral.mp hw))
  have hmp_ne : mp ≠ 0 := hmp_irred.ne_zero
  let P : Polynomial (Polynomial k) :=
    IsLocalization.integerNormalization (nonZeroDivisors (Polynomial k)) mp
  obtain ⟨d, hd_mem, hd_eq⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial k)) mp
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hmapP : P.map (algebraMap (Polynomial k) (RatFunc k)) =
      Polynomial.C (algebraMap (Polynomial k) (RatFunc k) d) * mp := by
    change P.map (algebraMap (Polynomial k) (RatFunc k)) = d • mp at hd_eq
    rw [hd_eq, Algebra.smul_def]
    rfl
  have halg_t : (algebraMap (RatFunc k) F).comp (algebraMap (Polynomial k) (RatFunc k)) =
      Polynomial.eval₂RingHom (algebraMap k F) t := by
    apply Polynomial.ringHom_ext'
    · ext a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change (ratFuncHomOfTranscendental ht) (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) =
        algebraMap k F a
      rw [ratFuncHomOfTranscendental_algebraMap, Polynomial.aeval_C]
    · simp [show (algebraMap (RatFunc k) F) RatFunc.X = t from ratFuncHomOfTranscendental_X ht]
  have hmp_eval : Polynomial.eval₂ (algebraMap (RatFunc k) F) w mp = 0 := by
    rw [Polynomial.eval₂_map, hcomp_t]
    exact minpoly.aeval k⟮t⟯ w
  have hP_eval : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k F) t) w P = 0 := by
    rw [← halg_t, ← Polynomial.eval₂_map, hmapP, Polynomial.eval₂_mul, hmp_eval, mul_zero]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hmapP
    have hd0 : Polynomial.C (algebraMap (Polynomial k) (RatFunc k) d) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (RatFunc.algebraMap_ne_zero hd_ne)
    exact hmp_ne ((mul_eq_zero.mp hmapP.symm).resolve_left hd0)
  let Q : Polynomial (Polynomial k) := P.primPart
  have hQ_prim : Q.IsPrimitive := P.isPrimitive_primPart
  have hQ_assoc : P = Polynomial.C P.content * Q := Polynomial.eq_C_content_mul_primPart P
  have hcontent_ne : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP_ne
  have hQ_eval : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k F) t) w Q = 0 := by
    have h1 : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k F) t) w
        (Polynomial.C P.content * Q) = 0 := hQ_assoc ▸ hP_eval
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C] at h1
    have hcn : Polynomial.eval₂RingHom (algebraMap k F) t P.content ≠ 0 := fun hz =>
      hcontent_ne (aeval_injective_of_transcendental ht (by simpa [Polynomial.aeval_def] using hz))
    exact (mul_eq_zero.mp h1).resolve_left hcn
  have hQ_irred_frac : Irreducible (Q.map (algebraMap (Polynomial k) (RatFunc k))) := by
    rw [hQ_assoc, Polynomial.map_mul, Polynomial.map_C] at hmapP
    have hu1 : IsUnit (Polynomial.C (algebraMap (Polynomial k) (RatFunc k) P.content)) :=
      (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hcontent_ne)).map Polynomial.C
    have hu2 : IsUnit (Polynomial.C (algebraMap (Polynomial k) (RatFunc k) d)) :=
      (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hd_ne)).map Polynomial.C
    obtain ⟨u1, hu1_eq⟩ := hu1
    obtain ⟨u2, hu2_eq⟩ := hu2
    have hassoc : Associated (Q.map (algebraMap (Polynomial k) (RatFunc k))) mp := by
      refine ⟨u1 * u2⁻¹, ?_⟩
      calc Q.map (algebraMap (Polynomial k) (RatFunc k)) * ↑(u1 * u2⁻¹)
          = ↑u2⁻¹ * (↑u1 * Q.map (algebraMap (Polynomial k) (RatFunc k))) := by
            push_cast; ring
        _ = ↑u2⁻¹ * (↑u2 * mp) := by rw [hu1_eq, hu2_eq, hmapP]
        _ = mp := by rw [← mul_assoc, Units.inv_mul, one_mul]
    exact hassoc.irreducible_iff.mpr hmp_irred
  have hQ_irred : Irreducible Q :=
    (hQ_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mpr hQ_irred_frac
  rcases not_both_derivative_zero_of_irreducible hQ_irred with hdY | hdX
  · -- Case 1: `∂Q/∂Y ≠ 0`, so `w` is separable over `k⟮t⟯`.
    left
    have hmap_deriv_ne : (Q.map (algebraMap (Polynomial k) (RatFunc k))).derivative ≠ 0 := by
      rw [Polynomial.derivative_map]
      intro hz
      exact hdY (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial k) (RatFunc k))
        (by simpa using hz))
    have hsep_poly : (Q.map (algebraMap (Polynomial k) (RatFunc k))).Separable :=
      separable_of_irreducible_deriv_ne_zero hQ_irred_frac hmap_deriv_ne
    have hq_eval_rf : Polynomial.eval₂ (algebraMap (RatFunc k) F) w
        (Q.map (algebraMap (Polynomial k) (RatFunc k))) = 0 := by
      rw [Polynomial.eval₂_map, halg_t]; exact hQ_eval
    have hmin_dvd :
        minpoly k⟮t⟯ w ∣ (Q.map (algebraMap (Polynomial k) (RatFunc k))).map e.toRingHom := by
      apply minpoly.dvd k⟮t⟯ w
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap k⟮t⟯ F).comp e.toRingHom = algebraMap (RatFunc k) F := by
        ext r; rfl
      rwa [hcomp]
    exact (Polynomial.Separable.map hsep_poly).of_dvd hmin_dvd
  · -- Case 2: `∂Q/∂X ≠ 0`, so `w` is transcendental over `k` and `t` is separable over `k⟮w⟯`.
    right
    let R : Polynomial (Polynomial k) := swapPolyHom k Q
    have hR_irred : Irreducible R :=
      (MulEquiv.irreducible_iff (swapPolyEquiv (k := k)).toMulEquiv).mpr hQ_irred
    have hR_eval : Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap k F) w) t R = 0 := by
      rw [eval₂_swapPolyHom]; exact hQ_eval
    have hR_dY : R.derivative ≠ 0 := by
      rw [derivative_swapPolyHom]
      intro hz
      exact hdX ((swapPolyEquiv (k := k)).injective (by simpa [swapPolyEquiv] using hz))
    have hR_natDeg_pos : 0 < R.natDegree := by
      by_contra h
      push Not at h
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
      exact hR_dY (by rw [hC, Polynomial.derivative_C])
    have hR_prim : R.IsPrimitive :=
      isPrimitive_of_irreducible_of_natDegree_pos hR_irred hR_natDeg_pos
    have hw_tr : Transcendental k w := by
      intro hwa
      let mw : Polynomial k := minpoly k w
      have hmw_irred : Irreducible mw := minpoly.irreducible (isAlgebraic_iff_isIntegral.mp hwa)
      have ht_tr_w : Transcendental k⟮w⟯ t := by
        intro hta
        have : Algebra.IsAlgebraic k k⟮w⟯ :=
          IntermediateField.isAlgebraic_adjoin_simple (isAlgebraic_iff_isIntegral.mp hwa)
        have hti : IsIntegral k⟮w⟯ t := isAlgebraic_iff_isIntegral.mp hta
        have : Algebra.IsIntegral k k⟮w⟯ := ⟨fun z =>
          isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic z)⟩
        have ht_int : IsIntegral k t :=
          isIntegral_trans (A := k⟮w⟯) t hti
        exact ht ht_int.isAlgebraic
      have hdiv : ∀ j, mw ∣ R.coeff j := by
        intro j
        apply minpoly.dvd k w
        let Rw : Polynomial k⟮w⟯ :=
          R.map (Polynomial.aeval (R := k) (IntermediateField.AdjoinSimple.gen k w)).toRingHom
        have hRw0 : Polynomial.aeval (R := k⟮w⟯) t Rw = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap k⟮w⟯ F).comp
              (Polynomial.aeval (R := k) (IntermediateField.AdjoinSimple.gen k w)).toRingHom =
              Polynomial.eval₂RingHom (algebraMap k F) w := by
            ext a <;> simp
          rwa [hcomp]
        have hRw_eq : Rw = 0 := by
          by_contra hne
          exact ht_tr_w ⟨Rw, hne, hRw0⟩
        have hj := congrArg (fun g => g.coeff j) hRw_eq
        simp only [Rw, Polynomial.coeff_map, Polynomial.coeff_zero] at hj
        have hjF := congrArg (algebraMap k⟮w⟯ F) hj
        change (algebraMap k⟮w⟯ F) (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k w) (R.coeff j)) = 0 at hjF
        have haev_map : ∀ p : Polynomial k,
            (algebraMap k⟮w⟯ F) (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k w) p) =
              Polynomial.aeval w p := fun p => by
          change (IsScalarTower.toAlgHom k k⟮w⟯ F)
            (Polynomial.aeval (IntermediateField.AdjoinSimple.gen k w) p) = Polynomial.aeval w p
          rw [← Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k k⟮w⟯ F)]
          simp
        rwa [haev_map] at hjF
      have hmw_C_dvd : Polynomial.C mw ∣ R := by
        refine ⟨∑ j ∈ R.support, Polynomial.monomial j (hdiv j).choose, ?_⟩
        ext j
        rw [Polynomial.coeff_C_mul, coeff_sum_eq]
        by_cases hj : j ∈ R.support
        · rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
            exact congrArg (fun p : Polynomial k => p.coeff _) (hdiv j).choose_spec
          · intro i _ hne; exact Finsupp.single_eq_of_ne hne.symm
          · intro h; exact (h hj).elim
        · rw [Polynomial.notMem_support_iff.mp hj]
          have hs0 : ∑ i ∈ R.support, (Polynomial.monomial i (hdiv i).choose).coeff j = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            exact Finsupp.single_eq_of_ne (fun h => hj (h.symm ▸ hi))
          rw [hs0, mul_zero]
      exact hmw_irred.not_isUnit (hR_prim mw hmw_C_dvd)
    refine ⟨hw_tr, ?_⟩
    let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental hw_tr
    have : IsScalarTower k (RatFunc k) F := isScalarTower_ratFunc_of_transcendental hw_tr
    let ew : RatFunc k ≃ₐ[k] k⟮w⟯ := ratFuncEquivAdjoin hw_tr
    have hR_irred_frac : Irreducible (R.map (algebraMap (Polynomial k) (RatFunc k))) :=
      (hR_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hR_irred
    have hR_deriv_frac : (R.map (algebraMap (Polynomial k) (RatFunc k))).derivative ≠ 0 := by
      rw [Polynomial.derivative_map]
      intro hz
      exact hR_dY (Polynomial.map_injective _ (IsFractionRing.injective (Polynomial k) (RatFunc k))
        (by simpa using hz))
    have hR_sep_frac : (R.map (algebraMap (Polynomial k) (RatFunc k))).Separable :=
      separable_of_irreducible_deriv_ne_zero hR_irred_frac hR_deriv_frac
    have hmin_dvd :
        minpoly k⟮w⟯ t ∣ (R.map (algebraMap (Polynomial k) (RatFunc k))).map ew.toRingHom := by
      apply minpoly.dvd k⟮w⟯ t
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap k⟮w⟯ F).comp ew.toRingHom = algebraMap (RatFunc k) F := by
        ext r; rfl
      rw [hcomp, Polynomial.eval₂_map]
      have halg : (algebraMap (RatFunc k) F).comp (algebraMap (Polynomial k) (RatFunc k)) =
          Polynomial.eval₂RingHom (algebraMap k F) w := by
        apply Polynomial.ringHom_ext'
        · ext a
          simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          change (ratFuncHomOfTranscendental hw_tr) (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C a)) =
            algebraMap k F a
          rw [ratFuncHomOfTranscendental_algebraMap, Polynomial.aeval_C]
        · simp [show (algebraMap (RatFunc k) F) RatFunc.X = w from ratFuncHomOfTranscendental_X hw_tr]
      rwa [halg]
    exact (Polynomial.Separable.map hR_sep_frac).of_dvd hmin_dvd

/-- Transitivity of element separability across an intermediate field. -/
private theorem isSeparable_of_tower {K L F : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra L F] [Algebra K F] [IsScalarTower K L F]
    [Algebra.IsSeparable K L] {u : F} (hu : IsSeparable L u) : IsSeparable K u := by
  let M := separableClosure L F
  have : Algebra.IsSeparable K M := Algebra.IsSeparable.trans K L M
  have huM : u ∈ M := mem_separableClosure_iff.mpr hu
  have : IsScalarTower K M F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmin_eq : minpoly K u = minpoly K (⟨u, huM⟩ : M) :=
    minpoly.algebraMap_eq M.val.injective ⟨u, huM⟩
  change (minpoly K u).Separable
  rw [hmin_eq]
  exact Algebra.IsSeparable.isSeparable K (⟨u, huM⟩ : M)

/-- Every algebraic function field over a perfect field admits a separating transcendental
element `x : F` such that `F / k⟮x⟯` is finite and separable. -/
theorem exists_separating_transcendental [PerfectField k]
    {F : Type*} [Field F] [Algebra k F] (hF : IsFunctionField k F) :
    ∃ x : F, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  classical
  have ⟨x₀, hx₀, hfin₀⟩ := hF
  have hgen : ∀ s : Finset F,
      ∃ t : F, Transcendental k t ∧
        ∀ z ∈ IntermediateField.adjoin k (insert x₀ (s : Set F)), IsSeparable k⟮t⟯ z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨x₀, hx₀, fun z hz => ?_⟩
      have hz' : z ∈ k⟮x₀⟯ := by simpa using hz
      exact isSeparable_algebraMap (F := k⟮x₀⟯) (K := F) ⟨z, hz'⟩
    | @insert w s _ ih =>
      obtain ⟨t, ht, hsep⟩ := ih
      have : FiniteDimensional k⟮t⟯ F := hF.finiteDimensional_adjoin ht
      have hw_alg : IsAlgebraic k⟮t⟯ w := Algebra.IsAlgebraic.isAlgebraic w
      rcases separable_or_swap_separable ht hw_alg with hws | ⟨hw_tr, hts⟩
      · refine ⟨t, ht, fun z hz => ?_⟩
        rw [Finset.coe_insert, Set.insert_comm] at hz
        have hle : IntermediateField.adjoin k (insert w (insert x₀ (s : Set F))) ≤
            (separableClosure k⟮t⟯ F).restrictScalars k := by
          rw [IntermediateField.adjoin_le_iff]
          intro u hu
          rw [Set.mem_insert_iff] at hu
          rcases hu with rfl | hu
          · exact mem_separableClosure_iff.mpr hws
          · exact mem_separableClosure_iff.mpr
              (hsep u (IntermediateField.subset_adjoin k _ hu))
        exact mem_separableClosure_iff.mp (hle hz)
      · refine ⟨w, hw_tr, fun z hz => ?_⟩
        rw [Finset.coe_insert, Set.insert_comm] at hz
        let L := IntermediateField.adjoin k⟮w⟯ ({t} : Set F)
        have : Algebra.IsSeparable k⟮w⟯ L := by
          rw [IntermediateField.isSeparable_adjoin_simple_iff_isSeparable]
          exact hts
        have hL_le : IntermediateField.adjoin k (insert w (insert x₀ (s : Set F))) ≤
            (separableClosure k⟮w⟯ F).restrictScalars k := by
          rw [IntermediateField.adjoin_le_iff]
          intro u hu
          rw [Set.mem_insert_iff] at hu
          rcases hu with rfl | hu
          · exact mem_separableClosure_iff.mpr
              (isSeparable_algebraMap (F := k⟮u⟯) (K := F) (IntermediateField.AdjoinSimple.gen k u))
          · have hu_sep_t : IsSeparable k⟮t⟯ u :=
              hsep u (IntermediateField.subset_adjoin k _ hu)
            have hkt_le : k⟮t⟯ ≤ L.restrictScalars k := by
              rw [IntermediateField.adjoin_simple_le_iff]
              exact IntermediateField.mem_adjoin_simple_self k⟮w⟯ t
            let : Algebra k⟮t⟯ L := (IntermediateField.inclusion hkt_le).toRingHom.toAlgebra
            have : IsScalarTower k⟮t⟯ L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
            have hu_sep_L : IsSeparable L u := hu_sep_t.tower_top L
            exact mem_separableClosure_iff.mpr (isSeparable_of_tower hu_sep_L)
        exact mem_separableClosure_iff.mp (hL_le hz)
  let : FiniteDimensional k⟮x₀⟯ F := hfin₀
  let b := Module.finBasis k⟮x₀⟯ F
  let s : Finset F := Finset.univ.image b
  obtain ⟨t, ht, hsep⟩ := hgen s
  refine ⟨t, ht, ⟨fun z => hsep z ?_⟩⟩
  have hmem : z ∈ Submodule.span k⟮x₀⟯ (Set.range b) := by rw [b.span_eq]; trivial
  have hsub : Set.range b ⊆ (s : Set F) := by
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem b (Finset.mem_univ i))
  have hx₀_mem : x₀ ∈ IntermediateField.adjoin k (insert x₀ (s : Set F)) :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert x₀ _)
  have hle : k⟮x₀⟯ ≤ IntermediateField.adjoin k (insert x₀ (s : Set F)) := by
    rw [IntermediateField.adjoin_simple_le_iff]; exact hx₀_mem
  have hspan : ∀ u ∈ Submodule.span k⟮x₀⟯ (Set.range b),
      u ∈ IntermediateField.adjoin k (insert x₀ (s : Set F)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv => exact IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem x₀ (hsub hv))
    | zero => exact zero_mem _
    | add v₁ v₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a v _ hv => exact mul_mem (hle a.2) hv
  exact hspan z hmem

end BivariateSeparability

section PrimitiveSeparableModel

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Packaged primitive separable model `(x, y, m_poly)` of an algebraic function field `F / k`. -/
structure PrimitiveSeparableModel (k F : Type*) [Field k] [Field F] [Algebra k F] where
  /-- The underlying rational-parameter model `(x, hx, finiteDimensional_adjoin)`. -/
  base : RationalParameterModel k F
  /-- Separability of `F` over `k⟮base.x⟯`. -/
  isSeparable : Algebra.IsSeparable k⟮base.x⟯ F
  /-- A primitive element generating `F` over `RatFunc k`. -/
  y : F
  /-- `y` generates `F` over `RatFunc k`. -/
  adjoin_y_eq_top :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental base.hx
    IntermediateField.adjoin (RatFunc k) ({y} : Set F) = ⊤

namespace PrimitiveSeparableModel

variable (M : PrimitiveSeparableModel k F)

/-- `F` is separable over `RatFunc k` for the algebra induced by `M.base.hx`. -/
theorem isSeparable_ratFunc :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
    Algebra.IsSeparable (RatFunc k) F := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  have : Algebra.IsSeparable k⟮M.base.x⟯ F := M.isSeparable
  exact ⟨fun z => isSeparable_ratFunc_of_adjoin M.base.hx
    (Algebra.IsSeparable.isSeparable k⟮M.base.x⟯ z)⟩

/-- The minimal polynomial `m_poly : Polynomial (RatFunc k)` of the primitive element `M.y`. -/
noncomputable def m_poly : Polynomial (RatFunc k) :=
  letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  minpoly (RatFunc k) M.y

theorem m_poly_monic : M.m_poly.Monic := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  have : Module.Finite (RatFunc k) F := M.base.moduleFinite
  exact minpoly.monic (Algebra.IsIntegral.isIntegral M.y)

theorem m_poly_irreducible : Irreducible M.m_poly := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  have : Module.Finite (RatFunc k) F := M.base.moduleFinite
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral M.y)

theorem m_poly_separable : M.m_poly.Separable := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  have : Algebra.IsSeparable (RatFunc k) F := M.isSeparable_ratFunc
  exact Algebra.IsSeparable.isSeparable (RatFunc k) M.y

theorem m_poly_aeval_eq_zero :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
    Polynomial.aeval M.y M.m_poly = 0 := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  exact minpoly.aeval (RatFunc k) M.y

theorem m_poly_natDegree_eq_finrank :
    letI : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
    M.m_poly.natDegree = Module.finrank (RatFunc k) F := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental M.base.hx
  have : Module.Finite (RatFunc k) F := M.base.moduleFinite
  have h1 : Module.finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) ({M.y} : Set F)) =
      M.m_poly.natDegree :=
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral M.y)
  rw [M.adjoin_y_eq_top, IntermediateField.finrank_top'] at h1
  exact h1.symm

end PrimitiveSeparableModel

/-- Build a `PrimitiveSeparableModel` from a `RationalParameterModel` over which `F` is separable,
using `Field.exists_primitive_element`. -/
theorem exists_primitiveSeparableModel_of_isSeparable
    (base : RationalParameterModel k F) (hsep : Algebra.IsSeparable k⟮base.x⟯ F) :
    Nonempty (PrimitiveSeparableModel k F) := by
  let : Algebra (RatFunc k) F := algebraRatFuncOfTranscendental base.hx
  have : Module.Finite (RatFunc k) F := base.moduleFinite
  have : Algebra.IsSeparable k⟮base.x⟯ F := hsep
  have : Algebra.IsSeparable (RatFunc k) F :=
    ⟨fun z => isSeparable_ratFunc_of_adjoin base.hx
      (Algebra.IsSeparable.isSeparable k⟮base.x⟯ z)⟩
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc k) F
  exact ⟨⟨base, hsep, y, hy⟩⟩

/-- Every algebraic function field over a perfect field (in particular, any finite field) admits
a `PrimitiveSeparableModel`. -/
theorem exists_primitiveSeparableModel [PerfectField k] (hF : IsFunctionField k F) :
    Nonempty (PrimitiveSeparableModel k F) := by
  obtain ⟨x, hx, hsep⟩ := exists_separating_transcendental hF
  exact exists_primitiveSeparableModel_of_isSeparable
    (rationalParameterModel_of_transcendental hF hx) hsep

end PrimitiveSeparableModel

end FunctionFieldChebotarev
