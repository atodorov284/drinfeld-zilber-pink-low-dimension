module

public import DrinfeldZilberPinkLowDim.Infra.GenDegBezout
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Subadditivity of the degree of functions on a curve (task ZL-19, `opus-zpl-s5k`)

For a field `L` over `k` and `f, g ∈ L` transcendental over `k` with `L` finite over `k(f)` and over
`k(g)`, `[L : k(f + g)] ≤ [L : k(f)] + [L : k(g)]` (`finrank_adjoin_add_le`).

Proof (plane curves, no valuations). Let `a = [k(f,g) : k(f)]`, `b = [k(f,g) : k(g)]`.
1. Clearing the denominators of the minimal polynomial of `g` over `k(f) ≅ k(X)` gives a primitive
   `P ∈ k[X][Y]` with `P(f, g) = 0` and `deg_Y P ≤ a`, which divides every `Q` with `Q(f, g) = 0`
   (Gauss's lemma, `exists_rel`).
2. The same for `(g, f)`, swapped, gives `Q` with `deg_X Q ≤ b`, so `deg_X P ≤ b` (`P ∣ Q`).
3. `P(h - Y, Y)` with `h = f + g` is a nonzero polynomial of degree `≤ a + b` over `k(h)` killing `g`
   (`(X, Y) ↦ (X - Y, Y)` is an automorphism), so `[k(f,g) : k(h)] ≤ a + b`; tower law.
-/

namespace ZilberPinkLowDim.GenDegSubadd

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

noncomputable section

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Evaluating `Q ∈ k[X][Y]` at `(f, g)` through `k(f)`. -/
theorem aeval_map_gen (f g : L) (Q : k[X][Y]) :
    aeval g (Q.map (aeval (AdjoinSimple.gen k f) : k[X] →ₐ[k] k⟮f⟯).toRingHom) =
      aevalAeval f g Q := by
  have : ((aeval g : k⟮f⟯[X] →ₐ[k⟮f⟯] L).restrictScalars k).comp
      (Polynomial.mapAlgHom (aeval (AdjoinSimple.gen k f))) = aevalAeval f g := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp
    · simp
  simpa using DFunLike.congr_fun this Q

theorem transcendental_gen {f : L} (hf : Transcendental k f) :
    Function.Injective (aeval (AdjoinSimple.gen k f) : k[X] →ₐ[k] k⟮f⟯) := by
  intro p q hpq
  have h := congrArg (algebraMap k⟮f⟯ L) hpq
  rw [← aeval_algebraMap_apply, ← aeval_algebraMap_apply] at h
  exact (transcendental_iff_injective.mp hf) (by simpa using h)

/-- **Step 1** (Gauss's lemma). -/
theorem exists_rel (f g : L) (hf : Transcendental k f) (hg : IsIntegral k⟮f⟯ g) :
    ∃ P : k[X][Y], P.IsPrimitive ∧ P ≠ 0 ∧ aevalAeval f g P = 0 ∧
      P.natDegree ≤ (minpoly k⟮f⟯ g).natDegree ∧
      ∀ Q : k[X][Y], aevalAeval f g Q = 0 → P ∣ Q := by
  classical
  set e : RatFunc k ≃ₐ[k] k⟮f⟯ := RatFunc.algEquivOfTranscendental f hf with he
  set m := minpoly k⟮f⟯ g with hm
  have hm0 : m ≠ 0 := minpoly.ne_zero hg
  set m' : (RatFunc k)[X] := m.map (e.symm : k⟮f⟯ →+* RatFunc k) with hm'
  have hcomp' : ∀ p : k[X], e (algebraMap k[X] (RatFunc k) p) = aeval (AdjoinSimple.gen k f) p :=
    fun p => by rw [he, RatFunc.algEquivOfTranscendental_algebraMap]
  have hcomp : ((e : RatFunc k →+* k⟮f⟯)).comp (algebraMap k[X] (RatFunc k)) =
      (aeval (AdjoinSimple.gen k f) : k[X] →ₐ[k] k⟮f⟯).toRingHom :=
    RingHom.ext fun p => hcomp' p
  have hm'e : m'.map (e : RatFunc k →+* k⟮f⟯) = m := by
    rw [hm', Polynomial.map_map]
    convert Polynomial.map_id
    ext x
    simp
  obtain ⟨b, hbM, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) m'
  set P0 := IsLocalization.integerNormalization (nonZeroDivisors k[X]) m' with hP0
  have hm'0 : m' ≠ 0 := (Polynomial.map_ne_zero_iff e.symm.toRingEquiv.toRingHom.injective).2 hm0
  have hP00 : P0 ≠ 0 := by
    rw [hP0, Ne, IsFractionRing.integerNormalization_eq_zero_iff]; exact hm'0
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hbM
  -- `P0` mapped to `k(f)`
  have hP0f : P0.map (aeval (AdjoinSimple.gen k f) : k[X] →ₐ[k] k⟮f⟯).toRingHom =
      C (aeval (AdjoinSimple.gen k f) b) * m := by
    have := congrArg (Polynomial.map (e : RatFunc k →+* k⟮f⟯)) hb
    rw [Polynomial.map_map, hcomp, Algebra.smul_def, Polynomial.map_mul, hm'e,
      Polynomial.algebraMap_apply, Polynomial.map_C, RingHom.coe_coe, hcomp'] at this
    exact this
  have hevP0 : aevalAeval f g P0 = 0 := by
    rw [← aeval_map_gen]
    rw [hP0f, map_mul, hm, minpoly.aeval, mul_zero]
  set P := P0.primPart with hP
  have hcont0 : P0.content ≠ 0 := by rwa [Ne, Polynomial.content_eq_zero_iff]
  have hdecomp := P0.eq_C_content_mul_primPart
  refine ⟨P, P0.isPrimitive_primPart, P0.isPrimitive_primPart.ne_zero, ?_, ?_, ?_⟩
  · have h1 : aevalAeval f g P0 = aeval f P0.content * aevalAeval f g P := by
      conv_lhs => rw [hdecomp]
      rw [map_mul, aevalAeval_C]
    rw [hevP0] at h1
    have h2 : aeval f P0.content ≠ 0 := by
      intro h0
      exact hcont0 ((transcendental_iff_injective.mp hf) (by rw [h0, map_zero]))
    exact (mul_eq_zero.mp h1.symm).resolve_left h2
  · rw [hP, natDegree_primPart]
    have h1 : P0.natDegree = (P0.map (algebraMap k[X] (RatFunc k))).natDegree :=
      (natDegree_map_eq_of_injective (IsFractionRing.injective k[X] (RatFunc k)) _).symm
    rw [h1, hb, Algebra.smul_def, Polynomial.algebraMap_apply, natDegree_C_mul, hm',
      natDegree_map]
    exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hb0
  · intro Q hQ
    refine P0.isPrimitive_primPart.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc k) ?_
    have hdvd1 : m ∣ Q.map (aeval (AdjoinSimple.gen k f) : k[X] →ₐ[k] k⟮f⟯).toRingHom :=
      minpoly.dvd _ _ (by rw [← hQ, ← aeval_map_gen])
    have hdvd2 : m' ∣ Q.map (algebraMap k[X] (RatFunc k)) := by
      have := Polynomial.map_dvd (e.symm : k⟮f⟯ →+* RatFunc k) hdvd1
      rw [Polynomial.map_map] at this
      convert this using 2
      refine RingHom.ext fun p => ?_
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [← hcomp' p]
      simp
    have hdvd3 : P.map (algebraMap k[X] (RatFunc k)) ∣ m' := by
      have h1 := congrArg (Polynomial.map (algebraMap k[X] (RatFunc k))) hdecomp
      rw [hb, Polynomial.map_mul, Polynomial.map_C, Algebra.smul_def,
        Polynomial.algebraMap_apply] at h1
      have hu : IsUnit (C (algebraMap k[X] (RatFunc k) b)) :=
        isUnit_C.2 (IsUnit.mk0 _
          ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hb0))
      rw [← hu.dvd_mul_left, h1]
      exact dvd_mul_left _ _
    exact hdvd3.trans hdvd2

/-- The coefficients of `p ∈ k[X][Y]` have degree at most `deg_X p = deg (swap p)`. -/
theorem natDegree_coeff_le_swap (p : k[X][Y]) (j : ℕ) :
    (p.coeff j).natDegree ≤ (Bivariate.swap p).natDegree := by
  classical
  set q := Bivariate.swap p with hq
  have hp : p = Bivariate.swap q := by rw [hq, Bivariate.swap_swap_apply]
  have hqs : Bivariate.swap q = ∑ i ∈ Finset.range (q.natDegree + 1),
      (q.coeff i).map C * C (X ^ i) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Bivariate.swap_C, Bivariate.swap_Y, ← C_pow]
  rw [hp, hqs, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [coeff_mul_C, coeff_map]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

/-- **Step 2**: `deg_X P ≤ [k(f,g) : k(g)]`. -/
theorem exists_rel_bideg (f g : L) (hf : Transcendental k f) (hg : Transcendental k g)
    (hgf : IsIntegral k⟮f⟯ g) (hfg : IsIntegral k⟮g⟯ f) :
    ∃ P : k[X][Y], P ≠ 0 ∧ aevalAeval f g P = 0 ∧
      P.natDegree ≤ (minpoly k⟮f⟯ g).natDegree ∧
      (Bivariate.swap P).natDegree ≤ (minpoly k⟮g⟯ f).natDegree := by
  obtain ⟨P, -, hP0, hPev, hPdeg, hPdvd⟩ := exists_rel f g hf hgf
  obtain ⟨Q0, -, hQ00, hQev, hQdeg, -⟩ := exists_rel g f hg hfg
  refine ⟨P, hP0, hPev, hPdeg, ?_⟩
  have hQ : aevalAeval f g (Bivariate.swap Q0) = 0 := by
    rw [Bivariate.aevalAeval_swap]; exact hQev
  obtain ⟨S, hS⟩ := hPdvd _ hQ
  have hQ0' : Bivariate.swap Q0 ≠ 0 := by
    intro h; apply hQ00
    rw [← Bivariate.swap_swap_apply Q0, h, map_zero]
  have hS0 : S ≠ 0 := by rintro rfl; rw [mul_zero] at hS; exact hQ0' hS
  have h1 := congrArg (fun r => (Bivariate.swap r).natDegree) hS
  simp only [Bivariate.swap_swap_apply, map_mul] at h1
  rw [natDegree_mul (by simpa using hP0) (by simpa using hS0)] at h1
  omega

/-- Degree of `c(X - Y)` in `Y`. -/
theorem natDegree_aeval_sub_le (c : k[X]) :
    (aeval (C X - X : k[X][Y]) c).natDegree ≤ c.natDegree := by
  rw [aeval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_pow_le).trans ?_)
  have : (C X - X : k[X][Y]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  nlinarith

/-- **Step 3**: `g` is algebraic over `k(h)` of degree `≤ deg_Y P + deg_X P`. -/
theorem natDegree_minpoly_add_le (f g : L) (hh : Transcendental k (f + g)) (P : k[X][Y])
    (hP0 : P ≠ 0) (hP : aevalAeval f g P = 0) :
    IsIntegral k⟮f + g⟯ g ∧
      (minpoly k⟮f + g⟯ g).natDegree ≤ P.natDegree + (Bivariate.swap P).natDegree := by
  classical
  set h := f + g with hhdef
  let σ : k[X][Y] →ₐ[k] k[X][Y] := aevalAeval (C X - X) X
  let τ : k[X][Y] →ₐ[k] k[X][Y] := aevalAeval (C X + X) X
  have hτσ : τ.comp σ = AlgHom.id k k[X][Y] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [σ, τ]
    · simp [σ, τ]
  have hσinj : Function.Injective σ := by
    intro p q hpq
    have := congrArg τ hpq
    change (τ.comp σ) p = (τ.comp σ) q at this
    rwa [hτσ] at this
  have hevσ : (aevalAeval h g).comp σ = aevalAeval f g := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [σ, hhdef]
    · simp [σ]
  set R : k⟮h⟯[X] := (σ P).map (aeval (AdjoinSimple.gen k h) : k[X] →ₐ[k] k⟮h⟯).toRingHom with hR
  have hR0 : R ≠ 0 := by
    rw [hR, Ne, Polynomial.map_eq_zero_iff (transcendental_gen hh)]
    intro h0
    exact hP0 (hσinj (h0.trans (map_zero σ).symm))
  have hRg : aeval g R = 0 := by
    have := aeval_map_gen h g (σ P)
    rw [hR, this]
    change ((aevalAeval h g).comp σ) P = 0
    rw [hevσ, hP]
  have hint : IsIntegral k⟮h⟯ g := (show IsAlgebraic k⟮h⟯ g from ⟨R, hR0, hRg⟩).isIntegral
  refine ⟨hint, ?_⟩
  refine (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k⟮h⟯ g hR0 hRg)).trans ?_
  refine natDegree_map_le.trans ?_
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [map_mul, map_pow]
  have hσC : σ (C (P.coeff i)) = aeval (C X - X : k[X][Y]) (P.coeff i) := by
    simp [σ]
  have hσX : σ X = X := by simp [σ]
  rw [hσC, hσX]
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X_pow]
  have h1 := (natDegree_aeval_sub_le (P.coeff i)).trans (natDegree_coeff_le_swap P i)
  have h2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  omega

theorem relfinrank_adjoin_pair (x y : L) (hy : IsIntegral k⟮x⟯ y) :
    relfinrank k⟮x⟯ (adjoin k {x, y}) = (minpoly k⟮x⟯ y).natDegree := by
  have hle : k⟮x⟯ ≤ adjoin k {x, y} :=
    adjoin_simple_le_iff.2 (subset_adjoin _ _ (by simp))
  rw [relfinrank_eq_finrank_of_le hle]
  have : extendScalars hle = k⟮x⟯⟮y⟯ := by
    ext z
    change z ∈ adjoin k {x, y} ↔ z ∈ (k⟮x⟯⟮y⟯).restrictScalars k
    rw [adjoin_simple_adjoin_simple]
  rw [this, adjoin.finrank hy]

/-- **Subadditivity of the degree.** -/
theorem finrank_adjoin_add_le (f g : L) (hf : Transcendental k f) (hg : Transcendental k g)
    (hh : Transcendental k (f + g)) [FiniteDimensional k⟮f⟯ L] [FiniteDimensional k⟮g⟯ L] :
    Module.finrank k⟮f + g⟯ L ≤ Module.finrank k⟮f⟯ L + Module.finrank k⟮g⟯ L := by
  have hgf : IsIntegral k⟮f⟯ g := IsIntegral.of_finite _ _
  have hfg : IsIntegral k⟮g⟯ f := IsIntegral.of_finite _ _
  obtain ⟨P, hP0, hP, hPa, hPb⟩ := exists_rel_bideg f g hf hg hgf hfg
  obtain ⟨hint, hdeg⟩ := natDegree_minpoly_add_le f g hh P hP0 hP
  set M := adjoin k ({f, g} : Set L) with hM
  have hMg : adjoin k ({g, f} : Set L) = M := by rw [hM, Set.pair_comm]
  have hMh : adjoin k ({f + g, g} : Set L) = M := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      · exact add_mem (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp))
      · exact subset_adjoin _ _ (by simp)
    · rw [hM, adjoin_le_iff]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz <;> rw [hz]
      · have : f = (f + g) - g := by ring
        rw [this]
        exact sub_mem (subset_adjoin _ _ (by simp)) (subset_adjoin _ _ (by simp))
      · exact subset_adjoin _ _ (by simp)
  have hrf := relfinrank_adjoin_pair f g hgf
  have hrg := relfinrank_adjoin_pair g f hfg
  have hrh := relfinrank_adjoin_pair (f + g) g hint
  rw [hMg] at hrg
  rw [hMh] at hrh
  have hlf : k⟮f⟯ ≤ M := adjoin_simple_le_iff.2 (subset_adjoin _ _ (by simp))
  have hlg : k⟮g⟯ ≤ M := adjoin_simple_le_iff.2 (subset_adjoin _ _ (by simp))
  have hlh : k⟮f + g⟯ ≤ M := by rw [← hMh]; exact adjoin_simple_le_iff.2 (subset_adjoin _ _ (by simp))
  rw [← relfinrank_mul_finrank_top hlf, ← relfinrank_mul_finrank_top hlg,
    ← relfinrank_mul_finrank_top hlh, hrf, hrg, hrh, ← add_mul]
  exact Nat.mul_le_mul_right _ (hdeg.trans (Nat.add_le_add hPa hPb))

/-! ## Curves: `genDeg` of single functions -/

section Curve

set_option synthInstance.maxHeartbeats 400000

open ZilberPinkLowDim.Sec5

variable {Kb : Type*} [Field Kb] {N : ℕ} (X : Set (Fin N → Kb))
  [hXp : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime]

theorem trdeg_funField_eq : Algebra.trdeg Kb (funField X) = (vdim X : Cardinal) := by
  have hfin : Algebra.trdeg Kb (coordRing X) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing X)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing X) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing X) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing X) e).2 hcard
  have hv : vdim X = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  have : Algebra.IsAlgebraic (coordRing X) (funField X) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (coordRing X))
  rw [← trdeg_add_eq Kb (coordRing X) (A := funField X), trdeg_eq_zero (R := coordRing X), add_zero, hcard, hv]

/-- On a curve, the function field is finite over `k̄(x)` for every nonconstant `x`. -/
theorem finite_of_transcendental (hd : vdim X = 1) (x : funField X) (hx : Transcendental Kb x) :
    FiniteDimensional Kb⟮x⟯ (funField X) := by
  have hind : AlgebraicIndependent Kb ((↑) : ({x} : Set (funField X)) → funField X) :=
    algebraicIndependent_unique_type_iff.mpr hx
  have htr := trdeg_funField_eq X
  rw [hd] at htr
  have hb := hind.isTranscendenceBasis_of_trdeg_le (by rw [htr]; exact Cardinal.one_lt_aleph0)
    (by rw [htr, Cardinal.mk_singleton]; simp)
  have halg := hb.isAlgebraic_field
  rw [Subtype.range_coe] at halg
  have : Algebra.EssFiniteType Kb (funField X) := inferInstance
  have : Algebra.EssFiniteType Kb⟮x⟯ (funField X) := Algebra.EssFiniteType.of_comp Kb _ _
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem finrank_funField_eq_zero (hd : vdim X = 1) : Module.finrank Kb (funField X) = 0 := by
  by_contra h
  have : FiniteDimensional Kb (funField X) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have h1 := trdeg_funField_eq X
  rw [trdeg_eq_zero, hd] at h1
  simp at h1

theorem eq_algebraMap_of_not_transcendental [IsAlgClosed Kb] {x : funField X}
    (hx : ¬ Transcendental Kb x) : ∃ c : Kb, x = algebraMap Kb (funField X) c := by
  have hint : IsIntegral Kb x := (not_not.mp hx).isIntegral
  haveI := IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Kb) (K := Kb⟮x⟯)).2
    (AdjoinSimple.gen Kb x)
  exact ⟨c, by simpa using (congrArg (algebraMap Kb⟮x⟯ (funField X)) hc).symm⟩

theorem genDeg_eq_finrank {ι : Type*} (j0 : ι) (hj : ∀ j, j = j0)
    (F : ι → MvPolynomial (Fin N) Kb) :
    genDeg X F = Module.finrank Kb⟮toFun X (F j0)⟯ (funField X) := by
  unfold genDeg
  rw [dite_eq_left_of_eq_true (eq_true hXp.out)]
  have : Set.range (fun i => toFun X (F i)) = {toFun X (F j0)} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj'⟩ => by rw [← hj', hj j], fun h => ⟨j0, h.symm⟩⟩
  rw [this]

omit hXp in
theorem toFun_add (f g : MvPolynomial (Fin N) Kb) : toFun X (f + g) = toFun X f + toFun X g := by
  unfold toFun
  rw [(Ideal.Quotient.mk _).map_add f g]
  exact (algebraMap _ _).map_add _ _

/-- **Subadditivity of `genDeg` on a curve** (single functions). -/
theorem genDeg_add_le [IsAlgClosed Kb] (hd : vdim X = 1) {ι : Type*} (j0 : ι) (hj : ∀ j, j = j0)
    (f g : ι → MvPolynomial (Fin N) Kb) :
    genDeg X (fun j => f j + g j) ≤ genDeg X f + genDeg X g := by
  rw [genDeg_eq_finrank X j0 hj, genDeg_eq_finrank X j0 hj, genDeg_eq_finrank X j0 hj, toFun_add]
  set x := toFun X (f j0)
  set y := toFun X (g j0)
  by_cases hxy : Transcendental Kb (x + y)
  swap
  · obtain ⟨c, hc⟩ := eq_algebraMap_of_not_transcendental X hxy
    have : Kb⟮x + y⟯ = ⊥ := by rw [hc, adjoin_simple_eq_bot_iff]; exact IntermediateField.algebraMap_mem _ c
    rw [this, finrank_bot', finrank_funField_eq_zero X hd]
    exact Nat.zero_le _
  by_cases hx : Transcendental Kb x
  swap
  · obtain ⟨c, hc⟩ := eq_algebraMap_of_not_transcendental X hx
    have : Kb⟮x + y⟯ = Kb⟮y⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff, hc]
        exact add_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ _)
      · rw [adjoin_simple_le_iff]
        have : y = (x + y) - algebraMap Kb (funField X) c := by rw [hc]; ring
        have hmem : (x + y) - algebraMap Kb (funField X) c ∈ Kb⟮x + y⟯ :=
          sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)
        rwa [← this] at hmem
    rw [this]; exact Nat.le_add_left _ _
  by_cases hy : Transcendental Kb y
  swap
  · obtain ⟨c, hc⟩ := eq_algebraMap_of_not_transcendental X hy
    have : Kb⟮x + y⟯ = Kb⟮x⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff, hc]
        exact add_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)
      · rw [adjoin_simple_le_iff]
        have : x = (x + y) - algebraMap Kb (funField X) c := by rw [hc]; ring
        have hmem : (x + y) - algebraMap Kb (funField X) c ∈ Kb⟮x + y⟯ :=
          sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ c)
        rwa [← this] at hmem
    rw [this]; exact Nat.le_add_right _ _
  haveI := finite_of_transcendental X hd x hx
  haveI := finite_of_transcendental X hd y hy
  exact finrank_adjoin_add_le x y hx hy hxy

/-- On a curve, a function with `genDeg = 0` is constant. -/
theorem const_of_genDeg_eq_zero [IsAlgClosed Kb] (hd : vdim X = 1) {ι : Type*} (j0 : ι)
    (hj : ∀ j, j = j0) (F : ι → MvPolynomial (Fin N) Kb) (h0 : genDeg X F = 0) :
    ∃ c : Kb, ∀ y ∈ X, MvPolynomial.eval y (F j0) = c := by
  rw [genDeg_eq_finrank X j0 hj] at h0
  have hx : ¬ Transcendental Kb (toFun X (F j0)) := by
    intro hx
    haveI := finite_of_transcendental X hd _ hx
    exact (Module.finrank_pos (R := Kb⟮toFun X (F j0)⟯) (M := funField X)).ne' h0
  obtain ⟨c, hc⟩ := eq_algebraMap_of_not_transcendental X hx
  refine ⟨c, fun y hy => ?_⟩
  have h1 : toFun X (F j0 - MvPolynomial.C c) = 0 := by
    have : toFun X (MvPolynomial.C c) = algebraMap Kb (funField X) c := rfl
    rw [sub_eq_add_neg, toFun_add, ← neg_one_mul, show toFun X (-1 * MvPolynomial.C c) =
      -toFun X (MvPolynomial.C c) by simp [toFun], this, hc]
    ring
  have h2 : F j0 - MvPolynomial.C c ∈ MvPolynomial.vanishingIdeal Kb X := by
    unfold toFun at h1
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  have := h2 y hy
  simp only [MvPolynomial.aeval_eq_eval, map_sub, MvPolynomial.eval_C] at this
  exact sub_eq_zero.mp this

end Curve

end

end ZilberPinkLowDim.GenDegSubadd
