module

public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option warningAsError false

set_option autoImplicit false

/-!
# Frobenius elements at valuation rings of algebraic extensions

Bourbaki, *Commutative Algebra* V §2.3 Prop. 6 and VI §8: for an algebraic extension `Ω/K` with
`Ω` algebraically closed and a valuation ring `O` of `Ω` whose restriction to `K` has a finite
residue field of `N` elements, there is `σ ∈ Aut(Ω/K)` with `σ(O) ⊆ O` and `σ y ≡ y^N` modulo
the maximal ideal of `O` (`exists_frob_algClosed`).

Proof: for the separable closure `S` of `K` in `Ω` (a Galois extension with profinite Galois
group), the integral closure `B` of `A = O ∩ K` in `S` carries the continuous Galois action with
invariants `A`, and Mathlib's `Ideal.Quotient.stabilizerHom_surjective_of_profinite` lifts the
`N`-power Frobenius of `B/Q` (`Q = 𝔪_O ∩ B`) to `g ∈ Gal(S/K)` (`exists_frob_galois`). Every
`y ∈ O ∩ S` is `b/s` with `b, s ∈ B`, `s ∉ Q` (`exists_integral_mul`, via the integrality of the
tails `f /ₘ X^k` of a normalized equation `f(y) = 0`, `isIntegral_tail`), so `g(O ∩ S) ⊆ O` and
`g y ≡ y^N`. Finally `g` extends to `Ω`, and `Ω/S` is purely inseparable.

Author: `opus-zpl-f9e` (2026-12-26).
-/

namespace ZilberPinkLowDim.FrobValuation

open Polynomial

/-! ## 1. Tails of a polynomial equation are integral -/

section Tail

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]

theorem aeval_mem_span_of_natDegree_lt (y : F) (d : ℕ) (p : R[X]) (hp : p.natDegree < d) :
    aeval y p ∈ Submodule.span R (Set.range fun j : Fin d => y ^ (j : ℕ)) := by
  rw [aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simp only [Finset.mem_range] at hi
  omega

/-- If `f(y) = 0` and `0 < deg f`, then `y^m (f /ₘ X^k)(y)` is integral over `R` for `m ≤ 1`,
`m ≤ k` (the module spanned by `1, y, …, y^{deg f - 1}` is stable under it). -/
theorem isIntegral_tail (y : F) (f : R[X]) (hf : aeval y f = 0) (hd : 0 < f.natDegree)
    (k m : ℕ) (hm : m ≤ 1) (hmk : m ≤ k) :
    IsIntegral R (y ^ m * aeval y (f /ₘ (X ^ k))) := by
  classical
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    simp [Subsingleton.elim f 0] at hd
  set d := f.natDegree with hd_def
  have hX : (X ^ k : R[X]).Monic := monic_X_pow k
  set g := f /ₘ X ^ k with hg_def
  set h := f %ₘ X ^ k with hh_def
  have hfgh : h + X ^ k * g = f := modByMonic_add_div f (X ^ k)
  by_cases hkd : k ≤ d
  swap
  · have : g = 0 := by
      rw [hg_def, divByMonic_eq_zero_iff hX, degree_X_pow]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast (not_le.1 hkd))
    rw [this, map_zero, mul_zero]
    exact isIntegral_zero
  have hgdeg : g.natDegree = d - k := by
    rw [hg_def, natDegree_divByMonic f hX, natDegree_X_pow]
  have hh : h = 0 ∨ h.natDegree < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; simp [hh_def]
    · right
      have := natDegree_modByMonic_lt f hX (by
        intro h1; have := congrArg natDegree h1; simp at this; omega)
      simpa using this
  set N := Submodule.span R (Set.range fun j : Fin d => y ^ (j : ℕ)) with hN
  set x := y ^ m * aeval y g with hx
  have hyk : y ^ k * aeval y g = - aeval y h := by
    have := congrArg (aeval y) hfgh
    rw [map_add, map_mul, map_pow, aeval_X, hf] at this
    linear_combination this
  have hgen : ∀ j : Fin d, x * y ^ (j : ℕ) ∈ N := by
    intro j
    have hj := j.2
    by_cases hjk : m + (j : ℕ) < k
    · have : x * y ^ (j : ℕ) = aeval y (X ^ (m + j) * g) := by
        rw [map_mul, map_pow, aeval_X, hx]; ring
      rw [this]
      refine aeval_mem_span_of_natDegree_lt y d _ ?_
      refine (natDegree_mul_le).trans_lt ?_
      rw [natDegree_X_pow, hgdeg]
      omega
    · have e : m + (j : ℕ) = (m + j - k) + k := by omega
      have : x * y ^ (j : ℕ) = - aeval y (X ^ (m + j - k) * h) := by
        have h2 : x * y ^ (j : ℕ) = y ^ (m + j - k) * (y ^ k * aeval y g) := by
          rw [hx, ← mul_assoc, ← pow_add, ← e]; ring
        rw [h2, hyk, map_mul, map_pow, aeval_X, mul_neg]
      rw [this]
      refine Submodule.neg_mem _ (aeval_mem_span_of_natDegree_lt y d _ ?_)
      rcases hh with h0 | hlt
      · rw [h0, mul_zero, natDegree_zero]; omega
      · refine (natDegree_mul_le).trans_lt ?_
        rw [natDegree_X_pow]
        omega
  have hle : N ≤ N.comap (LinearMap.mulLeft R x) := by
    rw [hN, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hgen j
  have hne : N ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨1, Submodule.subset_span ⟨⟨0, hd⟩, by simp⟩, one_ne_zero⟩
  exact isIntegral_of_smul_mem_submodule N hne (Submodule.fg_span (Set.finite_range _)) x
    (fun n hn => hle hn)

end Tail

/-! ## 2. Valuation lemmas -/

section Val

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

omit [Algebra K L] in
theorem mem_nonunits_iff' (V : ValuationSubring L) (x : L) :
    x ∈ V.nonunits ↔ x ∈ V ∧ (x ≠ 0 → x⁻¹ ∉ V) := by
  rw [ValuationSubring.mem_nonunits_iff, ← V.valuation_le_one_iff, ← V.valuation_le_one_iff]
  constructor
  · intro h
    refine ⟨h.le, fun hx hinv => ?_⟩
    rw [map_inv₀] at hinv
    have h0 : 0 < V.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    rw [inv_le_one₀ h0] at hinv
    exact absurd h (not_lt.2 hinv)
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · simp [hx]
    · refine lt_of_le_of_ne h1 fun he => h2 hx ?_
      rw [map_inv₀, he, inv_one]

omit [Algebra K L] in
theorem mem_comap_nonunits_iff (O : ValuationSubring L) (f : K →+* L) (x : K) :
    x ∈ (O.comap f).nonunits ↔ f x ∈ O.nonunits := by
  rw [mem_nonunits_iff', mem_nonunits_iff', ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, (map_ne_zero f)]

/-- Integral elements over `V ∩ K` lie in `V`. -/
theorem valuation_le_one_of_isIntegral (V : ValuationSubring L) {x : L}
    (hx : IsIntegral (V.comap (algebraMap K L)) x) : V.valuation x ≤ 1 := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  by_contra hlt
  rw [not_le] at hlt
  have hpx' : aeval x p = 0 := hpx
  rw [hp.as_sum, map_add, map_pow, aeval_X, map_sum] at hpx'
  have hsum : V.valuation (∑ i ∈ Finset.range p.natDegree, aeval x (C (p.coeff i) * X ^ i)) <
      V.valuation x ^ p.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, aeval_X, aeval_C, map_mul, map_pow]
    have hc : V.valuation (algebraMap (V.comap (algebraMap K L)) L (p.coeff i)) ≤ 1 := by
      rw [V.valuation_le_one_iff]
      exact (p.coeff i).2
    calc V.valuation (algebraMap _ L (p.coeff i)) * V.valuation x ^ i
        ≤ 1 * V.valuation x ^ i := mul_le_mul_of_nonneg_right hc zero_le
      _ = V.valuation x ^ i := one_mul _
      _ < V.valuation x ^ p.natDegree := pow_lt_pow_right₀ hlt hi
  have : V.valuation (x ^ p.natDegree) =
      V.valuation (∑ i ∈ Finset.range p.natDegree, aeval x (C (p.coeff i) * X ^ i)) := by
    rw [eq_neg_of_add_eq_zero_left hpx', Valuation.map_neg]
  rw [map_pow] at this
  exact absurd this (ne_of_gt hsum)

/-- If the constant coefficient has valuation `1`, the others valuation `< 1`, and `v y ≤ 1`,
then `v(p(y)) = 1`. -/
theorem valuation_aeval_eq_one (V : ValuationSubring L) (p : (V.comap (algebraMap K L))[X]) {y : L}
    (hy : V.valuation y ≤ 1)
    (h0 : V.valuation (algebraMap (V.comap (algebraMap K L)) L (p.coeff 0)) = 1)
    (h1 : ∀ i, 1 ≤ i → V.valuation (algebraMap (V.comap (algebraMap K L)) L (p.coeff i)) < 1) :
    V.valuation (aeval y p) = 1 := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ']
  have hrest : V.valuation (∑ i ∈ Finset.range p.natDegree, p.coeff (i + 1) • y ^ (i + 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    calc V.valuation (algebraMap _ L (p.coeff (i + 1))) * V.valuation y ^ (i + 1)
        ≤ V.valuation (algebraMap _ L (p.coeff (i + 1))) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le hy) zero_le
      _ < 1 := by rw [mul_one]; exact h1 (i + 1) (by omega)
  rw [pow_zero, Algebra.smul_def, mul_one, add_comm, Valuation.map_add_eq_of_lt_left _ (h0 ▸ hrest),
    h0]

end Val

/-! ## 3. Every element of `V` is a quotient `b / s` of integral elements, `s` a unit of `V` -/

section Loc

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An algebraic element satisfies an equation over a valuation ring with a coefficient `1`. -/
theorem exists_normalized (A : ValuationSubring K) (y : L) (hy : IsAlgebraic K y) :
    ∃ f : A[X], aeval y f = 0 ∧ ∃ i, f.coeff i = 1 := by
  classical
  obtain ⟨p, hp0, hpy⟩ := hy
  obtain ⟨i0, hi0, hmax⟩ := p.support.exists_max_image (fun i => A.valuation (p.coeff i))
    (Polynomial.support_nonempty.2 hp0)
  have hc : p.coeff i0 ≠ 0 := mem_support_iff.1 hi0
  set q := C (p.coeff i0)⁻¹ * p with hq
  have hqA : ∀ n, q.coeff n ∈ A := by
    intro n
    rw [hq, coeff_C_mul, ← A.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hn : n ∈ p.support
    · have h0 : A.valuation (p.coeff i0) ≠ 0 := (Valuation.ne_zero_iff _).2 hc
      rw [inv_mul_le_one₀ (zero_lt_iff.2 h0)]
      exact hmax n hn
    · rw [notMem_support_iff.1 hn, map_zero, mul_zero]; exact zero_le
  have hlift : q ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨q.coeff n, hqA n⟩, rfl⟩
  obtain ⟨f, hf⟩ := mem_lifts _ |>.1 hlift
  refine ⟨f, ?_, i0, ?_⟩
  · rw [← aeval_map_algebraMap K, hf, hq, map_mul, aeval_C, hpy, mul_zero]
  · apply Subtype.ext
    have := congrArg (fun r => r.coeff i0) hf
    simp only [coeff_map] at this
    change algebraMap A K (f.coeff i0) = 1
    rw [this, hq, coeff_C_mul, inv_mul_cancel₀ hc]

/-- Every `y ∈ V` (with `L/K` algebraic) is `b / s`, `b, s` integral over `V ∩ K`, `v(s) = 1`. -/
theorem exists_integral_mul [Algebra.IsAlgebraic K L] (V : ValuationSubring L) {y : L}
    (hy : V.valuation y ≤ 1) :
    ∃ s b : L, IsIntegral (V.comap (algebraMap K L)) s ∧ IsIntegral (V.comap (algebraMap K L)) b ∧
      b = y * s ∧ V.valuation s = 1 := by
  classical
  set A := V.comap (algebraMap K L) with hA
  obtain ⟨f, hf, i0, hi0⟩ := exists_normalized A y (Algebra.IsAlgebraic.isAlgebraic y)
  set w : ℕ → _ := fun i => V.valuation (algebraMap A L (f.coeff i)) with hw
  have hw1 : ∀ i, w i ≤ 1 := fun i => (V.valuation_le_one_iff _).2 (f.coeff i).2
  set U := (Finset.range (f.natDegree + 1)).filter (fun i => w i = 1) with hU
  have hi0U : i0 ∈ U := by
    rw [hU, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : f.coeff i0 ≠ 0 := by rw [hi0]; exact one_ne_zero
      exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero this)
    · simp [hw, hi0]
  set r := U.max' ⟨i0, hi0U⟩ with hr
  have hrU : r ∈ U := U.max'_mem _
  have hr1 : w r = 1 := (Finset.mem_filter.1 hrU).2
  have hgt : ∀ i, r < i → w i < 1 := by
    intro i hi
    refine lt_of_le_of_ne (hw1 i) fun he => ?_
    by_cases hid : i ≤ f.natDegree
    · have : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), he⟩
      exact absurd (U.le_max' i this) (not_le.2 hi)
    · simp only [hw, coeff_eq_zero_of_natDegree_lt (not_le.1 hid), map_zero] at he
      exact zero_ne_one he
  have hrd : r ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hrU).1)
  have hr0 : 1 ≤ r := by
    by_contra h0
    have hr' : r = 0 := by omega
    have := valuation_aeval_eq_one V f hy (by rw [← hr']; exact hr1)
      (fun i hi => hgt i (by omega))
    rw [hf, map_zero] at this
    exact zero_ne_one this
  have hd : 0 < f.natDegree := by omega
  set g := f /ₘ X ^ r with hg
  have hgc : ∀ i, g.coeff i = f.coeff (i + r) := by
    intro i
    have hfgh := modByMonic_add_div f (X ^ r)
    have hh : (f %ₘ X ^ r).coeff (i + r) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have := natDegree_modByMonic_lt f (monic_X_pow r) (fun h1 => by
        have := congrArg natDegree h1; simp at this; omega)
      rw [natDegree_X_pow] at this
      omega
    conv_rhs => rw [← hfgh]
    rw [coeff_add, hh, zero_add, coeff_X_pow_mul]
  refine ⟨aeval y g, y * aeval y g, ?_, ?_, rfl, ?_⟩
  · simpa using isIntegral_tail y f hf hd r 0 (by omega) (by omega)
  · simpa using isIntegral_tail y f hf hd r 1 le_rfl hr0
  · refine valuation_aeval_eq_one V g hy ?_ ?_
    · rw [hgc, zero_add]; exact hr1
    · intro i hi; rw [hgc]; exact hgt _ (by omega)

end Loc

/-! ## 4. Frobenius elements in Galois extensions (profinite decomposition groups) -/

section Galois

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

attribute [local instance] Ideal.Quotient.field in
/-- **Frobenius in a (possibly infinite) Galois extension**: for a valuation ring `V` of `L` whose
restriction to `K` has `N` residue elements, some `g ∈ Gal(L/K)` maps `V` into `V` and satisfies
`g y ≡ y^N` modulo `𝔪_V`. -/
theorem exists_frob_galois [IsGalois K L] (V : ValuationSubring L) (N : ℕ)
    (hN : Nat.card (IsLocalRing.ResidueField (V.comap (algebraMap K L))) = N) (hN0 : N ≠ 0) :
    ∃ g : Gal(L/K), ∀ y : L, V.valuation y ≤ 1 →
      V.valuation (g y) ≤ 1 ∧ V.valuation (g y - y ^ N) < 1 := by
  classical
  set A := V.comap (algebraMap K L) with hA
  let B := integralClosure A L
  have hAL : Algebra.IsAlgebraic A L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := K)).2 inferInstance
  have : IsFractionRing B L := integralClosure.isFractionRing_of_algebraic (fun x hx => by
    rw [IsScalarTower.algebraMap_apply A K L, map_eq_zero_iff _ (algebraMap K L).injective] at hx
    exact Subtype.ext hx)
  let : MulSemiringAction Gal(L/K) B := IsIntegralClosure.MulSemiringAction A K L B
  have hsmul : ∀ (g : Gal(L/K)) (b : B), ((g • b : B) : L) = g (b : L) := fun g b =>
    algebraMap_galRestrict_apply A g b
  have : SMulCommClass Gal(L/K) A B := ⟨fun g a b => map_smul (galRestrict A K L B g) a b⟩
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(L/K) B := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    convert stabilizer_isOpen_of_isIntegral (K := K) (b : L) using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def, ← hsmul]
    exact Subtype.ext_iff
  have : Algebra.IsInvariant A B Gal(L/K) := ⟨fun b hb => by
    have hfix : ∀ g : Gal(L/K), g (b : L) = b := fun g => by rw [← hsmul, hb g]
    obtain ⟨k, hk⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (b : L)).2 hfix
    have hbi : IsIntegral A (b : L) := b.2
    rw [← hk, isIntegral_algebraMap_iff] at hbi
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hbi
    refine ⟨a, Subtype.ext ?_⟩
    change algebraMap A L a = _
    rw [IsScalarTower.algebraMap_apply A K L, ha, hk]⟩
  have BV : ∀ b : B, V.valuation (b : L) ≤ 1 := fun b => valuation_le_one_of_isIntegral V b.2
  let φ : B →+* V := (algebraMap B L).codRestrict V (fun b => (V.valuation_le_one_iff _).1 (BV b))
  set Q : Ideal B := (IsLocalRing.maximalIdeal V).comap φ with hQdef
  have hQ : ∀ b : B, b ∈ Q ↔ V.valuation (b : L) < 1 := fun b => by
    rw [hQdef, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff]; rfl
  set P := Q.under A with hPdef
  have hP : P = IsLocalRing.maximalIdeal A := by
    ext a
    rw [hPdef, Ideal.under_def, Ideal.mem_comap, hQ, ValuationSubring.valuation_lt_one_iff,
      ← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff]
    change algebraMap K L a ∈ V.nonunits ↔ _
    rw [← mem_comap_nonunits_iff]
  have hcard : Nat.card (A ⧸ P) = N := by rw [hP]; exact hN
  have : Finite (A ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hN0)
  have : P.IsMaximal := by rw [hP]; infer_instance
  have : Q.LiesOver P := Ideal.over_under Q
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap A B)
    (fun x => Algebra.IsIntegral.isIntegral x) Q (by change P.IsMaximal; infer_instance)
  obtain ⟨p, hc⟩ := CharP.exists (A ⧸ P)
  cases nonempty_fintype (A ⧸ P)
  obtain ⟨k, hp, hk⟩ := FiniteField.card (A ⧸ P) p
  have := CharP.of_ringHom_of_ne_zero (algebraMap (A ⧸ P) (B ⧸ Q)) p hp.ne_zero
  have : ExpChar (B ⧸ Q) p := .prime hp
  have : Algebra.IsIntegral (A ⧸ P) (B ⧸ Q) := Ideal.Quotient.algebra_isIntegral_of_liesOver Q P
  have : Algebra.IsAlgebraic (A ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : PerfectField (A ⧸ P) := inferInstance
  have : PerfectField (B ⧸ Q) := Algebra.IsAlgebraic.perfectField (A ⧸ P)
  have : PerfectRing (B ⧸ Q) p := ⟨(PerfectField.toPerfectRing (K := B ⧸ Q) p).bijective_frobenius⟩
  let l : (B ⧸ Q) ≃ₐ[A ⧸ P] B ⧸ Q :=
    { __ := iterateFrobeniusEquiv (B ⧸ Q) p k,
      commutes' r := by
        dsimp [iterateFrobenius_def]
        rw [← map_pow, ← hk, FiniteField.pow_card] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(L/K)) P Q l
  have hfrob : ∀ b : B, (σ : Gal(L/K)) • b - b ^ N ∈ Q := by
    intro b
    rw [← Ideal.Quotient.eq, ← hcard, Nat.card_eq_fintype_card, hk]
    exact DFunLike.congr_fun hσ (Ideal.Quotient.mk Q b)
  have hstab' : ∀ g0 : Gal(L/K), g0 • Q = Q → ∀ b : B, g0 • b ∈ Q ↔ b ∈ Q := by
    intro g0 h b
    conv_lhs => rw [← h]
    exact Ideal.smul_mem_pointwise_smul_iff
  have hstab := hstab' (σ : Gal(L/K)) (MulAction.mem_stabilizer_iff.1 σ.2)
  refine ⟨σ, fun y hy => ?_⟩
  obtain ⟨s, b, hs, hb, hbys, hs1⟩ := exists_integral_mul (K := K) V hy
  set s' : B := ⟨s, hs⟩
  set b' : B := ⟨b, hb⟩
  set g : Gal(L/K) := (σ : Gal(L/K)) with hg
  have hgs : g s = ((g • s' : B) : L) := (hsmul g s').symm
  have hgb : g b = ((g • b' : B) : L) := (hsmul g b').symm
  have hgs1 : V.valuation (g s) = 1 := by
    refine le_antisymm (hgs ▸ BV _) (not_lt.1 fun hlt => ?_)
    have : g • s' ∈ Q := (hQ _).2 (hgs ▸ hlt)
    rw [hstab, hQ] at this
    exact absurd hs1 (ne_of_lt this)
  have hgy : g y * g s = g b := by rw [hbys, map_mul]
  have hval : ∀ c : B, V.valuation (g (c : L) - (c : L) ^ N) < 1 := fun c => by
    have := (hQ _).1 (hfrob c)
    push_cast [hsmul] at this
    exact this
  constructor
  · have : V.valuation (g y) * V.valuation (g s) = V.valuation (g b) := by rw [← map_mul, hgy]
    rw [hgs1, mul_one] at this
    rw [this, hgb]
    exact BV _
  · have key : (g y - y ^ N) * (g s * s ^ N) =
        (g b - b ^ N) * s ^ N - b ^ N * (g s - s ^ N) := by
      rw [← hgy, hbys]; ring
    have h1 : V.valuation (g b - b ^ N) < 1 := hval b'
    have h2 : V.valuation (g s - s ^ N) < 1 := hval s'
    have hsN : V.valuation (s ^ N) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le (BV s')
    have hbN : V.valuation (b ^ N) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le (BV b')
    have hrhs : V.valuation ((g b - b ^ N) * s ^ N - b ^ N * (g s - s ^ N)) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ V.valuation (g b - b ^ N) * 1 := mul_le_mul_of_nonneg_left hsN zero_le
          _ < 1 := by rw [mul_one]; exact h1
      · rw [map_mul]
        calc _ ≤ 1 * V.valuation (g s - s ^ N) := mul_le_mul_of_nonneg_right hbN zero_le
          _ < 1 := by rw [one_mul]; exact h2
    have hden : V.valuation (g s * s ^ N) = 1 := by
      rw [map_mul, map_pow, hgs1, hs1, one_pow, one_mul]
    rw [← key, map_mul, hden, mul_one] at hrhs
    exact hrhs

end Galois

/-! ## 5. Frobenius elements over an algebraically closed algebraic extension -/

/-- **Existence of Frobenius elements** (Bourbaki, *Commutative Algebra* V §2.3 Prop. 6): for an
algebraic extension `Ω/K` with `Ω` algebraically closed and a valuation ring `O` of `Ω` whose
restriction to `K` has `N ≠ 0` residue elements, some `σ ∈ Aut(Ω/K)` maps `O` into `O` and
satisfies `σ y ≡ y^N` modulo `𝔪_O`. -/
theorem exists_frob_algClosed {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (O : ValuationSubring Ω) (N : ℕ)
    (hN : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K Ω))) = N) (hN0 : N ≠ 0) :
    ∃ σ : Ω ≃ₐ[K] Ω, ∀ y ∈ O, σ y ∈ O ∧ σ y - y ^ N ∈ O.nonunits := by
  classical
  have : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  have : Normal K Ω := IsAlgClosure.normal K Ω
  set S := separableClosure K Ω
  have : IsGalois K S := separableClosure.isGalois K Ω
  set V := O.comap (algebraMap S Ω) with hV
  have hVc : V.comap (algebraMap K S) = O.comap (algebraMap K Ω) := by
    rw [hV, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  obtain ⟨g, hg⟩ := exists_frob_galois V N (by rw [hVc]; exact hN) hN0
  refine ⟨g.liftNormal Ω, fun y hy => ?_⟩
  set e := ringExpChar K
  have : ExpChar K e := ringExpChar.expChar K
  have : ExpChar S e := expChar_of_injective_algebraMap (algebraMap K S).injective e
  have : ExpChar Ω e := expChar_of_injective_algebraMap (algebraMap K Ω).injective e
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem S e y
  have he : e ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero K e)
  have hzV : V.valuation z ≤ 1 := by
    rw [V.valuation_le_one_iff, hV, ValuationSubring.mem_comap, hz]
    exact pow_mem hy _
  obtain ⟨hgz1, hgz2⟩ := hg z hzV
  have hσpow : (g.liftNormal Ω y) ^ (e ^ n) = algebraMap S Ω (g z) := by
    rw [← map_pow, ← hz, AlgEquiv.liftNormal_commutes]
  constructor
  · have : (g.liftNormal Ω y) ^ (e ^ n) ∈ O := by
      rw [hσpow]
      have := (V.valuation_le_one_iff _).1 hgz1
      rwa [hV, ValuationSubring.mem_comap] at this
    rw [← O.valuation_le_one_iff] at this ⊢
    rwa [map_pow, pow_le_one_iff he] at this
  · have hmem : ((g.liftNormal Ω y) - y ^ N) ^ (e ^ n) ∈ O.nonunits := by
      rw [sub_pow_expChar_pow, hσpow, ← pow_mul, mul_comm, pow_mul, ← hz, ← map_pow, ← map_sub,
        ← mem_comap_nonunits_iff, ← hV, ValuationSubring.mem_nonunits_iff]
      exact hgz2
    rw [ValuationSubring.mem_nonunits_iff] at hmem ⊢
    rwa [map_pow, pow_lt_one_iff he] at hmem

end ZilberPinkLowDim.FrobValuation
