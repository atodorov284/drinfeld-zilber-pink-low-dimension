module

public import TauCeti.FieldTheory.FunctionField.AffineModel.Place
public import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Zeros
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
public import TauCeti.Algebra.Module.LocalizedModule.Lift
public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Polynomial.CommonXPower
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Degree.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
public import TauCeti.AlgebraicGeometry.WeilDivisor.FixedDegree.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.Data.Finsupp.DivMod
public import TauCeti.Data.Nat.MulSucc
public import TauCeti.FieldTheory.AlgebraicClosure
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.Adic
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Roots
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.IntermediateField.FieldRange
public import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
public import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
public import TauCeti.FieldTheory.Normal.FixedField
public import TauCeti.FieldTheory.PurelyInseparable.Embedding
public import TauCeti.FieldTheory.PurelyInseparable.Exponent
public import TauCeti.FieldTheory.RatFunc.Automorphism
public import TauCeti.FieldTheory.RatFunc.Transcendental
public import TauCeti.FieldTheory.Separable.SimpleRoot
public import TauCeti.FieldTheory.SeparableDegree
public import TauCeti.LinearAlgebra.Dimension.BaseChange
public import TauCeti.LinearAlgebra.Dimension.Localization
public import TauCeti.LinearAlgebra.Dimension.Tower
public import TauCeti.LinearAlgebra.Dual.Lemmas
public import TauCeti.LinearAlgebra.LinearIndependent.Algebra
public import TauCeti.LinearAlgebra.Matrix.Diagonal.Length
public import TauCeti.RingTheory.AlgebraTower
public import TauCeti.RingTheory.Algebraic.Basic
public import TauCeti.RingTheory.Algebraic.LinearIndependent
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.RingTheory.DedekindDomain.IntegralClosure
public import TauCeti.RingTheory.Ideal.GoingUp
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.IntegralClosure.Map
public import TauCeti.RingTheory.IntegralClosure.MvPolynomial
public import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
public import TauCeti.RingTheory.IntegralClosure.PurelyInseparable
public import TauCeti.RingTheory.IntegralClosure.Transfer
public import TauCeti.RingTheory.Japanese
public import TauCeti.RingTheory.Length
public import TauCeti.RingTheory.Length.Endomorphism
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Localization.Away.FractionRing
public import TauCeti.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.Localization.Integral
public import TauCeti.RingTheory.MvPolynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.Expand
public import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
public import TauCeti.RingTheory.RingHom.Basis
public import TauCeti.RingTheory.Valuation.AbsoluteValue
public import TauCeti.RingTheory.Valuation.Approximation
public import TauCeti.RingTheory.Valuation.Center
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
public import TauCeti.RingTheory.Valuation.Discrete.Order
public import TauCeti.RingTheory.Valuation.IsTrivialOn
public import TauCeti.RingTheory.Valuation.LinearIndependent
public import TauCeti.RingTheory.Valuation.Polynomial
public import TauCeti.RingTheory.Valuation.Sum
public import TauCeti.RingTheory.Valuation.ValuationSubring

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Local pole bounds for Hasse derivatives on a function field

Infrastructure for `lem:hasseheight` of *The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension* (task ZL-21). A *Hasse family* on a function field `F / k` is a sequence of additive
maps `d_i : F → F` with `d_0 = id`, the Leibniz rule `d_i(xy) = ∑_{a+b=i} d_a(x) d_b(y)` and
`d_i(k) = 0` for `i > 0` (for instance the Hasse derivatives with respect to a separating
element). For a place `P` with valuation `v` and a fixed `ν` we prove:

* `IsHasseFam.local_bound`: if a Dedekind model `R ⊆ 𝒪_P` with fraction field `F` is generated by
  finitely many elements `g` with `v(d_i g) ≤ exp(c)` (`1 ≤ i ≤ ν`), then
  `v(d_i u) ≤ exp(c i)` for all `u ∈ 𝒪_P`, and `v(d_i x) ≤ v(x) exp((c+1) i)` for all `x ≠ 0`
  (write `x = u π^n` with a prime element `π`).
* `IsHasseFam.exists_good`: there is a finite set `T` of places such that outside `T` the `d_i`,
  `i ≤ ν`, preserve `𝒪_P` and raise pole orders by at most `i`; at every place they raise orders by
  at most a constant times `i`. The models are the holomorphy rings `𝒪_{{Q}ᶜ}` (Tau Ceti).

Author: `opus-zpl-s9i` (2026-12-26).
-/

namespace ZilberPinkLowDim.HasseLocal

open TauCeti WithZero

/-- A Hasse family on `F / k`. -/
structure IsHasseFam (k : Type*) {F : Type*} [Field k] [Field F] [Algebra k F]
    (d : ℕ → F → F) : Prop where
  map_add : ∀ i x y, d i (x + y) = d i x + d i y
  map_mul : ∀ i x y, d i (x * y) = ∑ ij ∈ Finset.antidiagonal i, d ij.1 x * d ij.2 y
  map_zero_idx : ∀ x, d 0 x = x
  map_const : ∀ i, 0 < i → ∀ c : k, d i (algebraMap k F c) = 0

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Absolute bound `v(d_i x) ≤ exp(c i)` for `i ≤ ν`. -/
def Ebd (d : ℕ → F → F) (P : Place k F) (ν : ℕ) (c : ℤ) (x : F) : Prop :=
  ∀ i ≤ ν, P.valuation (d i x) ≤ exp (c * i)

/-- Relative bound `v(d_i x) ≤ v(x) exp(c i)` for `i ≤ ν`. -/
def Gbd (d : ℕ → F → F) (P : Place k F) (ν : ℕ) (c : ℤ) (x : F) : Prop :=
  ∀ i ≤ ν, P.valuation (d i x) ≤ P.valuation x * exp (c * i)

namespace IsHasseFam

variable {d : ℕ → F → F} (hd : IsHasseFam k d) (P : Place k F) (ν : ℕ)
include hd

theorem map_zero (i : ℕ) : d i 0 = 0 := by
  have h := hd.map_add i 0 0
  rw [add_zero] at h
  linear_combination -h

theorem map_one {i : ℕ} (hi : 0 < i) : d i 1 = 0 := by
  have := hd.map_const i hi 1
  rwa [_root_.map_one] at this

theorem map_sub (i : ℕ) (x y : F) : d i (x - y) = d i x - d i y := by
  have h := hd.map_add i (x - y) y
  rw [sub_add_cancel] at h
  linear_combination -h

theorem ebd_add {c : ℤ} {x y : F} (hx : Ebd d P ν c x) (hy : Ebd d P ν c y) :
    Ebd d P ν c (x + y) := fun i hi => by
  rw [hd.map_add]
  exact Valuation.map_add_le _ (hx i hi) (hy i hi)

theorem ebd_mul {c : ℤ} {x y : F} (hx : Ebd d P ν c x) (hy : Ebd d P ν c y) :
    Ebd d P ν c (x * y) := fun i hi => by
  rw [hd.map_mul]
  refine Valuation.map_sum_le _ fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [Valuation.map_mul]
  calc P.valuation (d ij.1 x) * P.valuation (d ij.2 y) ≤ exp (c * ij.1) * exp (c * ij.2) :=
        mul_le_mul' (hx _ (by omega)) (hy _ (by omega))
    _ = exp (c * i) := by
        rw [← exp_add, ← hij]; push_cast; ring_nf

theorem ebd_const (c : ℤ) (a : k) : Ebd d P ν c (algebraMap k F a) := fun i _ => by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hd.map_zero_idx]
    simpa using (P.mem_integers_iff.mp (P.algebraMap_mem_integers a))
  · rw [hd.map_const i hi, Valuation.map_zero]
    exact zero_le

theorem ebd_mono {c c' : ℤ} (hcc : c ≤ c') {x : F} (hx : Ebd d P ν c x) : Ebd d P ν c' x :=
  fun i hi => (hx i hi).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hcc (Int.natCast_nonneg i)))

theorem ebd_adjoin {c : ℤ} (G : Set F) (hG : ∀ g ∈ G, Ebd d P ν c g) :
    ∀ x ∈ Algebra.adjoin k G, Ebd d P ν c x := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hG x h
  | algebraMap r => exact hd.ebd_const P ν c r
  | add x y _ _ hx hy => exact hd.ebd_add P ν hx hy
  | mul x y _ _ hx hy => exact hd.ebd_mul P ν hx hy

theorem gbd_mul {c : ℤ} {x y : F} (hx : Gbd d P ν c x) (hy : Gbd d P ν c y) :
    Gbd d P ν c (x * y) := fun i hi => by
  rw [hd.map_mul]
  refine Valuation.map_sum_le _ fun ij hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [Valuation.map_mul, Valuation.map_mul]
  calc P.valuation (d ij.1 x) * P.valuation (d ij.2 y)
      ≤ (P.valuation x * exp (c * ij.1)) * (P.valuation y * exp (c * ij.2)) :=
        mul_le_mul' (hx _ (by omega)) (hy _ (by omega))
    _ = P.valuation x * P.valuation y * (exp (c * ij.1) * exp (c * ij.2)) := by
        rw [mul_mul_mul_comm]
    _ = P.valuation x * P.valuation y * exp (c * i) := by
        rw [← exp_add, ← hij]; push_cast; ring_nf

theorem gbd_one (c : ℤ) : Gbd d P ν c (1 : F) := fun i _ => by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hd.map_zero_idx]
  · rw [hd.map_one hi, Valuation.map_zero]
    exact zero_le

/-- Cancellation: `G(a)`, `G(ab)`, `a ≠ 0` imply `G(b)`. -/
theorem gbd_cancel {c : ℤ} {a b : F} (ha0 : a ≠ 0) (ha : Gbd d P ν c a)
    (hab : Gbd d P ν c (a * b)) : Gbd d P ν c b := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hmem : ((0 : ℕ), i) ∈ Finset.antidiagonal i := by simp
    have hsplit := hd.map_mul i a b
    rw [← Finset.add_sum_erase _ _ hmem, hd.map_zero_idx] at hsplit
    have key : a * d i b = d i (a * b) -
        ∑ ij ∈ (Finset.antidiagonal i).erase ((0 : ℕ), i), d ij.1 a * d ij.2 b := by
      rw [hsplit]; ring
    have hva : P.valuation a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
    have hbound : P.valuation a * P.valuation (d i b) ≤
        P.valuation a * (P.valuation b * exp (c * i)) := by
      rw [← Valuation.map_mul, key]
      refine Valuation.map_sub_le _ ?_ ?_
      · refine (hab i hi).trans (le_of_eq ?_)
        rw [Valuation.map_mul, mul_assoc]
      · refine Valuation.map_sum_le _ fun ij hij => ?_
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hij
        obtain ⟨hne, hij⟩ := hij
        have hlt : ij.2 < i := by
          rcases ij with ⟨j, l⟩
          simp only at hij ⊢
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact absurd (by rw [show l = i by omega]) hne
          · omega
        rw [Valuation.map_mul]
        calc P.valuation (d ij.1 a) * P.valuation (d ij.2 b)
            ≤ (P.valuation a * exp (c * ij.1)) * (P.valuation b * exp (c * ij.2)) :=
              mul_le_mul' (ha _ (by omega)) (ih _ hlt (by omega))
          _ = P.valuation a * (P.valuation b * (exp (c * ij.1) * exp (c * ij.2))) := by
              rw [mul_mul_mul_comm, mul_assoc]
          _ = P.valuation a * (P.valuation b * exp (c * i)) := by
              rw [← exp_add, ← hij]; push_cast; ring_nf
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hva)).mp hbound

theorem gbd_of_ebd {c : ℤ} {x : F} (hv : P.valuation x = 1) (hx : Ebd d P ν c x) :
    Gbd d P ν c x := fun i hi => by rw [hv, one_mul]; exact hx i hi

theorem ebd_of_gbd {c : ℤ} {x : F} (hv : P.valuation x ≤ 1) (hx : Gbd d P ν c x) :
    Ebd d P ν c x := fun i hi =>
  (hx i hi).trans (by simpa using mul_le_mul' hv (le_refl (exp (c * i))))

theorem gbd_pow {c : ℤ} {x : F} (hx : Gbd d P ν c x) (n : ℕ) : Gbd d P ν c (x ^ n) := by
  induction n with
  | zero => simpa using hd.gbd_one P ν c
  | succ n ih => rw [pow_succ]; exact hd.gbd_mul P ν ih hx

theorem gbd_inv {c : ℤ} {x : F} (hx0 : x ≠ 0) (hx : Gbd d P ν c x) : Gbd d P ν c x⁻¹ :=
  hd.gbd_cancel P ν hx0 hx (by rw [mul_inv_cancel₀ hx0]; exact hd.gbd_one P ν c)

theorem gbd_zpow {c : ℤ} {x : F} (hx0 : x ≠ 0) (hx : Gbd d P ν c x) (n : ℤ) :
    Gbd d P ν c (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hd.gbd_pow P ν hx n
  | negSucc n =>
    rw [zpow_negSucc]
    exact hd.gbd_inv P ν (pow_ne_zero _ hx0) (hd.gbd_pow P ν hx _)

/-- A prime element with absolute bound `c` has relative bound `c + 1`. -/
theorem gbd_prime {c : ℤ} {π : F} (hπ : P.valuation π = exp (-1)) (h : Ebd d P ν c π) :
    Gbd d P ν (c + 1) π := fun i hi => by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [hd.map_zero_idx]
  · refine (h i hi).trans ?_
    rw [hπ, ← exp_add, exp_le_exp]
    have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
    nlinarith

/-- **The local bound from a finitely generated Dedekind model.** -/
theorem local_bound (R : Subalgebra k F) [IsDedekindDomain R] [IsFractionRing R F]
    (hR : ∀ r : R, algebraMap R F r ∈ P.integers) (G : Set F) (hGR : Algebra.adjoin k G = R)
    {c : ℤ} (hc : 0 ≤ c) (hG : ∀ g ∈ G, Ebd d P ν c g) :
    (∀ u ∈ P.integers, Ebd d P ν c u) ∧ ∀ x : F, x ≠ 0 → Gbd d P ν (c + 1) x := by
  have hRbd : ∀ r : R, Ebd d P ν c (r : F) := fun r =>
    hd.ebd_adjoin P ν G hG _ (by rw [hGR]; exact r.2)
  have hvR : ∀ r : R, P.valuation (r : F) ≤ 1 := fun r => P.mem_integers_iff.mp (hR r)
  -- elements of `R` outside the centre are units at `P`
  have hunit : ∀ r : R, r ∉ (P.center hR).asIdeal → P.valuation (r : F) = 1 := by
    intro r hr
    rw [Place.mem_center_asIdeal, not_lt] at hr
    exact le_antisymm (hvR r) hr
  have hinvR : ∀ r : R, P.valuation (r : F) = 1 → Ebd d P ν c ((r : F)⁻¹) := by
    intro r hr
    have hr0 : (r : F) ≠ 0 := by
      intro h; rw [h, Valuation.map_zero] at hr; exact zero_ne_one hr
    refine hd.ebd_of_gbd P ν (by rw [Valuation.map_inv, hr, inv_one]) ?_
    exact hd.gbd_inv P ν hr0 (hd.gbd_of_ebd P ν hr (hRbd r))
  have hO : ∀ u ∈ P.integers, Ebd d P ν c u := by
    intro u hu
    have hvu := P.mem_integers_iff.mp hu
    obtain ⟨n, s, h⟩ :=
      IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq (P.center hR) u
    have hs1 : P.valuation ((s : R) : F) = 1 := hunit s s.2
    have hs0 : ((s : R) : F) ≠ 0 := by
      intro h; rw [h, Valuation.map_zero] at hs1; exact zero_ne_one hs1
    rcases h with h | h
    · have : u = (n : F) * ((s : R) : F)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hs0]; exact h
      rw [this]
      exact hd.ebd_mul P ν (hRbd n) (hinvR s hs1)
    · have h' : u * (n : F) = ((s : R) : F) := h
      have hn1 : P.valuation (n : F) = 1 := by
        have hm : P.valuation u * P.valuation (n : F) = 1 := by
          rw [← Valuation.map_mul, h', hs1]
        refine le_antisymm (hvR n) ?_
        by_contra hlt
        rw [not_le] at hlt
        have : P.valuation u * P.valuation (n : F) < 1 :=
          lt_of_le_of_lt (by simpa using mul_le_mul' hvu (le_refl (P.valuation (n : F)))) hlt
        rw [hm] at this
        exact lt_irrefl _ this
      have hn0 : (n : F) ≠ 0 := by
        intro h; rw [h, Valuation.map_zero] at hn1; exact zero_ne_one hn1
      have : u = ((s : R) : F) * (n : F)⁻¹ := by
        rw [← h', mul_assoc, mul_inv_cancel₀ hn0, mul_one]
      rw [this]
      exact hd.ebd_mul P ν (hRbd s) (hinvR n hn1)
  refine ⟨hO, fun x hx => ?_⟩
  obtain ⟨π, hπ0, hπ⟩ := P.exists_ne_zero_ord_eq 1
  have hvπ : P.valuation π = exp (-1) := by rw [P.valuation_eq_exp_neg_ord hπ0, hπ]
  have hπO : π ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by rw [hπ]; norm_num)
  have hGπ : Gbd d P ν (c + 1) π := hd.gbd_prime P ν hvπ (hO π hπO)
  set n := P.ord x
  have hpow0 : π ^ n ≠ 0 := zpow_ne_zero _ hπ0
  set u := x / π ^ n with hu
  have hu0 : u ≠ 0 := div_ne_zero hx hpow0
  have hordu : P.ord u = 0 := by
    rw [hu, P.ord_div_zpow hx hπ0, hπ]; ring
  have hvu : P.valuation u = 1 := by
    rw [P.valuation_eq_exp_neg_ord hu0, hordu, neg_zero, exp_zero]
  have huO : u ∈ P.integers := P.mem_integers_iff.mpr hvu.le
  have hGu : Gbd d P ν (c + 1) u :=
    hd.gbd_of_ebd P ν hvu (hd.ebd_mono P ν (by omega) (hO u huO))
  have hx' : x = u * π ^ n := by rw [hu, div_mul_cancel₀ _ hpow0]
  rw [hx']
  exact hd.gbd_mul P ν hGu (hd.gbd_zpow P ν hπ0 hGπ n)

omit hd in
theorem valuation_le_exp_neg_ord (z : F) : P.valuation z ≤ exp (-P.ord z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Valuation.map_zero]; exact zero_le
  · rw [P.valuation_eq_exp_neg_ord hz]

/-- Finitely many elements of `𝒪_P` satisfy a common absolute bound. -/
theorem exists_ebd_of_finite (G : Set F) (hG : G.Finite) (hGO : ∀ g ∈ G, g ∈ P.integers) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ g ∈ G, Ebd d P ν c g := by
  obtain ⟨M, hM⟩ := ((hG.prod (Set.finite_Iic ν)).image
    (fun gi : F × ℕ => -P.ord (d gi.2 gi.1))).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun g hg i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [hd.map_zero_idx]; simpa using P.mem_integers_iff.mp (hGO g hg)
  · have h1 : -P.ord (d i g) ≤ M := hM ⟨(g, i), ⟨hg, Set.mem_Iic.mpr hi⟩, rfl⟩
    refine (valuation_le_exp_neg_ord P _).trans (exp_le_exp.mpr ?_)
    have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
    have h2 : M ≤ max M 0 := le_max_left _ _
    have h3 : (0 : ℤ) ≤ max M 0 := le_max_right _ _
    nlinarith

omit hd in
/-- The holomorphy ring `𝒪_{{Q}ᶜ}` is generated by a finite set. -/
theorem exists_finite_adjoin_holomorphyRing (hF : IsFunctionField k F) (Q : Place k F) :
    ∃ G : Set F, G.Finite ∧ Algebra.adjoin k G = holomorphyRing ({Q}ᶜ : Set (Place k F)) := by
  have := finiteType_holomorphyRing_compl hF (Set.finite_singleton Q)
  obtain ⟨t, ht⟩ := this.out
  refine ⟨(holomorphyRing ({Q}ᶜ : Set (Place k F))).val '' (t : Set _),
    (t.finite_toSet.image _), ?_⟩
  rw [Algebra.adjoin_image, ht, Algebra.map_top, Subalgebra.range_val]

omit hd in
theorem isFractionRing_compl_singleton (hF : IsFunctionField k F) (Q : Place k F) :
    IsFractionRing (holomorphyRing ({Q}ᶜ : Set (Place k F))) F :=
  isFractionRing_holomorphyRing hF (by rw [compl_compl]; exact Set.singleton_nonempty Q)

/-- The bound at one place, from the model `𝒪_{{Q}ᶜ}` with `Q ≠ P`. -/
theorem exists_gbd (hF : IsFunctionField k F) (P : Place k F) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ x : F, x ≠ 0 → Gbd d P ν c x := by
  haveI := Place.infinite hF
  obtain ⟨Q, hQ⟩ := exists_ne P
  have hPS : P ∈ ({Q}ᶜ : Set (Place k F)) := by simpa [eq_comm] using hQ
  obtain ⟨G, hG, hGR⟩ := exists_finite_adjoin_holomorphyRing hF Q
  haveI := isDedekindDomain_holomorphyRing_compl hF (Set.finite_singleton Q)
  haveI := isFractionRing_compl_singleton hF Q
  have hR : ∀ r : holomorphyRing ({Q}ᶜ : Set (Place k F)),
      algebraMap (holomorphyRing ({Q}ᶜ : Set (Place k F))) F r ∈ P.integers :=
    fun r => coe_holomorphyRing_subset_integers hPS r.2
  have hGO : ∀ g ∈ G, g ∈ P.integers := fun g hg =>
    coe_holomorphyRing_subset_integers hPS (show g ∈ holomorphyRing _ from
      hGR ▸ Algebra.subset_adjoin hg)
  obtain ⟨c, hc, hcG⟩ := hd.exists_ebd_of_finite P ν G hG hGO
  exact ⟨c + 1, by omega, (hd.local_bound P ν _ hR G hGR hc hcG).2⟩

/-- **Global form.** Outside a finite set `T` of places, the `d_i` (`i ≤ ν`) preserve `𝒪_P` and
raise pole orders by at most `i`; at every place they raise orders by at most `c_P i`. -/
theorem exists_good (hF : IsFunctionField k F) :
    ∃ T : Set (Place k F), T.Finite ∧
      (∀ P ∉ T, (∀ u ∈ P.integers, Ebd d P ν 0 u) ∧ ∀ x : F, x ≠ 0 → Gbd d P ν 1 x) ∧
      ∀ P : Place k F, ∃ c : ℤ, 0 ≤ c ∧ ∀ x : F, x ≠ 0 → Gbd d P ν c x := by
  haveI := Place.infinite hF
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Place k F))
  obtain ⟨G, hG, hGR⟩ := exists_finite_adjoin_holomorphyRing hF Q₀
  haveI := isDedekindDomain_holomorphyRing_compl hF (Set.finite_singleton Q₀)
  haveI := isFractionRing_compl_singleton hF Q₀
  refine ⟨{Q₀} ∪ ⋃ g ∈ G, ⋃ i ∈ Set.Iic ν, {P : Place k F | P.ord (d i g) ≠ 0},
    (Set.finite_singleton Q₀).union (hG.biUnion fun g _ => (Set.finite_Iic ν).biUnion
      fun i _ => Place.finite_setOf_ord_ne_zero hF (d i g)), fun P hP => ?_,
    fun P => hd.exists_gbd ν hF P⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_Iic, not_or, not_exists, not_not] at hP
  obtain ⟨hPQ, hord⟩ := hP
  have hPS : P ∈ ({Q₀}ᶜ : Set (Place k F)) := hPQ
  have hR : ∀ r : holomorphyRing ({Q₀}ᶜ : Set (Place k F)),
      algebraMap (holomorphyRing ({Q₀}ᶜ : Set (Place k F))) F r ∈ P.integers :=
    fun r => coe_holomorphyRing_subset_integers hPS r.2
  have hcG : ∀ g ∈ G, Ebd d P ν 0 g := fun g hg i hi => by
    refine (valuation_le_exp_neg_ord P _).trans ?_
    rw [hord g hg i hi]; simp
  exact hd.local_bound P ν _ hR G hGR le_rfl hcG

end IsHasseFam

end ZilberPinkLowDim.HasseLocal
