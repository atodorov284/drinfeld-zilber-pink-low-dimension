module

public import DrinfeldZilberPinkLowDim.Spec
public import Mathlib
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Pi.Lemmas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Skew Laurent series in `τ^{-1}`

Infrastructure for Section 9 of *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*
(`sec:ML`, representations at infinity), task ZL-21. Neither Mathlib nor Tau Ceti has twisted
(skew) power or Laurent series rings: Mathlib's `SkewMonoidAlgebra` only covers finitely supported
elements.

Let `K` be a commutative ring and `s` a ring automorphism of `K`. The ring `K((τ^{-1}))_s` consists
of the series `∑_{k ≤ N} a_k τ^k` (coefficients vanish above some bound) with the multiplication
determined by `τ a = s(a) τ`:
`(∑ a_k τ^k)(∑ b_l τ^l) = ∑_m (∑_{k+l=m} a_k s^k(b_l)) τ^m`.
Each coefficient of a product is a finite sum. For `K = k̄` perfect and `s` the `q`-Frobenius this is
the ring `k̄((τ^{-1}))` of the manuscript, and for `K = F_0`, `s` the `p`-Frobenius, it is
`𝕃 = F_0((τ_0^{-1}))` of `ssec:ultra`.

* `SkewLaurent s`: the type, `SkewLaurent.coeff`, `SkewLaurent.ext`.
* `SkewLaurent.mulCoeff`: the coefficient formula (a `finsum`, the same formula as
  `ZilberPinkLowDim.twMul` of `Defs.lean`), `mulCoeff_eq_sum` (it is the sum over any large box).
* `instance : Ring (SkewLaurent s)` (proved: associativity, unit, distributivity).
* `SkewLaurent.C` (constants, a ring hom), `SkewLaurent.tau` (`τ`, a unit with inverse
  `tauInv`), `single`, the commutation `tau * C a = C (s a) * tau`, and the "polynomial part"
  predicate `IsPoly` (finitely many nonzero coefficients, all in degrees `≥ 0`) defining
  `K{τ}` inside the series ring.
* `SkewLaurent.ord`-free valuation predicates: `IsIntegral` (`deg ≤ 0`, the ring `𝒪`), used in
  the draft statements.
-/

namespace ZilberPinkLowDim

noncomputable section

open Finset

variable {K : Type*} [CommRing K]

namespace SkewLaurent

variable {s : RingAut K}


theorem bddAbove_support (f : SkewLaurent s) : BddAbove (Function.support f.coeff) := by
  obtain ⟨B, hB⟩ := f.bdd
  refine ⟨B, fun k hk => ?_⟩
  by_contra h
  exact hk (hB k (lt_of_not_ge h))

/-! ### Additive structure -/

/-! ### Multiplicative structure -/

@[simp] theorem coeff_one_mul (f : SkewLaurent s) : (1 * f).coeff = f.coeff := by rw [one_mul]

/-! ### Monomials, constants, `τ` -/

theorem coeff_single (n : ℤ) (a : K) (k : ℤ) :
    (single (s := s) n a).coeff k = if k = n then a else 0 := rfl

/-- `(a τ^n) f` has coefficients `a s^n(f_{m-n})`. -/
theorem coeff_single_mul (n : ℤ) (a : K) (f : SkewLaurent s) (m : ℤ) :
    (single n a * f).coeff m = a * (s ^ n) (f.coeff (m - n)) := by
  rw [coeff_mul, mulCoeff, finsum_eq_single _ n]
  · simp [coeff_single]
  · intro k hk
    simp [coeff_single, hk]

/-- `f (a τ^n)` has coefficients `f_{m-n} s^{m-n}(a)`. -/
theorem coeff_mul_single (n : ℤ) (a : K) (f : SkewLaurent s) (m : ℤ) :
    (f * single n a).coeff m = f.coeff (m - n) * (s ^ (m - n)) a := by
  rw [coeff_mul, mulCoeff, finsum_eq_single _ (m - n)]
  · simp [coeff_single]
  · intro k hk
    have : m - k ≠ n := fun h => hk (by omega)
    simp [coeff_single, this]

theorem single_mul_single (n n' : ℤ) (a b : K) :
    (single n a * single n' b : SkewLaurent s) = single (n + n') (a * (s ^ n) b) := by
  ext m
  rw [coeff_single_mul, coeff_single, coeff_single]
  by_cases h : m = n + n'
  · simp [h]
  · have : m - n ≠ n' := fun h' => h (by omega)
    simp [h, this]

variable (s) in
/-- Constants `K → K((τ^{-1}))_s`, `a ↦ a τ^0`. -/
def C : K →+* SkewLaurent s where
  toFun a := single 0 a
  map_one' := by ext k; simp [coeff_single, coeff_one]
  map_mul' a b := by rw [single_mul_single]; simp
  map_zero' := by ext k; simp [coeff_single]
  map_add' a b := by ext k; simp only [coeff_single, coeff_add, Pi.add_apply]; split_ifs <;> simp

theorem C_apply (a : K) : C s a = single 0 a := rfl

variable (s) in
/-- `τ`. -/
def tau : SkewLaurent s := single 1 1

variable (s) in
/-- `τ^{-1}`. -/
def tauInv : SkewLaurent s := single (-1) 1

theorem tau_mul_tauInv : tau s * tauInv s = 1 := by
  rw [tau, tauInv, single_mul_single]; ext k; simp [coeff_single, coeff_one]

theorem tauInv_mul_tau : tauInv s * tau s = 1 := by
  rw [tau, tauInv, single_mul_single]; ext k; simp [coeff_single, coeff_one]

/-- `τ a = s(a) τ`. -/
theorem tau_mul_C (a : K) : tau s * C s a = C s (s a) * tau s := by
  simp only [tau, C_apply, single_mul_single]
  simp

/-- `τ^n` for `n ∈ ℤ` as a monomial. -/
theorem single_one_zpow_eq (n : ℤ) : single (s := s) n 1 = single n 1 := rfl

/-! ### Subrings and degree conditions -/

/-- `f ∈ K{τ}`: a polynomial in `τ` (no negative powers). -/
def IsPoly (f : SkewLaurent s) : Prop := ∀ k, k < 0 → f.coeff k = 0

/-- `deg f ≤ 0`: `f` lies in `K[[τ^{-1}]]_s` (for `K = k̄` and `s` the `q`-Frobenius, the elements
of `𝒪`-type of the manuscript: `ord_{τ^{-1}} f ≥ 0`). -/
def IsIntegral (f : SkewLaurent s) : Prop := ∀ k, 0 < k → f.coeff k = 0

/-- The series with coefficient function `a : ℕ → K` of finite support, `∑ a_i τ^i ∈ K{τ}`
(the encoding `twOfAdd` of `Defs.lean`). -/
def ofAdd (a : ℕ → K) (ha : ∃ N, ∀ i, N < i → a i = 0) : SkewLaurent s :=
  ⟨fun m => if 0 ≤ m then a m.toNat else 0, by
    obtain ⟨N, hN⟩ := ha
    refine ⟨N, fun k hk => ?_⟩
    have : 0 ≤ k := by omega
    simp only [this, ↓reduceIte]
    exact hN _ (by omega)⟩

theorem ofAdd_isPoly (a : ℕ → K) (ha : ∃ N, ∀ i, N < i → a i = 0) :
    (ofAdd (s := s) a ha).IsPoly := fun k hk => by simp [ofAdd, not_le.2 hk]

end SkewLaurent

end

end ZilberPinkLowDim
