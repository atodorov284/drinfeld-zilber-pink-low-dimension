module

public import DrinfeldZilberPinkLowDim.Infra.SkewMap
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.LinearCombination

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Exact degrees and principal units in skew Laurent series rings over a field

Infrastructure for `lem:intertwiner` (*The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension*, Section 9, comparison paragraph). For `SkewLaurent s` over a field `K`:

* `IsTop a f`: `f` has exact degree `a` in `τ`; exact degrees add under products, powers, and
  under inverses they change sign; a dominant summand keeps its degree.
* `NoZeroDivisors (SkewLaurent s)`.
* Principal units (`OrdGe 1 (u - 1)`) form a group, and in characteristic `p` they are torsion
  free: `(1 + z)^{p^b v} - 1` has exact degree `p^b deg z` for `deg z < 0` and `p ∤ v`
  (`isTop_pow_sub_one`).
* `ratio_comparison`: the comparison step of `lem:intertwiner` in a commutative subring `Z`
  of `SkewLaurent s` with inverses: from `nm D_x^{N_j} = ε' (D_x + N_x)^{N_j}` and
  `nm D_Φ^{N_i} = ε (D_Φ + N_Φ)^{N_i}` with roots of unity `ε, ε'`, degree data and
  `N_i r_i = N_j r_j`, it gives `(N_x/D_x)^{p^{b_j}} = (N_Φ/D_Φ)^{p^{b_i}}` with
  `p^{b_l} ∥ N_l`.

Author: `opus-zpl-s9q` (2026-12-26).
-/

namespace ZilberPinkLowDim

noncomputable section

namespace SkewLaurent

open Finset

section Field

variable {K : Type*} [Field K] {s : RingAut K}

/-- `f` has exact degree `a`: `f_a ≠ 0` and `f_k = 0` for `k > a`. -/
def IsTop (a : ℤ) (f : SkewLaurent s) : Prop := f.coeff a ≠ 0 ∧ ∀ k, a < k → f.coeff k = 0

theorem IsTop.ne_zero {a : ℤ} {f : SkewLaurent s} (h : IsTop a f) : f ≠ 0 := by
  rintro rfl; exact h.1 (by simp [coeff_zero])

theorem IsTop.unique {a b : ℤ} {f : SkewLaurent s} (ha : IsTop a f) (hb : IsTop b f) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (ha.2 b h) hb.1
  · exact h
  · exact absurd (hb.2 a h) ha.1

theorem exists_isTop {f : SkewLaurent s} (hf : f ≠ 0) : ∃ a, IsTop a f := exists_top' hf

theorem IsTop.ordGe {a : ℤ} {f : SkewLaurent s} (h : IsTop a f) : OrdGe (-a) f :=
  fun k hk => h.2 k (by omega)

theorem IsTop.mul {a b : ℤ} {f g : SkewLaurent s} (hf : IsTop a f) (hg : IsTop b g) :
    IsTop (a + b) (f * g) := by
  refine ⟨?_, fun k hk => (hf.ordGe.mul hg.ordGe) k (by omega)⟩
  rw [coeff_mul_top f g hf.2 hg.2]
  exact mul_ne_zero hf.1 fun h => hg.1 ((s ^ a).injective (by rw [h, map_zero]))

theorem isTop_one : IsTop 0 (1 : SkewLaurent s) :=
  ⟨by simp [coeff_one], fun k hk => by simp [coeff_one, show k ≠ 0 by omega]⟩

theorem IsTop.pow {a : ℤ} {f : SkewLaurent s} (hf : IsTop a f) (n : ℕ) :
    IsTop (n * a) (f ^ n) := by
  induction n with
  | zero => simpa using isTop_one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hf
    rwa [show (n : ℤ) * a + a = ((n + 1 : ℕ) : ℤ) * a by push_cast; ring] at this

theorem IsTop.add_of_lt {a b : ℤ} {f g : SkewLaurent s} (hf : IsTop a f)
    (hg : ∀ k, b < k → g.coeff k = 0) (hb : b < a) : IsTop a (f + g) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [coeff_add, Pi.add_apply, hg a hb, add_zero]; exact hf.1
  · rw [coeff_add, Pi.add_apply, hg k (by omega), hf.2 k hk, add_zero]

theorem IsTop.C_mul {a : ℤ} {f : SkewLaurent s} {c : K} (hc : c ≠ 0) (hf : IsTop a f) :
    IsTop a (C s c * f) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [coeff_C_mul]; exact mul_ne_zero hc hf.1
  · rw [coeff_C_mul, hf.2 k hk, mul_zero]

theorem IsTop.inv {a : ℤ} {f g : SkewLaurent s} (hf : IsTop a f) (hfg : f * g = 1) :
    IsTop (-a) g := by
  have hg : OrdGe a g := ordGe_of_mul_eq_one hf.1 hf.2 hfg
  refine ⟨fun h0 => ?_, fun k hk => hg k (by omega)⟩
  have := coeff_mul_top f g (a := a) (b := -a) hf.2 (fun k hk => hg k (by omega))
  rw [hfg, h0, map_zero, mul_zero, show a + -a = 0 by ring] at this
  simp [coeff_one] at this

theorem IsTop.neg {a : ℤ} {f : SkewLaurent s} (hf : IsTop a f) : IsTop a (-f) := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [coeff_neg, Pi.neg_apply, neg_ne_zero]; exact hf.1
  · rw [coeff_neg, Pi.neg_apply, hf.2 k hk, neg_zero]

theorem mul_eq_zero' {f g : SkewLaurent s} (h : f * g = 0) : f = 0 ∨ g = 0 := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha⟩ := exists_isTop hc.1
  obtain ⟨b, hb⟩ := exists_isTop hc.2
  exact (ha.mul hb).ne_zero h

instance noZeroDivisors : NoZeroDivisors (SkewLaurent s) :=
  ⟨fun h => mul_eq_zero' h⟩

theorem OrdGe.add {a : ℤ} {f g : SkewLaurent s} (hf : OrdGe a f) (hg : OrdGe a g) :
    OrdGe a (f + g) := fun k hk => by simp [hf k hk, hg k hk]

theorem ordGe_C (c : K) : OrdGe 0 (C s c) := fun k hk => by
  rw [coeff_C, if_neg (by omega)]

/-! ### Principal units -/

theorem pu_mul {u v : SkewLaurent s} (hu : OrdGe 1 (u - 1)) (hv : OrdGe 1 (v - 1)) :
    OrdGe 1 (u * v - 1) := by
  have : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by noncomm_ring
  rw [this]
  exact ((hu.mul hv).mono (by norm_num)).add hu |>.add hv

theorem pu_pow {u : SkewLaurent s} (hu : OrdGe 1 (u - 1)) (n : ℕ) : OrdGe 1 (u ^ n - 1) := by
  induction n with
  | zero => intro k hk; simp
  | succ n ih => rw [pow_succ]; exact pu_mul ih hu

theorem isTop_of_pu {u : SkewLaurent s} (hu : OrdGe 1 (u - 1)) : IsTop 0 u := by
  have : u = 1 + (u - 1) := by abel
  rw [this]
  exact isTop_one.add_of_lt (b := -1) (fun k hk => hu k (by omega)) (by norm_num)

theorem pu_inv {u v : SkewLaurent s} (hu : OrdGe 1 (u - 1)) (h : u * v = 1) :
    OrdGe 1 (v - 1) := by
  have hv : OrdGe 0 v := by
    have := (isTop_of_pu hu).inv h
    simpa using this.ordGe
  have : v - 1 = -((u - 1) * v) := by
    rw [sub_mul, h, one_mul]; abel
  rw [this]
  intro k hk
  rw [coeff_neg, Pi.neg_apply, (hu.mul hv) k (by omega), neg_zero]

theorem pu_ne_zero {u : SkewLaurent s} (hu : OrdGe 1 (u - 1)) : u ≠ 0 := (isTop_of_pu hu).ne_zero

/-! ### Characteristic `p` -/

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem charP_skew : CharP (SkewLaurent s) p :=
  charP_of_injective_ringHom (f := C s) (fun a b h => by
    have := congrArg (fun f : SkewLaurent s => f.coeff 0) h
    simpa [C_apply, coeff_single] using this) p

theorem one_add_pow_expand (y : SkewLaurent s) (e : ℤ) (he : e < 0) (hy : IsTop e y) (v : ℕ) :
    ∃ Q : SkewLaurent s, OrdGe 0 Q ∧ (1 + y) ^ v = 1 + (v : SkewLaurent s) * y + y ^ 2 * Q := by
  induction v with
  | zero => exact ⟨0, fun k _ => by simp [coeff_zero], by simp⟩
  | succ v ih =>
    obtain ⟨Q, hQ, hQe⟩ := ih
    refine ⟨(v : SkewLaurent s) + Q + Q * y, ?_, ?_⟩
    · refine (OrdGe.add ?_ hQ).add ((hQ.mul hy.ordGe).mono (by omega))
      rw [← map_natCast (C s)]; exact ordGe_C _
    · rw [pow_succ, hQe]
      have hc : (v : SkewLaurent s) * y * y = y * y * (v : SkewLaurent s) := by
        rw [mul_assoc, (Nat.cast_commute v (y * y)).eq]
      push_cast
      rw [sq]
      calc (1 + (v : SkewLaurent s) * y + y * y * Q) * (1 + y)
          = 1 + ((v : SkewLaurent s) + 1) * y + ((v : SkewLaurent s) * y * y + y * y * Q +
              y * y * (Q * y)) := by noncomm_ring
        _ = _ := by rw [hc]; noncomm_ring

theorem isTop_one_add_pow_sub_one {y : SkewLaurent s} {e : ℤ} (he : e < 0) (hy : IsTop e y)
    {v : ℕ} (hv : ¬ p ∣ v) : IsTop e ((1 + y) ^ v - 1) := by
  obtain ⟨Q, hQ, hQe⟩ := one_add_pow_expand y e he hy v
  rw [hQe, show 1 + (v : SkewLaurent s) * y + y ^ 2 * Q - 1 = (v : SkewLaurent s) * y + y ^ 2 * Q
    by abel]
  have hv' : (v : K) ≠ 0 := by
    rwa [Ne, CharP.cast_eq_zero_iff K p]
  have h1 : IsTop e ((v : SkewLaurent s) * y) := by
    rw [← map_natCast (C s)]; exact hy.C_mul hv'
  refine h1.add_of_lt (b := 2 * e) (fun k hk => ?_) (by omega)
  have := ((hy.pow 2).ordGe.mul hQ) k
  exact this (by push_cast at *; omega)

theorem isTop_pow_sub_one {z : SkewLaurent s} {e : ℤ} (he : e < 0) (hz : IsTop e z) (b v : ℕ)
    (hv : ¬ p ∣ v) : IsTop ((p ^ b : ℕ) * e) ((1 + z) ^ (p ^ b * v) - 1) := by
  haveI := charP_skew (s := s) p
  rw [pow_mul, add_pow_char_pow_of_commute p b (Commute.one_left z), one_pow]
  have hp : 0 < ((p ^ b : ℕ) : ℤ) := by have := (Fact.out : p.Prime).pos; positivity
  exact isTop_one_add_pow_sub_one p (by nlinarith) (hz.pow _) hv

include p in
/-- Principal units are torsion free in characteristic `p`. -/
theorem pu_eq_one_of_pow {u : SkewLaurent s} (hu : OrdGe 1 (u - 1)) {k : ℕ} (hk : 0 < k)
    (h : u ^ k = 1) : u = 1 := by
  by_contra hne
  have hz : u - 1 ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨e, he⟩ := exists_isTop hz
  have he0 : e < 0 := by
    by_contra hc; exact he.1 (hu e (by omega))
  obtain ⟨b, v, hv, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p (Fact.out : p.Prime).ne_one
  have := isTop_pow_sub_one p he0 he b v hv
  rw [show 1 + (u - 1) = u by abel, h, sub_self] at this
  exact this.ne_zero rfl

end Field

/-! ### The comparison step -/

section Ratio

variable {K : Type*} [Field K] {s : RingAut K} (p : ℕ) [Fact p.Prime] [CharP K p]

/-- **The comparison step of `lem:intertwiner`** in a commutative subring `Z` (embedded by `ι`)
of `SkewLaurent s` with inverses of nonzero elements. -/
theorem ratio_comparison {Z : Type*} [CommRing Z] (ι : Z →+* SkewLaurent s)
    (hι : Function.Injective ι) (hinv : ∀ z : Z, z ≠ 0 → ∃ z', z * z' = 1)
    (nm ε ε' Dx Nx DΦ NΦ : Z) (a b a' b' : ℤ)
    (hDx : IsTop a (ι Dx)) (hNx : IsTop b (ι Nx)) (hDΦ : IsTop a' (ι DΦ)) (hNΦ : IsTop b' (ι NΦ))
    (Ni Nj ri rj : ℕ) (δ : ℤ) (hδ : 0 < δ) (hri : 0 < ri) (hrj : 0 < rj) (hNi : 0 < Ni)
    (hNj : 0 < Nj) (hx : a - b = rj * δ) (hΦ : a' - b' = ri * δ) (hN : Ni * ri = Nj * rj)
    (k k' : ℕ) (hk : 0 < k) (hk' : 0 < k') (hε : ε ^ k = 1) (hε' : ε' ^ k' = 1)
    (h1 : nm * Dx ^ Nj = ε' * (Dx + Nx) ^ Nj) (h2 : nm * DΦ ^ Ni = ε * (DΦ + NΦ) ^ Ni)
    (Dx' DΦ' : Z) (hDx' : Dx * Dx' = 1) (hDΦ' : DΦ * DΦ' = 1) :
    (Nx * Dx') ^ p ^ Nj.factorization p = (NΦ * DΦ') ^ p ^ Ni.factorization p := by
  haveI := charP_skew (s := s) p
  haveI : CharP Z p := ⟨fun x => by
    rw [← map_eq_zero_iff ι hι, map_natCast, CharP.cast_eq_zero_iff (SkewLaurent s) p]⟩
  have hp := (Fact.out : p.Prime)
  set qx := Nx * Dx' with hqx
  set qΦ := NΦ * DΦ' with hqΦ
  set ux := 1 + qx with hux
  set uΦ := 1 + qΦ with huΦ
  -- degrees of `q`
  have hqxT : IsTop (b - a) (ι qx) := by
    rw [hqx, map_mul, show b - a = b + -a by ring]
    exact hNx.mul (hDx.inv (by rw [← map_mul, hDx', map_one]))
  have hqΦT : IsTop (b' - a') (ι qΦ) := by
    rw [hqΦ, map_mul, show b' - a' = b' + -a' by ring]
    exact hNΦ.mul (hDΦ.inv (by rw [← map_mul, hDΦ', map_one]))
  have hba : b - a < 0 := by nlinarith
  have hba' : b' - a' < 0 := by nlinarith
  have puq : ∀ (q : Z) (e : ℤ), e < 0 → IsTop e (ι q) → OrdGe 1 (ι (1 + q) - 1) := by
    intro q e he hq
    rw [map_add, map_one, add_sub_cancel_left]
    exact fun k hk => hq.2 k (by omega)
  have hpux := puq qx _ hba hqxT
  have hpuΦ := puq qΦ _ hba' hqΦT
  -- inverses of the principal units
  have hne : ∀ u : Z, OrdGe 1 (ι u - 1) → u ≠ 0 := by
    intro u hu h0; apply pu_ne_zero hu; rw [h0, map_zero]
  obtain ⟨ux', hux'⟩ := hinv ux (hne ux hpux)
  obtain ⟨uΦ', huΦ'⟩ := hinv uΦ (hne uΦ hpuΦ)
  have hpux' : OrdGe 1 (ι ux' - 1) := pu_inv hpux (by rw [← map_mul, hux', map_one])
  have hpuΦ' : OrdGe 1 (ι uΦ' - 1) := pu_inv hpuΦ (by rw [← map_mul, huΦ', map_one])
  have toOne : ∀ t : Z, OrdGe 1 (ι t - 1) → ∀ m : ℕ, 0 < m → t ^ m = 1 → t = 1 := by
    intro t ht m hm htm
    apply hι
    rw [map_one]
    exact pu_eq_one_of_pow p ht hm (by rw [← map_pow, htm, map_one])
  -- `nm = ε' ux^{N_j} = ε uΦ^{N_i}`
  have hDxux : Dx + Nx = ux * Dx := by
    rw [hux, hqx]; linear_combination (-Nx) * hDx'
  have hDΦuΦ : DΦ + NΦ = uΦ * DΦ := by
    rw [huΦ, hqΦ]; linear_combination (-NΦ) * hDΦ'
  have e1 : nm = ε' * ux ^ Nj := by
    have := congrArg (· * Dx' ^ Nj) h1
    rw [hDxux, mul_pow] at this
    calc nm = nm * (Dx * Dx') ^ Nj := by rw [hDx', one_pow, mul_one]
      _ = ε' * (ux ^ Nj * (Dx * Dx') ^ Nj) := by rw [mul_pow]; linear_combination this
      _ = _ := by rw [hDx', one_pow, mul_one]
  have e2 : nm = ε * uΦ ^ Ni := by
    have := congrArg (· * DΦ' ^ Ni) h2
    rw [hDΦuΦ, mul_pow] at this
    calc nm = nm * (DΦ * DΦ') ^ Ni := by rw [hDΦ', one_pow, mul_one]
      _ = ε * (uΦ ^ Ni * (DΦ * DΦ') ^ Ni) := by rw [mul_pow]; linear_combination this
      _ = _ := by rw [hDΦ', one_pow, mul_one]
  -- the roots of unity cancel
  have heq : ux ^ Nj = uΦ ^ Ni := by
    have hεε : ε ^ (k - 1) * ε = 1 := by rw [← pow_succ, Nat.sub_add_cancel hk, hε]
    have htε : uΦ ^ Ni * ux' ^ Nj = ε ^ (k - 1) * ε' := by
      calc uΦ ^ Ni * ux' ^ Nj = ε ^ (k - 1) * ε * uΦ ^ Ni * ux' ^ Nj := by rw [hεε, one_mul]
        _ = ε ^ (k - 1) * nm * ux' ^ Nj := by rw [e2]; ring
        _ = ε ^ (k - 1) * ε' * (ux * ux') ^ Nj := by rw [e1]; ring
        _ = _ := by rw [hux', one_pow, mul_one]
    have hpt : OrdGe 1 (ι (uΦ ^ Ni * ux' ^ Nj) - 1) := by
      rw [map_mul, map_pow, map_pow]
      exact pu_mul (pu_pow hpuΦ _) (pu_pow hpux' _)
    have ht1 : uΦ ^ Ni * ux' ^ Nj = 1 := by
      refine toOne _ hpt (k * k') (by positivity) ?_
      have e3 : (k - 1) * (k * k') = k * ((k - 1) * k') := by ring
      rw [htε, mul_pow, ← pow_mul, e3, pow_mul, hε, one_pow, one_mul, mul_comm k k', pow_mul, hε',
        one_pow]
    calc ux ^ Nj = uΦ ^ Ni * ux' ^ Nj * ux ^ Nj := by rw [ht1, one_mul]
      _ = uΦ ^ Ni * (ux * ux') ^ Nj := by ring
      _ = _ := by rw [hux', one_pow, mul_one]
  -- `p`-parts and prime-to-`p` parts
  set bj := Nj.factorization p
  set bi := Ni.factorization p
  set vj := Nj / p ^ bj
  set vi := Ni / p ^ bi
  have hNj' : Nj = p ^ bj * vj := (Nat.mul_div_cancel' (Nat.ordProj_dvd Nj p)).symm
  have hNi' : Ni = p ^ bi * vi := (Nat.mul_div_cancel' (Nat.ordProj_dvd Ni p)).symm
  have hvj : ¬ p ∣ vj := Nat.not_dvd_ordCompl hp hNj.ne'
  have hvi : ¬ p ∣ vi := Nat.not_dvd_ordCompl hp hNi.ne'
  have tj := isTop_pow_sub_one p hba hqxT bj vj hvj
  have ti := isTop_pow_sub_one p hba' hqΦT bi vi hvi
  rw [← map_one ι, ← map_add, ← hux, ← hNj', ← map_pow, heq] at tj
  rw [← map_one ι, ← map_add, ← huΦ, ← hNi', ← map_pow] at ti
  have hdeg := tj.unique ti
  have hb : b - a = -(rj * δ) := by linarith
  have hb' : b' - a' = -(ri * δ) := by linarith
  rw [hb, hb'] at hdeg
  have h3 : (((p ^ bj : ℕ) : ℤ) * rj) * δ = (((p ^ bi : ℕ) : ℤ) * ri) * δ := by
    linear_combination -hdeg
  have hdeg' : p ^ bj * rj = p ^ bi * ri := by
    have := mul_right_cancel₀ hδ.ne' h3
    exact_mod_cast this
  have hv : vi = vj := by
    have hM : 0 < p ^ bi * ri := Nat.mul_pos (pow_pos hp.pos _) hri
    have : vi * (p ^ bi * ri) = vj * (p ^ bi * ri) := by
      calc vi * (p ^ bi * ri) = Ni * ri := by rw [hNi']; ring
        _ = Nj * rj := hN
        _ = vj * (p ^ bj * rj) := by rw [hNj']; ring
        _ = _ := by rw [hdeg']
    exact Nat.eq_of_mul_eq_mul_right hM this
  -- prime-to-`p` powers are injective on principal units
  have hvpos : 0 < vj := Nat.pos_of_ne_zero fun h => by rw [h] at hvj; exact hvj (dvd_zero p)
  have hpow : ux ^ p ^ bj = uΦ ^ p ^ bi := by
    have hpt : OrdGe 1 (ι (ux ^ p ^ bj * uΦ' ^ p ^ bi) - 1) := by
      rw [map_mul, map_pow, map_pow]
      exact pu_mul (pu_pow hpux _) (pu_pow hpuΦ' _)
    have ht1 : ux ^ p ^ bj * uΦ' ^ p ^ bi = 1 := by
      refine toOne _ hpt vj hvpos ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, ← hNj', heq, ← hv, ← hNi', ← mul_pow, huΦ', one_pow]
    calc ux ^ p ^ bj = ux ^ p ^ bj * uΦ' ^ p ^ bi * uΦ ^ p ^ bi := by
          rw [mul_assoc, ← mul_pow, mul_comm uΦ' uΦ, huΦ', one_pow, mul_one]
      _ = _ := by rw [ht1, one_mul]
  rw [hux, huΦ, add_pow_char_pow, add_pow_char_pow, one_pow, one_pow] at hpow
  exact add_left_cancel hpow

end Ratio

end SkewLaurent

end

end ZilberPinkLowDim
