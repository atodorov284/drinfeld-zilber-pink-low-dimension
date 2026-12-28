module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import Mathlib.FieldTheory.Perfect

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Bridge: the coefficient encoding of `Defs.lean` and the ring `k̄((τ^{-1}))`

Task ZL-21. `ZilberPinkLowDim.Defs` encodes twisted Laurent series as coefficient functions
`ℤ → k̄` with the product `twMul` (a `finsum` using `twistPow`, i.e. `a^{q^k}` with `q^{-k}`-th roots
chosen by `Classical.epsilon` for `k < 0`). This file shows that on a perfect field of
characteristic `p` with `q = p^w` this is exactly the multiplication of the ring
`SkewLaurent (qFrob p w)` of `Infra/SkewLaurent.lean`, where `qFrob p w` is the `q`-Frobenius
automorphism.

* `qFrob p w = Frob_p^w` (defined in `Defs.lean` since the second freeze) and `qFrob_pow_apply`
  (`= a^{p^{wn}}`).
* `qFrob_zpow_apply` (proved): `(qFrob p w)^k a = twistPow Fq k a` for all `k ∈ ℤ` when
  `#𝔽_q = p^w`.
* `twMul_eq_mulCoeff` (proved): `twMul Fq f g = SkewLaurent.mulCoeff (qFrob p w) f g`.
* `toSkew`: a coefficient function with bounded-above support as an element of the ring, with
  `toSkew_mul` (proved): `toSkew (twMul Fq f g) = toSkew f * toSkew g`.
-/

namespace ZilberPinkLowDim

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p]

theorem frob_pow_apply (n : ℕ) (a : Kb) : ((frobeniusEquiv Kb p : RingAut Kb) ^ n) a = a ^ (p ^ n) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RingAut.mul_apply, frobeniusEquiv_apply, frobenius_def, ih, ← pow_mul,
      pow_succ' p n]

theorem qFrob_pow_apply (w n : ℕ) (a : Kb) : (qFrob p w ^ n) a = a ^ (p ^ (w * n)) := by
  rw [qFrob, ← pow_mul, frob_pow_apply]

omit [PerfectRing Kb p] in
theorem pow_injective_of_charP (n : ℕ) : Function.Injective (fun y : Kb => y ^ (p ^ n)) := by
  intro x y hxy
  have := (iterateFrobenius_inj Kb p n)
  exact this (by simpa [iterateFrobenius_def] using hxy)

/-- **The two encodings of `τ^k a τ^{-k}` agree.** -/
theorem qFrob_zpow_apply {w : ℕ} (hq : Fintype.card Fq = p ^ w) (k : ℤ) (a : Kb) :
    (qFrob p w ^ k) a = twistPow Fq k a := by
  unfold twistPow
  rcases le_or_gt 0 k with hk | hk
  · rw [if_pos hk]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [zpow_natCast, qFrob_pow_apply, hq, ← pow_mul, Int.toNat_natCast]
  · rw [if_neg (not_le.2 hk)]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    have hneg : (-k).toNat = n := by omega
    rw [hneg, hn]
    have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ n) = a := by
      refine ⟨(qFrob p w ^ (-(n : ℤ))) a, ?_⟩
      rw [hq, ← pow_mul, ← qFrob_pow_apply, ← zpow_natCast, ← RingAut.mul_apply, ← zpow_add]
      simp
    have hspec := Classical.epsilon_spec hex
    set y := Classical.epsilon (fun y : Kb => y ^ (Fintype.card Fq ^ n) = a) with hy
    apply pow_injective_of_charP p (w * n)
    simp only
    rw [hq, ← pow_mul] at hspec
    rw [hspec, ← qFrob_pow_apply, ← zpow_natCast, ← RingAut.mul_apply, ← zpow_add]
    simp

/-- `twMul` is the product coefficient of the ring `SkewLaurent (qFrob p w)`. -/
theorem twMul_eq_mulCoeff {w : ℕ} (hq : Fintype.card Fq = p ^ w) (f g : ℤ → Kb) :
    twMul Fq f g = SkewLaurent.mulCoeff (qFrob p w) f g := by
  funext m
  simp only [twMul, SkewLaurent.mulCoeff, qFrob_zpow_apply p hq]

/-- A coefficient function with bounded-above support as an element of `k̄((τ^{-1}))`. -/
def toSkew (w : ℕ) (f : ℤ → Kb) (hf : IsTwSeries f) : SkewLaurent (qFrob (Kb := Kb) p w) :=
  SkewLaurent.ofBddAbove f hf

theorem isTwSeries_twMul {w : ℕ} (hq : Fintype.card Fq = p ^ w) {f g : ℤ → Kb}
    (hf : IsTwSeries f) (hg : IsTwSeries g) : IsTwSeries (twMul Fq f g) := by
  rw [twMul_eq_mulCoeff p hq]
  exact (toSkew p w f hf * toSkew p w g hg).bddAbove_support

theorem toSkew_mul {w : ℕ} (hq : Fintype.card Fq = p ^ w) {f g : ℤ → Kb} (hf : IsTwSeries f)
    (hg : IsTwSeries g) :
    toSkew p w (twMul Fq f g) (isTwSeries_twMul p hq hf hg) = toSkew p w f hf * toSkew p w g hg := by
  ext m
  simp only [toSkew, SkewLaurent.coeff_mul, twMul_eq_mulCoeff p hq, SkewLaurent.coeff_ofBddAbove]
  rfl

end

end ZilberPinkLowDim
