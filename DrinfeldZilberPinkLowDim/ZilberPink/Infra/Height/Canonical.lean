module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Absolute
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.InvariantCurves
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCTwistsepFrob

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The canonical height of a Drinfeld module (global theory)

Gap item H2 (global part) of `goals/full-zilber-pink/INFRA.md`, task T4. Built on task T2
(`ZilberPink.Infra.Height.Absolute`, the absolute height on `k̄`).

The canonical height of Denis (Denis 1992, §2; Poonen 1995, §3) of a Drinfeld module `φ` over
`k̄ = \overline{𝔽_q(T)}` of rank `r` is the Tate limit
`ĥ_φ(z) = lim_{n → ∞} q^{-rn} h(φ_{T^n}(z))`.
It is the unique function with `ĥ_φ - h` bounded and `ĥ_φ(φ_T z) = q^r ĥ_φ(z)`.

## Contents

1. `ZilberPink.Infra.TateLimit`: Tate's limit argument for an arbitrary self map `f : X → X`,
   a function `h : X → ℝ` and `d > 1` with `|h(f x) - d h(x)| ≤ C`: existence of
   `tateLimit f h d x = lim h(f^n x) / d^n`, the bound `|tateLimit - h| ≤ C / (d - 1)`, the
   functional equation, uniqueness, semiconjugacy (`tateLimit_semiconj`: a map `u` commuting
   with `f` and multiplying `h` by `e` up to `O(1)` multiplies `tateLimit` by `e` exactly),
   subadditivity and nonnegativity.
2. Heights of polynomial values in a field with only nonarchimedean admissible absolute values
   (`archAbsVal = 0`): the local-to-global principle `logHeight₁_le_sum_of_forall` and, for
   `P = ∑_{i ≤ D} c_i Z^i`, the explicit bounds
   `h(P(x)) ≤ ∑ h(c_i) + D h(x)` and `D h(x) ≤ h(P(x)) + h(c_D⁻¹) + D ∑_{i<D} h(c_i/c_D)`.
3. The same bounds for the absolute height `absLogHeight` on an algebraic extension `Kb` of a
   function field, with constants that only depend on the absolute heights of the coefficients
   (`absLogHeight_eval_le`, `absLogHeight_eval_ge`, `exists_abs_absLogHeight_eval_sub_le`).
4. Drinfeld modules (`DrinfeldData Fq Kb`, read with base `q = |𝔽_q|` as in
   `WeakZilberPink.phiAG`): `stdHeight` (the standard height on `Kb`), `canHeight φ`, and
   `canHeight_phi : ĥ(φ_a z) = q^{r deg a} ĥ(z)` for `a ≠ 0`, `ĥ = h + O(1)`,
   `ĥ(y + z) ≤ ĥ(y) + ĥ(z)`, `ĥ(-z) = ĥ(z)`, `ĥ ≥ 0`, uniqueness, and the canonical height
   `canHeightProd` of a product `φ_1 × ⋯ × φ_n` (and of a `WeakZilberPink.ProdModule`).

The hypothesis `φ.s = 1` of the sketch in INFRA.md is not needed: all statements are about the
`𝔽_q[T]`-action `a ↦ φ_a = WeakZilberPink.phiAG φ a` used by the frozen interface. The functional
equation needs `a ≠ 0` (for `a = 0` the left side is `ĥ(0) = 0`).

## Status (2026-12-26)

* §1 (Tate limit): fully proved, no `sorry`.
* §2: fully proved (`logHeight₁_le_sum_of_forall`, `logHeight₁_sum_mul_pow_le`,
  `le_logHeight₁_sum_mul_pow`), no `sorry` (2026-12-26, opus-zpl-freeze).
* §3: fully proved, no `sorry` (`Polynomial.eval` forms added 2026-12-26, opus-zpl-ht).
* §4: fully proved, no `sorry`, standard axioms (2026-12-26, opus-zpl-ht; earlier
  `exists_abs_stdHeight_phiEval_sub_le`, `exists_abs_canHeight_sub_stdHeight_le` by opus-zpl-freeze).
  Helpers: `evalAdd_self_eq_range`, `phiEval_X_eq`, `phiEval_eq_sum_iterate` (`φ_a = ∑ a_k φ_T^{∘k}`),
  `phiEval_X_smul`, `exists_abs_stdHeight_phiEval_X_sub_le`, `one_lt_card_pow_r`.
-/

open Filter Topology

namespace ZilberPink.Infra

/-! ## 1. Tate's limit argument -/

namespace TateLimit

variable {X : Type*} (f : X → X) (h : X → ℝ) (d : ℝ)

variable {f h d}

theorem dist_tateSeq_le (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) (x : X)
    (n : ℕ) : dist (h (f^[n] x) / d ^ n) (h (f^[n + 1] x) / d ^ (n + 1)) ≤ C / d * (1 / d) ^ n := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  rw [Real.dist_eq, Function.iterate_succ_apply']
  set y := f^[n] x
  have hpos : 0 < d ^ (n + 1) := pow_pos hd0 _
  have heq : h y / d ^ n - h (f y) / d ^ (n + 1) = -(h (f y) - d * h y) / d ^ (n + 1) := by
    field_simp
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |h (f y) - d * h y| ≤ C := hC y
    _ = C / d * (1 / d) ^ n * d ^ (n + 1) := by
        rw [one_div_pow, pow_succ]; field_simp

theorem tendsto_tateLimit (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) (x : X) :
    Tendsto (fun n : ℕ => h (f^[n] x) / d ^ n) atTop (𝓝 (tateLimit f h d x)) := by
  have hr : 1 / d < 1 := (div_lt_one (zero_lt_one.trans hd)).mpr hd
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hr (dist_tateSeq_le hd hC x)))

theorem abs_tateLimit_sub_le (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) (x : X) :
    |tateLimit f h d x - h x| ≤ C / (d - 1) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hr : 1 / d < 1 := (div_lt_one hd0).mpr hd
  have := dist_le_of_le_geometric_of_tendsto₀ _ _ hr (dist_tateSeq_le hd hC x)
    (tendsto_tateLimit hd hC x)
  rw [Real.dist_eq, abs_sub_comm] at this
  simp only [Function.iterate_zero_apply, pow_zero, div_one] at this
  refine this.trans (le_of_eq ?_)
  have : d - 1 ≠ 0 := by linarith
  field_simp

theorem tateLimit_apply (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) (x : X) :
    tateLimit f h d (f x) = d * tateLimit f h d x := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  have h1 := tendsto_tateLimit hd hC (f x)
  have h2 := ((tendsto_tateLimit hd hC x).comp (tendsto_add_atTop_nat 1)).const_mul d
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply, ← Function.iterate_succ_apply, pow_succ]
  field_simp

theorem tateLimit_iterate (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) (n : ℕ)
    (x : X) : tateLimit f h d (f^[n] x) = d ^ n * tateLimit f h d x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', tateLimit_apply hd hC, ih, pow_succ]; ring

/-- **Uniqueness.** A function `g` with `g - h` bounded and `g ∘ f = d g` is the Tate limit. -/
theorem eq_tateLimit (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) {g : X → ℝ}
    {B : ℝ} (hg : ∀ x, |g x - h x| ≤ B) (hgf : ∀ x, g (f x) = d * g x) (x : X) :
    g x = tateLimit f h d x := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  set B' := B + C / (d - 1)
  have hD : ∀ y, |g y - tateLimit f h d y| ≤ B' := fun y => by
    calc |g y - tateLimit f h d y| = |(g y - h y) - (tateLimit f h d y - h y)| := by ring_nf
      _ ≤ |g y - h y| + |tateLimit f h d y - h y| := abs_sub _ _
      _ ≤ B' := add_le_add (hg y) (abs_tateLimit_sub_le hd hC y)
  have hit : ∀ n : ℕ, g (f^[n] x) - tateLimit f h d (f^[n] x) =
      d ^ n * (g x - tateLimit f h d x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hgf, tateLimit_apply hd hC, pow_succ, mul_assoc, ← mul_sub,
        ih]
      ring
  by_contra hne
  have hpos : 0 < |g x - tateLimit f h d x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B' / |g x - tateLimit f h d x|) hd
  have h1 := hD (f^[n] x)
  rw [hit, abs_mul, abs_of_pos (pow_pos hd0 n)] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- **Semiconjugacy.** If `u` commutes with `f` and `h(u x) = e h(x) + O(1)` with `e > 0`, then
`tateLimit (u x) = e · tateLimit x`. -/
theorem tateLimit_semiconj (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C)
    {u : X → X} (hu : ∀ x, u (f x) = f (u x)) {e C' : ℝ} (he : 0 < e)
    (hue : ∀ x, |h (u x) - e * h x| ≤ C') (x : X) :
    tateLimit f h d (u x) = e * tateLimit f h d x := by
  have key := eq_tateLimit hd hC (g := fun y => tateLimit f h d (u y) / e)
    (B := (C / (d - 1) + C') / e) (fun y => ?_) (fun y => ?_) x
  · rw [← key]
    field_simp
  · rw [show tateLimit f h d (u y) / e - h y =
      ((tateLimit f h d (u y) - h (u y)) + (h (u y) - e * h y)) / e by field_simp; ring,
      abs_div, abs_of_pos he]
    gcongr
    exact (abs_add_le _ _).trans (add_le_add (abs_tateLimit_sub_le hd hC _) (hue y))
  · rw [hu, tateLimit_apply hd hC]
    ring

/-- Changing `h` by a bounded function does not change the Tate limit. -/
theorem tateLimit_congr (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C)
    {h' : X → ℝ} {B : ℝ} (hh' : ∀ x, |h' x - h x| ≤ B) (x : X) :
    tateLimit f h' d x = tateLimit f h d x := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hC' : ∀ x, |h' (f x) - d * h' x| ≤ B + C + d * B := fun y => by
    calc |h' (f y) - d * h' y| = |(h' (f y) - h (f y)) + (h (f y) - d * h y) - d * (h' y - h y)| := by
          ring_nf
      _ ≤ |(h' (f y) - h (f y)) + (h (f y) - d * h y)| + |d * (h' y - h y)| := abs_sub _ _
      _ ≤ |h' (f y) - h (f y)| + |h (f y) - d * h y| + |d * (h' y - h y)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ B + C + d * B := by
          rw [abs_mul, abs_of_pos hd0]
          gcongr
          · exact hh' _
          · exact hC y
          · exact hh' y
  refine (eq_tateLimit hd hC' (g := tateLimit f h d) (B := C / (d - 1) + B) (fun y => ?_)
    (fun y => tateLimit_apply hd hC y) x).symm
  calc |tateLimit f h d y - h' y| = |(tateLimit f h d y - h y) - (h' y - h y)| := by ring_nf
    _ ≤ |tateLimit f h d y - h y| + |h' y - h y| := abs_sub _ _
    _ ≤ C / (d - 1) + B := add_le_add (abs_tateLimit_sub_le hd hC y) (hh' y)

theorem tateLimit_nonneg (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C)
    (hh : ∀ x, 0 ≤ h x) (x : X) : 0 ≤ tateLimit f h d x :=
  ge_of_tendsto' (tendsto_tateLimit hd hC x) fun n =>
    div_nonneg (hh _) (pow_nonneg (zero_lt_one.trans hd).le n)

theorem tateLimit_eq_zero_of_fixed (hd : 1 < d) {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C)
    {x : X} (hx : f x = x) : tateLimit f h d x = 0 := by
  have h1 := tateLimit_apply hd hC x
  rw [hx] at h1
  have : (d - 1) * tateLimit f h d x = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · exact h2

/-- **Subadditivity.** If `f` is additive and `h(x + y) ≤ h(x) + h(y) + C₀`, then the Tate limit
is subadditive. -/
theorem tateLimit_add_le {X : Type*} [Add X] {f : X → X} {h : X → ℝ} {d : ℝ} (hd : 1 < d)
    {C : ℝ} (hC : ∀ x, |h (f x) - d * h x| ≤ C) (hf : ∀ x y, f (x + y) = f x + f y) {C₀ : ℝ}
    (hadd : ∀ x y, h (x + y) ≤ h x + h y + C₀) (x y : X) :
    tateLimit f h d (x + y) ≤ tateLimit f h d x + tateLimit f h d y := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hit : ∀ n : ℕ, f^[n] (x + y) = f^[n] x + f^[n] y := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, hf]
  have hr : 1 / d < 1 := (div_lt_one hd0).mpr hd
  have hzero : Tendsto (fun n : ℕ => C₀ * (1 / d) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul C₀
  have hlim := ((tendsto_tateLimit hd hC x).add (tendsto_tateLimit hd hC y)).add hzero
  rw [add_zero] at hlim
  refine le_of_tendsto_of_tendsto' (tendsto_tateLimit hd hC (x + y)) hlim fun n => ?_
  rw [hit, one_div_pow, mul_one_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (hadd _ _) (pow_nonneg hd0.le n)

end TateLimit

/-! ## 2. Heights of polynomial values over a field -/

namespace FFHeight

open Height AdmissibleAbsValues

section Field

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- **Local to global.** In a field whose admissible absolute values are all nonarchimedean,
a local inequality `max(|y|_v, 1) ≤ ∏ max(|z_j|_v, 1)^{n_j}` at every place gives
`h(y) ≤ ∑ n_j h(z_j)`. -/
theorem logHeight₁_le_sum_of_forall (hK : archAbsVal (K := K) = 0) {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (z : ι → K) (y : K)
    (h : ∀ v ∈ nonarchAbsVal (K := K), max (v y) 1 ≤ ∏ j ∈ s, max (v (z j)) 1 ^ n j) :
    logHeight₁ y ≤ ∑ j ∈ s, (n j : ℝ) * logHeight₁ (z j) := by
  classical
  have hfin : ∀ w : K,
      Function.HasFiniteMulSupport (fun v : nonarchAbsVal (K := K) => max (v.val w) 1) := by
    intro w
    by_cases hw : w = 0
    · have : (fun v : nonarchAbsVal (K := K) => max (v.val w) 1) = fun _ => 1 := by
        funext v; simp [hw]
      rw [this]; exact Function.hasFiniteMulSupport_one
    · refine Set.Finite.subset (hasFiniteMulSupport hw) fun v hv => ?_
      simp only [Function.mem_mulSupport] at hv ⊢
      intro h1; exact hv (by rw [h1, max_self])
  have hmul : mulHeight₁ y ≤ ∏ j ∈ s, mulHeight₁ (z j) ^ n j := by
    simp only [mulHeight₁_eq, hK, Multiset.map_zero, Multiset.prod_zero, one_mul]
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), ∏ j ∈ s, max (v.val (z j)) 1 ^ n j :=
          finprod_le_finprod₀ (hfin y) (fun v => by positivity)
            (Function.HasFiniteMulSupport.prod (fun j => (hfin (z j)).pow (n j)) s)
            (fun v => h v.val v.prop)
      _ = ∏ j ∈ s, ∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z j)) 1 ^ n j :=
          finprod_prod_comm s _ fun j _ => (hfin (z j)).pow (n j)
      _ = ∏ j ∈ s, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (z j)) 1) ^ n j :=
          Finset.prod_congr rfl fun j _ => (finprod_pow (hfin (z j)) (n j)).symm
  rw [logHeight₁_eq_log_mulHeight₁]
  calc Real.log (mulHeight₁ y) ≤ Real.log (∏ j ∈ s, mulHeight₁ (z j) ^ n j) :=
        Real.log_le_log (mulHeight₁_pos y) hmul
    _ = ∑ j ∈ s, (n j : ℝ) * logHeight₁ (z j) := by
      rw [Real.log_prod (fun j _ => by have := mulHeight₁_pos (z j); positivity)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.log_pow, logHeight₁_eq_log_mulHeight₁]

/-- Upper bound for the height of a polynomial value: `h(∑_{i ≤ D} c_i x^i) ≤ ∑ h(c_i) + D h(x)`. -/
theorem logHeight₁_sum_mul_pow_le (hK : archAbsVal (K := K) = 0) (c : ℕ → K) (D : ℕ) (x : K) :
    logHeight₁ (∑ i ∈ Finset.range (D + 1), c i * x ^ i) ≤
      ∑ i ∈ Finset.range (D + 1), logHeight₁ (c i) + D * logHeight₁ x := by
  classical
  have key := logHeight₁_le_sum_of_forall hK (Finset.insertNone (Finset.range (D + 1)))
    (fun j => j.elim D fun _ => 1) (fun j => j.elim x c)
    (∑ i ∈ Finset.range (D + 1), c i * x ^ i) fun v hv => ?_
  · rw [Finset.sum_insertNone] at key
    simp only [Option.elim, Nat.cast_one, one_mul] at key
    linarith
  · have hna := isNonarchimedean v hv
    rw [Finset.prod_insertNone]
    simp only [Option.elim, pow_one]
    set Mx := max (v x) 1
    set Mc := ∏ i ∈ Finset.range (D + 1), max (v (c i)) 1
    have hMx : 1 ≤ Mx := le_max_right _ _
    have hMc : 1 ≤ Mc := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
    refine max_le ?_ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMx) hMc)
    refine (hna.apply_sum_le_sup Finset.nonempty_range_add_one).trans
      (Finset.sup'_le _ _ fun i hi => ?_)
    rw [map_mul, map_pow, mul_comm]
    have h1 : v x ^ i ≤ Mx ^ D := (pow_le_pow_left₀ (v.nonneg x) (le_max_left _ _) i).trans
      (pow_le_pow_right₀ hMx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    exact mul_le_mul h1 (Finset.le_prod_max_one hi fun i => v (c i)) (v.nonneg _)
      (by positivity)

/-- Lower bound for the height of a polynomial value with leading coefficient `c_D ≠ 0`:
`D h(x) ≤ h(∑_{i ≤ D} c_i x^i) + h(c_D⁻¹) + D ∑_{i < D} h(c_i / c_D)`. -/
theorem le_logHeight₁_sum_mul_pow (hK : archAbsVal (K := K) = 0) (c : ℕ → K) (D : ℕ)
    (hc : c D ≠ 0) (x : K) :
    D * logHeight₁ x ≤ logHeight₁ (∑ i ∈ Finset.range (D + 1), c i * x ^ i) +
      logHeight₁ (c D)⁻¹ + D * ∑ i ∈ Finset.range D, logHeight₁ (c i / c D) := by
  classical
  set P := ∑ i ∈ Finset.range (D + 1), c i * x ^ i
  have key := logHeight₁_le_sum_of_forall hK
    (Finset.insertNone (Finset.insertNone (Finset.range D)))
    (fun j => j.elim 1 fun j' => j'.elim 1 fun _ => D)
    (fun j => j.elim P fun j' => j'.elim (c D)⁻¹ fun i => c i / c D) (x ^ D) fun v hv => ?_
  · rw [logHeight₁_pow] at key
    rw [Finset.sum_insertNone, Finset.sum_insertNone] at key
    simp only [Option.elim, Nat.cast_one, one_mul] at key
    rw [Finset.mul_sum]
    linarith
  · have hna := isNonarchimedean v hv
    rw [Finset.prod_insertNone, Finset.prod_insertNone]
    simp only [Option.elim, pow_one]
    set B := ∏ i ∈ Finset.range D, max (v (c i / c D)) 1
    have hB : 1 ≤ B := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
    have hP1 : 1 ≤ max (v P) 1 := le_max_right _ _
    have hc1 : 1 ≤ max (v (c D)⁻¹) 1 := le_max_right _ _
    have hBD : ∏ i ∈ Finset.range D, max (v (c i / c D)) 1 ^ D = B ^ D := Finset.prod_pow _ _ _
    rw [hBD]
    by_cases hx : v x ≤ B
    · calc max (v (x ^ D)) 1 = max (v x) 1 ^ D := by
            rw [map_pow]
            rcases le_total (v x) 1 with h1 | h1
            · rw [max_eq_right h1, one_pow, max_eq_right (pow_le_one₀ (v.nonneg x) h1)]
            · rw [max_eq_left h1, max_eq_left (one_le_pow₀ h1)]
        _ ≤ B ^ D := pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _)) (max_le hx hB) D
        _ ≤ max (v (c D)⁻¹) 1 * B ^ D := le_mul_of_one_le_left (by positivity) hc1
        _ ≤ max (v P) 1 * (max (v (c D)⁻¹) 1 * B ^ D) :=
            le_mul_of_one_le_left (by positivity) hP1
    · push_neg at hx
      have hx1 : 1 < v x := hB.trans_lt hx
      have hsum : v ((c D)⁻¹ * P) = v (x ^ D) := by
        have heq : (c D)⁻¹ * P = ∑ i ∈ Finset.range (D + 1), (c i / c D) * x ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [div_eq_inv_mul, mul_assoc]
        rw [heq, hna.apply_sum_eq_of_lt (g := fun i => c i / c D * x ^ i)
          (fun a => v.map_neg a) (Finset.self_mem_range_succ D)]
        · rw [div_self hc, one_mul]
        · intro j hj hjD
          have hjD' : j < D := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjD
          rw [div_self hc, one_mul, map_mul, map_pow, map_pow]
          have hbj : v (c j / c D) ≤ B :=
            Finset.le_prod_max_one (Finset.mem_range.mpr hjD') fun i => v (c i / c D)
          calc v (c j / c D) * v x ^ j ≤ B * v x ^ j :=
                mul_le_mul_of_nonneg_right hbj (pow_nonneg (v.nonneg x) j)
            _ < v x * v x ^ j := mul_lt_mul_of_pos_right hx (pow_pos (zero_lt_one.trans hx1) j)
            _ = v x ^ (j + 1) := by ring
            _ ≤ v x ^ D := pow_le_pow_right₀ hx1.le hjD'
      have hxD : max (v (x ^ D)) 1 = v (x ^ D) := by
        rw [map_pow]; exact max_eq_left (one_le_pow₀ hx1.le)
      rw [hxD, ← hsum, map_mul, mul_comm]
      calc v P * v (c D)⁻¹ ≤ max (v P) 1 * max (v (c D)⁻¹) 1 :=
            mul_le_mul (le_max_left _ _) (le_max_left _ _) (v.nonneg _) (by positivity)
        _ ≤ max (v P) 1 * (max (v (c D)⁻¹) 1 * B ^ D) := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)

end Field

/-! ## 3. Polynomial values and the absolute height -/

section Absolute

open TauCeti

variable {k F Kb : Type*} [Field k] [Field F] [Field Kb] [Algebra k F] [Algebra k Kb]
  [Algebra F Kb] [IsScalarTower k F Kb] (hF : IsFunctionField k F) (c : ℝ) (hc : 1 < c)
  [Algebra.IsAlgebraic F Kb]

/-- Elements `x` and `a 0, …, a D` lie in a common finite extension `K` of `F`, with a lift of
`a` to `K` that agrees with `a` on `range (D + 1)`. -/
theorem exists_finiteDimensional_lift (a : ℕ → Kb) (D : ℕ) (x : Kb) :
    ∃ K : IntermediateField F Kb, FiniteDimensional F K ∧ x ∈ K ∧
      ∀ i ∈ Finset.range (D + 1), a i ∈ K := by
  classical
  refine ⟨IntermediateField.adjoin F (insert x ((Finset.range (D + 1)).image a : Set Kb)),
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z,
    IntermediateField.subset_adjoin F _ (Set.mem_insert _ _), fun i hi => ?_⟩
  exact IntermediateField.subset_adjoin F _
    (Set.mem_insert_of_mem _ (by simp only [Finset.coe_image]; exact ⟨i, hi, rfl⟩))

/-- `h(∑_{i ≤ D} c_i x^i) ≤ ∑ h(c_i) + D h(x)` for the absolute height. -/
theorem absLogHeight_sum_mul_pow_le (a : ℕ → Kb) (D : ℕ) (x : Kb) :
    absLogHeight hF c hc (∑ i ∈ Finset.range (D + 1), a i * x ^ i) ≤
      ∑ i ∈ Finset.range (D + 1), absLogHeight hF c hc (a i) + D * absLogHeight hF c hc x := by
  classical
  obtain ⟨K, _, hx, ha⟩ := exists_finiteDimensional_lift (F := F) a D x
  let a' : ℕ → K := fun i => if h : a i ∈ K then ⟨a i, h⟩ else 0
  have ha' : ∀ i ∈ Finset.range (D + 1), ((a' i : K) : Kb) = a i := fun i hi => by
    simp [a', ha i hi]
  let x' : K := ⟨x, hx⟩
  have hsum : (∑ i ∈ Finset.range (D + 1), a i * x ^ i) =
      ((∑ i ∈ Finset.range (D + 1), a' i * x' ^ i : K) : Kb) := by
    show _ = K.val _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow]
    show _ = (a' i : Kb) * x ^ i
    rw [ha' i hi]
  have hpos : (0 : ℝ) < Module.finrank F K := by exact_mod_cast Module.finrank_pos
  have e1 : absLogHeight hF c hc (∑ i ∈ Finset.range (D + 1), a i * x ^ i) =
      ffLogHeight (hF.finite_extension (E := K)) c hc (∑ i ∈ Finset.range (D + 1), a' i * x' ^ i) /
        Module.finrank F K := by
    rw [hsum]; exact absLogHeight_eq hF c hc K _
  have e2 : absLogHeight hF c hc x =
      ffLogHeight (hF.finite_extension (E := K)) c hc x' / Module.finrank F K :=
    absLogHeight_eq hF c hc K x'
  have e3 : ∀ i ∈ Finset.range (D + 1), absLogHeight hF c hc (a i) =
      ffLogHeight (hF.finite_extension (E := K)) c hc (a' i) / Module.finrank F K := fun i hi => by
    rw [← ha' i hi]; exact absLogHeight_eq hF c hc K _
  rw [e1, e2, Finset.sum_congr rfl e3, ← Finset.sum_div, mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact @logHeight₁_sum_mul_pow_le K _ (admissibleAbsValues (hF.finite_extension (E := K)) c hc)
    (archAbsVal_admissibleAbsValues _ c hc) a' D x'

/-- `D h(x) ≤ h(∑_{i ≤ D} c_i x^i) + h(c_D⁻¹) + D ∑_{i<D} h(c_i/c_D)` for the absolute height,
if `c_D ≠ 0`. -/
theorem le_absLogHeight_sum_mul_pow (a : ℕ → Kb) (D : ℕ) (ha : a D ≠ 0) (x : Kb) :
    D * absLogHeight hF c hc x ≤ absLogHeight hF c hc (∑ i ∈ Finset.range (D + 1), a i * x ^ i) +
      absLogHeight hF c hc (a D)⁻¹ +
        D * ∑ i ∈ Finset.range D, absLogHeight hF c hc (a i / a D) := by
  classical
  obtain ⟨K, _, hx, haK⟩ := exists_finiteDimensional_lift (F := F) a D x
  let a' : ℕ → K := fun i => if h : a i ∈ K then ⟨a i, h⟩ else 0
  have ha' : ∀ i ∈ Finset.range (D + 1), ((a' i : K) : Kb) = a i := fun i hi => by
    simp [a', haK i hi]
  let x' : K := ⟨x, hx⟩
  have hD : ((a' D : K) : Kb) = a D := ha' D (Finset.self_mem_range_succ D)
  have ha'D : a' D ≠ 0 := fun h => ha (by rw [← hD, h]; rfl)
  have hsum : (∑ i ∈ Finset.range (D + 1), a i * x ^ i) =
      ((∑ i ∈ Finset.range (D + 1), a' i * x' ^ i : K) : Kb) := by
    show _ = K.val _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, map_pow]
    show _ = (a' i : Kb) * x ^ i
    rw [ha' i hi]
  have hinv : (a D)⁻¹ = (((a' D)⁻¹ : K) : Kb) := by
    rw [IntermediateField.coe_inv, hD]
  have hdiv : ∀ i ∈ Finset.range D, a i / a D = ((a' i / a' D : K) : Kb) := fun i hi => by
    rw [IntermediateField.coe_div, hD,
      ha' i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))]
  have hpos : (0 : ℝ) < Module.finrank F K := by exact_mod_cast Module.finrank_pos
  have e1 : absLogHeight hF c hc (∑ i ∈ Finset.range (D + 1), a i * x ^ i) =
      ffLogHeight (hF.finite_extension (E := K)) c hc (∑ i ∈ Finset.range (D + 1), a' i * x' ^ i) /
        Module.finrank F K := by
    rw [hsum]; exact absLogHeight_eq hF c hc K _
  have e2 : absLogHeight hF c hc x =
      ffLogHeight (hF.finite_extension (E := K)) c hc x' / Module.finrank F K :=
    absLogHeight_eq hF c hc K x'
  have e4 : absLogHeight hF c hc (a D)⁻¹ =
      ffLogHeight (hF.finite_extension (E := K)) c hc (a' D)⁻¹ / Module.finrank F K := by
    rw [hinv]; exact absLogHeight_eq hF c hc K _
  have e3 : ∀ i ∈ Finset.range D, absLogHeight hF c hc (a i / a D) =
      ffLogHeight (hF.finite_extension (E := K)) c hc (a' i / a' D) / Module.finrank F K :=
    fun i hi => by rw [hdiv i hi]; exact absLogHeight_eq hF c hc K _
  rw [e1, e2, e4, Finset.sum_congr rfl e3, ← Finset.sum_div, mul_div_assoc', mul_div_assoc',
    ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact @le_logHeight₁_sum_mul_pow K _ (admissibleAbsValues (hF.finite_extension (E := K)) c hc)
    (archAbsVal_admissibleAbsValues _ c hc) a' D ha'D x'

/-- `h(∑_{i ≤ D} a_i x^i) = D h(x) + O(1)` uniformly in `x`, if `a_D ≠ 0`. -/
theorem exists_abs_absLogHeight_sum_sub_le (a : ℕ → Kb) (D : ℕ) (ha : a D ≠ 0) :
    ∃ C, ∀ x, |absLogHeight hF c hc (∑ i ∈ Finset.range (D + 1), a i * x ^ i) -
      D * absLogHeight hF c hc x| ≤ C := by
  refine ⟨max (∑ i ∈ Finset.range (D + 1), absLogHeight hF c hc (a i))
    (absLogHeight hF c hc (a D)⁻¹ + D * ∑ i ∈ Finset.range D, absLogHeight hF c hc (a i / a D)),
    fun x => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := le_absLogHeight_sum_mul_pow hF c hc a D ha x
    have := le_max_right (∑ i ∈ Finset.range (D + 1), absLogHeight hF c hc (a i))
      (absLogHeight hF c hc (a D)⁻¹ + D * ∑ i ∈ Finset.range D, absLogHeight hF c hc (a i / a D))
    linarith
  · have := absLogHeight_sum_mul_pow_le hF c hc a D x
    have := le_max_left (∑ i ∈ Finset.range (D + 1), absLogHeight hF c hc (a i))
      (absLogHeight hF c hc (a D)⁻¹ + D * ∑ i ∈ Finset.range D, absLogHeight hF c hc (a i / a D))
    linarith

/-- `h(P(x)) ≤ ∑_i h(P_i) + deg P · h(x)`. -/
theorem absLogHeight_eval_le (P : Polynomial Kb) (x : Kb) :
    absLogHeight hF c hc (P.eval x) ≤
      ∑ i ∈ Finset.range (P.natDegree + 1), absLogHeight hF c hc (P.coeff i) +
        P.natDegree * absLogHeight hF c hc x := by
  rw [Polynomial.eval_eq_sum_range]
  exact absLogHeight_sum_mul_pow_le hF c hc P.coeff P.natDegree x

/-- `deg P · h(x) ≤ h(P(x)) + h(lc(P)⁻¹) + deg P · ∑_{i < deg P} h(P_i / lc(P))`. -/
theorem absLogHeight_eval_ge (P : Polynomial Kb) (x : Kb) :
    P.natDegree * absLogHeight hF c hc x ≤ absLogHeight hF c hc (P.eval x) +
      absLogHeight hF c hc P.leadingCoeff⁻¹ +
        P.natDegree * ∑ i ∈ Finset.range P.natDegree,
          absLogHeight hF c hc (P.coeff i / P.leadingCoeff) := by
  by_cases hP : P = 0
  · subst hP
    simp only [Polynomial.natDegree_zero, Nat.cast_zero, zero_mul]
    have h1 := absLogHeight_nonneg hF c hc (Polynomial.eval x (0 : Polynomial Kb))
    have h2 := absLogHeight_nonneg hF c hc (Polynomial.leadingCoeff (0 : Polynomial Kb))⁻¹
    linarith
  · rw [Polynomial.eval_eq_sum_range]
    exact le_absLogHeight_sum_mul_pow hF c hc P.coeff P.natDegree
      (Polynomial.leadingCoeff_ne_zero.mpr hP) x

/-- `h(P(x)) = deg P · h(x) + O(1)`, uniformly in `x`. -/
theorem exists_abs_absLogHeight_eval_sub_le (P : Polynomial Kb) :
    ∃ C, ∀ x, |absLogHeight hF c hc (P.eval x) - P.natDegree * absLogHeight hF c hc x| ≤ C := by
  by_cases hP : P = 0
  · subst hP
    exact ⟨0, fun x => by simp⟩
  · obtain ⟨C, hC⟩ := exists_abs_absLogHeight_sum_sub_le hF c hc P.coeff P.natDegree
      (Polynomial.leadingCoeff_ne_zero.mpr hP)
    exact ⟨C, fun x => by rw [Polynomial.eval_eq_sum_range]; exact hC x⟩

end Absolute

/-! ## 4. Drinfeld modules -/

section Drinfeld

open DenisAxSchanuel WeakZilberPink

variable (Fq : Type*) [Field Fq] [Fintype Fq] (Kb : Type*) [Field Kb] [Algebra (RatFunc Fq) Kb]

variable {Fq Kb}

theorem stdHeight_eq [inst : Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb] (x : Kb) :
    stdHeight Fq Kb x = ratFuncAbsLogHeight Fq Kb x := by
  have h : (((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra :
      Algebra Fq Kb) = inst :=
    Algebra.algebra_ext _ _ fun r => (IsScalarTower.algebraMap_apply Fq (RatFunc Fq) Kb r).symm
  subst h
  rfl

theorem stdHeight_nonneg (x : Kb) : 0 ≤ stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_nonneg _ _ _ x

variable [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem stdHeight_add_le (x y : Kb) :
    stdHeight Fq Kb (x + y) ≤ stdHeight Fq Kb x + stdHeight Fq Kb y := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_add_le _ _ _ x y

theorem stdHeight_neg (x : Kb) : stdHeight Fq Kb (-x) = stdHeight Fq Kb x := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight; exact absLogHeight_neg _ _ _ x

/-- Degree bookkeeping for iterated `q`-composition: if `D i = 0` for `i > r` and `D r ≠ 0`, then
the `k`-fold composite has `addCompPowG Q D k m = 0` for `m > r k` and a nonzero coefficient at
`m = r k`. -/
theorem addCompPowG_degree {C : Type*} [Field C] (Q : ℕ) (hQ : 0 < Q) (D : ℕ → C) (r : ℕ)
    (hD : ∀ i, r < i → D i = 0) (hDr : D r ≠ 0) (k : ℕ) :
    (∀ m, r * k < m → addCompPowG Q D k m = 0) ∧ addCompPowG Q D k (r * k) ≠ 0 := by
  induction k with
  | zero =>
    refine ⟨fun m hm => ?_, ?_⟩
    · simp only [addCompPowG, addIdG, mul_zero] at hm ⊢
      rw [if_neg (by omega)]
    · simp [addCompPowG, addIdG]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have hpow : ∀ i, Q ^ i ≠ 0 := fun i => pow_ne_zero _ hQ.ne'
    refine ⟨fun m hm => ?_, ?_⟩
    · show addCompG Q D (addCompPowG Q D k) m = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : r < i
      · rw [hD i hi, zero_mul]
      · rw [ih0 (m - i) (by rw [Nat.mul_succ] at hm; omega), zero_pow (hpow i), mul_zero]
    · show addCompG Q D (addCompPowG Q D k) (r * (k + 1)) ≠ 0
      unfold addCompG
      rw [Finset.sum_eq_single r]
      · rw [show r * (k + 1) - r = r * k by rw [Nat.mul_succ]; omega]
        exact mul_ne_zero hDr (pow_ne_zero _ ih1)
      · intro i _ hir
        rcases lt_or_gt_of_ne hir with h | h
        · rw [ih0 (r * (k + 1) - i) (by rw [Nat.mul_succ]; omega), zero_pow (hpow i), mul_zero]
        · rw [hD i h, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.mpr (by rw [Nat.mul_succ]; omega)) h

theorem phiAG_degree (φ : DrinfeldData Fq Kb) {a : Polynomial Fq} (ha : a ≠ 0) :
    (∀ m, φ.r * a.natDegree < m → phiAG φ a m = 0) ∧ phiAG φ a (φ.r * a.natDegree) ≠ 0 := by
  have hD : ∀ i, φ.r < i → φ.phiCoeffsG i = 0 := fun i hi => by
    simp only [DrinfeldData.phiCoeffsG, if_neg (show i ≠ 0 by omega)]
    exact φ.κ_supp i (Or.inr hi)
  have hDr : φ.phiCoeffsG φ.r ≠ 0 := by
    simp only [DrinfeldData.phiCoeffsG, if_neg φ.r_pos.ne']
    exact φ.κ_top
  have hdeg := addCompPowG_degree (Fintype.card Fq) Fintype.card_pos φ.phiCoeffsG φ.r hD hDr
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold phiAG
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ a.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    rw [(hdeg k).1 m (lt_of_le_of_lt (Nat.mul_le_mul_left _ hk') hm), mul_zero]
  · unfold phiAG
    rw [Finset.sum_eq_single a.natDegree]
    · refine mul_ne_zero ?_ (hdeg a.natDegree).2
      rw [Ne, map_eq_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective,
        map_eq_zero_iff _ (algebraMap Fq (RatFunc Fq)).injective]
      exact Polynomial.leadingCoeff_ne_zero.mpr ha
    · intro k hk hkn
      have hk' : k < a.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp k hk) hkn
      rw [(hdeg k).1 _ (Nat.mul_lt_mul_of_pos_left hk' φ.r_pos), mul_zero]
    · intro h
      exact absurd (Polynomial.natDegree_mem_support_of_nonzero ha) h

/-- `φ_a(z)` is a polynomial in `z` of degree `q^{r deg a}` with nonzero leading coefficient. -/
theorem exists_phiEval_eq_sum (φ : DrinfeldData Fq Kb) {a : Polynomial Fq} (ha : a ≠ 0) :
    ∃ c : ℕ → Kb, c (Fintype.card Fq ^ (φ.r * a.natDegree)) ≠ 0 ∧ ∀ z : Kb,
      phiEval φ a z = ∑ j ∈ Finset.range (Fintype.card Fq ^ (φ.r * a.natDegree) + 1),
        c j * z ^ j := by
  classical
  set q := Fintype.card Fq
  set M := φ.r * a.natDegree
  obtain ⟨h0, h1⟩ := phiAG_degree φ ha
  have hq : 2 ≤ q := by
    have := Fintype.one_lt_card (α := Fq); omega
  have hinj : Function.Injective (fun m : ℕ => q ^ m) := Nat.pow_right_injective hq
  refine ⟨fun j => ∑ m ∈ Finset.range (M + 1), if q ^ m = j then phiAG φ a m else 0, ?_, ?_⟩
  · dsimp only
    rw [Finset.sum_eq_single M]
    · rw [if_pos rfl]; exact h1
    · intro m _ hm; rw [if_neg fun h => hm (hinj h)]
    · intro h; exact absurd (Finset.self_mem_range_succ M) h
  · intro z
    have hfin : phiEval φ a z = ∑ m ∈ Finset.range (M + 1), phiAG φ a m * z ^ (q ^ m) := by
      unfold phiEval DenisAxSchanuel.evalAdd
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (M + 1)) fun m hm => ?_]
      · rfl
      · rw [Function.mem_support] at hm
        rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
        by_contra hlt
        exact hm (by rw [h0 m (by omega), map_zero, zero_mul])
    rw [hfin]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))))]

/-- `h(φ_a z) = q^{r deg a} h(z) + O(1)`. -/
theorem exists_abs_stdHeight_phiEval_sub_le (φ : DrinfeldData Fq Kb) {a : Polynomial Fq}
    (ha : a ≠ 0) : ∃ C, ∀ z, |stdHeight Fq Kb (phiEval φ a z) -
      (Fintype.card Fq : ℝ) ^ (φ.r * a.natDegree) * stdHeight Fq Kb z| ≤ C := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨c, hc0, hsum⟩ := exists_phiEval_eq_sum φ ha
  obtain ⟨C, hC⟩ := exists_abs_absLogHeight_sum_sub_le (TauCeti.IsFunctionField.ratFunc Fq)
    (Fintype.card Fq) (one_lt_card Fq) c _ hc0
  refine ⟨C, fun z => ?_⟩
  have h := hC z
  rw [← hsum z] at h
  push_cast at h
  exact h

theorem phiEval_add (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) (y z : Kb) :
    phiEval φ a (y + z) = phiEval φ a y + phiEval φ a z := by
  haveI := Invariant.charP_K (Fq := Fq) (K := Kb)
  have h := Invariant.aeval_phiAPoly_add (R := Kb) φ a y z
  simp only [Polynomial.coe_aeval_eq_eval] at h
  have e : ∀ w : Kb, phiEval φ a w = (Invariant.phiAPoly φ a).eval w := fun w =>
    Invariant.evalAdd_phiAG φ a w
  rw [e, e, e, h]

theorem phiEval_zero (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) : phiEval φ a 0 = 0 := by
  have h := phiEval_add φ a 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

theorem phiEval_neg (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) (z : Kb) :
    phiEval φ a (-z) = -phiEval φ a z := by
  have h := phiEval_add φ a (-z) z
  rw [neg_add_cancel, phiEval_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- `evalAdd` of a sequence supported in `[0, N]`, as a finite sum. -/
theorem evalAdd_self_eq_range (Q : ℕ) {c : ℕ → Kb} {N : ℕ} (hc : ∀ i, N < i → c i = 0) (y : Kb) :
    DenisAxSchanuel.evalAdd Q c y = ∑ i ∈ Finset.range (N + 1), c i * y ^ (Q ^ i) := by
  unfold DenisAxSchanuel.evalAdd
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun i hi => ?_]
  · rfl
  · rw [Function.mem_support] at hi
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hi (by rw [hc i (by omega), map_zero, zero_mul])

/-- `φ_T` as `evalAdd` of the coefficients `φ.phiCoeffsG`. -/
theorem phiEval_X_eq (φ : DrinfeldData Fq Kb) (z : Kb) :
    phiEval φ Polynomial.X z = DenisAxSchanuel.evalAdd (Fintype.card Fq) φ.phiCoeffsG z := by
  have h1 : phiAG φ Polynomial.X = addCompPowG (Fintype.card Fq) φ.phiCoeffsG 1 := by
    funext m
    simp [phiAG, Polynomial.support_X]
  have h2 := Columns.evalAdd_addCompPowG (Ω := Kb) φ 1 z
  rw [Function.iterate_one] at h2
  show DenisAxSchanuel.evalAdd _ (phiAG φ Polynomial.X) z = _
  rw [h1, h2]

/-- `φ_a(z) = ∑_k a_k φ_T^{∘k}(z)`. -/
theorem phiEval_eq_sum_iterate (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) (z : Kb) :
    phiEval φ a z = ∑ k ∈ a.support,
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
        (phiEval φ Polynomial.X)^[k] z := by
  classical
  set N := a.natDegree * φ.r
  have hD : ∀ k ∈ a.support, ∀ m, N < m →
      addCompPowG (Fintype.card Fq) φ.phiCoeffsG k m = 0 := fun k hk m hm =>
    Invariant.addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ φ.r
      (fun m hm => Invariant.phiCoeffsG_eq_zero_of_lt φ hm) k m
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_mem_supp k hk)) hm)
  have hA : ∀ m, N < m → phiAG φ a m = 0 := fun m hm => Invariant.phiAG_eq_zero_of_lt φ a hm
  have hT : (phiEval φ Polynomial.X) = fun w =>
      DenisAxSchanuel.evalAdd (Fintype.card Fq) φ.phiCoeffsG w := funext (phiEval_X_eq φ)
  show DenisAxSchanuel.evalAdd _ (phiAG φ a) z = _
  rw [evalAdd_self_eq_range _ hA, hT]
  have hR : ∀ k ∈ a.support,
      (fun w => DenisAxSchanuel.evalAdd (Fintype.card Fq) φ.phiCoeffsG w)^[k] z =
        ∑ m ∈ Finset.range (N + 1),
          addCompPowG (Fintype.card Fq) φ.phiCoeffsG k m * z ^ (Fintype.card Fq ^ m) :=
    fun k hk => by
      rw [← Columns.evalAdd_addCompPowG (Ω := Kb) φ, evalAdd_self_eq_range _ (hD k hk)]
  calc ∑ m ∈ Finset.range (N + 1), phiAG φ a m * z ^ (Fintype.card Fq ^ m)
      = ∑ m ∈ Finset.range (N + 1), ∑ k ∈ a.support,
          algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
            (addCompPowG (Fintype.card Fq) φ.phiCoeffsG k m * z ^ (Fintype.card Fq ^ m)) := by
        simp only [phiAG, Finset.sum_mul, mul_assoc]
    _ = _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k hk => by rw [hR k hk, Finset.mul_sum]

/-- `φ_T` commutes with the scalars `𝔽_q`. -/
theorem phiEval_X_smul (φ : DrinfeldData Fq Kb) (c : Fq) (y : Kb) :
    phiEval φ Polynomial.X (algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c) * y) =
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c) * phiEval φ Polynomial.X y := by
  have hφ : ∀ m, φ.r < m → φ.phiCoeffsG m = 0 := fun m hm =>
    Invariant.phiCoeffsG_eq_zero_of_lt φ hm
  rw [phiEval_X_eq, phiEval_X_eq, evalAdd_self_eq_range _ hφ, evalAdd_self_eq_range _ hφ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, ← map_pow, ← map_pow, FiniteField.pow_card_pow]
  ring

/-- `φ_a ∘ φ_T = φ_T ∘ φ_a`. -/
theorem phiEval_X_comm (φ : DrinfeldData Fq Kb) (a : Polynomial Fq) (z : Kb) :
    phiEval φ a (phiEval φ Polynomial.X z) = phiEval φ Polynomial.X (phiEval φ a z) := by
  let T : Kb →+ Kb := AddMonoidHom.mk' (phiEval φ Polynomial.X) (phiEval_add φ Polynomial.X)
  rw [phiEval_eq_sum_iterate φ a (phiEval φ Polynomial.X z), phiEval_eq_sum_iterate φ a z]
  show _ = T _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = phiEval φ Polynomial.X _
  rw [phiEval_X_smul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- **`ĥ = h + O(1)`.** -/
theorem exists_abs_canHeight_sub_stdHeight_le (φ : DrinfeldData Fq Kb) :
    ∃ C, ∀ z, |canHeight φ z - stdHeight Fq Kb z| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_sub_le φ (Polynomial.X_ne_zero (R := Fq))
  rw [Polynomial.natDegree_X, mul_one] at hC
  have hd : (1 : ℝ) < (Fintype.card Fq : ℝ) ^ φ.r := one_lt_pow₀ (one_lt_card Fq) φ.r_pos.ne'
  exact ⟨C / ((Fintype.card Fq : ℝ) ^ φ.r - 1), fun z => TateLimit.abs_tateLimit_sub_le hd hC z⟩

/-- `h(φ_T z) = q^r h(z) + O(1)`. -/
theorem exists_abs_stdHeight_phiEval_X_sub_le (φ : DrinfeldData Fq Kb) :
    ∃ C, ∀ z, |stdHeight Fq Kb (phiEval φ Polynomial.X z) -
      (Fintype.card Fq : ℝ) ^ φ.r * stdHeight Fq Kb z| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_sub_le φ (Polynomial.X_ne_zero (R := Fq))
  rw [Polynomial.natDegree_X, mul_one] at hC
  exact ⟨C, hC⟩

theorem one_lt_card_pow_r (φ : DrinfeldData Fq Kb) : (1 : ℝ) < (Fintype.card Fq : ℝ) ^ φ.r :=
  one_lt_pow₀ (one_lt_card Fq) φ.r_pos.ne'

/-- **Functional equation** `ĥ(φ_a z) = q^{r deg a} ĥ(z)` for `a ≠ 0`. -/
theorem canHeight_phi (φ : DrinfeldData Fq Kb) {a : Polynomial Fq} (ha : a ≠ 0) (z : Kb) :
    canHeight φ (phiEval φ a z) = (Fintype.card Fq : ℝ) ^ (φ.r * a.natDegree) * canHeight φ z := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  obtain ⟨C', hC'⟩ := exists_abs_stdHeight_phiEval_sub_le φ ha
  exact TateLimit.tateLimit_semiconj (one_lt_card_pow_r φ) hC (phiEval_X_comm φ a)
    (pow_pos (by exact_mod_cast Fintype.card_pos) _) hC' z

theorem canHeight_phi_X (φ : DrinfeldData Fq Kb) (z : Kb) :
    canHeight φ (phiEval φ Polynomial.X z) = (Fintype.card Fq : ℝ) ^ φ.r * canHeight φ z := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  exact TateLimit.tateLimit_apply (one_lt_card_pow_r φ) hC z

/-- **Uniqueness.** `ĥ_φ` is the only function with `ĥ - h` bounded and `ĥ ∘ φ_T = q^r ĥ`. -/
theorem eq_canHeight (φ : DrinfeldData Fq Kb) {g : Kb → ℝ} {B : ℝ}
    (hg : ∀ z, |g z - stdHeight Fq Kb z| ≤ B)
    (hgT : ∀ z, g (phiEval φ Polynomial.X z) = (Fintype.card Fq : ℝ) ^ φ.r * g z) (z : Kb) :
    g z = canHeight φ z := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  exact TateLimit.eq_tateLimit (one_lt_card_pow_r φ) hC hg hgT z

theorem canHeight_nonneg (φ : DrinfeldData Fq Kb) (z : Kb) : 0 ≤ canHeight φ z := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  exact TateLimit.tateLimit_nonneg (one_lt_card_pow_r φ) hC stdHeight_nonneg z

@[simp] theorem canHeight_zero (φ : DrinfeldData Fq Kb) : canHeight φ 0 = 0 := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  exact TateLimit.tateLimit_eq_zero_of_fixed (one_lt_card_pow_r φ) hC (phiEval_zero φ _)

@[simp] theorem canHeight_neg (φ : DrinfeldData Fq Kb) (z : Kb) :
    canHeight φ (-z) = canHeight φ z := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  have h := TateLimit.tateLimit_semiconj (one_lt_card_pow_r φ) hC (u := fun w => -w)
    (fun w => (phiEval_neg φ Polynomial.X w).symm) (e := 1) (C' := 0) one_pos
    (fun w => by simp [stdHeight_neg]) z
  rw [one_mul] at h
  exact h

/-- **Triangle inequality** `ĥ(y + z) ≤ ĥ(y) + ĥ(z)`. -/
theorem canHeight_add_le (φ : DrinfeldData Fq Kb) (y z : Kb) :
    canHeight φ (y + z) ≤ canHeight φ y + canHeight φ z := by
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_phiEval_X_sub_le φ
  exact TateLimit.tateLimit_add_le (one_lt_card_pow_r φ) hC (phiEval_add φ Polynomial.X)
    (C₀ := 0) (fun x y => by rw [add_zero]; exact stdHeight_add_le x y) y z

theorem canHeight_sub_le (φ : DrinfeldData Fq Kb) (y z : Kb) :
    canHeight φ (y - z) ≤ canHeight φ y + canHeight φ z := by
  rw [sub_eq_add_neg, ← canHeight_neg φ z]
  exact canHeight_add_le φ y (-z)

theorem canHeight_sum_le (φ : DrinfeldData Fq Kb) {ι : Type*} (s : Finset ι) (z : ι → Kb) :
    canHeight φ (∑ i ∈ s, z i) ≤ ∑ i ∈ s, canHeight φ (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (canHeight_add_le φ _ _).trans (by linarith)

/-! ### Products -/

/-- The canonical height `ĥ_G(x) = ∑_i ĥ_{φ_i}(x_i)` on `G = φ_1 × ⋯ × φ_n`. -/
noncomputable def canHeightProd {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (x : Fin n → Kb) : ℝ :=
  ∑ i, canHeight (φ i) (x i)

theorem exists_abs_canHeightProd_sub_le {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) :
    ∃ C, ∀ x : Fin n → Kb, |canHeightProd φ x - ∑ i, stdHeight Fq Kb (x i)| ≤ C := by
  choose C hC using fun i => exists_abs_canHeight_sub_stdHeight_le (φ i)
  refine ⟨∑ i, C i, fun x => ?_⟩
  unfold canHeightProd
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hC i (x i))

theorem canHeightProd_phi {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) {a : Polynomial Fq}
    (ha : a ≠ 0) (x : Fin n → Kb) :
    canHeightProd φ (fun i => phiEval (φ i) a (x i)) =
      ∑ i, (Fintype.card Fq : ℝ) ^ ((φ i).r * a.natDegree) * canHeight (φ i) (x i) := by
  unfold canHeightProd
  exact Finset.sum_congr rfl fun i _ => canHeight_phi (φ i) ha (x i)

theorem canHeightProd_nonneg {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (x : Fin n → Kb) :
    0 ≤ canHeightProd φ x := by
  exact Finset.sum_nonneg fun i _ => canHeight_nonneg (φ i) (x i)

theorem canHeightProd_add_le {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (x y : Fin n → Kb) :
    canHeightProd φ (x + y) ≤ canHeightProd φ x + canHeightProd φ y := by
  unfold canHeightProd
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => canHeight_add_le (φ i) (x i) (y i)

theorem canHeightProd_eq_zero_iff {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (x : Fin n → Kb) :
    canHeightProd φ x = 0 ↔ ∀ i, canHeight (φ i) (x i) = 0 := by
  unfold canHeightProd
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => canHeight_nonneg (φ i) (x i)]
  simp

/-- For `G : ProdModule Fq Kb`, `ĥ_G(Φ_a x) = ∑_i q^{r_i deg a} ĥ_{φ_i}(x_i)` (`a ≠ 0`). -/
theorem canHeightProd_Phi (G : ProdModule Fq Kb) {a : Polynomial Fq} (ha : a ≠ 0)
    (x : Fin G.n → Kb) :
    canHeightProd G.φ (G.Phi Kb a x) =
      ∑ i, (Fintype.card Fq : ℝ) ^ ((G.φ i).r * a.natDegree) * canHeight (G.φ i) (x i) := by
  exact canHeightProd_phi G.φ ha x

end Drinfeld

end FFHeight

end ZilberPink.Infra
