module

public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Substituting an additive polynomial into Hahn series with exponents in `ℤ[1/q]`

Task ZL-19 (`opus-zpl-f5d`), for `EX_tsmul` (`Proofs/Sec5HahnTheta.lean`).

Let `R` be a field of characteristic `p`, `q = p^w`, and let `P = ∑_{j ≤ d} a_j Y^{q^j}` be an
additive polynomial with `a_d ≠ 0`, given through its Frobenius twists `b k j = a_j^{q^k}`
(`k ∈ ℤ`). For `k ∈ ℤ` put `Q_k = P(Y)^{q^k} = ∑_j b k j Y^{q^{k+j}}` (a finite sum), and for
`e = n / q^K` put `Z_e = Q_{-K}^n` (`= P(Y)^e`). On the subring `A` of Hahn series whose exponents
are sums of a bounded number of powers `q^k` (`k ∈ ℤ`), the substitution
`σ(∑ c_e Y^e) = ∑ c_e Z_e` is a well defined ring homomorphism (`sigmaHom`) with
`deg σ(S) = q^d deg S` (`ee_sigma`).

Summability (`fam`): a fixed exponent `f` is a sum of at most `B` powers `q^{k'}` with
`k' > t - B` whenever `f q^{-t} ∈ ℤ` (`carry_lt`, carries), and the exponents of `Z_e`
for `e = ∑ q^k` are the sums `∑ q^{k + j_k}`, `0 ≤ j_k ≤ d`. Hence only finitely many `e`
contribute to `f`. The union of the supports lies in the `B`-fold sums of the reverse well-ordered
set `{0} ∪ {q^k ≤ M}`.

No `sorry`.
-/

namespace ZilberPinkLowDim.HahnSubst

open HahnSeries OrderDual
open scoped Pointwise

noncomputable section

variable {R : Type*} [Field R]

/-! ### Carries -/

/-- **Carries.** If `q ≥ 2`, `0 ∈ m` and `q^t ∣ ∑_{a ∈ m} q^a`, then `t < #m`. -/
theorem carry_lt (q : ℕ) (hq : 2 ≤ q) :
    ∀ (n : ℕ) (m : Multiset ℕ), Multiset.card m = n → (0 : ℕ) ∈ m → ∀ t : ℕ,
      q ^ t ∣ (m.map fun a => q ^ a).sum → t < n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m hm h0 t ht
  have hn : 0 < n := by
    rw [← hm]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨0, h0⟩
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact hn
  -- split off the zeros
  set c := m.count 0 with hc
  set m' := m.filter (fun a => a ≠ 0) with hm'
  have hsplit : m = Multiset.replicate c 0 + m' := by
    rw [hm', hc]
    ext a
    by_cases ha : a = 0
    · subst ha; simp
    · simp [Multiset.count_filter, Multiset.count_replicate, ha, Ne.symm ha]
  have hc0 : 0 < c := Multiset.count_pos.mpr h0
  have hsum : (m.map fun a => q ^ a).sum = c + (m'.map fun a => q ^ a).sum := by
    rw [hsplit, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
    simp
  have hm'q : q ∣ (m'.map fun a => q ^ a).sum := by
    refine Multiset.dvd_sum fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have : a ≠ 0 := (Multiset.mem_filter.mp ha).2
    exact dvd_pow_self q this
  have hqc : q ∣ c := by
    have h1 : q ∣ (m.map fun a => q ^ a).sum := (dvd_pow_self q htpos.ne').trans ht
    rw [hsum] at h1
    exact (Nat.dvd_add_left hm'q).mp h1
  obtain ⟨c', hc'⟩ := hqc
  have hc'0 : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · rw [h, mul_zero] at hc'; omega
    · exact h
  -- the reduced multiset
  set m2 := Multiset.replicate c' 0 + m'.map (fun a => a - 1) with hm2
  have hsum2 : (m.map fun a => q ^ a).sum = q * (m2.map fun a => q ^ a).sum := by
    rw [hsum, hm2, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
      Multiset.sum_replicate, Multiset.map_map, mul_add, hc']
    simp only [pow_zero, smul_eq_mul, mul_one]
    congr 1
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    have : a ≠ 0 := (Multiset.mem_filter.mp ha).2
    simp only [Function.comp_apply]
    rw [← pow_succ']
    congr 1
    omega
  have hcard2 : Multiset.card m2 < n := by
    rw [hm2, Multiset.card_add, Multiset.card_replicate, Multiset.card_map, ← hm, hsplit,
      Multiset.card_add, Multiset.card_replicate]
    have : c' < c := by
      rw [hc']
      have : 2 * c' ≤ q * c' := Nat.mul_le_mul_right _ hq
      omega
    omega
  have hdvd2 : q ^ (t - 1) ∣ (m2.map fun a => q ^ a).sum := by
    rw [hsum2] at ht
    have hq0 : 0 < q := by omega
    have : q ^ t = q * q ^ (t - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this] at ht
    exact (Nat.mul_dvd_mul_iff_left hq0).mp ht
  have h02 : (0 : ℕ) ∈ m2 := by
    rw [hm2]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨hc'0.ne', rfl⟩))
  have := ih _ hcard2 m2 rfl h02 (t - 1) hdvd2
  omega

/-! ### The data -/

variable (p : ℕ) [Fact p.Prime] [CharP R p]

instance charP_hahn : CharP (HahnSeries ℚᵒᵈ R) p :=
  charP_of_injective_algebraMap (R := R) (A := HahnSeries ℚᵒᵈ R)
    (by
      intro x y h
      exact HahnSeries.C_injective h) p

/-- The data of the substitution `Y ↦ P(Y)`: `q = p^w`, `b k j = a_j^{q^k}`, `a_d ≠ 0`. -/
structure Data (R : Type*) [Field R] (p : ℕ) where
  w : ℕ
  hw : 0 < w
  d : ℕ
  b : ℤ → ℕ → R
  hb : ∀ k j, b (k + 1) j = b k j ^ (p ^ w)
  hbd : ∀ k, b k d ≠ 0

variable {p}
variable (D : Data R p)

/-- `q` as a rational number. -/
def qq : ℚ := ((p ^ D.w : ℕ) : ℚ)

theorem two_le_q : 2 ≤ p ^ D.w := by
  have hp := (Fact.out : p.Prime).two_le
  calc 2 ≤ p := hp
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ D.w := Nat.pow_le_pow_right (by omega) D.hw

theorem one_lt_qq : (1 : ℚ) < qq D := by
  unfold qq
  exact_mod_cast (by have := two_le_q D; omega : 1 < p ^ D.w)

theorem qq_pos : (0 : ℚ) < qq D := zero_lt_one.trans (one_lt_qq D)

theorem qq_zpow_injective : Function.Injective fun k : ℤ => qq D ^ k :=
  zpow_right_injective₀ (qq_pos D) (one_lt_qq D).ne'

theorem qq_zpow_lt_iff {k l : ℤ} : qq D ^ k < qq D ^ l ↔ k < l :=
  zpow_lt_zpow_iff_right₀ (one_lt_qq D)

theorem qq_zpow_le_iff {k l : ℤ} : qq D ^ k ≤ qq D ^ l ↔ k ≤ l :=
  zpow_le_zpow_iff_right₀ (one_lt_qq D)

/-- `Q_k = P(Y)^{q^k} = ∑_{j ≤ d} b k j Y^{q^{k+j}}`. -/
def Q (k : ℤ) : HahnSeries ℚᵒᵈ R :=
  ∑ j ∈ Finset.range (D.d + 1), single (toDual (qq D ^ (k + j))) (D.b k j)

theorem Q_pow (k : ℤ) : Q D k ^ (p ^ D.w) = Q D (k + 1) := by
  unfold Q
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_pow, D.hb]
  have : (p ^ D.w) • toDual (qq D ^ (k + j)) = toDual (qq D ^ (k + 1 + j)) := by
    rw [show (p ^ D.w) • toDual (qq D ^ (k + j)) = toDual ((p ^ D.w : ℕ) * qq D ^ (k + j)) from by
      rw [← nsmul_eq_mul]; rfl]
    apply congrArg toDual
    change qq D * _ = _
    rw [show k + 1 + (j : ℤ) = (k + j) + 1 by ring, zpow_add_one₀ (qq_pos D).ne', mul_comm]
  rw [this]

theorem Q_pow_iter (k : ℤ) (m : ℕ) : Q D k ^ ((p ^ D.w) ^ m) = Q D (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, Q_pow]
    congr 1
    push_cast; ring

theorem qq_eq : ((p : ℚ) ^ D.w) = qq D := by simp [qq]

/-- `e` has the form `n / q^K`. -/
def HasRep (e : ℚ) : Prop := ∃ K n : ℕ, e = n / qq D ^ K

/-- `Z_e = P(Y)^e` for `e = n / q^K` (`0` otherwise). -/
def Z (e : ℚ) : HahnSeries ℚᵒᵈ R :=
  open Classical in
  if h : HasRep D e then Q D (-(h.choose : ℤ)) ^ h.choose_spec.choose else 0

theorem Q_pow_rep (K n K' : ℕ) :
    Q D (-(K : ℤ)) ^ n = Q D (-((K + K' : ℕ) : ℤ)) ^ ((p ^ D.w) ^ K' * n) := by
  rw [pow_mul, Q_pow_iter]
  congr 2
  push_cast; ring

theorem Z_eq {e : ℚ} {K n : ℕ} (he : e = n / qq D ^ K) : Z D e = Q D (-(K : ℤ)) ^ n := by
  have h : HasRep D e := ⟨K, n, he⟩
  unfold Z
  rw [dif_pos h]
  set K0 := h.choose
  set n0 := h.choose_spec.choose
  have he0 : e = n0 / qq D ^ K0 := h.choose_spec.choose_spec
  rw [Q_pow_rep D K0 n0 K, Q_pow_rep D K n K0, add_comm K0 K]
  congr 1
  have hq0 : qq D ≠ 0 := (qq_pos D).ne'
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [qq_eq]
  have h1 := he0.symm.trans he
  field_simp at h1
  linear_combination h1

theorem Z_zero : Z D 0 = 1 := by
  rw [Z_eq D (K := 0) (n := 0) (by simp)]
  simp

theorem hasRep_add {e e' : ℚ} (h : HasRep D e) (h' : HasRep D e') : HasRep D (e + e') := by
  obtain ⟨K, n, rfl⟩ := h
  obtain ⟨K', n', rfl⟩ := h'
  refine ⟨K + K', (p ^ D.w) ^ K' * n + (p ^ D.w) ^ K * n', ?_⟩
  have hq0 : qq D ≠ 0 := (qq_pos D).ne'
  push_cast
  rw [qq_eq, pow_add]
  field_simp

theorem Z_add {e e' : ℚ} (h : HasRep D e) (h' : HasRep D e') : Z D (e + e') = Z D e * Z D e' := by
  obtain ⟨K, n, rfl⟩ := h
  obtain ⟨K', n', rfl⟩ := h'
  have hq0 : qq D ≠ 0 := (qq_pos D).ne'
  have hsum : (n : ℚ) / qq D ^ K + n' / qq D ^ K' =
      (((p ^ D.w) ^ K' * n + (p ^ D.w) ^ K * n' : ℕ) : ℚ) / qq D ^ (K + K') := by
    push_cast
    rw [qq_eq, pow_add]
    field_simp
  rw [Z_eq D hsum, Z_eq D rfl, Z_eq D rfl, pow_add, Q_pow_rep D K n K', Q_pow_rep D K' n' K,
    add_comm K' K]

theorem hasRep_qpow (k : ℤ) : HasRep D (qq D ^ k) := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    refine ⟨0, (p ^ D.w) ^ m, ?_⟩
    simp [qq]
  · refine ⟨(-k).toNat, 1, ?_⟩
    rw [Nat.cast_one, one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; omega

theorem Z_qpow (k : ℤ) : Z D (qq D ^ k) = Q D k := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Z_eq D (K := 0) (n := (p ^ D.w) ^ m) (by simp [qq]), Q_pow_iter]
    simp
  · rw [Z_eq D (K := (-k).toNat) (n := 1), pow_one]
    · congr 1; omega
    · rw [Nat.cast_one, one_div, ← zpow_natCast, ← zpow_neg]
      congr 1; omega

/-! ### Sums of powers of `q` -/

/-- `∑_{k ∈ s} q^k`. -/
def ssum (s : Multiset ℤ) : ℚ := (s.map fun k => qq D ^ k).sum

/-- Sums of at most `B` powers of `q`. -/
def Sig (B : ℕ) : Set ℚ := {e | ∃ s : Multiset ℤ, Multiset.card s ≤ B ∧ e = ssum D s}

theorem ssum_zero : ssum D 0 = 0 := by simp [ssum]

theorem ssum_cons (k : ℤ) (s : Multiset ℤ) : ssum D (k ::ₘ s) = qq D ^ k + ssum D s := by
  simp [ssum]

theorem ssum_add (s t : Multiset ℤ) : ssum D (s + t) = ssum D s + ssum D t := by
  simp [ssum]

theorem ssum_nonneg (s : Multiset ℤ) : 0 ≤ ssum D s :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (zpow_pos (qq_pos D) k).le

theorem le_ssum {s : Multiset ℤ} {k : ℤ} (hk : k ∈ s) : qq D ^ k ≤ ssum D s := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hk
  rw [ssum_cons]
  linarith [ssum_nonneg D t]

theorem hasRep_ssum (s : Multiset ℤ) : HasRep D (ssum D s) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [ssum_zero]⟩
  | cons k s ih => rw [ssum_cons]; exact hasRep_add D (hasRep_qpow D k) ih

theorem Z_ssum (s : Multiset ℤ) : Z D (ssum D s) = (s.map (Q D)).prod := by
  induction s using Multiset.induction_on with
  | empty => rw [ssum_zero, Z_zero]; simp
  | cons k s ih =>
    rw [ssum_cons, Z_add D (hasRep_qpow D k) (hasRep_ssum D s), Z_qpow, ih, Multiset.map_cons,
      Multiset.prod_cons]

theorem sig_mono {B B' : ℕ} (h : B ≤ B') : Sig D B ⊆ Sig D B' := by
  rintro e ⟨s, hs, rfl⟩
  exact ⟨s, hs.trans h, rfl⟩

theorem zero_mem_sig (B : ℕ) : (0 : ℚ) ∈ Sig D B := ⟨0, by simp, (ssum_zero D).symm⟩

theorem sig_add {B B' : ℕ} {e e' : ℚ} (he : e ∈ Sig D B) (he' : e' ∈ Sig D B') :
    e + e' ∈ Sig D (B + B') := by
  obtain ⟨s, hs, rfl⟩ := he
  obtain ⟨s', hs', rfl⟩ := he'
  exact ⟨s + s', by rw [Multiset.card_add]; omega, (ssum_add D s s').symm⟩

/-! ### Leading terms and supports of `Q_k` and `Z_e` -/

theorem coeff_Q (k : ℤ) (g : ℚᵒᵈ) :
    (Q D k).coeff g = ∑ j ∈ Finset.range (D.d + 1),
      if g = toDual (qq D ^ (k + j)) then D.b k j else 0 := by
  unfold Q
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_single]
  convert rfl

theorem coeff_Q_qpow (k : ℤ) (j : ℕ) (hj : j ≤ D.d) :
    (Q D k).coeff (toDual (qq D ^ (k + j))) = D.b k j := by
  rw [coeff_Q, Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro i _ hij
    rw [if_neg]
    intro h
    have := qq_zpow_injective D (congrArg ofDual h)
    omega
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem mem_support_Q {k : ℤ} {g : ℚᵒᵈ} (hg : g ∈ (Q D k).support) :
    ∃ j : ℕ, j ≤ D.d ∧ g = toDual (qq D ^ (k + j)) := by
  by_contra hc
  push_neg at hc
  apply (HahnSeries.mem_support _ _).mp hg
  rw [coeff_Q]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [if_neg (hc j (by have := Finset.mem_range.mp hj; omega))]

theorem Q_ne_zero (k : ℤ) : Q D k ≠ 0 := by
  intro h
  have := coeff_Q_qpow D k D.d le_rfl
  rw [h, HahnSeries.coeff_zero] at this
  exact D.hbd k this.symm

theorem order_Q (k : ℤ) : (Q D k).order = toDual (qq D ^ (k + D.d)) := by
  refine le_antisymm (order_le_of_coeff_ne_zero ?_) ?_
  · rw [coeff_Q_qpow D k D.d le_rfl]; exact D.hbd k
  · have := coeff_order_eq_zero.not.mpr (Q_ne_zero D k)
    obtain ⟨j, hj, hjg⟩ := mem_support_Q D ((HahnSeries.mem_support _ _).mpr this)
    rw [hjg]
    change qq D ^ (k + j) ≤ qq D ^ (k + D.d)
    rw [qq_zpow_le_iff]
    omega

theorem Z_ssum_ne_zero (s : Multiset ℤ) : Z D (ssum D s) ≠ 0 := by
  rw [Z_ssum]
  exact Multiset.prod_ne_zero (by
    intro h
    obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp h
    exact Q_ne_zero D k hk)

/-- `D = q^d`. -/
def Dq : ℚ := qq D ^ (D.d : ℤ)

theorem order_Z_ssum (s : Multiset ℤ) : (Z D (ssum D s)).order = toDual (Dq D * ssum D s) := by
  induction s using Multiset.induction_on with
  | empty => rw [ssum_zero, Z_zero, mul_zero]; simp
  | cons k s ih =>
    have h1 := Z_ssum_ne_zero D s
    rw [ssum_cons, Z_add D (hasRep_qpow D k) (hasRep_ssum D s), Z_qpow,
      HahnSeries.order_mul (Q_ne_zero D k) h1, order_Q, ih]
    change toDual (qq D ^ (k + D.d) + Dq D * ssum D s) = _
    congr 1
    unfold Dq
    rw [zpow_add₀ (qq_pos D).ne']
    ring

theorem le_of_mem_support_Z {s : Multiset ℤ} {f : ℚᵒᵈ}
    (hf : f ∈ (Z D (ssum D s)).support) : ofDual f ≤ Dq D * ssum D s := by
  have := order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp hf)
  rw [order_Z_ssum] at this
  exact this

theorem coeff_Z_top (s : Multiset ℤ) :
    (Z D (ssum D s)).coeff (toDual (Dq D * ssum D s)) ≠ 0 := by
  rw [← order_Z_ssum]
  exact coeff_order_eq_zero.not.mpr (Z_ssum_ne_zero D s)

/-- The exponents of `Z_e`, `e = ∑_{k ∈ s} q^k`, are the sums `∑ q^{k + j_k}`, `0 ≤ j_k ≤ d`. -/
theorem support_Z_ssum (s : Multiset ℤ) {f : ℚᵒᵈ} (hf : f ∈ (Z D (ssum D s)).support) :
    ∃ s' : Multiset ℤ, Multiset.Rel (fun k k' : ℤ => k ≤ k' ∧ k' ≤ k + (D.d : ℤ)) s s' ∧
      ofDual f = ssum D s' := by
  rw [Z_ssum] at hf
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    refine ⟨0, Multiset.Rel.zero, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero] at hf
    rw [← single_zero_one, support_single_of_ne one_ne_zero, Set.mem_singleton_iff] at hf
    rw [hf, ssum_zero]; rfl
  | cons k s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hf
    obtain ⟨f1, hf1, f2, hf2, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hf)
    obtain ⟨j, hj, rfl⟩ := mem_support_Q D hf1
    obtain ⟨s', hrel, hs'⟩ := ih hf2
    refine ⟨(k + j) ::ₘ s', Multiset.Rel.cons ⟨by omega, by omega⟩ hrel, ?_⟩
    rw [ssum_cons, ← hs']
    rfl

/-! ### Finiteness of the contributions to a fixed exponent -/

theorem rel_card {s s' : Multiset ℤ} {r : ℤ → ℤ → Prop} (h : Multiset.Rel r s s') :
    Multiset.card s = Multiset.card s' :=
  Multiset.card_eq_card_of_rel h

/-- **Lower bound for the exponents of a representation** `f = ∑_{k' ∈ s'} q^{k'}` with
`f q^K ∈ ℕ`. -/
theorem lower_bound {s' : Multiset ℤ} {K n : ℕ} (hf : ssum D s' = n / qq D ^ K) :
    ∀ k' ∈ s', -(K : ℤ) - Multiset.card s' < k' := by
  classical
  intro k' hk'
  have hne : s'.toFinset.Nonempty := ⟨k', Multiset.mem_toFinset.mpr hk'⟩
  set a := s'.toFinset.min' hne with ha
  have ha_le : ∀ k ∈ s', a ≤ k := fun k hk => Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hk)
  have ha_mem : a ∈ s' := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have hcard : 0 < Multiset.card s' := Multiset.card_pos_iff_exists_mem.mpr ⟨k', hk'⟩
  by_cases haK : -(K : ℤ) ≤ a
  · have := ha_le k' hk'; omega
  push_neg at haK
  -- `N = ∑ q^{k - a}` is divisible by `q^{-K - a}`
  set m : Multiset ℕ := s'.map fun k => (k - a).toNat with hm
  have h0 : (0 : ℕ) ∈ m := Multiset.mem_map.mpr ⟨a, ha_mem, by simp⟩
  set t : ℕ := (-(K : ℤ) - a).toNat with ht
  have hN : ((m.map fun x => (p ^ D.w) ^ x).sum : ℚ) = qq D ^ (-a) * ssum D s' := by
    rw [hm, Multiset.map_map, Nat.cast_multiset_sum, Multiset.map_map]
    unfold ssum
    rw [← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun k hk => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [qq_eq, ← zpow_natCast, ← zpow_add₀ (qq_pos D).ne']
    congr 1
    have := ha_le k hk
    omega
  have hdvd : (p ^ D.w) ^ t ∣ (m.map fun x => (p ^ D.w) ^ x).sum := by
    refine ⟨n, ?_⟩
    apply Nat.cast_injective (R := ℚ)
    rw [hN, hf]
    push_cast
    rw [qq_eq]
    have hq0 : qq D ≠ 0 := (qq_pos D).ne'
    have : (t : ℤ) = -(K : ℤ) - a := by omega
    rw [← zpow_natCast (qq D) t, this, ← zpow_natCast (qq D) K]
    rw [show -(K : ℤ) - a = -a + -(K : ℤ) by ring, zpow_add₀ hq0, zpow_neg (qq D) (K : ℤ),
      zpow_natCast]
    field_simp
  have := carry_lt (p ^ D.w) (two_le_q D) _ m rfl h0 t hdvd
  rw [hm, Multiset.card_map] at this
  have := ha_le k' hk'
  omega

theorem ssum_le_of_rel {s s' : Multiset ℤ}
    (h : Multiset.Rel (fun k k' : ℤ => k ≤ k' ∧ k' ≤ k + (D.d : ℤ)) s s') :
    ssum D s ≤ ssum D s' := by
  induction s using Multiset.induction_on generalizing s' with
  | empty =>
    rw [Multiset.rel_zero_left.mp h]
  | cons k s ih =>
    obtain ⟨k', t, hkk', hrel, rfl⟩ := Multiset.rel_cons_left.mp h
    rw [ssum_cons, ssum_cons]
    have := ih hrel
    have : qq D ^ k ≤ qq D ^ k' := (qq_zpow_le_iff D).mpr hkk'.1
    linarith

theorem ssum_eq_nat {s : Multiset ℤ} {L : ℤ} (hL : ∀ k ∈ s, L ≤ k) :
    ssum D s = (((s.map fun k => (p ^ D.w) ^ (k - L).toNat).sum : ℕ) : ℚ) * qq D ^ L := by
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  unfold ssum
  rw [← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun k hk => ?_
  simp only [Function.comp_apply]
  push_cast
  rw [qq_eq, ← zpow_natCast, ← zpow_add₀ (qq_pos D).ne']
  congr 1
  have := hL k hk
  omega

/-- **Only finitely many exponents `e ∈ Σ_B` contribute to a fixed exponent `f`.** -/
theorem finite_contrib (B : ℕ) (f : ℚᵒᵈ) :
    {e : ℚ | e ∈ Sig D B ∧ f ∈ (Z D e).support}.Finite := by
  by_cases hf : ∃ s0 : Multiset ℤ, ofDual f = ssum D s0
  · obtain ⟨s0, hs0⟩ := hf
    obtain ⟨K, n, hKn⟩ := hasRep_ssum D s0
    set L : ℤ := -(K : ℤ) - B - D.d with hL
    set N := ⌊ofDual f / qq D ^ L⌋₊
    refine ((Finset.range (N + 1)).image (fun m : ℕ => (m : ℚ) * qq D ^ L)).finite_toSet.subset ?_
    rintro e ⟨⟨s, hs, rfl⟩, hfe⟩
    obtain ⟨s', hrel, hs'⟩ := support_Z_ssum D s hfe
    have hcard := Multiset.card_eq_card_of_rel hrel
    have hlb := lower_bound D (s' := s') (K := K) (n := n) (by rw [← hs', hs0, hKn])
    have hk : ∀ k ∈ s, L ≤ k := by
      intro k hk
      obtain ⟨k', hk', hkk'⟩ := Multiset.exists_mem_of_rel_of_mem hrel hk
      have := hlb k' hk'
      omega
    have hle : ssum D s ≤ ofDual f := by rw [hs']; exact ssum_le_of_rel D hrel
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨_, ?_, (ssum_eq_nat D hk).symm⟩
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [le_div_iff₀ (zpow_pos (qq_pos D) L), ← ssum_eq_nat D hk]
    exact hle
  · refine Set.finite_empty.subset ?_
    rintro e ⟨⟨s, -, rfl⟩, hfe⟩
    obtain ⟨s', -, hs'⟩ := support_Z_ssum D s hfe
    exact absurd ⟨s', hs'⟩ hf

/-! ### Reverse well-ordering of bounded `Σ_B` -/

/-- `{0} ∪ {q^k ≤ M}`. -/
def Tset (M : ℚ) : Set ℚᵒᵈ := {f | f = toDual 0 ∨ ∃ k : ℤ, f = toDual (qq D ^ k) ∧ qq D ^ k ≤ M}

theorem isPWO_Tset (M : ℚ) : (Tset D M).IsPWO := by
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt M (one_lt_qq D)
  have hsub : Tset D M ⊆ {toDual 0} ∪
      ((fun j : ℕ => toDual (qq D ^ ((K0 : ℤ) - j))) '' Set.univ) := by
    rintro f (rfl | ⟨k, rfl, hk⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨(K0 - k).toNat, trivial, ?_⟩
      have hkK : k < K0 := by
        have : qq D ^ k < qq D ^ (K0 : ℤ) := by rw [zpow_natCast]; linarith
        exact (qq_zpow_lt_iff D).mp this
      simp only
      congr 2
      omega
  refine Set.IsPWO.mono (Set.IsPWO.union (Set.finite_singleton _).isPWO ?_) hsub
  refine Set.IsPWO.image_of_monotone (Set.isPWO_of_wellQuasiOrderedLE _) ?_
  intro j j' hjj'
  change qq D ^ ((K0 : ℤ) - j') ≤ qq D ^ ((K0 : ℤ) - j)
  rw [qq_zpow_le_iff]
  omega

/-- `n`-fold sums of `Tset`. -/
def sumN (M : ℚ) : ℕ → Set ℚᵒᵈ
  | 0 => {0}
  | n + 1 => sumN M n + Tset D M

theorem isPWO_sumN (M : ℚ) : ∀ n, (sumN D M n).IsPWO
  | 0 => (Set.finite_singleton _).isPWO
  | n + 1 => (isPWO_sumN M n).add (isPWO_Tset D M)

theorem mem_sumN (M : ℚ) : ∀ (n : ℕ) (s : Multiset ℤ), Multiset.card s ≤ n →
    (∀ k ∈ s, qq D ^ k ≤ M) → toDual (ssum D s) ∈ sumN D M n
  | 0, s, hs, _ => by
    rw [Multiset.card_eq_zero.mp (Nat.le_zero.mp hs), ssum_zero]
    exact rfl
  | n + 1, s, hs, hM => by
    induction s using Multiset.induction_on with
    | empty =>
      rw [ssum_zero]
      refine Set.mem_add.mpr ⟨0, ?_, toDual 0, Or.inl rfl, by simp⟩
      have := mem_sumN M n 0 (by simp) (by simp)
      rwa [ssum_zero] at this
    | cons k t _ =>
      rw [ssum_cons]
      refine Set.mem_add.mpr ⟨toDual (ssum D t), ?_, toDual (qq D ^ k),
        Or.inr ⟨k, rfl, hM k (Multiset.mem_cons_self _ _)⟩, ?_⟩
      · refine mem_sumN M n t ?_ fun k' hk' => hM k' (Multiset.mem_cons_of_mem hk')
        rw [Multiset.card_cons] at hs; omega
      · change toDual (ssum D t + qq D ^ k) = _
        rw [add_comm]

theorem isPWO_sig (B : ℕ) (M : ℚ) : {f : ℚᵒᵈ | ofDual f ∈ Sig D B ∧ ofDual f ≤ M}.IsPWO := by
  refine (isPWO_sumN D M B).mono ?_
  rintro f ⟨⟨s, hs, hfs⟩, hfM⟩
  have : f = toDual (ssum D s) := by rw [← hfs]; rfl
  rw [this]
  exact mem_sumN D M B s hs fun k hk => (le_ssum D hk).trans (hfs ▸ hfM)

/-! ### The summable family `e ↦ c_e Z_e` and `σ` -/

/-- Exponents are sums of a bounded number of powers of `q`. -/
def InA (S : HahnSeries ℚᵒᵈ R) : Prop := ∃ B, ∀ e ∈ S.support, ofDual e ∈ Sig D B

theorem Dq_pos : 0 < Dq D := zpow_pos (qq_pos D) _

theorem coeff_smul_Z (S : HahnSeries ℚᵒᵈ R) (e g : ℚᵒᵈ) :
    (S.coeff e • Z D (ofDual e)).coeff g = S.coeff e * (Z D (ofDual e)).coeff g := by
  rw [HahnSeries.coeff_smul, smul_eq_mul]

/-- The family `e ↦ c_e Z_e`. -/
def fam (S : HahnSeries ℚᵒᵈ R) (hS : InA D S) : SummableFamily ℚᵒᵈ R ℚᵒᵈ where
  toFun e := S.coeff e • Z D (ofDual e)
  isPWO_iUnion_support' := by
    obtain ⟨B, hB⟩ := hS
    refine (isPWO_sig D B (Dq D * ofDual S.order)).mono ?_
    intro f hf
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hf
    rw [HahnSeries.mem_support, coeff_smul_Z] at he
    have hce : S.coeff e ≠ 0 := left_ne_zero_of_mul he
    have hsupp : f ∈ (Z D (ofDual e)).support :=
      (HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul he)
    obtain ⟨s, hs, hse⟩ := hB e ((HahnSeries.mem_support _ _).mpr hce)
    rw [hse] at hsupp
    obtain ⟨s', hrel, hs'⟩ := support_Z_ssum D s hsupp
    refine ⟨⟨s', by rw [← Multiset.card_eq_card_of_rel hrel]; exact hs, hs'⟩, ?_⟩
    calc ofDual f ≤ Dq D * ssum D s := le_of_mem_support_Z D hsupp
      _ ≤ Dq D * ofDual S.order := by
        refine mul_le_mul_of_nonneg_left ?_ (Dq_pos D).le
        rw [← hse]
        exact order_le_of_coeff_ne_zero hce
  finite_co_support' g := by
    obtain ⟨B, hB⟩ := hS
    refine ((finite_contrib D B g).image toDual).subset ?_
    intro e he
    simp only [Set.mem_setOf_eq, coeff_smul_Z] at he
    exact ⟨ofDual e, ⟨hB e ((HahnSeries.mem_support _ _).mpr (left_ne_zero_of_mul he)),
      (HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul he)⟩, rfl⟩

theorem fam_apply (S : HahnSeries ℚᵒᵈ R) (hS : InA D S) (e : ℚᵒᵈ) :
    fam D S hS e = S.coeff e • Z D (ofDual e) := rfl

/-- **The substitution `σ`** (`0` outside `A`). -/
def sig (S : HahnSeries ℚᵒᵈ R) : HahnSeries ℚᵒᵈ R :=
  open Classical in if h : InA D S then (fam D S h).hsum else 0

theorem coeff_sig (S : HahnSeries ℚᵒᵈ R) (hS : InA D S) (g : ℚᵒᵈ) :
    (sig D S).coeff g = ∑ᶠ e, S.coeff e * (Z D (ofDual e)).coeff g := by
  unfold sig
  rw [dif_pos hS, SummableFamily.coeff_hsum]
  rfl

theorem finite_supp (S : HahnSeries ℚᵒᵈ R) (hS : InA D S) (g : ℚᵒᵈ) :
    (Function.support fun e => S.coeff e * (Z D (ofDual e)).coeff g).Finite := by
  refine ((fam D S hS).finite_co_support g).subset ?_
  intro e he
  simpa [fam_apply, coeff_smul_Z] using he

theorem inA_C (c : R) : InA D (C c) := by
  refine ⟨0, fun e he => ?_⟩
  have : e = 0 := by rw [C_apply] at he; exact support_single_subset he
  rw [this]
  exact zero_mem_sig D 0

theorem sig_C (c : R) : sig D (C c) = C c := by
  ext g
  rw [coeff_sig D _ (inA_C D c), finsum_eq_single _ 0]
  · rw [C_apply, coeff_single_same, ofDual_zero, Z_zero, ← C_apply]
    by_cases hg : g = 0
    · subst hg; simp [C_apply]
    · simp [C_apply, coeff_single_of_ne hg, coeff_one, hg]
  · intro e he
    rw [C_apply, coeff_single_of_ne he, zero_mul]

theorem inA_add {S T : HahnSeries ℚᵒᵈ R} (hS : InA D S) (hT : InA D T) : InA D (S + T) := by
  obtain ⟨B, hB⟩ := hS
  obtain ⟨B', hB'⟩ := hT
  refine ⟨max B B', fun e he => ?_⟩
  rcases HahnSeries.support_add_subset S T he with h | h
  · exact sig_mono D (le_max_left _ _) (hB e h)
  · exact sig_mono D (le_max_right _ _) (hB' e h)

theorem inA_neg {S : HahnSeries ℚᵒᵈ R} (hS : InA D S) : InA D (-S) := by
  obtain ⟨B, hB⟩ := hS
  exact ⟨B, fun e he => hB e (by rwa [support_neg] at he)⟩

theorem inA_mul {S T : HahnSeries ℚᵒᵈ R} (hS : InA D S) (hT : InA D T) : InA D (S * T) := by
  obtain ⟨B, hB⟩ := hS
  obtain ⟨B', hB'⟩ := hT
  refine ⟨B + B', fun e he => ?_⟩
  obtain ⟨e1, h1, e2, h2, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset he)
  exact sig_add D (hB e1 h1) (hB' e2 h2)

theorem sig_add_eq {S T : HahnSeries ℚᵒᵈ R} (hS : InA D S) (hT : InA D T) :
    sig D (S + T) = sig D S + sig D T := by
  ext g
  rw [HahnSeries.coeff_add, coeff_sig D _ hS, coeff_sig D _ hT, coeff_sig D _ (inA_add D hS hT),
    ← finsum_add_distrib (finite_supp D S hS g) (finite_supp D T hT g)]
  refine finsum_congr fun e => ?_
  rw [HahnSeries.coeff_add, add_mul]

theorem Z_mul_of_ne {S T : HahnSeries ℚᵒᵈ R} (hS : InA D S) (hT : InA D T) {e e' : ℚᵒᵈ}
    (he : S.coeff e ≠ 0) (he' : T.coeff e' ≠ 0) :
    Z D (ofDual e) * Z D (ofDual e') = Z D (ofDual (e + e')) := by
  obtain ⟨B, hB⟩ := hS
  obtain ⟨B', hB'⟩ := hT
  obtain ⟨s, -, hs⟩ := hB e ((HahnSeries.mem_support _ _).mpr he)
  obtain ⟨s', -, hs'⟩ := hB' e' ((HahnSeries.mem_support _ _).mpr he')
  rw [ofDual_add, Z_add D (by rw [hs]; exact hasRep_ssum D s) (by rw [hs']; exact hasRep_ssum D s')]

theorem sig_mul_eq {S T : HahnSeries ℚᵒᵈ R} (hS : InA D S) (hT : InA D T) :
    sig D (S * T) = sig D S * sig D T := by
  classical
  have hST := inA_mul D hS hT
  have hR : sig D S * sig D T = ((fam D S hS).mul (fam D T hT)).hsum := by
    rw [SummableFamily.hsum_mul]; unfold sig; rw [dif_pos hS, dif_pos hT]
  rw [hR]
  ext g
  rw [coeff_sig D _ hST, SummableFamily.coeff_hsum]
  set φ : ℚᵒᵈ × ℚᵒᵈ → R := fun x => (((fam D S hS).mul (fam D T hT)) x).coeff g with hφdef
  have hφ : ∀ x : ℚᵒᵈ × ℚᵒᵈ,
      φ x = S.coeff x.1 * T.coeff x.2 * (Z D (ofDual (x.1 + x.2))).coeff g := by
    intro x
    change ((S.coeff x.1 • Z D (ofDual x.1)) * (T.coeff x.2 • Z D (ofDual x.2))).coeff g = _
    rw [smul_mul_smul_comm, HahnSeries.coeff_smul, smul_eq_mul]
    by_cases h1 : S.coeff x.1 = 0
    · simp [h1]
    by_cases h2 : T.coeff x.2 = 0
    · simp [h2]
    rw [Z_mul_of_ne D hS hT h1 h2]
  have hU : (Function.support φ).Finite := ((fam D S hS).mul (fam D T hT)).finite_co_support g
  set U := hU.toFinset with hUdef
  have hmemU : ∀ x, φ x ≠ 0 → x ∈ U := fun x hx => by
    rw [hUdef, Set.Finite.mem_toFinset]; exact hx
  rw [finsum_eq_sum_of_support_subset φ (s := U) (fun x hx => hmemU x hx)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℚᵒᵈ × ℚᵒᵈ => x.1 + x.2)
    (t := U.image fun x => x.1 + x.2) (fun x hx => Finset.mem_image_of_mem _ hx)]
  rw [finsum_eq_sum_of_support_subset _ (s := U.image fun x => x.1 + x.2)]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [HahnSeries.coeff_mul, Finset.sum_mul]
    have h1 : ∑ x ∈ Finset.antidiagonal S.isPWO_support T.isPWO_support f,
        S.coeff x.1 * T.coeff x.2 * (Z D (ofDual f)).coeff g =
        ∑ x ∈ Finset.antidiagonal S.isPWO_support T.isPWO_support f, φ x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hφ, (Finset.mem_antidiagonal.mp hx).2.2]
    rw [h1, ← Finset.sum_filter_ne_zero, ← Finset.sum_filter_ne_zero (s := U.filter _)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, HahnSeries.mem_support]
    constructor
    · rintro ⟨⟨-, -, hx⟩, hφx⟩
      exact ⟨⟨hmemU x hφx, hx⟩, hφx⟩
    · rintro ⟨⟨-, hx⟩, hφx⟩
      rw [hφ] at hφx
      refine ⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul hφx),
        right_ne_zero_of_mul (left_ne_zero_of_mul hφx), hx⟩, ?_⟩
      rw [hφ]; exact hφx
  · intro f hf
    rw [Function.mem_support, HahnSeries.coeff_mul, Finset.sum_mul] at hf
    obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    have hx' := Finset.mem_antidiagonal.mp hx
    have : φ x ≠ 0 := by rw [hφ, hx'.2.2]; exact hx0
    exact Finset.mem_image.mpr ⟨x, hmemU x this, hx'.2.2⟩

/-- **The subring `A`** of Hahn series whose exponents are sums of a bounded number of
powers of `q`. -/
def subA : Subring (HahnSeries ℚᵒᵈ R) where
  carrier := {S | InA D S}
  zero_mem' := ⟨0, fun e he => by simp at he⟩
  one_mem' := by rw [Set.mem_setOf_eq, ← C_one]; exact inA_C D 1
  add_mem' := inA_add D
  neg_mem' := inA_neg D
  mul_mem' := inA_mul D

/-- **`σ : A → k((Y^ℚ))`, `Y ↦ P(Y)`, as a ring homomorphism.** -/
def sigmaHom : subA D →+* HahnSeries ℚᵒᵈ R where
  toFun S := sig D S
  map_one' := by rw [Subring.coe_one, ← C_one, sig_C]
  map_mul' S T := by rw [Subring.coe_mul, sig_mul_eq D S.2 T.2]
  map_zero' := by rw [Subring.coe_zero, ← C_zero, sig_C, C_zero]
  map_add' S T := by rw [Subring.coe_add, sig_add_eq D S.2 T.2]

theorem sigmaHom_apply (S : subA D) : sigmaHom D S = sig D S := rfl

/-! ### Degrees -/

theorem order_sig (S : HahnSeries ℚᵒᵈ R) (hS : InA D S) :
    (sig D S).order = toDual (Dq D * ofDual S.order) := by
  by_cases hS0 : S = 0
  · subst hS0
    rw [← C_zero, sig_C, C_zero, order_zero]
    simp
  set e0 := S.order with he0
  have hc0 : S.coeff e0 ≠ 0 := coeff_order_eq_zero.not.mpr hS0
  obtain ⟨B, hB⟩ := hS
  have hrep : ∀ e, S.coeff e ≠ 0 → ∃ s, ofDual e = ssum D s := fun e he => by
    obtain ⟨s, -, hs⟩ := hB e ((HahnSeries.mem_support _ _).mpr he)
    exact ⟨s, hs⟩
  have hle : ∀ e, S.coeff e ≠ 0 → ofDual e ≤ ofDual e0 := fun e he =>
    order_le_of_coeff_ne_zero he
  have hsupp : ∀ e f, S.coeff e ≠ 0 → (Z D (ofDual e)).coeff f ≠ 0 →
      ofDual f ≤ Dq D * ofDual e := by
    intro e f he hf
    obtain ⟨s, hs⟩ := hrep e he
    rw [hs] at hf ⊢
    exact le_of_mem_support_Z D ((HahnSeries.mem_support _ _).mpr hf)
  have hS' : InA D S := ⟨B, hB⟩
  have hc1 : (sig D S).coeff (toDual (Dq D * ofDual e0)) ≠ 0 := by
    rw [coeff_sig D S hS', finsum_eq_single _ e0]
    · obtain ⟨s, hs⟩ := hrep e0 hc0
      refine mul_ne_zero hc0 ?_
      rw [hs]
      exact coeff_Z_top D s
    · intro e he
      by_cases hce : S.coeff e = 0
      · rw [hce, zero_mul]
      by_contra hne
      have h1 := hsupp e _ hce (right_ne_zero_of_mul hne)
      have h2 : ofDual e < ofDual e0 := lt_of_le_of_ne (hle e hce) (fun h => he (ofDual.injective h))
      have := mul_lt_mul_of_pos_left h2 (Dq_pos D)
      change Dq D * ofDual e0 ≤ Dq D * ofDual e at h1
      linarith
  have hc2 : ∀ f, (sig D S).coeff f ≠ 0 → ofDual f ≤ Dq D * ofDual e0 := by
    intro f hf
    rw [coeff_sig D S hS'] at hf
    obtain ⟨e, he⟩ : ∃ e, S.coeff e * (Z D (ofDual e)).coeff f ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf (finsum_eq_zero_of_forall_eq_zero h)
    exact (hsupp e f (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)).trans
      (mul_le_mul_of_nonneg_left (hle e (left_ne_zero_of_mul he)) (Dq_pos D).le)
  refine le_antisymm (order_le_of_coeff_ne_zero hc1) ?_
  have hne : sig D S ≠ 0 := fun h => hc1 (by rw [h, HahnSeries.coeff_zero])
  exact hc2 _ (coeff_order_eq_zero.not.mpr hne)

theorem ee_sig (S : HahnSeries ℚᵒᵈ R) (hS : InA D S) :
    ofDual (sig D S).order = Dq D * ofDual S.order := by
  rw [order_sig D S hS]; rfl

/-! ### Series supported on the powers `q^k` -/

theorem inA_of_qpow (S : HahnSeries ℚᵒᵈ R)
    (hS : ∀ e ∈ S.support, ∃ k : ℤ, e = toDual (qq D ^ k)) : InA D S := by
  refine ⟨1, fun e he => ?_⟩
  obtain ⟨k, rfl⟩ := hS e he
  exact ⟨{k}, by simp, by simp [ssum]⟩

theorem coeff_sig_qpow (S : HahnSeries ℚᵒᵈ R)
    (hS : ∀ e ∈ S.support, ∃ k : ℤ, e = toDual (qq D ^ k)) (g : ℚᵒᵈ) :
    (sig D S).coeff g = ∑ᶠ k : ℤ, S.coeff (toDual (qq D ^ k)) * (Q D k).coeff g := by
  rw [coeff_sig D S (inA_of_qpow D S hS)]
  have hinj : Function.Injective fun k : ℤ => toDual (qq D ^ k) :=
    fun k l h => qq_zpow_injective D (congrArg ofDual h)
  have h1 : ∑ᶠ k : ℤ, S.coeff (toDual (qq D ^ k)) * (Q D k).coeff g =
      ∑ᶠ k : ℤ, (fun e => S.coeff e * (Z D (ofDual e)).coeff g) (toDual (qq D ^ k)) := by
    refine finsum_congr fun k => ?_
    simp only [ofDual_toDual, Z_qpow]
  rw [h1, ← finsum_mem_range (f := fun e => S.coeff e * (Z D (ofDual e)).coeff g) hinj,
    finsum_mem_inter_support_eq _ _ Set.univ, finsum_mem_univ]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_univ, true_and, Function.mem_support,
    and_iff_right_iff_imp]
  intro he
  obtain ⟨k, rfl⟩ := hS e ((HahnSeries.mem_support _ _).mpr (left_ne_zero_of_mul he))
  exact ⟨k, rfl⟩

theorem coeff_Q_eq (k m : ℤ) :
    (Q D k).coeff (toDual (qq D ^ m)) =
      if 0 ≤ m - k ∧ m - k ≤ D.d then D.b k (m - k).toNat else 0 := by
  split_ifs with h
  · have := coeff_Q_qpow D k (m - k).toNat (by omega)
    rw [show k + ((m - k).toNat : ℤ) = m by omega] at this
    exact this
  · rw [coeff_Q]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    intro hm
    have := qq_zpow_injective D (congrArg ofDual hm)
    have := Finset.mem_range.mp hj
    omega

theorem coeff_Q_not (k : ℤ) (g : ℚᵒᵈ) (hg : ∀ m : ℤ, g ≠ toDual (qq D ^ m)) :
    (Q D k).coeff g = 0 := by
  rw [coeff_Q]
  exact Finset.sum_eq_zero fun j _ => if_neg (hg _)

end

end ZilberPinkLowDim.HahnSubst
