module

public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Inverses in skew Laurent series rings

For `ZilberPinkLowDim.SkewLaurent s` over a commutative ring: orders multiply, a series
`1 - h` with `ord h ≥ 1` is a two-sided unit (geometric series), hence so is every series
`∑_{k ≤ 0} a_k τ^k` with `a_0` a unit. Stability of a coefficient condition under products and
under the geometric series (used for `lem:uniformizer`, second sentence).
Author: `opus-zpl-s9a` (2026-12-26).
-/

namespace ZilberPinkLowDim

noncomputable section

namespace SkewLaurent

open Finset

variable {K : Type*} [CommRing K] {s : RingAut K}

theorem coeff_sum {ι : Type*} (t : Finset ι) (f : ι → SkewLaurent s) (k : ℤ) :
    (∑ i ∈ t, f i).coeff k = ∑ i ∈ t, (f i).coeff k := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [sum_insert ha, sum_insert ha, coeff_add, Pi.add_apply, ih]

theorem OrdGe.mul {a b : ℤ} {f g : SkewLaurent s} (hf : OrdGe a f) (hg : OrdGe b g) :
    OrdGe (a + b) (f * g) := by
  intro m hm
  rw [coeff_mul_eq_sum f g (Bf := -a) (Bg := -b) hf hg m (a := m + b) (b := -a) (by omega) le_rfl]
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

theorem ordGe_one : OrdGe 0 (1 : SkewLaurent s) := by
  intro k hk; have : k ≠ 0 := by omega
  simp [coeff_one, this]

theorem OrdGe.pow {f : SkewLaurent s} (hf : OrdGe 1 f) (n : ℕ) : OrdGe n (f ^ n) := by
  induction n with
  | zero => simpa using ordGe_one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hf
    simpa using this

theorem OrdGe.mono {a b : ℤ} {f : SkewLaurent s} (hf : OrdGe a f) (hba : b ≤ a) : OrdGe b f :=
  fun k hk => hf k (by omega)

theorem OrdGe.sub {a : ℤ} {f g : SkewLaurent s} (hf : OrdGe a f) (hg : OrdGe a g) :
    OrdGe a (f - g) := fun k hk => by simp [hf k hk, hg k hk]

/-- `∑_{n ≥ 0} h^n` for `ord h ≥ 1`. -/
def geom (h : SkewLaurent s) (hh : OrdGe 1 h) : SkewLaurent s :=
  ⟨fun m => ∑ n ∈ range ((-m).toNat + 1), (h ^ n).coeff m, ⟨0, fun k hk => by
    have : (-k).toNat = 0 := by omega
    have hk0 : k ≠ 0 := by omega
    rw [this, sum_range_one, pow_zero, coeff_one]; simp [hk0]⟩⟩

theorem geom_coeff_eq {h : SkewLaurent s} (hh : OrdGe 1 h) (m : ℤ) (N : ℕ) (hN : -m ≤ N) :
    (geom h hh).coeff m = (∑ n ∈ range (N + 1), h ^ n).coeff m := by
  rw [coeff_sum]
  show ∑ n ∈ range ((-m).toNat + 1), (h ^ n).coeff m = _
  apply Finset.sum_subset
  · intro n hn; simp only [mem_range] at hn ⊢; omega
  · intro n hn hn'
    simp only [mem_range] at hn hn'
    exact hh.pow n m (by omega)

theorem geom_sub_ordGe {h : SkewLaurent s} (hh : OrdGe 1 h) (N : ℕ) :
    OrdGe (N + 1) (geom h hh - ∑ n ∈ range (N + 1), h ^ n) := by
  intro k hk
  rw [coeff_sub, Pi.sub_apply, geom_coeff_eq hh k N (by omega), sub_self]

theorem one_sub_mul_geom {h : SkewLaurent s} (hh : OrdGe 1 h) : (1 - h) * geom h hh = 1 := by
  ext m
  set N := (-m).toNat
  have h1h : OrdGe 0 (1 - h) := ordGe_one.sub (hh.mono (by norm_num))
  have hsplit : (1 - h) * geom h hh = (1 - h) * (geom h hh - ∑ n ∈ range (N + 1), h ^ n) +
      (1 - h) * ∑ n ∈ range (N + 1), h ^ n := by rw [← mul_add, sub_add_cancel]
  rw [hsplit, mul_neg_geom_sum, coeff_add, Pi.add_apply,
    (h1h.mul (geom_sub_ordGe hh N)) m (by omega), zero_add, coeff_sub, Pi.sub_apply,
    (hh.pow (N + 1)) m (by push_cast; omega), sub_zero]

theorem geom_mul_one_sub {h : SkewLaurent s} (hh : OrdGe 1 h) : geom h hh * (1 - h) = 1 := by
  ext m
  set N := (-m).toNat
  have h1h : OrdGe 0 (1 - h) := ordGe_one.sub (hh.mono (by norm_num))
  have hsplit : geom h hh * (1 - h) = (geom h hh - ∑ n ∈ range (N + 1), h ^ n) * (1 - h) +
      (∑ n ∈ range (N + 1), h ^ n) * (1 - h) := by rw [← add_mul, sub_add_cancel]
  rw [hsplit, geom_sum_mul_neg, coeff_add, Pi.add_apply,
    ((geom_sub_ordGe hh N).mul h1h) m (by omega), zero_add, coeff_sub, Pi.sub_apply,
    (hh.pow (N + 1)) m (by push_cast; omega), sub_zero]

theorem coeff_C_mul (a : K) (f : SkewLaurent s) (m : ℤ) : (C s a * f).coeff m = a * f.coeff m := by
  rw [C_apply, coeff_single_mul]; simp

theorem coeff_C (a : K) (m : ℤ) : (C s a).coeff m = if m = 0 then a else 0 := by
  rw [C_apply, coeff_single]

/-- `1 - C(c) f`. -/
def oneSubC (c : K) (f : SkewLaurent s) : SkewLaurent s := 1 - C s c * f

theorem ordGe_oneSubC {f : SkewLaurent s} (hf : OrdGe 0 f) {c : K} (hc : c * f.coeff 0 = 1) :
    OrdGe 1 (oneSubC c f) := by
  intro k hk
  rw [oneSubC, coeff_sub, Pi.sub_apply, coeff_C_mul, coeff_one]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hc]
  · simp only [hk0, ite_false]; rw [hf k (by omega)]; simp

/-- A series `f` with `ord f ≥ 0` and `f_0` a unit has the two-sided inverse
`g = (∑_n (1 - c f)^n) c`, with `ord g ≥ 0`. -/
theorem inv_of_ordGe_zero {f : SkewLaurent s} (hf : OrdGe 0 f) {c : K} (hc : c * f.coeff 0 = 1) :
    OrdGe 0 (geom (oneSubC c f) (ordGe_oneSubC hf hc) * C s c) ∧
      f * (geom (oneSubC c f) (ordGe_oneSubC hf hc) * C s c) = 1 ∧
      (geom (oneSubC c f) (ordGe_oneSubC hf hc) * C s c) * f = 1 := by
  have hfc : f.coeff 0 * c = 1 := by rw [mul_comm]; exact hc
  have hh := ordGe_oneSubC hf hc
  set h := oneSubC c f with hdef
  have hcf : C s c * f = 1 - h := by rw [hdef, oneSubC]; abel
  refine ⟨?_, ?_, ?_⟩
  · have hg : OrdGe 0 (geom h hh) := by
      intro k hk
      have hk0 : k ≠ 0 := by omega
      rw [geom_coeff_eq hh k 0 (by omega), sum_range_one, pow_zero, coeff_one]; simp [hk0]
    have hC : OrdGe 0 (C s c) := by
      intro k hk
      have hk0 : k ≠ 0 := by omega
      rw [coeff_C]; simp [hk0]
    simpa using hg.mul hC
  · have hf' : f = C s (f.coeff 0) * (1 - h) := by
      rw [← hcf, ← mul_assoc, ← map_mul, hfc, map_one, one_mul]
    calc f * (geom h hh * C s c) = C s (f.coeff 0) * ((1 - h) * geom h hh) * C s c := by
          conv_lhs => rw [hf']
          simp only [mul_assoc]
      _ = 1 := by rw [one_sub_mul_geom, mul_one, ← map_mul, hfc, map_one]
  · rw [mul_assoc, hcf, geom_mul_one_sub]

/-! ### A coefficient condition stable under products -/

/-- `P_T(f)`: `ord f ≥ 0` and `s^a(f_{-a}) ∈ T` for all `a ≥ 0`. -/
def CoeffIn (T : Subring K) (f : SkewLaurent s) : Prop :=
  OrdGe 0 f ∧ ∀ a : ℕ, (s ^ a) (f.coeff (-(a : ℤ))) ∈ T

variable {T : Subring K}

theorem CoeffIn.add {f g : SkewLaurent s} (hf : CoeffIn T f) (hg : CoeffIn T g) :
    CoeffIn T (f + g) :=
  ⟨fun k hk => by simp [hf.1 k hk, hg.1 k hk], fun a => by
    simpa using T.add_mem (hf.2 a) (hg.2 a)⟩

theorem CoeffIn.neg {f : SkewLaurent s} (hf : CoeffIn T f) : CoeffIn T (-f) :=
  ⟨fun k hk => by simp [hf.1 k hk], fun a => by simpa using T.neg_mem (hf.2 a)⟩

theorem CoeffIn.sub {f g : SkewLaurent s} (hf : CoeffIn T f) (hg : CoeffIn T g) :
    CoeffIn T (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem coeffIn_one : CoeffIn T (1 : SkewLaurent s) :=
  ⟨ordGe_one, fun a => by
    rw [coeff_one]; dsimp only; split_ifs <;> simp [T.one_mem, T.zero_mem]⟩

theorem coeffIn_C {c : K} (hc : c ∈ T) : CoeffIn T (C s c) :=
  ⟨fun k hk => by have hk0 : k ≠ 0 := by omega
                  rw [coeff_C]; simp [hk0], fun a => by
    rw [coeff_C]; split_ifs with h
    · have : a = 0 := by omega
      subst this; simpa using hc
    · simp [T.zero_mem]⟩

theorem CoeffIn.mul (hT : ∀ x ∈ T, s x ∈ T) {f g : SkewLaurent s} (hf : CoeffIn T f)
    (hg : CoeffIn T g) : CoeffIn T (f * g) := by
  have hTn : ∀ n : ℕ, ∀ x ∈ T, (s ^ n) x ∈ T := by
    intro n; induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ', RingAut.mul_apply]; exact hT _ (ih x hx)
  refine ⟨by simpa using hf.1.mul hg.1, fun a => ?_⟩
  rw [coeff_mul_eq_sum f g (Bf := 0) (Bg := 0) (fun k hk => hf.1 k (by omega))
    (fun k hk => hg.1 k (by omega)) (-(a : ℤ)) (a := -(a : ℤ)) (b := 0) (by omega) le_rfl,
    map_sum]
  refine T.sum_mem fun k hk => ?_
  simp only [mem_Icc] at hk
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = -(i : ℤ) := ⟨(-k).toNat, by omega⟩
  have hia : i ≤ a := by omega
  rw [map_mul]
  refine T.mul_mem ?_ ?_
  · have : (s ^ a) (f.coeff (-(i : ℤ))) = (s ^ (a - i)) ((s ^ i) (f.coeff (-(i : ℤ)))) := by
      rw [← RingAut.mul_apply, ← pow_add, Nat.sub_add_cancel hia]
    rw [this]; exact hTn _ _ (hf.2 i)
  · have hidx : -(a : ℤ) - -(i : ℤ) = -((a - i : ℕ) : ℤ) := by push_cast [hia]; ring
    rw [hidx, ← RingAut.mul_apply]
    have : ((s ^ a : RingAut K) * s ^ (-(i : ℤ))) = s ^ (a - i) := by
      rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]; congr 1; push_cast [hia]; ring
    rw [this]; exact hg.2 _

theorem CoeffIn.pow (hT : ∀ x ∈ T, s x ∈ T) {f : SkewLaurent s} (hf : CoeffIn T f) (n : ℕ) :
    CoeffIn T (f ^ n) := by
  induction n with
  | zero => simpa using (coeffIn_one (T := T) (s := s))
  | succ n ih => rw [pow_succ]; exact ih.mul hT hf

theorem CoeffIn.geom (hT : ∀ x ∈ T, s x ∈ T) {h : SkewLaurent s} (hh : OrdGe 1 h)
    (hc : CoeffIn T h) : CoeffIn T (geom h hh) := by
  refine ⟨fun k hk => ?_, fun a => ?_⟩
  · have hk0 : k ≠ 0 := by omega
    rw [geom_coeff_eq hh k 0 (by omega), sum_range_one, pow_zero, coeff_one]; simp [hk0]
  · show (s ^ a) (∑ n ∈ range ((-(-(a : ℤ))).toNat + 1), (h ^ n).coeff (-(a : ℤ))) ∈ T
    rw [map_sum]
    exact T.sum_mem fun n _ => (hc.pow hT n).2 a

end SkewLaurent

end

end ZilberPinkLowDim
