module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Integrality of the Frobenius `τ^h` acting on a field of characteristic `p`

Infrastructure for `frob_integral` (`Infra/FrobCharPoly.lean`). Let `κ` be a field of
characteristic `p`, `Q = p^n`, and `F = {c ∈ κ : c^{Q^h} = c}` (a finite field). Write
`mono c i : y ↦ c y^{Q^i}` in `End(κ, +)`. Let `ρ : A → End(κ, +)` be a ring homomorphism from a
commutative ring whose image commutes with `τ^h = mono 1 h`, and `t ∈ A` with
`ρ(t) = ∑_{j ≤ r} mono (a_j) j`, `a_j ∈ F`, `a_r ≠ 0`, `r > 0`.

Then `τ^h` is integral over `A` (`frob_integral_of_mono`): the `A`-span `N` (through left
multiplication by `ρ`) of the finitely many `mono c i`, `c ∈ F`, `i < r`, contains every
`mono c n` (`c ∈ F`) by left division by `ρ(t)`, so it is stable under left multiplication by
`τ^h`; Cayley-Hamilton for this `A`-linear map on the finitely generated `N`, applied to `1 ∈ N`.

Author: `opus-zpl-f9h` (2026-12-26).
-/

namespace ZilberPinkLowDim.Infra.FrobIntegral

open Polynomial
open scoped Classical

noncomputable section

variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (n : ℕ)

/-- `y ↦ c y^{(p^n)^i}`. -/
def mono (c : κ) (i : ℕ) : AddMonoid.End κ where
  toFun y := c * y ^ ((p ^ n) ^ i)
  map_zero' := by
    rw [zero_pow (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)), mul_zero]
  map_add' y z := by
    rw [← pow_mul, add_pow_char_pow, mul_add]

theorem mono_apply (c : κ) (i : ℕ) (y : κ) : mono p n c i y = c * y ^ ((p ^ n) ^ i) := rfl

theorem mono_mul (c d : κ) (i j : ℕ) :
    mono p n c i * mono p n d j = mono p n (c * d ^ ((p ^ n) ^ i)) (i + j) := by
  refine DFunLike.ext _ _ fun y => ?_
  show c * (d * y ^ ((p ^ n) ^ j)) ^ ((p ^ n) ^ i) = _
  rw [mono_apply, mul_pow, ← pow_mul y, ← pow_add (p ^ n) j i, add_comm j i, mul_assoc]

theorem mono_one_zero : mono p n (1 : κ) 0 = 1 := by
  refine DFunLike.ext _ _ fun y => ?_
  show 1 * y ^ ((p ^ n) ^ 0) = y
  simp

theorem endSum_apply {ι : Type*} (s : Finset ι) (g : ι → AddMonoid.End κ) (y : κ) :
    (∑ i ∈ s, g i) y = ∑ i ∈ s, g i y := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- `F`: `c^{Q^h} = c`. -/
def IsF (h : ℕ) (c : κ) : Prop := c ^ ((p ^ n) ^ h) = c

theorem isF_pow_mul {h : ℕ} {c : κ} (hc : IsF p n h c) (k : ℕ) : c ^ ((p ^ n) ^ (h * k)) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hc]

theorem isF_mul {h : ℕ} {c d : κ} (hc : IsF p n h c) (hd : IsF p n h d) : IsF p n h (c * d) := by
  unfold IsF at *; rw [mul_pow, hc, hd]

theorem isF_pow {h : ℕ} {c : κ} (hc : IsF p n h c) (m : ℕ) : IsF p n h (c ^ m) := by
  unfold IsF at *; rw [← pow_mul, mul_comm, pow_mul, hc]

theorem isF_inv {h : ℕ} {c : κ} (hc : IsF p n h c) : IsF p n h c⁻¹ := by
  unfold IsF at *; rw [inv_pow, hc]

theorem isF_one (h : ℕ) : IsF p n h (1 : κ) := by unfold IsF; rw [one_pow]

/-- The finite set `F`. -/
def Fset (h : ℕ) : Finset κ := ((X ^ ((p ^ n) ^ h) - X : κ[X]).roots.toFinset)

theorem mem_Fset {h : ℕ} (hn : 0 < n) (hh : 0 < h) (c : κ) : c ∈ Fset p n h ↔ IsF p n h c := by
  have hp := (Fact.out : p.Prime)
  have hQ : 1 < (p ^ n) ^ h := Nat.one_lt_pow hh.ne' (Nat.one_lt_pow hn.ne' hp.one_lt)
  have hne : (X ^ ((p ^ n) ^ h) - X : κ[X]) ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hQ]), natDegree_X_pow,
      natDegree_zero] at this
    omega
  rw [Fset, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
  rfl

variable {A : Type*} [CommRing A] (ρ : A →+* AddMonoid.End κ)

/-- `End(κ, +)` as an `A`-module through left multiplication by `ρ`. -/
def EndMod (_ρ : A →+* AddMonoid.End κ) : Type _ := AddMonoid.End κ

instance : AddCommGroup (EndMod ρ) := inferInstanceAs (AddCommGroup (AddMonoid.End κ))

/-- The underlying endomorphism. -/
def toE {ρ : A →+* AddMonoid.End κ} (f : EndMod ρ) : AddMonoid.End κ := f

/-- An endomorphism as an element of `EndMod`. -/
def ofE (f : AddMonoid.End κ) : EndMod ρ := f

@[simp] theorem toE_ofE (f : AddMonoid.End κ) : toE (ofE ρ f) = f := rfl
@[simp] theorem ofE_toE (f : EndMod ρ) : ofE ρ (toE f) = f := rfl
theorem toE_injective : Function.Injective (toE (ρ := ρ)) := fun _ _ h => h
@[simp] theorem toE_add (f g : EndMod ρ) : toE (f + g) = toE f + toE g := rfl
@[simp] theorem toE_sub (f g : EndMod ρ) : toE (f - g) = toE f - toE g := rfl
@[simp] theorem toE_zero : toE (0 : EndMod ρ) = 0 := rfl

instance : Module A (EndMod ρ) where
  smul b f := ofE ρ (ρ b * toE f)
  one_smul f := toE_injective ρ (show ρ 1 * toE f = toE f by rw [map_one, one_mul])
  mul_smul a b f := toE_injective ρ
    (show ρ (a * b) * toE f = ρ a * (ρ b * toE f) by rw [map_mul, mul_assoc])
  smul_zero b := toE_injective ρ (show ρ b * 0 = 0 by rw [mul_zero])
  smul_add b f g := toE_injective ρ
    (show ρ b * (toE f + toE g) = ρ b * toE f + ρ b * toE g by rw [mul_add])
  add_smul a b f := toE_injective ρ
    (show ρ (a + b) * toE f = ρ a * toE f + ρ b * toE f by rw [map_add, add_mul])
  zero_smul f := toE_injective ρ (show ρ 0 * toE f = 0 by rw [map_zero, zero_mul])

@[simp] theorem toE_smul (b : A) (f : EndMod ρ) : toE (b • f) = ρ b * toE f := rfl

@[simp] theorem toE_sum {ι : Type*} (s : Finset ι) (g : ι → EndMod ρ) :
    toE (∑ i ∈ s, g i) = ∑ i ∈ s, toE (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toE_add, ih]

/-- The `A`-span of `mono c i`, `c ∈ F`, `i < r`. -/
def Nspan (h r : ℕ) : Submodule A (EndMod ρ) :=
  Submodule.span A ↑((Finset.range r ×ˢ Fset p n h).image fun ia => ofE ρ (mono p n ia.2 ia.1))

/-- **Division**: every `mono c m`, `c ∈ F`, lies in the span. -/
theorem mono_mem_Nspan (hn : 0 < n) {h r : ℕ} (hh : 0 < h) (hr : 0 < r) (t : A) (a : ℕ → κ)
    (ha : ∀ j, IsF p n h (a j)) (har : a r ≠ 0)
    (ht : ρ t = ∑ j ∈ Finset.range (r + 1), mono p n (a j) j) :
    ∀ m (c : κ), IsF p n h c → ofE ρ (mono p n c m) ∈ Nspan p n ρ h r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro c hc
    by_cases hmr : m < r
    · exact Submodule.subset_span (Finset.mem_image.2 ⟨(m, c), Finset.mem_product.2
        ⟨Finset.mem_range.2 hmr, (mem_Fset p n hn hh c).2 hc⟩, rfl⟩)
    push Not at hmr
    set k := m - r
    set d : κ := (c * (a r)⁻¹) ^ ((p ^ n) ^ ((h - 1) * r))
    have hd : IsF p n h d := isF_pow p n (isF_mul p n hc (isF_inv p n (ha r))) _
    have hdr : a r * d ^ ((p ^ n) ^ r) = c := by
      rw [← pow_mul, ← pow_add, show (h - 1) * r + r = h * r by
        rcases Nat.exists_eq_succ_of_ne_zero hh.ne' with ⟨h', rfl⟩; simp; ring,
        isF_pow_mul p n (isF_mul p n hc (isF_inv p n (ha r))), mul_comm c, ← mul_assoc,
        mul_inv_cancel₀ har, one_mul]
    have hexp : ofE ρ (mono p n c m) = t • ofE ρ (mono p n d k) -
        ∑ j ∈ Finset.range r, ofE ρ (mono p n (a j * d ^ ((p ^ n) ^ j)) (j + k)) := by
      apply toE_injective ρ
      rw [toE_sub, toE_smul, toE_sum, toE_ofE, ht, Finset.sum_mul, Finset.sum_range_succ]
      simp only [toE_ofE, mono_mul]
      rw [hdr, show r + k = m by omega]
      abel
    rw [hexp]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (ih k (by omega) d hd))
      (Submodule.sum_mem _ fun j hj => ih _ (by have := Finset.mem_range.1 hj; omega) _
        (isF_mul p n (ha j) (isF_pow p n hd _)))

/-- **`τ^h` is integral over `A`.** -/
theorem frob_integral_of_mono (hn : 0 < n) {h r : ℕ} (hh : 0 < h) (hr : 0 < r) (t : A)
    (a : ℕ → κ) (ha : ∀ j, IsF p n h (a j)) (har : a r ≠ 0)
    (ht : ρ t = ∑ j ∈ Finset.range (r + 1), mono p n (a j) j)
    (hcomm : ∀ b, Commute (ρ b) (mono p n 1 h)) :
    ∃ f : A[X], f.Monic ∧ f.eval₂ ρ (mono p n 1 h) = 0 := by
  set N := Nspan p n ρ h r
  have hfin : Module.Finite A N := by
    unfold N Nspan
    exact Module.Finite.span_finset _ _
  have hstab : ∀ x ∈ N, ofE ρ (mono p n 1 h * toE x) ∈ N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨i, c⟩, hic, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨-, hc⟩ := Finset.mem_product.1 hic
      have hc' : IsF p n h c := (mem_Fset p n hn hh c).1 hc
      show ofE ρ (mono p n 1 h * mono p n c i) ∈ N
      rw [mono_mul, one_mul, show c ^ ((p ^ n) ^ h) = c from hc']
      exact mono_mem_Nspan p n ρ hn hh hr t a ha har ht _ c hc'
    | zero => rw [toE_zero, mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [toE_add, mul_add]; exact Submodule.add_mem _ hx hy
    | smul b x _ hx =>
      rw [toE_smul, ← mul_assoc, ← (hcomm b).eq, mul_assoc]
      exact Submodule.smul_mem _ b hx
  let L : N →ₗ[A] N :=
    { toFun := fun x => ⟨ofE ρ (mono p n 1 h * toE (x : EndMod ρ)), hstab _ x.2⟩
      map_add' := fun x y => Subtype.ext (toE_injective ρ (by
        show mono p n 1 h * (toE (x : EndMod ρ) + toE (y : EndMod ρ)) = _
        rw [mul_add]; rfl))
      map_smul' := fun b x => Subtype.ext (toE_injective ρ (by
        show mono p n 1 h * (ρ b * toE (x : EndMod ρ)) = ρ b * (mono p n 1 h * toE (x : EndMod ρ))
        rw [← mul_assoc, ← (hcomm b).eq, mul_assoc])) }
  have hLpow : ∀ i (x : N), toE (((L ^ i) x : N) : EndMod ρ) = mono p n 1 h ^ i * toE (x : EndMod ρ) := by
    intro i x
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc, ← ih]
      rfl
  obtain ⟨f, hf, hf0⟩ := LinearMap.exists_monic_and_aeval_eq_zero A L
  refine ⟨f, hf, ?_⟩
  have h1 : ofE ρ 1 ∈ N := by
    rw [← mono_one_zero p n]
    exact mono_mem_Nspan p n ρ hn hh hr t a ha har ht 0 1 (isF_one p n h)
  have := congrArg (fun g : N →ₗ[A] N => toE ((g ⟨ofE ρ 1, h1⟩ : N) : EndMod ρ)) hf0
  simp only [LinearMap.zero_apply, Submodule.coe_zero, toE_zero] at this
  rw [← this, aeval_eq_sum_range, eval₂_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum,
    toE_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, toE_smul, hLpow]
  simp

end

end ZilberPinkLowDim.Infra.FrobIntegral
