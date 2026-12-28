module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Dirichlet's approximation theorem over `F_∞ = 𝔽_q((1/T))`

Infrastructure task T12 (gap item H7) of `goals/full-zilber-pink/INFRA.md`, the pigeonhole step of
zp-doc Lemma `rational` (`research/investigations/INV-20261224-zp-doc-a1811913/notes/zp-proof.tex`).

We model `F_∞ = 𝔽_q((1/T))` as `LaurentSeries Fq` in the uniformizer `x = 1/T`, and
`A = 𝔽_q[T]` inside it through `toFinf : T ↦ x⁻¹` (`Polynomial.aeval`). For `f ∈ F_∞` the
coefficients `f.coeff n` with `n ≤ 0` form the polynomial part and those with `n ≥ 1` the
fractional part, and `|f| = q ^ (-order f)`. So `(f - a).coeff n = 0` for all `n ≤ e` means
`|f - a| ≤ q ^ (-e-1)`.

* `toFinf_coeff`: `(toFinf p).coeff n = p.coeff (-n)` for `n ≤ 0` and `0` for `n > 0`.
* `exists_intPart`: every `f ∈ F_∞` is `a + (fractional part)` with `a ∈ A`.
* `exists_dirichlet`: **Dirichlet over `F_∞`.** For `k` linear forms `L_j(l) = ∑_i u_{j i} l_i`
  on `A^m` with coefficients in `F_∞` and `N, e` with `k e < m (N + 1)`, there is
  `l ∈ A^m \ 0` with `deg l_i ≤ N` and `a ∈ A^k` with `|L_j(l) - a_j| ≤ q ^ (-e-1)` for all `j`.
  In characteristic `p` the fractional-part map is `𝔽_q`-linear, so the pigeonhole principle is
  replaced by a dimension count and there is no loss of constants.
-/

namespace ZilberPink.Infra.Lattice

open Polynomial Module

variable (Fq : Type*) [Field Fq]

/-- The embedding `𝔽_q[T] → F_∞ = 𝔽_q((x))`, `T ↦ x⁻¹`. -/
noncomputable def toFinf : Fq[X] →+* LaurentSeries Fq :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) (1 : Fq))

variable {Fq}

theorem toFinf_coeff (p : Fq[X]) (n : ℤ) :
    (toFinf Fq p).coeff n = if n ≤ 0 then p.coeff (-n).toNat else 0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, HahnSeries.coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial d c =>
    have hm : toFinf Fq (monomial d c) = HahnSeries.single (-(d : ℤ)) c := by
      rw [toFinf, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, HahnSeries.single_pow,
        HahnSeries.C_mul_eq_smul]
      ext n
      simp [HahnSeries.coeff_single]
    rw [hm, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs <;> first | rfl | omega

/-- Every `f ∈ F_∞` has a polynomial part: `a ∈ A` with `(f - a).coeff n = 0` for `n ≤ 0`. -/
theorem exists_intPart (f : LaurentSeries Fq) :
    ∃ a : Fq[X], ∀ n : ℤ, n ≤ 0 → (f - toFinf Fq a).coeff n = 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ n : ℤ, n < -(D : ℤ) → f.coeff n = 0 := by
    by_cases hf : f = 0
    · exact ⟨0, fun n _ => by simp [hf]⟩
    refine ⟨(-f.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
    omega
  refine ⟨∑ d ∈ Finset.range (D + 1), monomial d (f.coeff (-(d : ℤ))), fun n hn => ?_⟩
  rw [HahnSeries.coeff_sub, toFinf_coeff]
  simp only [hn, ↓reduceIte, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [show (-(((-n).toNat : ℕ) : ℤ)) = n by omega, sub_self]
  · rw [hD n (by simp at h; omega), sub_zero]

/-- **Dirichlet's theorem over `F_∞`, fractional-part form.** -/
theorem exists_dirichlet_frac [Fintype Fq] {m k : ℕ} (u : Fin k → Fin m → LaurentSeries Fq)
    (N e : ℕ) (h : k * e < m * (N + 1)) :
    ∃ l : Fin m → Fq[X], l ≠ 0 ∧ (∀ i, (l i).natDegree ≤ N) ∧
      ∀ j : Fin k, ∀ n : ℤ, 1 ≤ n → n ≤ e → (∑ i, toFinf Fq (l i) * u j i).coeff n = 0 := by
  classical
  let Φ : (Fin m → degreeLT Fq (N + 1)) →ₗ[Fq] (Fin k → Fin e → Fq) :=
    { toFun := fun l j t => (∑ i, toFinf Fq (l i : Fq[X]) * u j i).coeff ((t : ℤ) + 1)
      map_add' := by
        intro l l'
        funext j t
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c l
        funext j t
        have hs : ∀ (p : Fq[X]) (g : LaurentSeries Fq),
            (toFinf Fq (c • p) * g) = HahnSeries.C c * (toFinf Fq p * g) := by
          intro p g
          rw [Polynomial.smul_eq_C_mul, map_mul, mul_assoc]
          simp [toFinf]
        show (∑ i, toFinf Fq ((c • l i : degreeLT Fq (N + 1)) : Fq[X]) * u j i).coeff ((t : ℤ) + 1)
          = c * (∑ i, toFinf Fq (l i : Fq[X]) * u j i).coeff ((t : ℤ) + 1)
        simp only [Submodule.coe_smul, hs, HahnSeries.C_mul_eq_smul, ← Finset.smul_sum,
          HahnSeries.coeff_smul, smul_eq_mul] }
  have : Module.Finite Fq (degreeLT Fq (N + 1)) :=
    Module.Finite.equiv (degreeLTEquiv Fq (N + 1)).symm
  have hdimV : finrank Fq (Fin m → degreeLT Fq (N + 1)) = m * (N + 1) := by
    rw [Module.finrank_pi_fintype, (degreeLTEquiv Fq (N + 1)).finrank_eq]
    simp
  have hdimW : finrank Fq (Fin k → Fin e → Fq) = k * e := by
    rw [Module.finrank_pi_fintype]
    simp
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) (by rw [hdimV, hdimW]; exact h)
  obtain ⟨l, hl, hl0⟩ := (Submodule.ne_bot_iff _).mp hker
  refine ⟨fun i => (l i : Fq[X]), ?_, fun i => ?_, fun j n hn1 hne => ?_⟩
  · intro h0
    apply hl0
    funext i
    exact Subtype.ext (congr_fun h0 i)
  · have := (l i).2
    rw [mem_degreeLT] at this
    exact natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast this))
  · have := congr_fun (congr_fun (LinearMap.mem_ker.mp hl) j) ⟨(n - 1).toNat, by omega⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rwa [show (((n - 1).toNat : ℕ) : ℤ) + 1 = n by omega] at this

/-- **Dirichlet's theorem over `F_∞`.** For `k e < m (N + 1)` there are `l ∈ A^m \ 0` with
`deg l_i ≤ N` and `a ∈ A^k` with `|∑_i u_{j i} l_i - a_j| ≤ q ^ (-e-1)` for every `j`. -/
theorem exists_dirichlet [Fintype Fq] {m k : ℕ} (u : Fin k → Fin m → LaurentSeries Fq)
    (N e : ℕ) (h : k * e < m * (N + 1)) :
    ∃ l : Fin m → Fq[X], l ≠ 0 ∧ (∀ i, (l i).natDegree ≤ N) ∧ ∃ a : Fin k → Fq[X],
      ∀ j : Fin k, ∀ n : ℤ, n ≤ e →
        (∑ i, toFinf Fq (l i) * u j i - toFinf Fq (a j)).coeff n = 0 := by
  obtain ⟨l, hl0, hdeg, hfrac⟩ := exists_dirichlet_frac u N e h
  refine ⟨l, hl0, hdeg, fun j => (exists_intPart (∑ i, toFinf Fq (l i) * u j i)).choose,
    fun j n hn => ?_⟩
  have hspec := (exists_intPart (∑ i, toFinf Fq (l i) * u j i)).choose_spec
  rcases le_or_gt n 0 with hn0 | hn0
  · exact hspec n hn0
  · rw [HahnSeries.coeff_sub, hfrac j n hn0 hn, toFinf_coeff]
    simp [not_le.mpr hn0]

end ZilberPink.Infra.Lattice
