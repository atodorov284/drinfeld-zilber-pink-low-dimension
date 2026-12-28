module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Nullstellensatz
public import DrinfeldZilberPinkLowDim.Unified.Carlitz.Polynomial.AdditivePowers

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Additive polynomials vanishing on a subgroup

Infrastructure for the proof of `lem:stabilizer` (*The Zilber-Pink Conjecture for Drinfeld Modules
in Low Dimension*, `sec:ML`): "A nonzero polynomial of least degree vanishing on `S_I(F_0)`, which
is dense, is additive ... Additive polynomials in characteristic `p` are `p`-polynomials."

* `totalDegree_translate_sub_le`: `f(X + u) - f(X)` has total degree `< deg f`.
* `exists_additive_of_vanishing`: if a nonzero polynomial vanishes on a set `H ∋ 0` closed under
  addition, a nonzero polynomial of least degree vanishing on `H` is additive (as a function).
* `eq_sum_pow_of_additive`: over an infinite field of characteristic `p`, a functionally additive
  polynomial is `∑_j ∑_{i < N} c_{j,i} X_j^{p^i}`.

Author: `opus-zpl-s9h` (2026-12-26).
-/

namespace ZilberPinkLowDim.AdditiveVanishing

open MvPolynomial

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- `f ↦ f(X + u)`. -/
def translate (u : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  bind₁ fun j => X j + C (u j)

theorem eval_translate (u v : Fin n → k) (f : MvPolynomial (Fin n) k) :
    eval v (translate u f) = eval (v + u) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f j hf =>
    simp only [translate] at hf
    simp [translate, hf]

theorem translate_monomial_sub (u : Fin n → k) (m : Fin n →₀ ℕ) :
    (translate u (monomial m 1) - monomial m 1).totalDegree ≤ m.degree - 1 ∧
      (m = 0 → translate u (monomial m 1) - monomial m 1 = 0) := by
  induction hd : m.degree generalizing m with
  | zero =>
    have hm : m = 0 := by
      ext j
      by_contra h
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h
      have : m j ≤ m.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)
      omega
    subst hm
    have : translate u (monomial 0 (1 : k)) - monomial 0 1 = 0 := by
      rw [← C_apply, C_1, map_one, sub_self]
    exact ⟨by rw [this]; simp, fun _ => this⟩
  | succ d ih =>
    have hm0 : m ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra h; push Not at h; exact hm0 (Finsupp.ext h)
    set m' := m - Finsupp.single j 1
    have hmm : m = m' + Finsupp.single j 1 := by
      ext i
      simp only [m', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hij]
    have hd' : m'.degree = d := by
      have := congrArg Finsupp.degree hmm
      rw [map_add, Finsupp.degree_single] at this
      omega
    obtain ⟨ih1, ih2⟩ := ih m' hd'
    refine ⟨?_, fun h => absurd h hm0⟩
    have hsplit : translate u (monomial m 1) - monomial m 1 =
        (translate u (monomial m' 1) - monomial m' 1) * (X j + C (u j)) +
          monomial m' 1 * C (u j) := by
      have h1 : (monomial m (1 : k) : MvPolynomial (Fin n) k) = monomial m' 1 * X j := by
        rw [hmm, X, monomial_mul_monomial, one_mul]
      rw [h1, map_mul]
      simp only [translate, bind₁_X_right]
      ring
    rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · by_cases hm'0 : m' = 0
      · rw [ih2 hm'0, zero_mul, totalDegree_zero]; exact Nat.zero_le _
      · refine (totalDegree_mul _ _).trans ?_
        have hX : (X j + C (u j) : MvPolynomial (Fin n) k).totalDegree ≤ 1 := by
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]
          · rw [totalDegree_C]; exact Nat.zero_le _
        have : 0 < d := by
          rcases Nat.eq_zero_or_pos d with h | h
          · exfalso; apply hm'0; ext i
            by_contra hi
            have : m' i ≤ m'.degree := by
              rw [Finsupp.degree_apply]
              exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 hi)
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
            omega
          · exact h
        omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, add_zero]
      refine (totalDegree_monomial_le _ _).trans ?_
      have : (m'.sum fun _ => id) = m'.degree := rfl
      omega

theorem totalDegree_translate_sub_le (u : Fin n → k) (f : MvPolynomial (Fin n) k) (d : ℕ)
    (hf : f.totalDegree ≤ d + 1) : (translate u f - f).totalDegree ≤ d := by
  classical
  have hexp : translate u f - f =
      ∑ m ∈ f.support, C (f.coeff m) * (translate u (monomial m 1) - monomial m 1) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (monomial m (f.coeff m) : MvPolynomial (Fin n) k) = C (f.coeff m) * monomial m 1 := by
      rw [C_mul_monomial, mul_one]
    rw [this, map_mul, mul_sub]
    simp [translate]
  rw [hexp]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (translate_monomial_sub u m).1.trans ?_
  have := le_totalDegree hm
  have : (m.sum fun _ e => e) = m.degree := rfl
  omega

/-- **Least degree implies additive.** If a nonzero polynomial vanishes on `H ∋ 0`, `H + H ⊆ H`,
then some nonzero polynomial vanishing on `H` is additive. -/
theorem exists_additive_of_vanishing (H : Set (Fin n → k)) (h0 : (0 : Fin n → k) ∈ H)
    (hadd : ∀ v ∈ H, ∀ v' ∈ H, v + v' ∈ H) (g : MvPolynomial (Fin n) k) (hg0 : g ≠ 0)
    (hg : ∀ v ∈ H, eval v g = 0) :
    ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧ (∀ v ∈ H, eval v f = 0) ∧
      ∀ u v, eval (u + v) f = eval u f + eval v f := by
  classical
  have hex : ∃ d, ∃ f : MvPolynomial (Fin n) k, f ≠ 0 ∧ (∀ v ∈ H, eval v f = 0) ∧
      f.totalDegree = d := ⟨_, g, hg0, hg, rfl⟩
  obtain ⟨f, hf0, hfH, hfd⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hmin : ∀ f' : MvPolynomial (Fin n) k, (∀ v ∈ H, eval v f' = 0) → f'.totalDegree < d →
      f' = 0 := by
    intro f' hf' hlt
    by_contra h
    exact Nat.find_min hex hlt ⟨f', h, hf', rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      rw [h, totalDegree_eq_zero_iff_eq_C] at hfd
      have := hfH 0 h0
      rw [hfd, eval_C] at this
      exact hf0 (by rw [hfd, this, C_0])
    · exact ⟨d - 1, by omega⟩
  -- step 1: `f(X + h) = f(X)` for `h ∈ H`
  have hstep1 : ∀ h ∈ H, ∀ v, eval (v + h) f = eval v f := by
    intro h hh v
    have hz : translate h f - f = 0 := by
      refine hmin _ (fun v hv => ?_) ?_
      · rw [map_sub, eval_translate, hfH _ (hadd v hv h hh), hfH v hv, sub_zero]
      · have := totalDegree_translate_sub_le h f d' (by omega)
        omega
    have := congrArg (eval v) hz
    rwa [map_sub, eval_translate, map_zero, sub_eq_zero] at this
  -- step 2: `f(X + u) = f(X) + f(u)` for all `u`
  refine ⟨f, hf0, hfH, fun u v => ?_⟩
  have hz : translate u f - f - C (eval u f) = 0 := by
    refine hmin _ (fun w hw => ?_) ?_
    · rw [map_sub, map_sub, eval_translate, eval_C, hfH w hw, add_comm, hstep1 w hw u]
      ring
    · have h1 := totalDegree_translate_sub_le u f d' (by omega)
      have := (totalDegree_sub (translate u f - f) (C (eval u f))).trans
        (max_le h1 (by rw [totalDegree_C]; exact Nat.zero_le _))
      omega
  have := congrArg (eval v) hz
  rw [map_sub, map_sub, eval_translate, eval_C, map_zero, sub_sub, sub_eq_zero, add_comm v u,
    add_comm (eval v f)] at this
  exact this

variable (p : ℕ) [Fact p.Prime] [CharP k p] [Infinite k]

/-- The `j`-th coordinate restriction `T ↦ f(T e_j)`. -/
def coordPoly (f : MvPolynomial (Fin n) k) (j : Fin n) : Polynomial k :=
  aeval (fun i => if i = j then Polynomial.X else 0) f

omit [Fact p.Prime] [CharP k p] [Infinite k] in
theorem eval_coordPoly (f : MvPolynomial (Fin n) k) (j : Fin n) (z : k) :
    (coordPoly f j).eval z = eval (Pi.single j z) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [coordPoly]
  | add f g hf hg => simp only [coordPoly] at hf hg ⊢; simp [hf, hg]
  | mul_X f i hf =>
    simp only [coordPoly] at hf ⊢
    rw [map_mul, Polynomial.eval_mul, hf, aeval_X, map_mul, eval_X]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Pi.single_apply]

omit [Fact p.Prime] [CharP k p] in
theorem isAdditive_coordPoly (f : MvPolynomial (Fin n) k)
    (hf : ∀ u v, eval (u + v) f = eval u f + eval v f) (j : Fin n) :
    Carlitz.IsAdditivePolynomial (coordPoly f j) := by
  set g := coordPoly f j
  have hadd : ∀ y z, g.eval (y + z) = g.eval y + g.eval z := by
    intro y z
    simp only [g, eval_coordPoly, Pi.single_add, hf]
  have h0 : g.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have := hadd 0 0
    rw [add_zero] at this
    simpa using this
  have htaylor : ∀ u, Polynomial.taylor u g = g + Polynomial.C (g.eval u) := by
    intro u
    refine Polynomial.funext fun z => ?_
    rw [Polynomial.taylor_eval, Polynomial.eval_add, Polynomial.eval_C, hadd]
  have hhasse : ∀ i, 0 < i → Polynomial.hasseDeriv i g = Polynomial.C (g.coeff i) := by
    intro i hi
    refine Polynomial.funext fun u => ?_
    rw [← Polynomial.taylor_coeff, htaylor, Polynomial.coeff_add, Polynomial.coeff_C,
      if_neg hi.ne', add_zero, Polynomial.eval_C]
  unfold Carlitz.IsAdditivePolynomial
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, Polynomial.eval_map,
    Polynomial.eval₂_C_X, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Polynomial.hasseDeriv_zero, if_pos rfl, h0, map_zero, zero_add]; rfl
  · rw [hhasse i hi, if_neg hi.ne', add_zero]

omit [Infinite k] in
theorem coordPoly_eq_sum (g : Polynomial k) (hg : Carlitz.IsAdditivePolynomial g) (N : ℕ)
    (hN : g.natDegree < N) :
    g = ∑ i ∈ Finset.range N, Polynomial.C (g.coeff (p ^ i)) * Polynomial.X ^ (p ^ i) := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  conv_lhs => rw [g.as_sum_support_C_mul_X_pow]
  have himg := Finset.sum_image (s := Finset.range N) (f := fun m => Polynomial.C (g.coeff m) *
    Polynomial.X ^ m) (g := fun i => p ^ i) (fun a _ b _ h => Nat.pow_right_injective hp h)
  rw [← himg]
  refine Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_)
  · obtain ⟨r, rfl⟩ := hg.support_powers hm
    refine Finset.mem_image.2 ⟨r, Finset.mem_range.2 ?_, rfl⟩
    have h1 := Polynomial.le_natDegree_of_mem_supp _ hm
    have h2 : r < p ^ r := Nat.lt_pow_self hp
    omega
  · rw [Polynomial.notMem_support_iff.1 hm, map_zero, zero_mul]

/-- **Additive polynomials are `p`-polynomials** (over an infinite field of characteristic `p`). -/
theorem eq_sum_pow_of_additive (f : MvPolynomial (Fin n) k)
    (hf : ∀ u v, eval (u + v) f = eval u f + eval v f) :
    ∃ (N : ℕ) (c : Fin n → ℕ → k),
      f = ∑ j, ∑ i ∈ Finset.range N, C (c j i) * X j ^ (p ^ i) := by
  classical
  set N := Finset.univ.sup (fun j => (coordPoly f j).natDegree) + 1
  refine ⟨N, fun j i => (coordPoly f j).coeff (p ^ i), ?_⟩
  have hφ : ∀ v : Fin n → k, eval v f = ∑ j, eval (Pi.single j (v j)) f := by
    intro v
    let φ : (Fin n → k) →+ k := AddMonoidHom.mk' (fun v => eval v f) hf
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact map_sum φ _ _
  refine MvPolynomial.funext fun v => ?_
  rw [hφ v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eval_coordPoly]
  have hN : (coordPoly f j).natDegree < N := by
    have := Finset.le_sup (f := fun j => (coordPoly f j).natDegree) (Finset.mem_univ j)
    omega
  conv_lhs => rw [coordPoly_eq_sum p _ (isAdditive_coordPoly f hf j) N hN]
  simp [Polynomial.eval_finsetSum, map_sum]

end

end ZilberPinkLowDim.AdditiveVanishing
