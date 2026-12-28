module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.HasseSchmidt

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Hasse derivatives as rank-one Hasse-Schmidt structures

Infrastructure for `sec:ML` of *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*
(subsection "Hasse derivatives", `lem:hasse`, `lem:hasseheight`), task ZL-21.

The lab already has Hasse-Schmidt structures of any rank,
`WeakZilberPink.HSStructure k₀ L σ` (`WeakZilberPink/Infra/HasseSchmidt.lean`: a ring hom
`D : L → L⟦t_σ⟧` with `D f ≡ f mod (t)` fixing `k₀`), their existence on fields with a finite
`p`-basis (`WeakZilberPink.hsOfPBasis`, `Infra/HSExist.lean`) and their ultraproducts
(`WeakZilberPink.Ultraproduct.hsStructure`, `Infra/UltraHS.lean`). Mathlib has
`Polynomial.hasseDeriv` (only on polynomial rings). The manuscript's Hasse derivatives with respect
to a separating element `t_0` are the rank-one case `σ = Unit` with `D(t_0) = t_0 + U` (the Taylor
homomorphism `t_0 ↦ t_0 + U`).

* `hasse D ν x = D^{(ν)}(x)`, the coefficient of `U^ν` in `D(x)`.
* `IsTaylor D t₀`: `D(t_0) = t_0 + U`.
* `IsIterative D`: `D^{(μ)} D^{(ν)} = binom(μ+ν, μ) D^{(μ+ν)}` (recorded as a predicate; for the
  Taylor structure on a separable algebraic extension of `𝔽_q(t_0)` it holds by uniqueness).
* `hasse_zero`, `hasse_add`, `hasse_mul` (Leibniz rule), `mem_constField_iff` (joint constants
  `= ⋂_{ν>0} ker D^{(ν)}`).
* `hasse_pow_char_pow` (manuscript `lem:hasse`(a), proved): `D^{(ν)}(x^{p^e}) = (D^{(ν/p^e)} x)^{p^e}`
  if `p^e ∣ ν`, and `0` otherwise.
-/

namespace ZilberPinkLowDim

noncomputable section

open MvPowerSeries WeakZilberPink

variable {k₀ L : Type*} [CommRing k₀] [Field L] [Algebra k₀ L]

/-- A family of Hasse derivatives on `L` over `k₀`: a rank-one Hasse-Schmidt structure. -/
abbrev HasseStr (k₀ L : Type*) [CommRing k₀] [Field L] [Algebra k₀ L] :=
  HSStructure k₀ L Unit

namespace HasseStr

variable (D : HasseStr k₀ L)

/-- `D^{(ν)}(x)`: the coefficient of `U^ν` in `D(x) ∈ L⟦U⟧`. -/
def hasse (ν : ℕ) (x : L) : L := coeff (Finsupp.single () ν) (D x)

/-- `D` is the Taylor homomorphism of `t_0`: `D(t_0) = t_0 + U`. -/
def IsTaylor (t₀ : L) : Prop := D t₀ = C t₀ + X ()

/-- Iterativity `D^{(μ)} D^{(ν)} = binom(μ+ν, μ) D^{(μ+ν)}`. -/
def IsIterative : Prop :=
  ∀ μ ν : ℕ, ∀ x : L, D.hasse μ (D.hasse ν x) = ((μ + ν).choose μ : L) * D.hasse (μ + ν) x

theorem single_unit_eq (α : Unit →₀ ℕ) : α = Finsupp.single () (α ()) := by
  ext; simp

@[simp] theorem hasse_zero (x : L) : D.hasse 0 x = x := by
  rw [hasse, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]
  exact D.constantCoeff_apply x

theorem hasse_add (ν : ℕ) (x y : L) : D.hasse ν (x + y) = D.hasse ν x + D.hasse ν y := by
  simp [hasse]

theorem hasse_sub (ν : ℕ) (x y : L) : D.hasse ν (x - y) = D.hasse ν x - D.hasse ν y := by
  simp [hasse]

/-- **Leibniz rule** `D^{(ν)}(xy) = ∑_{i+j=ν} D^{(i)}x D^{(j)}y`. -/
theorem hasse_mul (ν : ℕ) (x y : L) :
    D.hasse ν (x * y) = ∑ ij ∈ Finset.antidiagonal ν, D.hasse ij.1 x * D.hasse ij.2 y := by
  classical
  simp only [hasse, map_mul, coeff_mul]
  refine Finset.sum_nbij' (fun ab => (ab.1 (), ab.2 ())) (fun ij => (Finsupp.single () ij.1,
    Finsupp.single () ij.2)) ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    simp only [Finset.mem_antidiagonal] at hab ⊢
    have := congrArg (fun f => f ()) hab
    simpa using this
  · intro ij hij
    simp only [Finset.mem_antidiagonal] at hij ⊢
    rw [← Finsupp.single_add, hij]
  · intro ab _
    simp only
    rw [← single_unit_eq, ← single_unit_eq]
  · intro ij _
    simp
  · intro ab _
    simp only
    rw [← single_unit_eq, ← single_unit_eq]

/-- The joint constants: `x ∈ L^D` iff `D^{(ν)} x = 0` for all `ν > 0`. -/
theorem mem_constField_iff (x : L) :
    x ∈ D.constField ↔ ∀ ν : ℕ, 0 < ν → D.hasse ν x = 0 := by
  rw [HSStructure.mem_constField]
  constructor
  · intro h ν hν
    simp only [hasse, h, coeff_C]
    rw [if_neg]
    intro h0
    have := congrArg (fun f => f ()) h0
    simp at this
    omega
  · intro h
    ext α
    rw [single_unit_eq α, coeff_C]
    by_cases hα : α () = 0
    · rw [hα, Finsupp.single_zero, if_pos rfl, coeff_zero_eq_constantCoeff_apply,
        HSStructure.constantCoeff_apply]
    · rw [if_neg (by simpa using hα)]
      exact h _ (Nat.pos_of_ne_zero hα)

variable (p : ℕ) [Fact p.Prime] [CharP L p]

/-- **Manuscript `lem:hasse`(a).** `D^{(ν)}(x^{p^e}) = (D^{(ν/p^e)} x)^{p^e}` if `p^e ∣ ν`, and
`D^{(ν)}(x^{p^e}) = 0` otherwise. -/
theorem hasse_pow_char_pow (e ν : ℕ) (x : L) :
    D.hasse ν (x ^ (p ^ e)) = if p ^ e ∣ ν then (D.hasse (ν / p ^ e) x) ^ (p ^ e) else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have hp : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    rw [Nat.mul_div_cancel_left c hp, hasse, hasse]
    have : Finsupp.single () (p ^ e * c) = (p ^ e) • Finsupp.single () c := by
      rw [Finsupp.smul_single, smul_eq_mul]
    rw [this, HSStructure.coeff_smul_map_pow D p e x]
  · exact HSStructure.coeff_map_pow_of_not_dvd D p e x (i := ()) (by simpa using h)

end HasseStr

end

end ZilberPinkLowDim
