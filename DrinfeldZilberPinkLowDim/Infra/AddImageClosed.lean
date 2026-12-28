module

public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCCentral
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.VarDim

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Images of algebraic subgroups of `𝔾_a^n` under additive maps are closed (task ZL-3 infrastructure)

`isZarClosed_image_of_addSubgroup`: if `X ⊆ C^σ` is Zariski closed (`C` algebraically closed) and
the image `Y = P(X)` under a polynomial map is an additive subgroup, then `Y` is closed
(Borel, *Linear algebraic groups*, Cor. 1.4(a)). By Chevalley's theorem
(`DenisAxSchanuel.Drinfeld.PhaseCCentral.chevalley_points`, `exists_prime_pieces`,
`exists_dense_open`) there is `h`, a nonzerodivisor modulo `I(Y)`, with
`closure(Y) ∩ {h ≠ 0} ⊆ Y`. For `g ∈ closure(Y)` the polynomial `x ↦ h(x) h(g - x)` does not vanish on
`Y` (else `h(g - ·)` would vanish on `Y`, hence `h` would vanish on `g - closure(Y) ⊇ Y ∋ 0`, so
`1 ∈ I(Y)`), and a point `x ∈ Y` where it does not vanish gives `g - x ∈ Y`, so `g ∈ Y`.
-/

namespace ZilberPinkLowDim

namespace Infra

open MvPolynomial WeakZilberPink

noncomputable section

variable {C : Type*} [Field C] [IsAlgClosed C] {σ τ : Type*} [Finite σ] [Finite τ]

/-- Reflecting a polynomial through `g`: `(transPoly g Φ)(x) = Φ(g - x)`. -/
def transPoly (g : τ → C) (Φ : MvPolynomial τ C) : MvPolynomial τ C :=
  aeval (fun i => MvPolynomial.C (g i) - MvPolynomial.X i) Φ

theorem eval_transPoly (g x : τ → C) (Φ : MvPolynomial τ C) :
    eval x (transPoly g Φ) = eval (g - x) Φ := by
  unfold transPoly
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, map_sub, eval_C, Pi.sub_apply]

/-- Shifting a polynomial by `c`: `(shiftPoly c Φ)(x) = Φ(x - c)`. -/
def shiftPoly (c : τ → C) (Φ : MvPolynomial τ C) : MvPolynomial τ C :=
  aeval (fun i => MvPolynomial.X i - MvPolynomial.C (c i)) Φ

theorem eval_shiftPoly (c x : τ → C) (Φ : MvPolynomial τ C) :
    eval x (shiftPoly c Φ) = eval (x - c) Φ := by
  unfold shiftPoly
  induction Φ using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X, map_sub, eval_C, Pi.sub_apply]

/-- **Closed images of additive subgroups.** If `X` is closed and `P(X)` is an additive subgroup,
then `P(X)` is Zariski closed. -/
theorem isZarClosed_image_of_addSubgroup (P : τ → MvPolynomial σ C) {X : Set (σ → C)}
    (hX : IsZarClosed X) (hzero : (0 : τ → C) ∈ polyMap P '' X)
    (hsub : ∀ y ∈ polyMap P '' X, ∀ z ∈ polyMap P '' X, y - z ∈ polyMap P '' X) :
    IsZarClosed (polyMap P '' X) := by
  classical
  set Y := polyMap P '' X with hYdef
  obtain ⟨K, rfl⟩ := hX
  obtain ⟨S0, hS0⟩ := DenisAxSchanuel.Central.chevalley_points P K
  have hYS : ∀ y, y ∈ Y ↔ ∃ B ∈ S0, (∀ i, eval y (B.g i) = 0) ∧ eval y B.f ≠ 0 := by
    intro y
    rw [← hS0 y]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, fun t => rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, funext hxy⟩
  obtain ⟨pcs, hfin, hprime, hpcs⟩ := DenisAxSchanuel.Central.exists_prime_pieces Y S0 hYS
  obtain ⟨h, ha, hb⟩ := DenisAxSchanuel.Central.exists_dense_open Y pcs hfin hprime hpcs
  set I := vanishingIdeal C Y with hI
  refine ⟨I, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    rw [mem_zeroLocus_iff]
    intro Φ hΦ
    exact (mem_vanishingIdeal_iff.1 hΦ) y hy
  · intro g hg
    rw [mem_zeroLocus_iff] at hg
    -- `g - y ∈ closure(Y)` for `y ∈ Y`
    have hshift : ∀ y ∈ Y, ∀ Φ ∈ I, eval (g - y) Φ = 0 := by
      intro y hy Φ hΦ
      rw [← eval_shiftPoly]
      refine hg _ ?_
      rw [hI, mem_vanishingIdeal_iff]
      intro z hz
      change eval _ _ = 0; rw [eval_shiftPoly]
      exact (mem_vanishingIdeal_iff.1 hΦ) _ (hsub z hz y hy)
    have hex : ∃ x ∈ Y, eval x h ≠ 0 ∧ eval (g - x) h ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : h * transPoly g h ∈ I := by
        rw [hI, mem_vanishingIdeal_iff]
        intro x hx
        change eval _ _ = 0; rw [map_mul, eval_transPoly]
        by_cases hx0 : eval x h = 0
        · rw [hx0, zero_mul]
        · rw [hcon x hx hx0, mul_zero]
      have h2 := hb _ h1
      have h3 : h * 1 ∈ I := by
        rw [mul_one, hI, mem_vanishingIdeal_iff]
        intro y hy
        change eval _ _ = 0
        have := hshift y hy _ h2
        rwa [eval_transPoly, sub_sub_cancel] at this
      have h4 := (mem_vanishingIdeal_iff.1 (hb _ h3)) 0 hzero
      rw [map_one] at h4
      exact one_ne_zero h4
    obtain ⟨x, hx, -, hgx⟩ := hex
    have hgxY : g - x ∈ Y := by
      refine ha _ ?_ hgx
      rw [mem_zeroLocus_iff]
      exact hshift x hx
    have := hsub _ hgxY _ (hsub _ hzero _ hx)
    rwa [zero_sub, sub_neg_eq_add, sub_add_cancel] at this

end

end Infra

end ZilberPinkLowDim
