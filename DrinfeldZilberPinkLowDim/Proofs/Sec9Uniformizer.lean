module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.SkewLaurent
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:uniformizer`, second sentence (`Sec9Draft.uniformizer_inv`)

"Its inverse `Z_λ^{-1} = ∑_{a ≥ 0} b_{-a} τ^{-a}` satisfies `b_{-a}^{q^a} ∈ K^sep`."

Proof: in `k̄((τ^{-1}))` (`SkewLaurent (qFrob p w)`), `Z = C(z_0)(1 - h)` with `ord h ≥ 1`, so
`Z^{-1} = (∑_n h^n) C(z_0^{-1})` (`SkewLaurent.inv_of_ordGe_zero`). The condition
"`s^a(f_{-a}) ∈ K^sep` for all `a`" (`SkewLaurent.CoeffIn`) is stable under sums, products and the
geometric series because `K^sep` is stable under `x ↦ x^q`.
Author: `opus-zpl-s9a` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]

omit [IsAlgClosed Kb] in
/-- `Kb ⊇ 𝔽_q(T)` has the characteristic of `𝔽_q`, and `#𝔽_q = p^w`. -/
theorem exists_charP_card :
    ∃ (p w : ℕ), p.Prime ∧ CharP Kb p ∧ Fintype.card Fq = p ^ w := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  refine ⟨ringChar Fq, n, hp, ?_, hcard⟩
  have hinj : Function.Injective ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))) :=
    (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  exact charP_of_injective_ringHom hinj (ringChar Fq)

/-- The core statement, for given `p`, `w`. -/
theorem uniformizer_inv_aux (p w : ℕ) [Fact p.Prime] [CharP Kb p] (hq : Fintype.card Fq = p ^ w)
    (K : IntermediateField (RatFunc Fq) Kb) (Z : ℤ → Kb) (hZ0 : ∀ m, 0 < m → Z m = 0)
    (hZ00 : Z 0 ≠ 0) (hZs : ∀ m, IsSeparable K (Z m)) :
    ∃ Zinv : ℤ → Kb, (∀ m, 0 < m → Zinv m = 0) ∧ twMul Fq Z Zinv = twTauPow 0 ∧
      twMul Fq Zinv Z = twTauPow 0 ∧
      ∀ a : ℕ, IsSeparable K (Zinv (-(a : ℤ)) ^ (Fintype.card Fq ^ a)) := by
  have hbdd : IsTwSeries Z := ⟨0, fun k hk => by
    by_contra h; exact hk (hZ0 k (lt_of_not_ge h))⟩
  set S := toSkew p w Z hbdd with hSdef
  have hS0 : SkewLaurent.OrdGe 0 S := fun k hk => hZ0 k (by omega)
  have hc : (Z 0)⁻¹ * S.coeff 0 = 1 := inv_mul_cancel₀ hZ00
  obtain ⟨hord, h1, h2⟩ := SkewLaurent.inv_of_ordGe_zero hS0 hc
  set Tinv := SkewLaurent.geom (SkewLaurent.oneSubC (Z 0)⁻¹ S)
    (SkewLaurent.ordGe_oneSubC hS0 hc) * SkewLaurent.C (qFrob (Kb := Kb) p w) (Z 0)⁻¹ with hTdef
  -- the coefficient condition
  let T : Subring Kb := (separableClosure K Kb).toSubfield.toSubring
  have hmemT : ∀ x : Kb, x ∈ T ↔ IsSeparable K x := fun x => mem_separableClosure_iff
  have hpow : ∀ (n : ℕ) (x : Kb), ((qFrob (Kb := Kb) p w) ^ n) x = x ^ (Fintype.card Fq ^ n) := by
    intro n x; rw [qFrob_pow_apply, hq, ← pow_mul]
  have hT : ∀ x ∈ T, qFrob (Kb := Kb) p w x ∈ T := by
    intro x hx
    have := hpow 1 x
    rw [pow_one] at this
    rw [this]; exact T.pow_mem hx _
  have hCS : SkewLaurent.CoeffIn T S :=
    ⟨hS0, fun a => by rw [hpow, (hmemT _)]; exact (hmemT _).1 (T.pow_mem ((hmemT _).2 (hZs _)) _)⟩
  have hcT : (Z 0)⁻¹ ∈ T := (separableClosure K Kb).inv_mem ((hmemT _).2 (hZs 0))
  have hh : SkewLaurent.CoeffIn T (SkewLaurent.oneSubC (Z 0)⁻¹ S) :=
    SkewLaurent.coeffIn_one.sub ((SkewLaurent.coeffIn_C hcT).mul hT hCS)
  have hTinv : SkewLaurent.CoeffIn T Tinv :=
    (hh.geom hT (SkewLaurent.ordGe_oneSubC hS0 hc)).mul hT (SkewLaurent.coeffIn_C hcT)
  have htau : (1 : SkewLaurent (qFrob (Kb := Kb) p w)).coeff = twTauPow 0 := by
    funext m; simp [SkewLaurent.coeff_one, twTauPow]
  refine ⟨Tinv.coeff, fun m hm => hord m (by omega), ?_, ?_, fun a => ?_⟩
  · rw [twMul_eq_mulCoeff p hq]
    show SkewLaurent.mulCoeff _ S.coeff Tinv.coeff = _
    rw [← SkewLaurent.coeff_mul, h1, htau]
  · rw [twMul_eq_mulCoeff p hq]
    show SkewLaurent.mulCoeff _ Tinv.coeff S.coeff = _
    rw [← SkewLaurent.coeff_mul, h2, htau]
  · have := hTinv.2 a
    rw [hpow] at this
    exact (hmemT _).1 this

/-- **`lem:uniformizer`, second sentence** (exact statement `Sec9Draft.uniformizer_inv`). -/
theorem uniformizer_inv_proof [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb) (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries (G.cd.ψ lam) K Z) :
    ∃ Zinv : ℤ → Kb, (∀ m, 0 < m → Zinv m = 0) ∧ twMul Fq Z Zinv = twTauPow 0 ∧
      twMul Fq Zinv Z = twTauPow 0 ∧
      ∀ a : ℕ, IsSeparable K (Zinv (-(a : ℤ)) ^ (Fintype.card Fq ^ a)) := by
  obtain ⟨p, w, hp, hchar, hq⟩ := exists_charP_card (Fq := Fq) (Kb := Kb)
  have : Fact p.Prime := ⟨hp⟩
  exact uniformizer_inv_aux p w hq K Z hZ.1 hZ.2.1 hZ.2.2.1

end

end ZilberPinkLowDim.Sec9Proofs
