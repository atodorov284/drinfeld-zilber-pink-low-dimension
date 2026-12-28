module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9FrobNorm
public import DrinfeldZilberPinkLowDim.Infra.FrobDegDvd
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The degree of the Frobenius field divides the rank (Drinfeld modules over finite fields)

Setting of `lem:frobnorm` (`Proofs/Sec9FrobNorm.lean`): `𝒪` a Dedekind domain, `κ` a finite field
with `q^h` elements, `χ : 𝒪 → κ{τ} ⊆ κ((τ^{-1}))` of rank `n'` (`hrank`), and `m ∈ 𝒪[X]` monic,
irreducible over `E = Frac 𝒪`, with `m(τ^h) = 0`. Then `deg m ∣ n'` (`natDegree_dvd_rank`;
Drinfeld, Gekeler 1991: `[E(π) : E]` divides the rank).

Proof: `V = E ⊗_𝒪 κ{τ}` has dimension `h n'` (as in `frobnorm_proof`). Left multiplication `φ` by
`π = τ^h` has `m(φ) = 0`, right multiplication `A` by a generator `α` of `κ` over `𝔽_q` and right
multiplication `R` by `τ` commute with `φ`, `R` is injective, `A R = R A^q` (`τ α = α^q τ`) and
`μ(A) = 0` for `μ` the minimal polynomial of `α` over `𝔽_q` (of degree `h`). So
`h deg m ∣ h n'` by `FrobDegDvd.mul_dvd_finrank`.

Author: `opus-zpl-f9i` (2026-12-26).
-/

universe u

namespace ZilberPinkLowDim.Infra.FrobModule

open SkewLaurent Polynomial ZilberPinkLowDim.Sec9FrobNorm

noncomputable section

variable {p : ℕ} [Fact p.Prime] {w : ℕ}
variable {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p]
variable {O : Type u} [CommRing O]

/-- Right multiplication by `g ∈ κ{τ}` on `κ{τ}`, an `𝒪`-linear map. -/
def rightMul (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) (g : Lκ p w κ) (hg : g.IsPoly) :
    polyMod χ hpoly →ₗ[O] polyMod χ hpoly where
  toFun x := ⟨ofL χ (toL (x : ChiL p w κ χ) * g), isPoly_mul x.2 hg⟩
  map_add' x y := Subtype.ext (toL_injective (by
    show (toL (x : ChiL p w κ χ) + toL (y : ChiL p w κ χ)) * g = _
    rw [add_mul]; rfl))
  map_smul' b x := Subtype.ext (toL_injective (by
    show (χ b * toL (x : ChiL p w κ χ)) * g = χ b * (toL (x : ChiL p w κ χ) * g)
    rw [mul_assoc]))

theorem polyVal_rightMul (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) (g : Lκ p w κ)
    (hg : g.IsPoly) (x : polyMod χ hpoly) :
    polyVal χ hpoly (rightMul χ hpoly g hg x) = polyVal χ hpoly x * g := rfl

theorem rightMul_pow (χ : O →+* Lκ p w κ) (hpoly : ∀ b, (χ b).IsPoly) (g : Lκ p w κ)
    (hg : g.IsPoly) (n : ℕ) (x : polyMod χ hpoly) :
    polyVal χ hpoly ((rightMul χ hpoly g hg ^ n) x) = polyVal χ hpoly x * g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one]; rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, polyVal_rightMul, ih, pow_succ, mul_assoc]

theorem isPoly_C (a : κ) : (C (qFrob (Kb := κ) p w) a).IsPoly := by
  intro k hk
  rw [C_apply, coeff_single, if_neg (by omega)]

theorem isPoly_single_one : (single (s := qFrob (Kb := κ) p w) (1 : ℤ) 1).IsPoly := by
  intro k hk
  rw [coeff_single, if_neg (by omega)]

variable [Fintype κ]

/-- **The degree of the Frobenius field divides the rank.** -/
theorem natDegree_dvd_rank {Fq : Type*} [Field Fq] [Fintype Fq]
    (q : ℕ) (hq : Fintype.card Fq = q) (hqw : q = p ^ w)
    [IsDedekindDomain O] [Algebra Fq O] [Algebra Fq κ]
    (χ : O →+* SkewLaurent (qFrob (Kb := κ) p w))
    (hpoly : ∀ b, (χ b).IsPoly)
    (hlin : ∀ c : Fq, χ (algebraMap Fq O c) = SkewLaurent.C _ (algebraMap Fq κ c))
    (n' : ℕ) (hn' : 0 < n')
    (hrank : ∀ b : O, b ≠ 0 → ∃ dg : ℕ, (χ b).coeff dg ≠ 0 ∧
      (∀ k : ℤ, (dg : ℤ) < k → (χ b).coeff k = 0) ∧
      q ^ dg = Nat.card (O ⧸ Ideal.span {b}) ^ n')
    (h : ℕ) (hh : Fintype.card κ = q ^ h)
    (m : Polynomial O) (hm : m.Monic)
    (hmπ : Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0)
    (hirr : Irreducible (m.map (algebraMap O (FractionRing O)))) :
    m.natDegree ∣ n' := by
  classical
  set E := FractionRing O
  have hh0 : h ≠ 0 := by
    rintro rfl
    have : Fintype.card κ = 1 := by rw [hh, pow_zero]
    exact absurd this (Fintype.one_lt_card).ne'
  have hχ : ∀ b : O, b ≠ 0 → χ b ≠ 0 := fun b hb hχb => by
    obtain ⟨dg, hdg, -⟩ := hrank b hb
    exact hdg (by rw [hχb]; rfl)
  -- the ideal `𝔭` and the constant coefficient of `m`
  set 𝔭 := RingHom.ker (gammaHom χ hpoly)
  have h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0 := fun b => by rw [RingHom.mem_ker]; rfl
  obtain ⟨h𝔭max, -⟩ := ideal_maximal_finite χ hpoly 𝔭 h𝔭
  set c := m.coeff 0
  have hc𝔭 : c ∈ 𝔭 := coeff_zero_mem χ hpoly hh0 𝔭 h𝔭 m hmπ
  have hc0 : c ≠ 0 := coeff_zero_ne_zero χ m hm hmπ hirr
  have hcu : ¬ IsUnit c := fun hu => h𝔭max.ne_top (Ideal.eq_top_of_isUnit_mem _ hc𝔭 hu)
  have := polyMod_finite χ hpoly q n' hn' hrank c hc0 hcu
  have := polyMod_torsionFree χ hpoly hχ
  set M := polyMod χ hpoly
  -- the rank `dim_E (E ⊗ M) = h n'`
  obtain ⟨dg, hdg, hdg', hdgc⟩ := hrank c hc0
  have hquot := card_quot_chi χ hpoly hqw hh c dg hdg hdg'
  have hfinq : ∀ a : O, a ≠ 0 → Finite (O ⧸ Ideal.span {a}) := fun a ha => by
    obtain ⟨dga, -, -, hdga⟩ := hrank a ha
    refine Nat.finite_of_card_ne_zero fun h0 => ?_
    rw [h0, zero_pow hn'.ne'] at hdga
    exact pow_ne_zero _ (by rintro rfl; exact Fintype.card_ne_zero hq) hdga
  rw [card_quot_smul_eq_pow_finrank c hc0 hfinq, mul_comm h dg, pow_mul q dg h, hdgc,
    ← pow_mul] at hquot
  have hcard1 : 1 < Nat.card (O ⧸ Ideal.span {c}) := by
    have hne : Nat.card (O ⧸ Ideal.span {c}) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn'.ne'] at hdgc
      exact absurd hdgc (pow_ne_zero _ (by
        rintro rfl; rw [hq.symm] at hqw; exact Fintype.card_ne_zero hq))
    haveI : Finite (O ⧸ Ideal.span {c}) := Nat.finite_of_card_ne_zero hne
    haveI : Nontrivial (O ⧸ Ideal.span {c}) := Ideal.Quotient.nontrivial_iff.2 (by
      rw [Ne, Ideal.span_singleton_eq_top]; exact hcu)
    exact Finite.one_lt_card
  have hdim : Module.finrank E (TensorProduct O E M) = h * n' := by
    rw [mul_comm]; exact Nat.pow_right_injective hcard1 hquot
  -- characteristic
  have : CharP Fq p := (RingHom.charP_iff_charP (algebraMap Fq κ) p).2 inferInstance
  have : CharP O p := charP_of_injective_algebraMap (algebraMap Fq O).injective p
  have : CharP E p := charP_of_injective_algebraMap (IsFractionRing.injective O E) p
  -- the generator `α` of `κ` over `𝔽_q`
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top Fq κ
  have hαint : IsIntegral Fq α := .of_finite Fq α
  set μ := minpoly Fq α
  have hμirr : Irreducible μ := minpoly.irreducible hαint
  have hμdeg : μ.natDegree = h := by
    have h1 : μ.natDegree = Module.finrank Fq κ := by
      rw [← IntermediateField.adjoin.finrank hαint, hα, IntermediateField.finrank_top']
    have h2 : Fintype.card κ = q ^ Module.finrank Fq κ := by
      rw [← hq]; exact Module.card_fintype (Module.Free.chooseBasis Fq κ) |>.trans (by
        rw [Module.finrank_eq_card_chooseBasisIndex])
    rw [h1]
    exact Nat.pow_right_injective (by rw [← hq]; exact Fintype.one_lt_card) (h2.symm.trans hh)
  -- the maps on `M`
  set φ0 := piMap χ hpoly hqw hh
  set A0 := rightMul χ hpoly (C _ α) (isPoly_C α)
  set R0 := rightMul χ hpoly (single 1 1) isPoly_single_one
  have hfixz : ∀ (a : κ), qFrob (Kb := κ) p w a = a → ∀ n : ℤ, ((qFrob (Kb := κ) p w) ^ n) a = a := by
    intro a ha n
    have hs : qFrob (Kb := κ) p w ∈ MulAction.stabilizer (RingAut κ) a := ha
    exact zpow_mem hs n
  have hcentral : ∀ (a : κ) (g : Lκ p w κ), qFrob (Kb := κ) p w a = a →
      C _ a * g = g * C _ a := by
    intro a g ha
    ext k
    rw [C_apply, coeff_single_mul, coeff_mul_single, sub_zero, zpow_zero, hfixz a ha, mul_comm]
    rfl
  have hqFrob : ∀ a : κ, qFrob (Kb := κ) p w a = a ^ q := fun a => by
    have := ZilberPinkLowDim.qFrob_pow_apply (p := p) w 1 a
    rw [pow_one, mul_one] at this
    rw [this, hqw]
  have hfixFq : ∀ c : Fq, qFrob (Kb := κ) p w (algebraMap Fq κ c) = algebraMap Fq κ c := fun c => by
    rw [hqFrob, ← map_pow, ← hq, FiniteField.pow_card]
  -- the maps on `M`
  set φ0 := piMap χ hpoly hqw hh
  set A0 := rightMul χ hpoly (C _ α) (isPoly_C α)
  set R0 := rightMul χ hpoly (single 1 1) isPoly_single_one
  have hAφ0 : Commute A0 φ0 := LinearMap.ext fun x => polyVal_injective χ hpoly (by
    show polyVal χ hpoly (A0 (φ0 x)) = polyVal χ hpoly (φ0 (A0 x))
    rw [polyVal_rightMul]
    show (single (h : ℤ) 1 * polyVal χ hpoly x) * C _ α =
      single (h : ℤ) 1 * (polyVal χ hpoly x * C _ α)
    rw [mul_assoc])
  have hRφ0 : Commute R0 φ0 := LinearMap.ext fun x => polyVal_injective χ hpoly (by
    show polyVal χ hpoly (R0 (φ0 x)) = polyVal χ hpoly (φ0 (R0 x))
    rw [polyVal_rightMul]
    show (single (h : ℤ) 1 * polyVal χ hpoly x) * single 1 1 =
      single (h : ℤ) 1 * (polyVal χ hpoly x * single 1 1)
    rw [mul_assoc])
  have hτα : (single 1 1 : Lκ p w κ) * C _ α = C _ (α ^ q) * single 1 1 := by
    rw [C_apply, C_apply, single_mul_single, single_mul_single, map_one, mul_one, one_mul,
      zpow_one, hqFrob, add_zero, zero_add]
  have hAR0 : A0 * R0 = R0 * A0 ^ Fintype.card Fq := LinearMap.ext fun x =>
    polyVal_injective χ hpoly (by
      show polyVal χ hpoly x * single 1 1 * C _ α =
        polyVal χ hpoly ((A0 ^ Fintype.card Fq) x) * single 1 1
      rw [rightMul_pow, ← map_pow, hq, mul_assoc, mul_assoc, hτα])
  have hR0 : Function.Injective R0 := by
    intro x y hxy
    apply polyVal_injective χ hpoly
    have h1 := congrArg (polyVal χ hpoly) hxy
    rw [polyVal_rightMul, polyVal_rightMul] at h1
    by_contra hne
    refine mul_ne_zero' (sub_ne_zero.2 hne) (g := single 1 1) (fun h0 => ?_) (by rw [sub_mul, h1, sub_self])
    have := congrArg (fun g : Lκ p w κ => g.coeff 1) h0
    change (if (1:ℤ) = 1 then (1:κ) else 0) = 0 at this
    simp at this
  have hμA0 : Polynomial.aeval A0 (μ.map (algebraMap Fq O)) = 0 := by
    refine LinearMap.ext fun x => polyVal_injective χ hpoly ?_
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero]
    have hterm : ∀ i, polyVal χ hpoly (((μ.map (algebraMap Fq O)).coeff i • A0 ^ i) x) =
        polyVal χ hpoly x * C _ (algebraMap Fq κ (μ.coeff i) * α ^ i) := by
      intro i
      rw [LinearMap.smul_apply, polyVal_smul, rightMul_pow, Polynomial.coeff_map, hlin,
        ← mul_assoc, hcentral _ _ (hfixFq _), mul_assoc, ← map_pow, ← map_mul]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, ← map_sum,
      natDegree_map_eq_of_injective (algebraMap Fq O).injective]
    have : ∑ i ∈ Finset.range (μ.natDegree + 1), algebraMap Fq κ (μ.coeff i) * α ^ i = 0 := by
      have h0 := minpoly.aeval Fq α
      rw [Polynomial.aeval_eq_sum_range] at h0
      simpa [Algebra.smul_def] using h0
    rw [this, map_zero, mul_zero]
  -- base change to `E`
  set V := TensorProduct O E M
  set bc := Module.End.baseChangeHom O E M
  set φ : V →ₗ[E] V := bc φ0
  set A : V →ₗ[E] V := bc A0
  set R : V →ₗ[E] V := bc R0
  have hφ : Polynomial.aeval φ (m.map (algebraMap O E)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply bc φ0 m
    erw [this, aeval_piMap χ hpoly hqw hh m hmπ, map_zero]
  have hAμ : Polynomial.aeval A (μ.map ((algebraMap O E).comp (algebraMap Fq O))) = 0 := by
    rw [← Polynomial.map_map, Polynomial.aeval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply bc A0 (μ.map (algebraMap Fq O))
    erw [this, hμA0, map_zero]
  have hR : Function.Injective R := by
    show Function.Injective (R0.baseChange E)
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap R0 hR0
  have hAR : A ∘ₗ R = R ∘ₗ A ^ Fintype.card Fq := by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_pow, ← map_mul, ← map_mul,
      hAR0]
  have hdvd := ZilberPinkLowDim.Infra.FrobDegDvd.mul_dvd_finrank
    ((algebraMap O E).comp (algebraMap Fq O)) p w (hq ▸ hqw) φ A R (m.map (algebraMap O E))
    (hm.map _) hirr hφ (hAφ0.map bc) (hRφ0.map bc) hR hAR μ hμirr hAμ
  rw [hdim, hμdeg, hm.natDegree_map] at hdvd
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hh0) hdvd

end

end ZilberPinkLowDim.Infra.FrobModule
