module

public import Mathlib
public import DrinfeldZilberPinkLowDim.Infra.FrobCharPoly
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import DrinfeldZilberPinkLowDim.Infra.EndoNormCard

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The reduction `χ : B → κ{τ}` of a Drinfeld module with good reduction

Infrastructure for `reduced_module` (`Proofs/Sec9Intertwiner.lean`, section `SimDivisor`).

* Section 1 (abstract): for a perfect field `κ₀` of characteristic `p`, `q = p^w`, and a field
  homomorphism `ι : κ₀ → κ` into an infinite field `κ` of characteristic `p`, the evaluation
  `Ψ : κ₀{τ} → End(κ, +)`, `∑ c_i τ^i ↦ (y ↦ ∑ ι(c_i) y^{q^i})`, is additive, multiplicative and
  injective on polynomials (`psiE_add`, `psiE_mul`, `psiE_injective`).
* Section 2 (concrete): `κ₀ = κ(O ∩ K'')`, `ι : κ₀ → κ(O)`, and `χ_b = ∑ (b_j mod 𝔪) τ^j` for the
  endomorphism `b`; `Ψ(χ_b) = b̄ = redEval b`, so `χ` is a ring homomorphism by injectivity of `Ψ`.

Author: `opus-zpl-f9h` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Infra.ReducedChi

open DenisAxSchanuel WeakZilberPink Polynomial SkewLaurent
open ZilberPinkLowDim.Infra.FrobIntegral

noncomputable section

/-! ## 1. Evaluation of `κ₀{τ}` on `κ` -/

section Abstract

variable (p : ℕ) [Fact p.Prime] (w : ℕ)
variable {κ₀ : Type*} [Field κ₀] [CharP κ₀ p] [PerfectRing κ₀ p]
variable {κ : Type*} [Field κ] [CharP κ p] (ι : κ₀ →+* κ)

/-- `(q^i)`-th power twist. -/
theorem qFrob_natPow_apply (i : ℕ) (a : κ₀) :
    ((qFrob (Kb := κ₀) p w) ^ (i : ℤ)) a = a ^ ((p ^ w) ^ i) := by
  rw [zpow_natCast, qFrob, ← pow_mul, ← pow_mul]
  induction w * i generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RingAut.mul_apply, frobeniusEquiv_apply, frobenius_def, ih, ← pow_mul,
      pow_succ' p n]

/-- `Ψ(f) = ∑_{i ≤ B} mono (ι f_i) i`. -/
def psiE (f : SkewLaurent (qFrob (Kb := κ₀) p w)) : AddMonoid.End κ :=
  ∑ i ∈ Finset.range ((Classical.choose f.bdd_nonneg).toNat + 1), mono p w (ι (f.coeff i)) i

theorem mono_zero (i : ℕ) : mono p w (0 : κ) i = 0 := by
  refine DFunLike.ext _ _ fun y => ?_
  rw [mono_apply, zero_mul]; rfl

theorem mono_add (c d : κ) (i : ℕ) : mono p w (c + d) i = mono p w c i + mono p w d i := by
  refine DFunLike.ext _ _ fun y => ?_
  show (c + d) * _ = c * _ + d * _
  rw [add_mul]

theorem psiE_eq (f : SkewLaurent (qFrob (Kb := κ₀) p w)) (M : ℕ)
    (hM : ∀ k : ℤ, (M : ℤ) < k → f.coeff k = 0) :
    psiE p w ι f = ∑ i ∈ Finset.range (M + 1), mono p w (ι (f.coeff i)) i := by
  unfold psiE
  have hB := Classical.choose_spec f.bdd_nonneg
  have key : ∀ M M' : ℕ, M ≤ M' → (∀ k : ℤ, (M : ℤ) < k → f.coeff k = 0) →
      ∑ i ∈ Finset.range (M + 1), mono p w (ι (f.coeff i)) i =
        ∑ i ∈ Finset.range (M' + 1), mono p w (ι (f.coeff i)) i := by
    intro M M' hMM' hM
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun i _ hi => ?_
    rw [Finset.mem_range] at hi
    rw [hM i (by omega), map_zero, mono_zero]
  rw [key _ _ (le_max_left _ M) (fun k hk => hB.2 k (by omega)),
    key _ _ (le_max_right (Classical.choose f.bdd_nonneg).toNat M) hM]

theorem psiE_add (f g : SkewLaurent (qFrob (Kb := κ₀) p w)) :
    psiE p w ι (f + g) = psiE p w ι f + psiE p w ι g := by
  obtain ⟨B, hB0, hB⟩ := f.bdd_nonneg
  obtain ⟨B', hB0', hB'⟩ := g.bdd_nonneg
  rw [psiE_eq p w ι f (max B.toNat B'.toNat) (fun k hk => hB k (by omega)),
    psiE_eq p w ι g (max B.toNat B'.toNat) (fun k hk => hB' k (by omega)),
    psiE_eq p w ι (f + g) (max B.toNat B'.toNat) (fun k hk => by
      rw [SkewLaurent.coeff_add, Pi.add_apply, hB k (by omega), hB' k (by omega), add_zero]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SkewLaurent.coeff_add, Pi.add_apply, map_add, mono_add]

theorem psiE_zero : psiE p w ι (0 : SkewLaurent (qFrob (Kb := κ₀) p w)) = 0 := by
  have := psiE_add p w ι 0 0
  rw [add_zero] at this
  exact (left_eq_add.1 this)

theorem psiE_sum {ι' : Type*} (s : Finset ι') (g : ι' → SkewLaurent (qFrob (Kb := κ₀) p w)) :
    psiE p w ι (∑ i ∈ s, g i) = ∑ i ∈ s, psiE p w ι (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact psiE_zero p w ι
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psiE_add, ih]

theorem psiE_single (i : ℕ) (c : κ₀) :
    psiE p w ι (single (s := qFrob (Kb := κ₀) p w) (i : ℤ) c) = mono p w (ι c) i := by
  rw [psiE_eq p w ι _ i (fun k hk => by rw [coeff_single, if_neg (by omega)]),
    Finset.sum_eq_single i]
  · rw [coeff_single, if_pos rfl]
  · intro j _ hj
    rw [coeff_single, if_neg (by omega), map_zero, mono_zero]
  · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self i)) h

/-- A polynomial in `τ` is a sum of monomials. -/
theorem eq_sum_single' {f : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly) {M : ℕ}
    (hM : ∀ k : ℤ, (M : ℤ) < k → f.coeff k = 0) :
    f = ∑ i ∈ Finset.range (M + 1), single (i : ℤ) (f.coeff i) := by
  ext k
  rw [SkewLaurent.coeff_sum]
  simp only [coeff_single]
  by_cases hk : 0 ≤ k ∧ k ≤ M
  · rw [Finset.sum_eq_single k.toNat]
    · rw [if_pos (by omega), show ((k.toNat : ℕ) : ℤ) = k by omega]
    · intro i _ hi; rw [if_neg (by omega)]
    · intro hi; exact absurd (Finset.mem_range.2 (by omega)) hi
  · rw [Finset.sum_eq_zero (fun i hi => by rw [if_neg (by have := Finset.mem_range.1 hi; omega)])]
    rcases not_and_or.1 hk with h | h
    · exact hf k (by omega)
    · exact hM k (by omega)

theorem psiE_poly (f : SkewLaurent (qFrob (Kb := κ₀) p w)) (hf : f.IsPoly) {M : ℕ}
    (hM : ∀ k : ℤ, (M : ℤ) < k → f.coeff k = 0) :
    psiE p w ι f = ∑ i ∈ Finset.range (M + 1), psiE p w ι (single (i : ℤ) (f.coeff i)) := by
  conv_lhs => rw [eq_sum_single' p w hf hM]
  rw [psiE_sum]

theorem psiE_single_mul (i j : ℕ) (c d : κ₀) :
    psiE p w ι (single (s := qFrob (Kb := κ₀) p w) (i : ℤ) c * single (j : ℤ) d) =
      psiE p w ι (single (i : ℤ) c) * psiE p w ι (single (j : ℤ) d) := by
  rw [single_mul_single, show (i : ℤ) + j = ((i + j : ℕ) : ℤ) by push_cast; rfl, psiE_single,
    psiE_single, psiE_single, mono_mul, qFrob_natPow_apply, map_mul, map_pow]

theorem bound_of_poly (f : SkewLaurent (qFrob (Kb := κ₀) p w)) :
    ∃ M : ℕ, ∀ k : ℤ, (M : ℤ) < k → f.coeff k = 0 := by
  obtain ⟨B, hB0, hB⟩ := f.bdd_nonneg
  exact ⟨B.toNat, fun k hk => hB k (by omega)⟩

theorem psiE_mul {f g : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly) (hg : g.IsPoly) :
    psiE p w ι (f * g) = psiE p w ι f * psiE p w ι g := by
  obtain ⟨M, hM⟩ := bound_of_poly p w f
  obtain ⟨N, hN⟩ := bound_of_poly p w g
  conv_lhs => rw [eq_sum_single' p w hf hM, eq_sum_single' p w hg hN, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [psiE_poly p w ι f hf hM, psiE_poly p w ι g hg hN, psiE_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [psiE_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact psiE_single_mul p w ι i j _ _

theorem psiE_one : psiE p w ι (1 : SkewLaurent (qFrob (Kb := κ₀) p w)) = 1 := by
  have h1 : (1 : SkewLaurent (qFrob (Kb := κ₀) p w)) = single ((0 : ℕ) : ℤ) 1 := by
    ext k; simp [coeff_single, SkewLaurent.coeff_one]
  rw [h1, psiE_single, map_one, mono_one_zero]

theorem psiE_apply (f : SkewLaurent (qFrob (Kb := κ₀) p w)) {M : ℕ}
    (hM : ∀ k : ℤ, (M : ℤ) < k → f.coeff k = 0) (y : κ) :
    psiE p w ι f y = ∑ i ∈ Finset.range (M + 1), ι (f.coeff i) * y ^ ((p ^ w) ^ i) := by
  rw [psiE_eq p w ι f M hM, endSum_apply]
  rfl

/-- `Ψ` is injective on polynomials when `κ` is infinite. -/
theorem psiE_injective [Infinite κ] (hw : 0 < w) {f g : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly)
    (hg : g.IsPoly) (hfg : psiE p w ι f = psiE p w ι g) : f = g := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨M, hM⟩ := bound_of_poly p w (f - g)
  have hfg' : psiE p w ι (f - g) = 0 := by
    have := psiE_add p w ι (f - g) g
    rw [sub_add_cancel, hfg] at this
    exact (add_eq_right.1 this.symm)
  set P : κ[X] := ∑ i ∈ Finset.range (M + 1), C (ι ((f - g).coeff i)) * X ^ ((p ^ w) ^ i)
  have hP : P = 0 := by
    apply Polynomial.funext
    intro y
    have := congrArg (fun F : AddMonoid.End κ => F y) hfg'
    change psiE p w ι (f - g) y = 0 at this
    rw [psiE_apply p w ι _ hM] at this
    rw [eval_zero, ← this]
    simp only [P, Polynomial.eval_finsetSum]
    simp
  rw [← sub_eq_zero]
  ext k
  rw [SkewLaurent.coeff_zero, Pi.zero_apply]
  by_cases hk0 : k < 0
  · rw [SkewLaurent.coeff_sub, Pi.sub_apply, hf k hk0, hg k hk0, sub_zero]
  by_cases hkM : (M : ℤ) < k
  · exact hM k hkM
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i := ⟨k.toNat, by omega⟩
  have hiM : i ≤ M := by omega
  have hcoeff := congrArg (fun Q : κ[X] => Q.coeff ((p ^ w) ^ i)) hP
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
  have hq : 1 < p ^ w := Nat.one_lt_pow hw.ne' hp.one_lt
  rw [Finset.sum_eq_single i] at hcoeff
  · rw [if_pos rfl] at hcoeff
    exact (map_eq_zero ι).1 hcoeff
  · intro j _ hji
    rw [if_neg (fun h => hji (Nat.pow_right_injective hq h).symm)]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Polynomials in `τ` are closed under products. -/
theorem isPoly_mul' {f g : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly) (hg : g.IsPoly) :
    (f * g).IsPoly := by
  intro k hk
  obtain ⟨Bf, hBf⟩ := f.bdd
  obtain ⟨Bg, hBg⟩ := g.bdd
  rw [coeff_mul_eq_sum f g hBf hBg k (a := k - Bg) (b := Bf) le_rfl le_rfl]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < 0
  · rw [hf j hj, zero_mul]
  · rw [hg (k - j) (by omega), map_zero, mul_zero]

theorem isPoly_add' {f g : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly) (hg : g.IsPoly) :
    (f + g).IsPoly := fun k hk => by
  rw [SkewLaurent.coeff_add, Pi.add_apply, hf k hk, hg k hk, add_zero]

theorem isPoly_one' : (1 : SkewLaurent (qFrob (Kb := κ₀) p w)).IsPoly := fun k hk => by
  simp [SkewLaurent.coeff_one, show k ≠ 0 by omega]

theorem isPoly_zero' : (0 : SkewLaurent (qFrob (Kb := κ₀) p w)).IsPoly := fun _ _ => rfl

theorem isPoly_sum' {ι' : Type*} (t : Finset ι') {g : ι' → SkewLaurent (qFrob (Kb := κ₀) p w)}
    (hg : ∀ i ∈ t, (g i).IsPoly) : (∑ i ∈ t, g i).IsPoly := by
  classical
  induction t using Finset.induction_on with
  | empty => exact isPoly_zero' p w
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isPoly_add' p w (hg a (Finset.mem_insert_self a t))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

theorem isPoly_pow' {f : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly) (i : ℕ) :
    (f ^ i).IsPoly := by
  induction i with
  | zero => rw [pow_zero]; exact isPoly_one' p w
  | succ i ih => rw [pow_succ]; exact isPoly_mul' p w ih hf

theorem psiE_pow {f : SkewLaurent (qFrob (Kb := κ₀) p w)} (hf : f.IsPoly) (i : ℕ) :
    psiE p w ι (f ^ i) = psiE p w ι f ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, psiE_one]
  | succ i ih => rw [pow_succ, pow_succ, psiE_mul p w ι (isPoly_pow' p w hf i) hf, ih]

theorem isPoly_single' (h : ℕ) : (single (s := qFrob (Kb := κ₀) p w) (h : ℤ) 1).IsPoly :=
  fun k hk => by rw [coeff_single, if_neg (by omega)]

end Abstract

/-! ## 2. The reduction of `ψ` -/

section Concrete

open ZilberPinkLowDim.Infra.FrobCharPoly ZilberPinkLowDim.Infra.EndoDegree

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (O : ValuationSubring Kb) (K'' : IntermediateField (RatFunc Fq) Kb)

/-- `O ∩ K''` as a subring of `k̄`. -/
def subS : Subring Kb := K''.toSubalgebra.toSubring ⊓ O.toSubring

theorem mem_subS {y : Kb} : y ∈ subS O K'' ↔ y ∈ K'' ∧ y ∈ O := Iff.rfl

/-- The valuation subring `O ∩ K''` of `K''`. -/
abbrev Opp : ValuationSubring K'' := O.comap (algebraMap K'' Kb)

/-- `O ∩ K'' → O''`. -/
def toOpp : subS O K'' →+* Opp O K'' where
  toFun y := ⟨⟨y, y.2.1⟩, ValuationSubring.mem_comap.2 y.2.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `O'' → O`. -/
def oppToO : Opp O K'' →+* O where
  toFun y := ⟨((y : K'') : Kb), ValuationSubring.mem_comap.1 y.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The residue map `O ∩ K'' → κ₀ = κ(O'')`. -/
def resS : subS O K'' →+* IsLocalRing.ResidueField (Opp O K'') :=
  (IsLocalRing.residue _).comp (toOpp O K'')

open Classical in
/-- The residue map, extended by `0` outside `O ∩ K''`. -/
def res0 (y : Kb) : IsLocalRing.ResidueField (Opp O K'') :=
  if hy : y ∈ subS O K'' then resS O K'' ⟨y, hy⟩ else 0

theorem res0_of_mem {y : Kb} (hy : y ∈ subS O K'') : res0 O K'' y = resS O K'' ⟨y, hy⟩ :=
  dif_pos hy

theorem res0_zero : res0 O K'' 0 = 0 := by
  rw [res0_of_mem O K'' (subS O K'').zero_mem]
  exact map_zero (resS O K'')

theorem nonunits_comap (y : K'') : y ∈ (Opp O K'').nonunits ↔ (y : Kb) ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀]
  constructor
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; exact h
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact h

theorem res0_eq_zero_iff {y : Kb} (hy : y ∈ subS O K'') : res0 O K'' y = 0 ↔ y ∈ O.nonunits := by
  rw [res0_of_mem O K'' hy]
  show IsLocalRing.residue _ (toOpp O K'' ⟨y, hy⟩) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, nonunits_comap]
  rfl

/-- `κ₀ = κ(O'') → κ(O)`. -/
def iotaR : IsLocalRing.ResidueField (Opp O K'') →+* IsLocalRing.ResidueField O :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue O).comp (oppToO O K'')) fun x hx => by
    rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    rw [← ValuationSubring.coe_mem_nonunits_iff, nonunits_comap] at hx
    exact hx

theorem iotaR_res0 {y : Kb} (hy : y ∈ subS O K'') : iotaR O K'' (res0 O K'' y) = resO O y := by
  rw [res0_of_mem O K'' hy, resO_of_mem O hy.2]
  rfl

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

theorem endOf_support (b : endDiffSubring ψ hs) : ∃ N, ∀ i, N < i → endOf ψ b i = 0 :=
  (endOf_spec ψ b.2).1.2.2.1

theorem endOf_mem_subS (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (b : endDiffSubring ψ hs) (j : ℕ) :
    endOf ψ b j ∈ subS O K'' :=
  ⟨hend _ (endOf_spec ψ b.2).1 j, hint _ (endOf_spec ψ b.2).1 j⟩

variable (p : ℕ) [Fact p.Prime] (w : ℕ)
variable [CharP (IsLocalRing.ResidueField (Opp O K'')) p]
  [PerfectRing (IsLocalRing.ResidueField (Opp O K'')) p]

/-- `χ_b = ∑ (b_j mod 𝔪) τ^j`. -/
def chiFun (b : endDiffSubring ψ hs) : SkewLaurent (qFrob (Kb := IsLocalRing.ResidueField (Opp O K'')) p w) :=
  ofAdd (fun j => res0 O K'' (endOf ψ b j)) (by
    obtain ⟨N, hN⟩ := endOf_support ψ hs b
    exact ⟨N, fun i hi => by rw [hN i hi, res0_zero]⟩)

theorem chiFun_coeff_nat (b : endDiffSubring ψ hs) (i : ℕ) :
    (chiFun O K'' ψ hs p w b).coeff i = res0 O K'' (endOf ψ b i) := by
  simp [chiFun, ofAdd]

theorem chiFun_isPoly (b : endDiffSubring ψ hs) : (chiFun O K'' ψ hs p w b).IsPoly :=
  ofAdd_isPoly _ _

theorem chiFun_bound (b : endDiffSubring ψ hs) {N : ℕ} (hN : ∀ i, N < i → endOf ψ b i = 0) :
    ∀ k : ℤ, (N : ℤ) < k → (chiFun O K'' ψ hs p w b).coeff k = 0 := by
  intro k hk
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i := ⟨k.toNat, by omega⟩
  rw [chiFun_coeff_nat, hN i (by omega), res0_zero]

variable [CharP (IsLocalRing.ResidueField O) p]

theorem psiE_chi (hq : Fintype.card Fq = p ^ w)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (b : endDiffSubring ψ hs) :
    psiE p w (iotaR O K'') (chiFun O K'' ψ hs p w b) = redEval hs hint b := by
  obtain ⟨N, hN⟩ := endOf_support ψ hs b
  refine DFunLike.ext _ _ fun y => ?_
  rw [psiE_apply p w _ _ (chiFun_bound O K'' ψ hs p w b hN), redEval_apply,
    evalAdd_res_sum O (N := N) (fun i hi => by rw [hN i hi, resO_of_mem O O.zero_mem]; exact map_zero _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chiFun_coeff_nat, iotaR_res0 O K'' (endOf_mem_subS O K'' ψ hs hint hend b i), hq]

variable [IsAlgClosed Kb]

theorem w_pos (hq : Fintype.card Fq = p ^ w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · have := Fintype.one_lt_card (α := Fq)
    rw [hq, h0, pow_zero] at this
    omega
  · exact h0

theorem chiFun_inj (hq : Fintype.card Fq = p ^ w)
    {f g : SkewLaurent (qFrob (Kb := IsLocalRing.ResidueField (Opp O K'')) p w)}
    (hf : f.IsPoly) (hg : g.IsPoly) (hfg : psiE p w (iotaR O K'') f = psiE p w (iotaR O K'') g) :
    f = g := by
  have := infinite_residue Fq O
  exact psiE_injective p w (iotaR O K'') (w_pos p w hq) hf hg hfg

/-- **The reduction `χ : B → κ₀{τ}`**, a ring homomorphism. -/
def chi (hq : Fintype.card Fq = p ^ w)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') :
    endDiffSubring ψ hs →+* SkewLaurent (qFrob (Kb := IsLocalRing.ResidueField (Opp O K'')) p w) where
  toFun := chiFun O K'' ψ hs p w
  map_one' := chiFun_inj O K'' p w hq (chiFun_isPoly O K'' ψ hs p w 1) (isPoly_one' p w) (by
    rw [psiE_chi O K'' ψ hs p w hq hint hend, psiE_one, map_one])
  map_mul' b b' := chiFun_inj O K'' p w hq (chiFun_isPoly O K'' ψ hs p w _)
    (isPoly_mul' p w (chiFun_isPoly O K'' ψ hs p w _) (chiFun_isPoly O K'' ψ hs p w _)) (by
    rw [psiE_mul p w _ (chiFun_isPoly O K'' ψ hs p w _) (chiFun_isPoly O K'' ψ hs p w _),
      psiE_chi O K'' ψ hs p w hq hint hend, psiE_chi O K'' ψ hs p w hq hint hend,
      psiE_chi O K'' ψ hs p w hq hint hend, map_mul])
  map_zero' := chiFun_inj O K'' p w hq (chiFun_isPoly O K'' ψ hs p w 0) (isPoly_zero' p w) (by
    rw [psiE_chi O K'' ψ hs p w hq hint hend, psiE_zero, map_zero])
  map_add' b b' := chiFun_inj O K'' p w hq (chiFun_isPoly O K'' ψ hs p w _)
    (isPoly_add' p w (chiFun_isPoly O K'' ψ hs p w _) (chiFun_isPoly O K'' ψ hs p w _)) (by
    rw [psiE_add, psiE_chi O K'' ψ hs p w hq hint hend, psiE_chi O K'' ψ hs p w hq hint hend,
      psiE_chi O K'' ψ hs p w hq hint hend, map_add])

theorem chi_apply (hq : Fintype.card Fq = p ^ w)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (b : endDiffSubring ψ hs) :
    chi O K'' ψ hs p w hq hint hend b = chiFun O K'' ψ hs p w b := rfl

/-! ## 3. The clauses of `reduced_module` -/

theorem ringChar_eq [CharP Kb p] (hq : Fintype.card Fq = p ^ w) : ringChar Fq = p := by
  have h1 : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  exact CharP.eq Kb h1 ‹_›

/-- `𝔽_q → O ∩ K''`. -/
def fqS : Fq →+* subS O K'' :=
  RingHom.codRestrict ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))) (subS O K'')
    fun c => ⟨IntermediateField.algebraMap_mem K'' _, mem_of_pow_eq_self O (Fintype.one_lt_card (α := Fq)) (by
      rw [← map_pow, FiniteField.pow_card])⟩

/-- `𝔽_q → κ₀`. -/
def algFq : Fq →+* IsLocalRing.ResidueField (Opp O K'') := (resS O K'').comp (fqS O K'')

theorem endOf_polyD (a : Polynomial Fq) : endOf ψ (polyD ψ hs a) = phiAG ψ a := by
  have := endOf_eq ψ (SubmoduleLinear.isMorphG_phiAG ψ hs a)
  rwa [show phiAG ψ a 0 = (polyD ψ hs a : Kb) from Invariant.phiAG_zero ψ a] at this

theorem phiAG_C (c : Fq) (m : ℕ) : phiAG ψ (Polynomial.C c) m =
    if m = 0 then algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [phiAG]
  · unfold phiAG
    rw [Polynomial.support_C hc, Finset.sum_singleton, Polynomial.coeff_C_zero]
    simp [addCompPowG, addIdG]

theorem chi_C (hq : Fintype.card Fq = p ^ w)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (c : Fq) :
    chi O K'' ψ hs p w hq hint hend (polyD ψ hs (Polynomial.C c)) =
      SkewLaurent.C _ (algFq O K'' c) := by
  ext k
  rw [chi_apply, SkewLaurent.C_apply, coeff_single]
  rcases lt_or_ge k 0 with hk | hk
  · rw [chiFun_isPoly O K'' ψ hs p w _ k hk, if_neg (by omega)]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = i := ⟨k.toNat, by omega⟩
  rw [chiFun_coeff_nat, endOf_polyD, phiAG_C]
  by_cases hi : i = 0
  · subst hi
    simp only [Nat.cast_zero, ↓reduceIte]
    exact res0_of_mem O K'' (fqS O K'' c).2
  · rw [if_neg hi, if_neg (by exact_mod_cast hi), res0_zero]

theorem chi_coeff_zero (hq : Fintype.card Fq = p ^ w)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (b : endDiffSubring ψ hs) :
    (chi O K'' ψ hs p w hq hint hend b).coeff 0 = 0 ↔ (b : Kb) ∈ O.nonunits := by
  have h0 := chiFun_coeff_nat O K'' ψ hs p w b 0
  rw [Nat.cast_zero] at h0
  rw [chi_apply, h0, res0_eq_zero_iff O K'' (endOf_mem_subS O K'' ψ hs hint hend b 0),
    (endOf_spec ψ b.2).2]

/-- **The leading coefficient of an endomorphism is a unit at a place of good reduction**:
`b_e κ_r^{q^e} = κ_r b_e^{q^r}` (top coefficient of `b ∘ ψ_T = ψ_T ∘ b`). -/
theorem lead_inv_mem (hκO : ∀ j, ψ.κ j ∈ O) (hr : (ψ.κ ψ.r)⁻¹ ∈ O)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    {e : ℕ} (he : b e ≠ 0) (htop : ∀ i, e < i → b i = 0) : (b e)⁻¹ ∈ O := by
  set Q := Fintype.card Fq
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have hφ := phiCoeffsG_support ψ
  have hr0 := ψ.r_pos
  have hφr : ψ.phiCoeffsG ψ.r = ψ.κ ψ.r := by
    simp [DrinfeldData.phiCoeffsG, show ψ.r ≠ 0 by omega]
  have hcomm := congrFun hb.2.2.2 (e + ψ.r)
  simp only [addCompG] at hcomm
  rw [Finset.sum_eq_single e, Finset.sum_eq_single ψ.r] at hcomm
  rotate_left
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [htop _ (by omega), zero_pow (pow_ne_zero _ (by omega)), mul_zero]
    · rw [hφ i h, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hφ _ (by omega), zero_pow (pow_ne_zero _ (by omega)), mul_zero]
    · rw [htop i h, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [show e + ψ.r - e = ψ.r by omega, show e + ψ.r - ψ.r = e by omega, hφr] at hcomm
  set u := b e
  set k := ψ.κ ψ.r
  have hk0 : k ≠ 0 := ψ.κ_top
  have hQr : 2 ≤ Q ^ ψ.r := by
    calc 2 ≤ Q := hQ1
      _ = Q ^ 1 := (pow_one Q).symm
      _ ≤ Q ^ ψ.r := Nat.pow_le_pow_right (by omega) hr0
  have h1 : u ^ (Q ^ ψ.r - 1) * k = k ^ (Q ^ e) := by
    apply mul_left_cancel₀ he
    rw [hcomm, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), mul_comm]
  have hinv : u⁻¹ = u ^ (Q ^ ψ.r - 2) * k * k⁻¹ ^ (Q ^ e) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', show Q ^ ψ.r - 2 + 1 = Q ^ ψ.r - 1 by omega, h1,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hk0)]
  rw [hinv]
  exact O.mul_mem _ _ (O.mul_mem _ _ (O.pow_mem (hint _ hb e) _) (hκO _)) (O.pow_mem hr _)

/-- The top coefficient of a nonzero endomorphism. -/
theorem endOf_top (b : endDiffSubring ψ hs) (hb : b ≠ 0) :
    ∃ e, endOf ψ b e ≠ 0 ∧ ∀ i, e < i → endOf ψ b i = 0 := by
  classical
  obtain ⟨N, hN⟩ := endOf_support ψ hs b
  have h0 : endOf ψ b 0 ≠ 0 := by
    rw [(endOf_spec ψ b.2).2]
    exact fun h => hb (Subtype.ext h)
  set e := Nat.findGreatest (fun i => endOf ψ b i ≠ 0) N
  refine ⟨e, Nat.findGreatest_spec (P := fun i => endOf ψ b i ≠ 0) (Nat.zero_le N) h0,
    fun i hi => ?_⟩
  by_cases hiN : i ≤ N
  · by_contra hne
    exact Nat.findGreatest_is_greatest (P := fun i => endOf ψ b i ≠ 0) hi hiN hne
  · exact hN i (by omega)

/-- **The `τ`-degree of an endomorphism** (`Infra/EndoNormCard.lean`): for `b ∈ B = End ψ` nonzero, of `τ`-degree
`e`, `q^e = #(B/b)^D` with `D = r/[E:k]`. Proof: `q^e = |b|_∞^r` (`deg_τ ψ_x = r log_q |x|`,
compare `ThetaAlg.Ea_lead_eq`) and `#(B/bB) = |N_{E/k}(b)|_∞ = |b|_∞^{[E:k]}` (`B` is a free
`A`-module of rank `[E:k]`, and `∞` has a single place in `E`). -/
theorem endo_tauDeg_card (hmψ : IsMaxOrder ψ) (D : ℕ)
    (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) (b : endDiffSubring ψ hs)
    (hb : b ≠ 0) (e : ℕ) (he : endOf ψ b e ≠ 0) (htop : ∀ i, e < i → endOf ψ b i = 0) :
    Fintype.card Fq ^ e = Nat.card (endDiffSubring ψ hs ⧸ Ideal.span {b}) ^ D :=
  EndoNormCard.tauDeg_card ψ hs hmψ D hD b hb e he htop

theorem chi_rank (hq : Fintype.card Fq = p ^ w)
    (hκO : ∀ j, ψ.κ j ∈ O) (hr : (ψ.κ ψ.r)⁻¹ ∈ O)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (hmψ : IsMaxOrder ψ) (D : ℕ)
    (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) (b : endDiffSubring ψ hs)
    (hb : b ≠ 0) :
    ∃ dg : ℕ, (chi O K'' ψ hs p w hq hint hend b).coeff dg ≠ 0 ∧
      (∀ k : ℤ, (dg : ℤ) < k → (chi O K'' ψ hs p w hq hint hend b).coeff k = 0) ∧
      Fintype.card Fq ^ dg = Nat.card (endDiffSubring ψ hs ⧸ Ideal.span {b}) ^ D := by
  obtain ⟨e, he, htop⟩ := endOf_top ψ hs b hb
  refine ⟨e, ?_, chiFun_bound O K'' ψ hs p w b htop,
    endo_tauDeg_card ψ hs hmψ D hD b hb e he htop⟩
  rw [chi_apply, chiFun_coeff_nat, Ne,
    res0_eq_zero_iff O K'' (endOf_mem_subS O K'' ψ hs hint hend b e),
    ValuationSubring.mem_nonunits_iff_or, not_or, not_not]
  exact ⟨he, lead_inv_mem O ψ hκO hr hint (endOf_spec ψ b.2).1 he htop⟩

theorem chi_eval_frob (hq : Fintype.card Fq = p ^ w)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'') (h : ℕ)
    (Q : Polynomial (endDiffSubring ψ hs))
    (hQ : Polynomial.eval₂ (redEval hs hint) (frobEnd Fq O h) Q = 0) :
    Polynomial.eval₂ (chi O K'' ψ hs p w hq hint hend) (SkewLaurent.single (h : ℤ) 1) Q = 0 := by
  have hpoly : ∀ i, ((chi O K'' ψ hs p w hq hint hend (Q.coeff i)) *
      SkewLaurent.single (s := qFrob (Kb := IsLocalRing.ResidueField (Opp O K'')) p w)
        (h : ℤ) 1 ^ i).IsPoly := fun i =>
    isPoly_mul' p w (chiFun_isPoly O K'' ψ hs p w _) (isPoly_pow' p w (isPoly_single' p w h) i)
  apply chiFun_inj O K'' p w hq (by
    rw [Polynomial.eval₂_eq_sum_range]; exact isPoly_sum' p w _ fun i _ => hpoly i)
    (isPoly_zero' p w)
  rw [psiE_zero, Polynomial.eval₂_eq_sum_range, psiE_sum, ← hQ, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chi_apply, psiE_mul p w _ (chiFun_isPoly O K'' ψ hs p w _)
    (isPoly_pow' p w (isPoly_single' p w h) i),
    psiE_pow p w _ (isPoly_single' p w h), psiE_single, map_one,
    psiE_chi O K'' ψ hs p w hq hint hend]
  congr 2
  refine DFunLike.ext _ _ fun y => ?_
  rw [frobEnd_apply, mono_apply, one_mul, hq]

end Concrete

end

end ZilberPinkLowDim.Infra.ReducedChi
