module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields
public import DrinfeldZilberPinkLowDim.Infra.AdditiveVanishing

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

/-!
# The additive polynomial `Q` of `lem:stabilizer`

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proof of `lem:stabilizer`, end of the first paragraph: "A nonzero
polynomial of least degree vanishing on `S_I(F_0)`, which is dense, is additive ... Additive
polynomials in characteristic `p` are `p`-polynomials, so `Q_j ∈ F_0[τ_0]`."

`exists_additive_vanishing_proof` is the statement `Sec9Algind.exists_additive_vanishing` (with the
standing hypotheses `hq`, `hU`, which give the algebraically closed subfield `F_0`,
`Sec9Proofs.ultra_fields_proof`). Proof: `S_I(F_0)` is the zero set over `F_0` of the
`F_0`-polynomials `T`, a proper set containing `0` and closed under addition. A nonzero
`F_0`-polynomial of least degree vanishing on it is additive
(`AdditiveVanishing.exists_additive_of_vanishing`), hence a `p`-polynomial
(`AdditiveVanishing.eq_sum_pow_of_additive`), and it vanishes on `S_I` by the Nullstellensatz over
`F_0` (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`: this is the density of `S_I(F_0)`).

Author: `opus-zpl-s9h` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9AdditiveQ

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim.Sec9Draft MvPolynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

set_option maxHeartbeats 1000000 in
theorem exists_additive_vanishing_proof (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    {n : ℕ} (SI : Set (Fin n → Kst (Kb := Kb) U))
    (hSI : SI ≠ Set.univ ∧ (0 ∈ SI ∧ (∀ v ∈ SI, ∀ v' ∈ SI, v + v' ∈ SI) ∧ ∀ v ∈ SI, -v ∈ SI) ∧
      ∃ T : Set (MvPolynomial (Fin n) (Kst (Kb := Kb) U)),
        (∀ f ∈ T, ∀ m, f.coeff m ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧
        SI = {v | ∀ f ∈ T, MvPolynomial.eval v f = 0}) :
    ∃ Q : Fin n → LL p U (Kb := Kb), (∀ j, (Q j).IsPoly) ∧
      (∀ j k, (Q j).coeff k ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U) ∧ Q ≠ 0 ∧
      ∀ v ∈ SI, ∑ j, addEval p U (Q j) (v j) = 0 := by
  classical
  obtain ⟨⟨-, S0, -, hS0, -, hS0alg⟩, -⟩ := Sec9Proofs.ultra_fields_proof (Fq := Fq) (Kb := Kb) p w U M hq hU
  have := hS0alg
  have : CharP S0 p :=
    (RingHom.charP_iff (Subfield.subtype S0) (Subfield.subtype_injective S0) p).mpr inferInstance
  obtain ⟨hne, ⟨h0, hadd, -⟩, T, hTF, hSIeq⟩ := hSI
  set ι : S0 →+* Kst (Kb := Kb) U := S0.subtype
  have hmemS0 : ∀ c, c ∈ F0 (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U ↔ c ∈ S0 := by
    intro c; rw [← SetLike.mem_coe, hS0]
  -- `F_0`-models of the polynomials in `T`
  have hlift : ∀ f ∈ T, ∃ g : MvPolynomial (Fin n) S0, map ι g = f := by
    intro f hf
    have : f ∈ Set.range (map ι) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, (hmemS0 _).1 (hTF f hf m)⟩, rfl⟩
    exact this
  set T' : Set (MvPolynomial (Fin n) S0) := {g | map ι g ∈ T}
  have heval : ∀ (u : Fin n → S0) (g : MvPolynomial (Fin n) S0),
      eval (fun j => ι (u j)) (map ι g) = ι (eval u g) := by
    intro u g
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | mul_X a i ha => rw [map_mul, map_mul, ha, map_X, eval_X, map_mul, eval_X, map_mul]
  set H : Set (Fin n → S0) := {u | ∀ g ∈ T', eval u g = 0}
  have hH : ∀ u, u ∈ H ↔ (fun j => ι (u j)) ∈ SI := by
    intro u
    rw [hSIeq]
    constructor
    · intro hu f hf
      obtain ⟨g, rfl⟩ := hlift f hf
      rw [heval, hu g hf, map_zero]
    · intro hu g hg
      have := hu _ hg
      rw [heval] at this
      exact (map_eq_zero_iff ι (Subfield.subtype_injective S0)).1 this
  have hH0 : (0 : Fin n → S0) ∈ H := by
    refine (hH 0).2 ?_
    have : (fun j => ι ((0 : Fin n → S0) j)) = 0 := by funext j; rfl
    rw [this]; exact h0
  have hHadd : ∀ u ∈ H, ∀ u' ∈ H, u + u' ∈ H := by
    intro u hu u' hu'
    refine (hH _).2 ?_
    have := hadd _ ((hH u).1 hu) _ ((hH u').1 hu')
    have e : (fun j => ι ((u + u') j)) = (fun j => ι (u j)) + (fun j => ι (u' j)) := by
      funext j; rfl
    rw [e]; exact this
  -- a nonzero `F_0`-polynomial vanishing on `S_I(F_0)`
  obtain ⟨g, hgT, hg0⟩ : ∃ g ∈ T', g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hSIeq, Set.eq_univ_iff_forall]
    intro v f hf
    obtain ⟨g, rfl⟩ := hlift f hf
    rw [hall g hf, map_zero, map_zero]
  obtain ⟨f, hf0, hfH, hfadd⟩ :=
    AdditiveVanishing.exists_additive_of_vanishing H hH0 hHadd g hg0 (fun u hu => hu g hgT)
  -- `f` vanishes on `S_I` (Nullstellensatz over `F_0`)
  have hfSI : ∀ v ∈ SI, eval v (map ι f) = 0 := by
    intro v hv
    have hrad : f ∈ (Ideal.span T').radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := S0)]
      intro x hx
      exact hfH x fun g' hg' => hx g' (Ideal.subset_span hg')
    obtain ⟨N, hN⟩ := hrad
    have key : ∀ q ∈ Ideal.span T', eval v (map ι q) = 0 := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        rw [hSIeq] at hv
        exact hv _ hq
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
      | smul a b _ hb => rw [smul_eq_mul, map_mul, map_mul, hb, mul_zero]
    have := key _ hN
    rw [map_pow, map_pow] at this
    exact pow_eq_zero_iff'.1 this |>.1
  -- `f` is a `p`-polynomial
  obtain ⟨N, c, hfc⟩ := AdditiveVanishing.eq_sum_pow_of_additive p f hfadd
  let a : Fin n → ℕ → Kst (Kb := Kb) U := fun j i => if i < N then ι (c j i) else 0
  have ha : ∀ j, ∃ N', ∀ i, N' < i → a j i = 0 := fun j => ⟨N, fun i hi => by
    simp only [a]; rw [if_neg (by omega)]⟩
  refine ⟨fun j => SkewLaurent.ofAdd (a j) (ha j), fun j => SkewLaurent.ofAdd_isPoly _ _,
    fun j k => ?_, ?_, fun v hv => ?_⟩
  · rw [hmemS0]
    simp only [SkewLaurent.ofAdd, a]
    split_ifs
    · exact (c j _).2
    · exact S0.zero_mem
    · exact S0.zero_mem
  · intro hQ
    apply hf0
    rw [hfc]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i hi => ?_
    have := congrArg (fun Q => (Q j).coeff (i : ℤ)) hQ
    simp only [SkewLaurent.ofAdd, a, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
      if_pos (Finset.mem_range.1 hi)] at this
    have hc : c j i = 0 := (map_eq_zero_iff ι (Subfield.subtype_injective S0)).1 this
    rw [hc, map_zero, zero_mul]
  · have := hfSI v hv
    have hev : eval v (map ι (∑ j, ∑ i ∈ Finset.range N, C (c j i) * X j ^ (p ^ i) :
          MvPolynomial (Fin n) S0)) =
        (∑ j, ∑ i ∈ Finset.range N, ι (c j i) * v j ^ (p ^ i) : Kst (Kb := Kb) U) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_C, map_X, map_mul, map_pow, eval_C, eval_X]
    rw [hfc, hev] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold addEval
    rw [finsum_eq_sum_of_support_subset (s := Finset.range N) _ (by
      intro i hi
      rw [Function.mem_support] at hi
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hi (by simp [SkewLaurent.ofAdd, a, if_neg h]))]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [SkewLaurent.ofAdd, a, if_pos (Finset.mem_range.1 hi), ι]

end

end ZilberPinkLowDim.Sec9AdditiveQ
