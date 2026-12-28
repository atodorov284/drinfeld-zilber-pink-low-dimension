module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.Conductor
public import DrinfeldZilberPinkLowDim.Proofs.ZL3
public import DrinfeldZilberPinkLowDim.Infra.AdditiveFinite
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.FormalCriterion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.ALAux
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Supporting
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.UltraASReps
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Anomalous
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Audit.Sanity
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.AtypicalBasic
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# ZL-6: `lem:pi` (normalization) and `lem:maximal`

Task ZL-6 of `goals/zilber-pink-low-dim/STATEMENTS.md` (§4): `pi_normalization`,
`maximal_isogeny`, `maximal_admissible`.

## `pi_normalization` is false as stated (statement issue)

The draft statement asks, for every factor `i`, for a nonzero `q`-polynomial
`π_i = ∑_e p_e X^{q^e}` with `π_i ∘ φ_{i,T} = ψ_{λ(i), T^{m_i}} ∘ π_i` (as `q`-composition of
coefficient sequences, `addCompG q`). Comparing the lowest nonzero coefficient `p_{e₀}` on both
sides gives `θ^{q^{e₀}} = θ^{m_i}`, so `m_i` must be a power of `q`
(`pow_eq_of_addCompG_phiAG`). But `m_i` is the inseparable degree of `E_{φ_i}/k`, a power of `p`,
which need not be a power of `q`: for `q = p^w` with `w ≥ 2` the module `χ_p` with
`χ_{p,T} = D^{∘p}`, `D = θ^{1/p} Z + Z^q`, has `E_{χ_p} = k(θ^{1/p})` and `m = p`
(`finInsepDegree_chiP`). Hence `pi_normalization_false`: for every `Fq` with `ringChar Fq ≠ q`
there is a product `G = χ_p` for which the conclusion of `pi_normalization` fails; since `H_Pink`
and `H_Tate` are true theorems, the statement is false. `GaloisField 2 2` is such an `Fq`
(`galoisField_two_two_ne`).

The manuscript's `π_i = Q_i ∘ (·)^{m_i} ∘ P_i` (companion paper, Definition 2.2) is an additive
polynomial in `p`-powers `X^{p^e}`, not a `q`-polynomial, and the identity
`π_i ∘ φ_{i,T} = ψ_{λ(i),T^{m_i}} ∘ π_i` holds as maps, not as an `addCompG q` identity.
Suggested fix: `π (Fin.cast hn.symm i) = ∑ᶠ e, C (p e) * X i ^ (ringChar Fq ^ e)` and the
intertwining stated pointwise on `C`-points:
`polyMap π C (G.Phi C X y) = Gn'.Phi C (X ^ G.m i) (polyMap π C y)` coordinatewise (or with
`evalAdd`). (The frozen statement now has this form and is proved as `pi_normalization_proof`.)

## Status

`maximal_isogeny_proof`, `pi_normalization_proof` and `maximal_admissible_proof` have the types of
the frozen statements. Proved helpers: `exists_normFactor`, `normPoly_torsion`,
`normPoly_image_specialSet` (`π(H_R) = H^♮_R`), `normalization_special`, `isog_admissible`.
The file has no `sorry`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

namespace ZL6

variable {Fq : Type w} [Field Fq] [Fintype Fq]

/-! ## The lowest-coefficient obstruction -/

section Lowest

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

theorem phiAG_X_pow_zero (ψ : DrinfeldData Fq Kb) (m : ℕ) :
    phiAG ψ (Polynomial.X ^ m) 0 = theta Fq Kb ^ m := by
  unfold phiAG
  rw [Polynomial.support_X_pow (R := Fq) m, Finset.sum_singleton, Polynomial.coeff_X_pow_self,
    map_one, map_one, one_mul, DenisAxSchanuel.addCompPowG_zero]
  simp [DrinfeldData.phiCoeffsG]

theorem theta_pow_inj {a b : ℕ} (h : theta Fq Kb ^ a = theta Fq Kb ^ b) : a = b := by
  have h' : (RatFunc.X : RatFunc Fq) ^ a = RatFunc.X ^ b := by
    apply (algebraMap (RatFunc Fq) Kb).injective
    simpa [theta] using h
  have hd := congrArg RatFunc.intDegree h'
  rw [WeakZilberPink.Supporting.intDegree_pow' _ RatFunc.X_ne_zero,
    WeakZilberPink.Supporting.intDegree_pow' _ RatFunc.X_ne_zero, RatFunc.intDegree_X] at hd
  exact_mod_cast (by simpa using hd : (a : ℤ) = b)

/-- If a nonzero sequence `p` intertwines `φ_T` and `ψ_{T^m}` as `q`-polynomials, then `m` is a
power of `q` (compare the lowest nonzero coefficients). -/
theorem pow_eq_of_addCompG_phiAG (φ ψ : DrinfeldData Fq Kb) (m : ℕ) (p : ℕ → Kb) (hp : p ≠ 0)
    (h : addCompG (Fintype.card Fq) p φ.phiCoeffsG =
      addCompG (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ m)) p) :
    ∃ e : ℕ, Fintype.card Fq ^ e = m := by
  classical
  have hex : ∃ e, p e ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp (funext hcon)
  set e₀ := Nat.find hex with he₀
  have hpe : p e₀ ≠ 0 := Nat.find_spec hex
  have hlow : ∀ i < e₀, p i = 0 := fun i hi => by
    by_contra hne; exact Nat.find_min hex hi hne
  have hq : Fintype.card Fq ≠ 0 := Fintype.card_ne_zero
  have hL : addCompG (Fintype.card Fq) p φ.phiCoeffsG e₀ =
      p e₀ * theta Fq Kb ^ (Fintype.card Fq ^ e₀) := by
    unfold addCompG
    rw [Finset.sum_eq_single e₀]
    · simp [DrinfeldData.phiCoeffsG]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [hlow i (by omega), zero_mul]
    · simp
  have hR : addCompG (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ m)) p e₀ =
      theta Fq Kb ^ m * p e₀ := by
    unfold addCompG
    rw [Finset.sum_eq_single 0]
    · simp [phiAG_X_pow_zero]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [hlow (e₀ - i) (by omega), zero_pow (pow_ne_zero _ hq), mul_zero]
    · simp
  have h2 := congrFun h e₀
  rw [hL, hR, mul_comm] at h2
  exact ⟨e₀, theta_pow_inj (mul_right_cancel₀ hpe h2)⟩

end Lowest

/-! ## The module `χ_p` with `m = p` -/

theorem ringChar_prime : (ringChar Fq).Prime := CharP.char_is_prime Fq (ringChar Fq)

theorem ringChar_pos : 0 < ringChar Fq := (ringChar_prime (Fq := Fq)).pos

section ChiP

variable (Fq) (Kb : Type v) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `θ^{1/p}`. -/
def rootP : Kb :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (theta Fq Kb)
    (ringChar_pos (Fq := Fq)))

variable {Fq Kb}

theorem rootP_pow : rootP Fq Kb ^ ringChar Fq = theta Fq Kb :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (theta Fq Kb)
    (ringChar_pos (Fq := Fq)))

variable (Fq Kb) in
/-- `D(Z) = θ^{1/p} Z + Z^q`. -/
def dP : ℕ → Kb := fun j => if j = 0 then rootP Fq Kb else if j = 1 then 1 else 0

theorem dP_supp : ∀ i, 1 < i → dP Fq Kb i = 0 := fun i hi => by
  simp only [dP]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem dP_one : dP Fq Kb 1 = 1 := by simp [dP]

theorem dPK_spec :
    (∀ i, 1 * ringChar Fq < i → addCompPowG (Fintype.card Fq) (dP Fq Kb) (ringChar Fq) i = 0) ∧
      addCompPowG (Fintype.card Fq) (dP Fq Kb) (ringChar Fq) (1 * ringChar Fq) ≠ 0 :=
  addCompPowG_support_top (Fq := Fq) (dP Fq Kb) dP_supp (by rw [dP_one]; exact one_ne_zero)
    (ringChar Fq)

variable (Fq Kb) in
/-- The module `χ_p`: `χ_{p,T} = D^{∘p}`, of rank `p`. -/
def chiP : DrinfeldData Fq Kb where
  s := 1
  s_pos := one_pos
  r := ringChar Fq
  r_pos := ringChar_pos
  κ := fun j => if j = 0 then 0 else addCompPowG (Fintype.card Fq) (dP Fq Kb) (ringChar Fq) j
  κ_alg := fun _ => Algebra.IsAlgebraic.isAlgebraic _
  κ_top := by
    rw [ite_eq_right (ringChar_pos (Fq := Fq)).ne']
    simpa using (dPK_spec (Fq := Fq) (Kb := Kb)).2
  κ_supp := fun j hj => by
    rcases hj with rfl | hj
    · simp
    · rw [ite_eq_right (by omega)]
      exact (dPK_spec (Fq := Fq) (Kb := Kb)).1 j (by simpa using hj)

theorem chiP_phi : (chiP Fq Kb).phiCoeffsG =
    addCompPowG (Fintype.card Fq) (dP Fq Kb) (ringChar Fq) := by
  funext j
  unfold DrinfeldData.phiCoeffsG
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl, DenisAxSchanuel.addCompPowG_zero (Fq := Fq)]
    simp only [dP, ite_eq_left]
    exact rootP_pow.symm
  · simp [h0, chiP]

theorem dP_morph : IsMorphG (chiP Fq Kb) (chiP Fq Kb) (dP Fq Kb) :=
  ⟨rfl, rfl, ⟨1, dP_supp⟩, by rw [chiP_phi]; exact (addCompPowG_comm (Fq := Fq) _ _).symm⟩

/-- `E_{χ_p} = k(θ^{1/p})` has inseparable degree `p`. Upper bound: `m ≤ r = p` and `m` is a
power of `p`; lower bound: `θ^{1/p} = dD ∈ E`, and if `m = 1` then `θ^{1/p}` is separable over
`k`, so `k(θ^{1/p}) = k(θ) = k` and `θ` would be a `p`-th power in `k`. -/
theorem finInsepDegree_chiP :
    Field.finInsepDegree (RatFunc Fq) (endField (chiP Fq Kb)) = ringChar Fq := by
  set E := endField (chiP Fq Kb)
  have hE : FiniteDimensional (RatFunc Fq) E := endField_finiteDimensional_rel (chiP Fq Kb) rfl
  obtain ⟨a, ha⟩ := finInsepDegree_eq_ringChar_pow E hE
  have hp : (ringChar Fq).Prime := ringChar_prime
  obtain ⟨N0⟩ := exists_normData (chiP Fq Kb) rfl
  have hm0 : 0 < N0.m := by rw [N0.m_eq, ha]; exact pow_pos hp.pos _
  have hr := N0.rank_eq hm0
  have hP : N0.P ≠ 0 := fun h => by
    have := N0.P_zero; rw [h] at this; exact zero_ne_one this
  rw [← isMorphG_rank_eq N0.P_morph hP] at hr
  have hle : N0.m ≤ ringChar Fq := by
    have h1 : (chiP Fq Kb).r = ringChar Fq := rfl
    rw [← h1, hr]; exact Nat.le_mul_of_pos_right _ N0.φnat.r_pos
  rw [N0.m_eq, ha] at hle
  have haf : a ≤ 1 := by
    have : ringChar Fq ^ a ≤ ringChar Fq ^ 1 := by simpa using hle
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this
  rw [ha]
  rcases Nat.lt_or_ge a 1 with hlt | hge
  swap
  · rw [show a = 1 by omega, pow_one]
  exfalso
  have ha0 : a = 0 := by omega
  have hδ : rootP Fq Kb ∈ E :=
    IntermediateField.subset_adjoin _ _ ⟨dP Fq Kb, dP_morph, rfl⟩
  have hsep := isSeparable_pow_finInsepDegree E hδ
  rw [ha, ha0, pow_zero, pow_one] at hsep
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (RatFunc Fq) (ringChar Fq) := ProdModule.charP_ratFunc
  have : ExpChar (RatFunc Fq) (ringChar Fq) := ExpChar.prime hp
  have h1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable
    (RatFunc Fq) Kb hsep (ringChar Fq) 1
  have hy : rootP Fq Kb ^ ringChar Fq ^ 1 = algebraMap (RatFunc Fq) Kb RatFunc.X := by
    rw [pow_one]; exact rootP_pow
  rw [hy, IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ _)]
    at h1
  have hmem : rootP Fq Kb ∈ (⊥ : IntermediateField (RatFunc Fq) Kb) :=
    h1 ▸ IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨g, hg⟩ := IntermediateField.mem_bot.mp hmem
  have hgX : g ^ ringChar Fq = RatFunc.X :=
    (algebraMap (RatFunc Fq) Kb).injective (by rw [map_pow, hg]; exact rootP_pow)
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hgX
    exact RatFunc.X_ne_zero hgX.symm
  have hdeg := congrArg RatFunc.intDegree hgX
  rw [WeakZilberPink.Supporting.intDegree_pow' g hg0, RatFunc.intDegree_X] at hdeg
  have h1' := Int.eq_one_of_mul_eq_one_right (by positivity) hdeg
  have : ringChar Fq = 1 := by exact_mod_cast h1'
  exact hp.one_lt.ne' this

end ChiP

/-! ## `pi_normalization` fails for `G = χ_p` when `q ≠ p` -/

section Counterexample

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- If `q` is not prime, `p` is not a power of `q`. -/
theorem ringChar_ne_card_pow (hq : ringChar Fq ≠ Fintype.card Fq) (e : ℕ) :
    Fintype.card Fq ^ e ≠ ringChar Fq := by
  have hp : (ringChar Fq).Prime := ringChar_prime
  obtain ⟨f, -, hf⟩ := FiniteField.card Fq (ringChar Fq)
  intro h
  rcases e with _ | e
  · rw [pow_zero] at h; exact hp.one_lt.ne h
  · rw [hf, ← pow_mul] at h
    have h' : ringChar Fq ^ ((f : ℕ) * (e + 1)) = ringChar Fq ^ 1 := by rw [h, pow_one]
    have hfe := Nat.pow_right_injective hp.two_le h'
    have hf1 : (f : ℕ) = 1 := Nat.eq_one_of_mul_eq_one_right hfe
    exact hq (by rw [hf, hf1, pow_one])

/-- **`pi_normalization` is false (statement issue).** For every `Fq` with `q ≠ p` there is a
product `G = χ_p` (`n = 1`, `m_1 = p`) for which the conclusion of `pi_normalization` fails:
there is no nonzero `q`-polynomial `π_1` with `π_1 ∘ χ_{p,T} = ψ_{T^p} ∘ π_1`. -/
theorem pi_normalization_false (hq : ringChar Fq ≠ Fintype.card Fq) :
    ∃ G : ProdModule Fq Kb, ¬ ∃ (Gn : ProdModule Fq Kb) (hn : Gn.n = G.n)
      (π : Fin Gn.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized Gn ∧ (∀ i, Gn.φ (Fin.cast hn.symm i) = G.cd.ψ (G.cd.cls i)) ∧
      (∀ i, ∃ p : ℕ → Kb, p ≠ 0 ∧
        π (Fin.cast hn.symm i) =
          ∑ᶠ e : ℕ, MvPolynomial.C (p e) * MvPolynomial.X i ^ (Fintype.card Fq ^ e) ∧
        addCompG (Fintype.card Fq) p (G.φ i).phiCoeffsG =
          addCompG (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ G.m i)) p) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
        IsAdmissible G Gn C π ∧
          ∀ y : Fin G.n → C, IsTorsion Gn C (polyMap π C y) → IsTorsion G C y := by
  obtain ⟨G, e, hG⟩ := WeakZilberPink.Supporting.exists_prodModule_of
    (fun _ : Fin 1 => chiP Fq Kb) (fun _ => rfl)
  refine ⟨G, ?_⟩
  rintro ⟨Gn, hn, π, -, -, hπ, -⟩
  set i := e.symm 0
  obtain ⟨p, hp0, -, hp⟩ := hπ i
  obtain ⟨k, hk⟩ := pow_eq_of_addCompG_phiAG _ _ _ p hp0 hp
  have hm : G.m i = ringChar Fq := by
    show (G.N i).m = _
    rw [(G.N i).m_eq, hG i]
    exact finInsepDegree_chiP
  exact ringChar_ne_card_pow hq k (hk.trans hm)

end Counterexample

/-- A field with `q ≠ p`: `𝔽_4 = GaloisField 2 2`. -/
theorem galoisField_two_two_ne :
    letI := Fintype.ofFinite (GaloisField 2 2)
    ringChar (GaloisField 2 2) ≠ Fintype.card (GaloisField 2 2) := by
  let := Fintype.ofFinite (GaloisField 2 2)
  have h1 : ringChar (GaloisField 2 2) = 2 := ringChar.eq (GaloisField 2 2) 2
  have h2 : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num)
  rw [h1, h2]; norm_num

/-! ## `lem:maximal`, first part: `maximal_isogeny`

Statement-first split. `exists_conductor`: the integral closure `𝒪'` of `A` in `E_ψ` is a finite
`A`-module and `𝒪 ⊗ F = E`, so some `a ≠ 0` has `a 𝒪' ⊆ 𝒪 = End ψ`.
`exists_isog_of_conductor`: the algebraic form of `Λ' = 𝒪'Λ`: with `u_x ∈ End ψ` the endomorphism
of differential `a x` (`x ∈ 𝒪'`), the finite `ψ_T`-stable group `H = ∑_{x ∈ 𝒪'} u_x(ψ[a])` (the
image `e_Λ(𝒪'Λ)`) is the kernel of a separable isogeny `P : ψ → ψ'` (compare
`DenisAxSchanuel.exists_isog_theta_root`, which is the case `𝒪' = 𝒪[θ^{1/m}]`), and every
`x ∈ 𝒪'` descends to an endomorphism of `ψ'` with differential `x`. -/

section Maximal

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Helper (proved).** A conductor of `End ψ` in the maximal order: `Conductor.exists_conductor_of_div`
with `R = endDiffs ψ` (closed under `+`, `·`, containing `A`) and `E_ψ ⊆ R / A`
(`endField_eq_div`). -/
theorem exists_conductor (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ x ∈ endField ψ,
      (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem x → polyToK a * x ∈ endDiffs ψ := by
  have := endField_finiteDimensional_rel ψ hs
  refine Conductor.exists_conductor_of_div (endField ψ) (endDiffs ψ)
    (fun _ _ hx hy => endDiffs_add hx hy) (fun _ _ hx hy => endDiffs_mul hx hy)
    (fun c => endDiffs_aeval hs c) fun e he => ?_
  obtain ⟨d, hd, i, j, hij, rfl⟩ := endField_eq_div hs he
  have hX : polyToK (Fq := Fq) (Kb := Kb) Polynomial.X = theta Fq Kb := by
    show algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) = _
    rw [RatFunc.algebraMap_X]; rfl
  have hc : polyToK (Fq := Fq) (Kb := Kb) (Polynomial.X ^ j - Polynomial.X ^ i) =
      theta Fq Kb ^ j - theta Fq Kb ^ i := by
    rw [map_sub, map_pow, map_pow, hX]
  have hne : theta Fq Kb ^ j - theta Fq Kb ^ i ≠ 0 := theta_pow_sub_ne_zero_G hij
  refine ⟨Polynomial.X ^ j - Polynomial.X ^ i, fun h => hne (by rw [← hc, h, map_zero]), ?_⟩
  rw [hc, div_mul_cancel₀ _ hne]
  exact hd

/-- Two endomorphisms with the same differential are equal. -/
theorem endo_eq_of_diff {ψ : DrinfeldData Fq Kb} {b c : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    (hc : IsMorphG ψ ψ c) (h0 : b 0 = c 0) : b = c := by
  by_contra hne
  exact IsMorphG.coeff_zero_ne_zero (isMorphG_sub hb hc) (sub_ne_zero.2 hne) (by simp [h0])

theorem polyToK_injective : Function.Injective (polyToK (Fq := Fq) (Kb := Kb)) := by
  unfold polyToK
  rw [RingHom.coe_comp]
  exact (algebraMap (RatFunc Fq) Kb).injective.comp
    (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))

/-- Evaluation through an identity of composites (no condition on the bounds). -/
theorem evA_comp_eq' {b c b' c' : ℕ → Kb} {Nb Nc Nb' Nc' : ℕ} (hb : ∀ i, Nb < i → b i = 0)
    (hc : ∀ i, Nc < i → c i = 0) (hb' : ∀ i, Nb' < i → b' i = 0) (hc' : ∀ i, Nc' < i → c' i = 0)
    (h : addCompG (Fintype.card Fq) b c = addCompG (Fintype.card Fq) b' c') (x : Kb) :
    evA Fq Nb b (evA Fq Nc c x) = evA Fq Nb' b' (evA Fq Nc' c' x) := by
  rw [← evA_comp hb hc, ← evA_comp hb' hc', h]
  have hs1 : ∀ n, Nb + Nc < n → addCompG (Fintype.card Fq) b' c' n = 0 := fun n hn => by
    rw [← h]; exact addCompG_support_le Fq hb hc hn
  have hs2 : ∀ n, Nb' + Nc' < n → addCompG (Fintype.card Fq) b' c' n = 0 := fun n hn =>
    addCompG_support_le Fq hb' hc' hn
  rw [← evA_eq_of_le hs1 (le_max_left (Nb + Nc) (Nb' + Nc')),
    ← evA_eq_of_le hs2 (le_max_right (Nb + Nc) (Nb' + Nc'))]

/-- **Helper (proved).** The isogeny `ψ → ψ/H`, `H = ∑_{x ∈ 𝒪'} u_x(ψ[a]) = e_Λ(𝒪'Λ)`, given a
conductor `a`: `u_x` is the endomorphism with differential `a x`; `H ⊆ ψ[a]` is finite and
`ψ_T`-stable; if `ψ_a(y) ∈ H` then `u_x(y) ∈ H` (using `u_x ∘ u_{x'} = u_{xx'} ∘ ψ_a`), so `u_x`
descends to an endomorphism of `ψ/H` with differential `x`. -/
theorem exists_isog_of_conductor (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (a : Polynomial Fq)
    (ha : a ≠ 0) (hcond : ∀ x ∈ endField ψ,
      (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem x → polyToK a * x ∈ endDiffs ψ) :
    ∃ (ψ' : DrinfeldData Fq Kb) (P : ℕ → Kb), IsMorphG ψ ψ' P ∧ P 0 = 1 ∧
      ∀ x ∈ endField ψ, (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem x → x ∈ endDiffs ψ' := by
  classical
  let _ : Algebra Fq Kb :=
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  set α : Kb := polyToK (Fq := Fq) (Kb := Kb) a with hαdef
  have hα : α ≠ 0 := by
    intro h
    rw [hαdef, ← map_zero (polyToK (Fq := Fq) (Kb := Kb))] at h
    exact ha (polyToK_injective h)
  obtain ⟨B, hB, hB0⟩ := endDiffs_aeval (φ := ψ) hs a
  have hB0' : B 0 = α := hB0
  have hBne : B ≠ 0 := fun h => hα (by rw [← hB0', h]; rfl)
  obtain ⟨NB, hBt, hBs⟩ := exists_top_coeff hB.2.2.1 hBne
  set O' : Set Kb := {x | x ∈ endField ψ ∧ (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem x}
    with hO'
  have hO'mul : ∀ x ∈ O', ∀ x' ∈ O', x * x' ∈ O' := fun x hx x' hx' =>
    ⟨mul_mem hx.1 hx'.1, RingHom.IsIntegralElem.mul _ hx.2 hx'.2⟩
  have hUex : ∀ x, ∃ U : ℕ → Kb, x ∈ O' → IsMorphG ψ ψ U ∧ U 0 = α * x := by
    intro x
    by_cases hx : x ∈ O'
    · obtain ⟨U, hU, hU0⟩ := hcond x hx.1 hx.2
      exact ⟨U, fun _ => ⟨hU, hU0⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose U hU using hUex
  have hUN : ∀ x, ∃ N, x ∈ O' → ∀ i, N < i → U x i = 0 := by
    intro x
    by_cases hx : x ∈ O'
    · obtain ⟨N, hN⟩ := (hU x hx).1.2.2.1
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose NU hUs using hUN
  set bL := addLinG Fq NB B with hbL
  set uL : Kb → Module.End Fq Kb := fun x => addLinG Fq (NU x) (U x) with huL
  set tL := addLinG Fq ψ.r ψ.phiCoeffsG with htL
  have hφ := isMorphG_phiCoeffsG ψ hs
  have hφs := phiCoeffsG_support ψ
  have hub : ∀ x ∈ O', ∀ y, bL (uL x y) = uL x (bL y) := fun x hx y =>
    evA_comp_eq' hBs (hUs x hx) (hUs x hx) hBs (isMorphG_endo_comm hB (hU x hx).1) y
  have hut : ∀ x ∈ O', ∀ y, tL (uL x y) = uL x (tL y) := fun x hx y =>
    evA_comp_eq' hφs (hUs x hx) (hUs x hx) hφs (isMorphG_endo_comm hφ (hU x hx).1) y
  have hbt : ∀ y, tL (bL y) = bL (tL y) := fun y =>
    evA_comp_eq' hφs hBs hBs hφs (isMorphG_endo_comm hφ hB) y
  have hcomp : ∀ x ∈ O', ∀ x' ∈ O', ∀ y, uL x (uL x' y) = uL (x * x') (bL y) := by
    intro x hx x' hx' y
    have hxx' := hO'mul x hx x' hx'
    refine evA_comp_eq' (hUs x hx) (hUs x' hx') (hUs _ hxx') hBs ?_ y
    refine endo_eq_of_diff (isMorphG_comp_any (hU x' hx').1 (hU x hx).1)
      (isMorphG_comp_any hB (hU _ hxx').1) ?_
    rw [addCompG_zero_apply, addCompG_zero_apply, (hU x hx).2, (hU x' hx').2, (hU _ hxx').2,
      hB0']
    ring
  have hsurj : Function.Surjective bL := evA_surjective hBt
  have hkerfin : (LinearMap.ker bL : Set Kb).Finite :=
    (evA_zeroSet_finite (Fq := Fq) hBt).subset fun y hy => hy
  set H : Submodule Fq Kb := ⨆ x ∈ O', (LinearMap.ker bL).map (uL x) with hHdef
  have hmem : ∀ x ∈ O', ∀ y, bL y = 0 → uL x y ∈ H := fun x hx y hy =>
    Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx
      (Submodule.mem_map_of_mem (LinearMap.mem_ker.2 hy)))
  have hHker : H ≤ LinearMap.ker bL := iSup₂_le fun x hx => by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : bL y = 0 := hy
    show bL (uL x y) = 0
    rw [hub x hx, hy', map_zero]
  have hHfin : (H : Set Kb).Finite := hkerfin.subset hHker
  have hspan : Submodule.span Fq (hHfin.toFinset : Set Kb) = H := by
    rw [Set.Finite.coe_toFinset, Submodule.span_eq]
  obtain ⟨NP, P, hPs, hPN, hP1, -, hPz⟩ :=
    exists_subspacePoly (Fq := Fq) (⊤ : Subfield Kb) hHfin.toFinset (fun _ _ => trivial)
  rw [hspan] at hPz
  have hHt : ∀ w ∈ H, tL w ∈ H := by
    have hle : H ≤ H.comap tL := iSup₂_le fun x hx => by
      rintro _ ⟨y, hy, rfl⟩
      show tL (uL x y) ∈ H
      rw [hut x hx]
      exact hmem x hx _ (by rw [← hbt, LinearMap.mem_ker.1 hy, map_zero])
    exact fun w hw => hle hw
  obtain ⟨ψ', hP⟩ := exists_quotient_module ψ hs hPs hPN (by rw [hP1]; exact one_ne_zero)
    (fun i => Algebra.IsAlgebraic.isAlgebraic _) (fun x hx => (hPz _).2 (hHt x ((hPz x).1 hx)))
  have hPne : P ≠ 0 := fun h => one_ne_zero (by rw [← hP1, h]; rfl)
  have hkey : ∀ x ∈ O', ∀ y, bL y ∈ H → uL x y ∈ H := by
    intro x hx
    let H' : Submodule Fq Kb :=
      { carrier := {w | ∀ y, bL y = w → uL x y ∈ H}
        add_mem' := by
          intro w1 w2 h1 h2 y hy
          obtain ⟨y1, hy1⟩ := hsurj w1
          have h3 : bL (y - y1) = w2 := by rw [map_sub, hy, hy1, add_sub_cancel_left]
          rw [show y = y1 + (y - y1) by abel, map_add]
          exact add_mem (h1 y1 hy1) (h2 _ h3)
        zero_mem' := fun y hy => hmem x hx y hy
        smul_mem' := by
          intro c w hw y hy
          obtain ⟨y1, hy1⟩ := hsurj w
          have h3 : bL (y - c • y1) = 0 := by rw [map_sub, map_smul, hy, hy1, sub_self]
          rw [show y = (y - c • y1) + c • y1 by abel, map_add, map_smul]
          exact add_mem (hmem x hx _ h3) (H.smul_mem c (hw y1 hy1)) }
    have hle : H ≤ H' := iSup₂_le fun x' hx' => by
      rintro _ ⟨h, hh, rfl⟩ y hy
      obtain ⟨g, hg⟩ := hsurj h
      have h1 : bL (y - uL x' g) = 0 := by rw [map_sub, hy, hub x' hx', hg, sub_self]
      rw [show y = (y - uL x' g) + uL x' g by abel, map_add]
      refine add_mem (hmem x hx _ h1) ?_
      rw [hcomp x hx x' hx' g, hg]
      exact hmem _ (hO'mul x hx x' hx') h (LinearMap.mem_ker.1 hh)
    exact fun y hy => hle hy y rfl
  refine ⟨ψ', P, hP, hP1, fun x hxE hxi => ?_⟩
  have hx : x ∈ O' := ⟨hxE, hxi⟩
  obtain ⟨D, hD, hD0⟩ := exists_endo_of_kernel hP hPne (hU x hx).1 hB hBne hPs (hUs x hx) hBs
    (fun y hy => (hPz _).2 (hkey x hx y ((hPz _).1 hy)))
  refine ⟨D, hD, ?_⟩
  rw [(hU x hx).2, hB0'] at hD0
  exact mul_right_cancel₀ hα (hD0.trans (mul_comm _ _))

/-- `lem:maximal`, first part, from the two helpers. -/
theorem maximal_isogeny_proof (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) :
    ∃ (ψ' : DrinfeldData Fq Kb) (P : ℕ → Kb), IsMorphG ψ ψ' P ∧ P 0 ≠ 0 ∧ IsMaxOrder ψ' ∧
      endField ψ' = endField ψ := by
  obtain ⟨a, ha, hcond⟩ := exists_conductor ψ hs
  obtain ⟨ψ', P, hP, hP0, hint⟩ := exists_isog_of_conductor ψ hs a ha hcond
  have hPne : P ≠ 0 := fun h => by rw [h] at hP0; exact zero_ne_one hP0
  have hE : endField ψ = endField ψ' := endField_eq_of_isog hP hPne
  refine ⟨ψ', P, hP, by rw [hP0]; exact one_ne_zero, fun x hx hxi => hint x (hE ▸ hx) hxi,
    hE.symm⟩

end Maximal

/-! ## Generic facts on additive polynomials over a field `C ⊇ K₀` -/

section EvalAddGeneric

variable {K₀ : Type v} [Field K₀] [Algebra (RatFunc Fq) K₀]

/-- Evaluation of a composite is composition (over any `C ⊇ K₀`). -/
theorem evalAdd_comp_C {C : Type u} [Field C] [Algebra K₀ C] {a b : ℕ → K₀} {A B : ℕ}
    (ha : ∀ i, A < i → a i = 0) (hb : ∀ i, B < i → b i = 0) (z : C) :
    evalAdd (Fintype.card Fq) (addCompG (Fintype.card Fq) a b) z =
      evalAdd (Fintype.card Fq) a (evalAdd (Fintype.card Fq) b z) := by
  letI : Algebra (RatFunc Fq) C :=
    ((algebraMap K₀ C).comp (algebraMap (RatFunc Fq) K₀)).toAlgebra
  exact evalAdd_addCompG_K ha hb z

theorem evalAdd_phiAG_X (φ : DrinfeldData Fq K₀) {C : Type u} [Field C] [Algebra K₀ C] (z : C) :
    evalAdd (Fintype.card Fq) (phiAG φ Polynomial.X) z =
      evalAdd (Fintype.card Fq) φ.phiCoeffsG z := by
  rw [← ZilberPink.Infra.phiEnd_apply]
  simp [ZilberPink.Infra.phiEnd]
  rfl

theorem evalAdd_phiAG_C (φ : DrinfeldData Fq K₀) {C : Type u} [Field C] [Algebra K₀ C] (c : Fq)
    (z : C) :
    evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.C c)) z =
      Periodic.iotaK (Kb := K₀) C c * z := by
  rw [← ZilberPink.Infra.phiEnd_apply]
  simp [ZilberPink.Infra.phiEnd]
  rfl

theorem phiAG_X_pow (ψ : DrinfeldData Fq K₀) (m : ℕ) :
    phiAG ψ (Polynomial.X ^ m) = addCompPowG (Fintype.card Fq) ψ.phiCoeffsG m := by
  funext j
  unfold phiAG
  rw [Polynomial.support_X_pow (R := Fq) m, Finset.sum_singleton, Polynomial.coeff_X_pow_self,
    map_one, map_one, one_mul]

/-- A morphism intertwines `φ_a` and `ψ_a` for every `a ∈ A`, on any `C ⊇ K₀`. -/
theorem evalAdd_morph_phiAG {φ ψ : DrinfeldData Fq K₀} {P : ℕ → K₀} (hP : IsMorphG φ ψ P)
    {C : Type u} [Field C] [Algebra K₀ C] (a : Polynomial Fq) (z : C) :
    evalAdd (Fintype.card Fq) P (evalAdd (Fintype.card Fq) (phiAG φ a) z) =
      evalAdd (Fintype.card Fq) (phiAG ψ a) (evalAdd (Fintype.card Fq) P z) := by
  classical
  have : CharP C (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) K₀ C
  obtain ⟨-, -, ⟨NP, hNP⟩, hPc⟩ := hP
  have hT : ∀ w : C, evalAdd (Fintype.card Fq) P (evalAdd (Fintype.card Fq) φ.phiCoeffsG w) =
      evalAdd (Fintype.card Fq) ψ.phiCoeffsG (evalAdd (Fintype.card Fq) P w) := fun w => by
    rw [← evalAdd_comp_C hNP (phiCoeffsG_support φ), hPc,
      evalAdd_comp_C (phiCoeffsG_support ψ) hNP]
  have hC : ∀ (c : Fq) (w : C), evalAdd (Fintype.card Fq) P (Periodic.iotaK (Kb := K₀) C c * w) =
      Periodic.iotaK (Kb := K₀) C c * evalAdd (Fintype.card Fq) P w := fun c w => by
    rw [Periodic.evalAdd_eq_range' _ hNP, Periodic.evalAdd_eq_range' _ hNP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_pow, Periodic.iotaK_pow]
    ring
  have hadd : ∀ w w' : C, evalAdd (Fintype.card Fq) P (w + w') =
      evalAdd (Fintype.card Fq) P w + evalAdd (Fintype.card Fq) P w' :=
    ZilberPink.Infra.evalAdd_add_of_supp C hNP
  induction a using Polynomial.induction_on generalizing z with
  | C c => rw [evalAdd_phiAG_C, evalAdd_phiAG_C, hC]
  | add a b ha hb =>
    rw [ZilberPink.Infra.evalAdd_phiAG_add_left, ZilberPink.Infra.evalAdd_phiAG_add_left, hadd,
      ha, hb]
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.X * (Polynomial.C c * Polynomial.X ^ n) := by ring
    rw [e, ZilberPink.Infra.evalAdd_phiAG_mul φ C Polynomial.X _ z,
      ZilberPink.Infra.evalAdd_phiAG_mul ψ C Polynomial.X _ _, evalAdd_phiAG_X, evalAdd_phiAG_X,
      hT, ih]

/-- The polynomial `∑_{e ≤ N} b_e X^{Q^e}` over `C`. -/
def addPolyC (Q : ℕ) (b : ℕ → K₀) (N : ℕ) (C : Type*) [Field C] [Algebra K₀ C] : Polynomial C :=
  ∑ e ∈ Finset.range (N + 1), Polynomial.C (algebraMap K₀ C (b e)) * Polynomial.X ^ (Q ^ e)

theorem addPolyC_eval {Q : ℕ} {b : ℕ → K₀} {N : ℕ} (hb : ∀ i, N < i → b i = 0) {C : Type*}
    [Field C] [Algebra K₀ C] (x : C) : (addPolyC Q b N C).eval x = evalAdd Q b x := by
  unfold evalAdd addPolyC
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  exact hi (by rw [hb i (by omega), map_zero, zero_mul])

theorem addPolyC_coeff {Q : ℕ} (hQ : 2 ≤ Q) (b : ℕ → K₀) {N e : ℕ} (he : e ≤ N) {C : Type*}
    [Field C] [Algebra K₀ C] : (addPolyC Q b N C).coeff (Q ^ e) = algebraMap K₀ C (b e) := by
  classical
  have hinj : Function.Injective (fun e : ℕ => Q ^ e) := Nat.pow_right_injective hQ
  rw [addPolyC, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single e]
  · simp
  · intro c _ hc
    rw [if_neg (fun h => hc (hinj h.symm)), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Fibres of a nonzero additive polynomial are finite. -/
theorem evalAdd_fiber_finite {Q : ℕ} (hQ : 2 ≤ Q) {b : ℕ → K₀} (hb0 : b ≠ 0) {N : ℕ}
    (hb : ∀ i, N < i → b i = 0) (C : Type*) [Field C] [Algebra K₀ C] (c : C) :
    {x : C | evalAdd Q b x = c}.Finite := by
  classical
  obtain ⟨e, he⟩ : ∃ e, b e ≠ 0 := by
    by_contra h; push Not at h; exact hb0 (funext h)
  have heN : e ≤ N := by by_contra h; exact he (hb e (by omega))
  set F := addPolyC Q b N C - Polynomial.C c
  have hQe : Q ^ e ≠ 0 := pow_ne_zero _ (by omega)
  have hcoeff : F.coeff (Q ^ e) ≠ 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg hQe, sub_zero, addPolyC_coeff hQ b heN]
    exact (map_ne_zero _).2 he
  have hF : F ≠ 0 := fun h => hcoeff (by rw [h, Polynomial.coeff_zero])
  refine F.roots.toFinset.finite_toSet.subset fun x hx => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hF, Polynomial.IsRoot,
    F, Polynomial.eval_sub, Polynomial.eval_C, addPolyC_eval hb]
  exact sub_eq_zero.2 hx

/-- A nonzero additive polynomial is surjective on an algebraically closed field. -/
theorem evalAdd_surj {Q : ℕ} (hQ : 2 ≤ Q) {b : ℕ → K₀} (hb0 : b ≠ 0) {N : ℕ}
    (hb : ∀ i, N < i → b i = 0) (C : Type*) [Field C] [IsAlgClosed C] [Algebra K₀ C] :
    Function.Surjective (evalAdd (Ω := C) Q b) := by
  classical
  intro c
  obtain ⟨e, he⟩ : ∃ e, b e ≠ 0 := by
    by_contra h; push Not at h; exact hb0 (funext h)
  have heN : e ≤ N := by by_contra h; exact he (hb e (by omega))
  set F := addPolyC Q b N C - Polynomial.C c
  have hQe : Q ^ e ≠ 0 := pow_ne_zero _ (by omega)
  have hcoeff : F.coeff (Q ^ e) ≠ 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg hQe, sub_zero, addPolyC_coeff hQ b heN]
    exact (map_ne_zero _).2 he
  have hF : F ≠ 0 := fun h => hcoeff (by rw [h, Polynomial.coeff_zero])
  have hdeg : F.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hF]
    have h1 := Polynomial.le_natDegree_of_ne_zero hcoeff
    intro h0
    have : F.natDegree = 0 := by exact_mod_cast h0
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hdeg
  refine ⟨x, ?_⟩
  simp only [Polynomial.IsRoot, F, Polynomial.eval_sub, Polynomial.eval_C, addPolyC_eval hb] at hx
  exact sub_eq_zero.1 hx

/-- The kernel of `φ_a` (`a ≠ 0`) on `C` is finite. -/
theorem ker_phiAG_finite (φ : DrinfeldData Fq K₀) {a : Polynomial Fq} (ha : a ≠ 0) (C : Type*)
    [Field C] [Algebra K₀ C] : {w : C | evalAdd (Fintype.card Fq) (phiAG φ a) w = 0}.Finite := by
  have hc : ∀ m, a.natDegree * φ.r < m → phiAG φ a m = 0 := fun m hm =>
    Invariant.phiAG_eq_zero_of_lt φ a hm
  have hne : phiAG φ a ≠ 0 := by
    intro h
    have h1 := Invariant.phiAPoly_natDegree' φ ha
    have h' : ∀ m, Invariant.phiAG φ a m = 0 := fun m => congrFun h m
    have h2 : Invariant.phiAPoly φ a = 0 := by
      simp [Invariant.phiAPoly, Invariant.addPoly, h']
    rw [h2, Polynomial.natDegree_zero] at h1
    exact pow_ne_zero _ Fintype.card_ne_zero h1.symm
  exact evalAdd_fiber_finite Fintype.one_lt_card hne hc C 0

end EvalAddGeneric

/-! ## `lem:pi` (corrected, frozen form): `pi_normalization_proof`

Statement-first split. `G^♮ = normProd G` has the class representatives `ψ_{λ(i)}` as factors,
trivial normalization data and identity class isogenies. `π_i = ∑_e p_{i,e} X_i^{p^e}` is the
`p`-polynomial `Q_i ∘ (·)^{m_i} ∘ P_i` (`exists_normFactor`, proved); the generic facts about
`p`-polynomials (additivity, finite zero set, surjectivity) and the torsion statements are proved
from the intertwining `π_i ∘ φ_{i,T} = ψ_{λ(i),T^{m_i}} ∘ π_i`; the special-subvariety clauses
(`lem:pi`(b)) are `normalization_special`, proved from the helper
`normPoly_image_specialSet` (`π(H_R) = H^♮_R`). -/

section PiNormalization

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (Fq) in
/-- `∑_e p_e x^{p^e}` (`p = char 𝔽_q`). -/
def pEval {C : Type*} [Field C] [Algebra Kb C] (p : ℕ → Kb) (x : C) : C :=
  ∑ᶠ e : ℕ, algebraMap Kb C (p e) * x ^ (ringChar Fq ^ e)

variable (Fq) in
/-- The coordinatewise `p`-polynomial map `(∑_e p_{i,e} X_i^{p^e})_i`. -/
def normPoly {n : ℕ} (p : Fin n → ℕ → Kb) : Fin n → MvPolynomial (Fin n) Kb := fun i =>
  ∑ᶠ e : ℕ, MvPolynomial.C (p i e) * MvPolynomial.X i ^ (ringChar Fq ^ e)

/-- `G^♮ = ∏_i ψ_{λ(i)}`, normalized. -/
def normProd (G : ProdModule Fq Kb) : ProdModule Fq Kb where
  n := G.n
  φ := fun i => G.cd.ψ (G.cd.cls i)
  s_eq := fun i => G.cd.ψ_s _
  N := fun i => trivNormData _ (G.cd.ψ_s _) (one_eq_finInsepDegree_rep G _)
  cd :=
    { ℓ := G.cd.ℓ
      cls := G.cd.cls
      cls_surj := G.cd.cls_surj
      ψ := G.cd.ψ
      ψ_s := G.cd.ψ_s
      iso := fun _ => addIdG
      iso_morph := fun i => (isMorphG_id (G.cd.ψ (G.cd.cls i)) (G.cd.ψ_s _)).1
      iso_ne := fun i => (isMorphG_id (G.cd.ψ (G.cd.cls i)) (G.cd.ψ_s _)).2
      sep := G.cd.sep }

theorem normProd_normalized (G : ProdModule Fq Kb) : IsNormalized (normProd G) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem polyMap_normPoly {n : ℕ} (p : Fin n → ℕ → Kb) (hp : ∀ i, (Function.support (p i)).Finite)
    (C : Type u) [Field C] [Algebra Kb C] (y : Fin n → C) (i : Fin n) :
    polyMap (normPoly Fq p) C y i = pEval Fq (p i) (y i) := by
  simp only [polyMap, normPoly, pEval]
  rw [map_finsum _ ((hp i).subset fun e he => by
    simp only [Function.mem_support, ne_eq] at he ⊢
    intro h; exact he (by rw [h, map_zero, zero_mul]))]
  simp

variable (Fq) in
/-- The value `π_i(x) = Q_i((P_i(x))^{m_i})` of the normalization factor (`P_i = (G.N i).P`,
`Q_i = G.cd.iso i`). -/
def normFactorVal (G : ProdModule Fq Kb) (i : Fin G.n) {C : Type*} [Field C] [Algebra Kb C]
    (x : C) : C :=
  evalAdd (Fintype.card Fq) (G.cd.iso i) (evalAdd (Fintype.card Fq) (G.N i).P x ^ G.m i)

/-- Frobenius: `(D(y))^{p^μ} = D^{(p^μ)}(y^{p^μ})`. -/
theorem evalAdd_pow_char {C : Type u} [Field C] [Algebra Kb C] {D : ℕ → Kb} {N : ℕ}
    (hD : ∀ i, N < i → D i = 0) (μ : ℕ) (y : C) :
    evalAdd (Fintype.card Fq) D y ^ (ringChar Fq ^ μ) =
      evalAdd (Fintype.card Fq) (fun j => D j ^ (ringChar Fq ^ μ)) (y ^ (ringChar Fq ^ μ)) := by
  have : CharP C (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb C
  have : Fact (ringChar Fq).Prime := ⟨ringChar_prime⟩
  have hD' : ∀ i, N < i → D i ^ (ringChar Fq ^ μ) = 0 := fun i hi => by
    rw [hD i hi, zero_pow (pow_ne_zero _ (ringChar_pos (Fq := Fq)).ne')]
  rw [Periodic.evalAdd_eq_range' _ hD, Periodic.evalAdd_eq_range' _ hD', sum_pow_char_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm (Fintype.card Fq ^ j)]

theorem evalAdd_addIdG {C : Type u} [Field C] [Algebra Kb C] (y : C) :
    evalAdd (Fintype.card Fq) (addIdG : ℕ → Kb) y = y := by
  unfold evalAdd
  rw [finsum_eq_single _ 0 (fun i hi => by simp [addIdG, hi])]
  simp [addIdG]

theorem evalAdd_addCompPowG_C {C : Type u} [Field C] [Algebra Kb C] {D : ℕ → Kb} {N : ℕ}
    (hD : ∀ i, N < i → D i = 0) (k : ℕ) (y : C) :
    evalAdd (Fintype.card Fq) (addCompPowG (Fintype.card Fq) D k) y =
      (fun w => evalAdd (Fintype.card Fq) D w)^[k] y := by
  induction k generalizing y with
  | zero => exact evalAdd_addIdG y
  | succ k ih =>
    rw [addCompPowG, evalAdd_comp_C hD (fun m hm => Invariant.addCompPowG_eq_zero_of_lt _
      Fintype.card_pos D N hD k m hm), Function.iterate_succ_apply', ih]

theorem evalAdd_phiAG_X_pow {C : Type u} [Field C] [Algebra Kb C] (ψ : DrinfeldData Fq Kb) (k : ℕ)
    (y : C) : evalAdd (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ k)) y =
      (fun w => evalAdd (Fintype.card Fq) ψ.phiCoeffsG w)^[k] y := by
  rw [phiAG_X_pow]
  exact evalAdd_addCompPowG_C (phiCoeffsG_support ψ) k y

/-- **Helper (proved): the factor `π_i = Q_i ∘ (·)^{m_i} ∘ P_i`** (companion paper,
Definition 2.2 and Lemma 2.3) as a nonzero finitely supported `p`-polynomial, intertwining
`φ_{i,T}` and `ψ_{λ(i),T^{m_i}}`. With `q = p^w`, `m_i = p^μ` and `R = Q_i ∘ P_i^{(m_i)}`,
`π_i(x) = R(x^{m_i}) = ∑_n R_n x^{p^{μ + w n}}`. -/
theorem exists_normFactor (G : ProdModule Fq Kb) (i : Fin G.n) :
    ∃ p : ℕ → Kb, p ≠ 0 ∧ (Function.support p).Finite ∧
      (∀ (C : Type u) [Field C] [Algebra Kb C] (x : C), pEval Fq p x = normFactorVal Fq G i x) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (x : C),
        pEval Fq p (evalAdd (Fintype.card Fq) (phiAG (G.φ i) Polynomial.X) x) =
          evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ G.m i))
            (pEval Fq p x) := by
  classical
  set N := G.N i with hNdef
  set Q := G.cd.iso i with hQdef
  have hmG : G.m i = N.m := rfl
  obtain ⟨μ, hμ⟩ := finInsepDegree_eq_ringChar_pow (endField (G.φ i))
    (endField_finiteDimensional_rel (G.φ i) (G.s_eq i))
  have hm : N.m = ringChar Fq ^ μ := N.m_eq.trans hμ
  obtain ⟨w, -, hw⟩ := FiniteField.card Fq (ringChar Fq)
  obtain ⟨NP, hNP⟩ := N.P_morph.2.2.1
  have hQm : IsMorphG N.φnat (G.cd.ψ (G.cd.cls i)) Q := G.cd.iso_morph i
  obtain ⟨NQ, hNQ⟩ := hQm.2.2.1
  set Pm : ℕ → Kb := fun e => N.P e ^ (ringChar Fq ^ μ) with hPmdef
  have hPm : ∀ e, NP < e → Pm e = 0 := fun e he => by
    simp only [hPmdef, hNP e he, zero_pow (pow_ne_zero _ (ringChar_pos (Fq := Fq)).ne')]
  set R := addCompG (Fintype.card Fq) Q Pm with hRdef
  have hR : ∀ n, NQ + NP < n → R n = 0 := fun n hn => addCompG_support_le Fq hNQ hPm hn
  set g : ℕ → ℕ := fun n => μ + (w : ℕ) * n with hgdef
  have hg : Function.Injective g := fun a b h => by
    have h' : (w : ℕ) * a = (w : ℕ) * b := by simp only [hgdef] at h; omega
    exact Nat.eq_of_mul_eq_mul_left w.pos h'
  -- `π(x) = R(x^m)`
  have hval : ∀ (C : Type u) [Field C] [Algebra Kb C] (x : C),
      normFactorVal Fq G i x = evalAdd (Fintype.card Fq) R (x ^ (ringChar Fq ^ μ)) := by
    intro C _ _ x
    rw [normFactorVal, hmG, hm, evalAdd_pow_char hNP μ x, ← evalAdd_comp_C hNQ hPm]
  have hform : ∀ (C : Type u) [Field C] [Algebra Kb C] (x : C),
      pEval Fq (Function.extend g R 0) x = normFactorVal Fq G i x := by
    intro C _ _ x
    rw [hval, pEval, evalAdd]
    have hsupp : Function.support (fun k => algebraMap Kb C (Function.extend g R 0 k) *
        x ^ (ringChar Fq ^ k)) ⊆ Set.range g := by
      intro k hk
      by_contra hkr
      apply hk
      have : Function.extend g R 0 k = 0 := by
        rw [Function.extend_apply' _ _ _ (fun ⟨n, hn⟩ => hkr ⟨n, hn⟩)]; rfl
      simp [this]
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (Set.range g)
      (fun k hk => ⟨fun _ => hsupp hk, fun _ => trivial⟩), finsum_mem_range hg]
    refine finsum_congr fun n => ?_
    rw [hg.extend_apply, hw, hgdef]
    simp only
    rw [pow_add, pow_mul, pow_mul]
  refine ⟨Function.extend g R 0, ?_, ?_, hform, ?_⟩
  · intro h0
    have h := congrFun h0 (g 0)
    rw [hg.extend_apply] at h
    have hR0 : R 0 = Q 0 := by
      simp [hRdef, addCompG, hPmdef, N.P_zero]
    exact IsMorphG.coeff_zero_ne_zero hQm (G.cd.iso_ne i) (hR0 ▸ h)
  · refine ((Set.finite_Iic (NQ + NP)).image g).subset fun k hk => ?_
    by_cases h : ∃ n, g n = k
    · obtain ⟨n, rfl⟩ := h
      rw [Function.mem_support, hg.extend_apply] at hk
      exact ⟨n, Set.mem_Iic.2 (by by_contra hn; exact hk (hR n (by omega))), rfl⟩
    · rw [Function.mem_support, Function.extend_apply' _ _ _ h] at hk
      exact absurd rfl hk
  · intro C _ _ _ x
    obtain ⟨ND, hND⟩ := N.D_morph.2.2.1
    have hD' : ∀ j, ND < j → N.D j ^ (ringChar Fq ^ μ) = 0 := fun j hj => by
      rw [hND j hj, zero_pow (pow_ne_zero _ (ringChar_pos (Fq := Fq)).ne')]
    have hnat : N.φnat.phiCoeffsG = fun j => N.D j ^ (ringChar Fq ^ μ) := by
      funext j; rw [N.φnat_coeff j, hm]
    have hiter : ∀ (k : ℕ) (y : C), ((fun w => evalAdd (Fintype.card Fq) N.D w)^[k] y) ^
        (ringChar Fq ^ μ) = (fun w => evalAdd (Fintype.card Fq)
          (fun j => N.D j ^ (ringChar Fq ^ μ)) w)^[k] (y ^ (ringChar Fq ^ μ)) := by
      intro k
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalAdd_pow_char hND μ,
          ih]
    rw [hform, hform, normFactorVal, normFactorVal, evalAdd_morph_phiAG N.P_morph, evalAdd_phiAG_X,
      ← N.D_pow, evalAdd_addCompPowG_C hND, hmG, hm, hiter, ← hnat, ← evalAdd_phiAG_X_pow,
      evalAdd_morph_phiAG hQm, ← hm, ← hmG]

theorem pEval_eq_sum (p : ℕ → Kb) (hp : (Function.support p).Finite) {C : Type*} [Field C]
    [Algebra Kb C] (x : C) :
    pEval Fq p x = ∑ e ∈ hp.toFinset, algebraMap Kb C (p e) * x ^ (ringChar Fq ^ e) := by
  unfold pEval
  refine finsum_eq_sum_of_support_subset _ fun e he => ?_
  rw [Set.Finite.coe_toFinset, Function.mem_support]
  intro h; exact he (by simp [h])

variable (Fq) in
/-- The polynomial `∑_e p_e X^{p^e}` over `C`. -/
def pPoly (p : ℕ → Kb) (hp : (Function.support p).Finite) (C : Type*) [Field C] [Algebra Kb C] :
    Polynomial C :=
  ∑ e ∈ hp.toFinset, Polynomial.C (algebraMap Kb C (p e)) * Polynomial.X ^ (ringChar Fq ^ e)

theorem pPoly_eval (p : ℕ → Kb) (hp : (Function.support p).Finite) {C : Type*} [Field C]
    [Algebra Kb C] (x : C) : (pPoly Fq p hp C).eval x = pEval Fq p x := by
  rw [pEval_eq_sum p hp, pPoly, Polynomial.eval_finsetSum]
  simp

theorem pPoly_coeff (p : ℕ → Kb) (hp : (Function.support p).Finite) {C : Type*} [Field C]
    [Algebra Kb C] (e : ℕ) : (pPoly Fq p hp C).coeff (ringChar Fq ^ e) = algebraMap Kb C (p e) := by
  classical
  have hinj : Function.Injective (fun e : ℕ => ringChar Fq ^ e) :=
    Nat.pow_right_injective (ringChar_prime (Fq := Fq)).two_le
  rw [pPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases he : e ∈ hp.toFinset
  · rw [Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (hinj h.symm)), mul_zero]
    · intro h; exact absurd he h
  · have : p e = 0 := by
      by_contra h; exact he (by rw [Set.Finite.mem_toFinset]; exact h)
    rw [this, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [if_neg (fun h => he (by have hbe : e = b := hinj h; rw [hbe]; exact hb)), mul_zero]

theorem exists_ne_zero_of_ne (p : ℕ → Kb) (hp0 : p ≠ 0) : ∃ e, p e ≠ 0 := by
  by_contra h; push Not at h; exact hp0 (funext h)

theorem pPoly_ne_zero (p : ℕ → Kb) (hp0 : p ≠ 0) (hp : (Function.support p).Finite) {C : Type*}
    [Field C] [Algebra Kb C] : ∃ e, (pPoly Fq p hp C).coeff (ringChar Fq ^ e) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_ne_zero_of_ne p hp0
  exact ⟨e, by rw [pPoly_coeff]; exact (map_ne_zero _).2 he⟩

/-- **Helper (proved): additivity of `p`-polynomials.** -/
theorem pEval_add (p : ℕ → Kb) (hp : (Function.support p).Finite) (C : Type u) [Field C]
    [Algebra Kb C] (x y : C) : pEval Fq p (x + y) = pEval Fq p x + pEval Fq p y := by
  have : CharP C (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb C
  have : Fact (ringChar Fq).Prime := ⟨ringChar_prime⟩
  have : ExpChar C (ringChar Fq) := ExpChar.prime ringChar_prime
  rw [pEval_eq_sum p hp, pEval_eq_sum p hp, pEval_eq_sum p hp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [add_pow_char_pow, mul_add]

/-- **Helper (proved): a nonzero `p`-polynomial has finitely many zeros.** -/
theorem pEval_zero_finite (p : ℕ → Kb) (hp0 : p ≠ 0) (hp : (Function.support p).Finite)
    (C : Type u) [Field C] [Algebra Kb C] : {x : C | pEval Fq p x = 0}.Finite := by
  classical
  obtain ⟨e, he⟩ := pPoly_ne_zero (Fq := Fq) p hp0 hp (C := C)
  have hP : pPoly Fq p hp C ≠ 0 := fun h => he (by rw [h, Polynomial.coeff_zero])
  refine (pPoly Fq p hp C).roots.toFinset.finite_toSet.subset fun x hx => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot,
    pPoly_eval]
  exact hx

/-- **Helper (proved): a nonzero `p`-polynomial is surjective on an algebraically closed
field.** -/
theorem pEval_surj (p : ℕ → Kb) (hp0 : p ≠ 0) (hp : (Function.support p).Finite)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] : Function.Surjective (pEval Fq (C := C) p) := by
  intro z
  obtain ⟨e, he⟩ := pPoly_ne_zero (Fq := Fq) p hp0 hp (C := C)
  have hP : pPoly Fq p hp C ≠ 0 := fun h => he (by rw [h, Polynomial.coeff_zero])
  have hdeg : 0 < (pPoly Fq p hp C).degree := by
    rw [Polynomial.degree_eq_natDegree hP]
    have h1 := Polynomial.le_natDegree_of_ne_zero he
    have h2 : 0 < ringChar Fq ^ e := pow_pos ringChar_pos e
    exact_mod_cast (lt_of_lt_of_le h2 h1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (pPoly Fq p hp C - Polynomial.C z)
    (by rw [Polynomial.degree_sub_C hdeg]; exact hdeg.ne')
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, pPoly_eval, sub_eq_zero] at hx
  exact hx

/-- A point is torsion if each coordinate is killed by some nonzero `b_i` (take `∏ b_i`). -/
theorem isTorsion_of_coord (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]
    (y : Fin G.n → C) (h : ∀ i, ∃ b : Polynomial Fq, b ≠ 0 ∧
      evalAdd (Fintype.card Fq) (phiAG (G.φ i) b) (y i) = 0) : IsTorsion G C y := by
  classical
  choose b hb0 hb using h
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.2 fun i _ => hb0 i, funext fun i => ?_⟩
  show evalAdd (Fintype.card Fq) (phiAG (G.φ i) (∏ j, b j)) (y i) = 0
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ZilberPink.Infra.evalAdd_phiAG_mul, hb i,
    ZilberPink.Infra.evalAdd_phiAG_zero]

/-- A point with finite forward `φ_T`-orbit is torsion: `φ_{T^j}(y) = φ_{T^l}(y)` for some
`j < l`, so `φ_{T^l - T^j}` kills `y`. -/
theorem torsionPt_of_orbit_finite (φ : DrinfeldData Fq Kb) {C : Type u} [Field C] [Algebra Kb C]
    (y : C) (F : Set C) (hF : F.Finite)
    (h : ∀ k : ℕ, evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ k)) y ∈ F) :
    ∃ b : Polynomial Fq, b ≠ 0 ∧ evalAdd (Fintype.card Fq) (phiAG φ b) y = 0 := by
  obtain ⟨j, l, hjl, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem h hF
  refine ⟨Polynomial.X ^ l - Polynomial.X ^ j, fun h0 => ?_, ?_⟩
  · have := congrArg Polynomial.natDegree (sub_eq_zero.1 h0)
    simp only [Polynomial.natDegree_X_pow] at this
    omega
  · have h1 := ZilberPink.Infra.evalAdd_phiAG_add_left φ C (Polynomial.X ^ l - Polynomial.X ^ j)
      (Polynomial.X ^ j) y
    rw [sub_add_cancel] at h1
    calc evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ l - Polynomial.X ^ j)) y
        = (evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ l - Polynomial.X ^ j)) y +
            evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ j)) y) -
            evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ j)) y := by ring
      _ = 0 := by rw [← h1, heq, sub_self]

/-- Preimages of finite sets under a nonzero `p`-polynomial are finite. -/
theorem pEval_preimage_finite (p : ℕ → Kb) (hp0 : p ≠ 0) (hp : (Function.support p).Finite)
    (C : Type u) [Field C] [Algebra Kb C] {K : Set C} (hK : K.Finite) :
    {x : C | pEval Fq p x ∈ K}.Finite := by
  obtain ⟨N, hN⟩ := hp.bddAbove
  have hb : ∀ i, N < i → p i = 0 := fun i hi => by
    by_contra h; exact absurd (hN h) (by omega)
  refine (hK.biUnion fun c _ => evalAdd_fiber_finite (ringChar_prime (Fq := Fq)).two_le hp0 hb
    C c).subset fun x hx => Set.mem_biUnion hx rfl

/-- **Helper (proved): `π(y)` torsion implies `y` torsion** (`lem:pi`(a); with `π(y) = 0` it
also gives `ker π` torsion). If `ψ_a(π_i(y_i)) = 0`, then
`π_i(φ_{T^k}(y_i)) = ψ_{T^{k m_i}}(π_i(y_i)) ∈ ker ψ_a` for all `k`, and `π_i` has finite fibres, so
the forward orbit of `y_i` under `φ_{i,T}` is finite (`torsionPt_of_orbit_finite`). (This avoids
the norm to `𝔽_p[T]` of the original plan: only the `T`-intertwining is used.) -/
theorem normPoly_torsion (G : ProdModule Fq Kb) (p : Fin G.n → ℕ → Kb) (hp0 : ∀ i, p i ≠ 0)
    (hp : ∀ i, (Function.support (p i)).Finite) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hint : ∀ i (x : C),
        pEval Fq (p i) (evalAdd (Fintype.card Fq) (phiAG (G.φ i) Polynomial.X) x) =
          evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ G.m i))
            (pEval Fq (p i) x)) (y : Fin G.n → C) :
    IsTorsion (normProd G) C (polyMap (normPoly Fq p) C y) → IsTorsion G C y := by
  rintro ⟨a, ha, hz⟩
  refine isTorsion_of_coord G C y fun i => ?_
  set ψ := G.cd.ψ (G.cd.cls i) with hψ
  have hzi : evalAdd (Fintype.card Fq) (phiAG ψ a) (pEval Fq (p i) (y i)) = 0 := by
    have h1 := congrFun hz i
    change evalAdd (Fintype.card Fq) (phiAG ψ a) (polyMap (normPoly Fq p) C y i) = 0 at h1
    rwa [polyMap_normPoly p hp] at h1
  have hk : ∀ (k : ℕ) (x : C),
      pEval Fq (p i) (evalAdd (Fintype.card Fq) (phiAG (G.φ i) (Polynomial.X ^ k)) x) =
        evalAdd (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ (G.m i * k))) (pEval Fq (p i) x) := by
    intro k
    induction k with
    | zero =>
      intro x
      rw [pow_zero, mul_zero, pow_zero, ZilberPink.Infra.evalAdd_phiAG_one,
        ZilberPink.Infra.evalAdd_phiAG_one]
    | succ k ih =>
      intro x
      rw [pow_succ', ZilberPink.Infra.evalAdd_phiAG_mul, hint, ih,
        show G.m i * (k + 1) = G.m i + G.m i * k by ring, pow_add,
        ZilberPink.Infra.evalAdd_phiAG_mul]
  refine torsionPt_of_orbit_finite (G.φ i) (y i) _
    (pEval_preimage_finite (Fq := Fq) (p i) (hp0 i) (hp i) C (ker_phiAG_finite ψ ha C)) fun k => ?_
  show evalAdd (Fintype.card Fq) (phiAG ψ a) (pEval Fq (p i)
    (evalAdd (Fintype.card Fq) (phiAG (G.φ i) (Polynomial.X ^ k)) (y i))) = 0
  rw [hk, ZilberPink.Infra.evalAdd_phiAG_comm, hzi, ZilberPink.Infra.evalAdd_phiAG_zero]

theorem evalAdd_phiAG_sub_poly (φ : DrinfeldData Fq Kb) {C : Type u} [Field C] [Algebra Kb C]
    (a b : Polynomial Fq) (z : C) :
    evalAdd (Fintype.card Fq) (phiAG φ (a - b)) z =
      evalAdd (Fintype.card Fq) (phiAG φ a) z - evalAdd (Fintype.card Fq) (phiAG φ b) z := by
  have h1 := ZilberPink.Infra.evalAdd_phiAG_add_left φ C (a - b) b z
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

/-- Iterated intertwining: `π ∘ φ_{T^k} = ψ_{T^{mk}} ∘ π`. -/
theorem pEval_iter (φ ψ : DrinfeldData Fq Kb) (m : ℕ) (p : ℕ → Kb) {C : Type u} [Field C]
    [Algebra Kb C] (hint : ∀ x : C,
      pEval Fq p (evalAdd (Fintype.card Fq) (phiAG φ Polynomial.X) x) =
        evalAdd (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ m)) (pEval Fq p x)) (k : ℕ) (x : C) :
    pEval Fq p (evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ k)) x) =
      evalAdd (Fintype.card Fq) (phiAG ψ (Polynomial.X ^ (m * k))) (pEval Fq p x) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, mul_zero, pow_zero, ZilberPink.Infra.evalAdd_phiAG_one,
      ZilberPink.Infra.evalAdd_phiAG_one]
  | succ k ih =>
    rw [pow_succ', ZilberPink.Infra.evalAdd_phiAG_mul, hint, ih,
      show m * (k + 1) = m + m * k by ring, pow_add, ZilberPink.Infra.evalAdd_phiAG_mul]

/-- Variant of `torsionPt_of_orbit_finite` along the powers `T^{mk}`. -/
theorem torsionPt_of_orbit_finite_m (φ : DrinfeldData Fq Kb) {m : ℕ} (hm : 0 < m) {C : Type u}
    [Field C] [Algebra Kb C] (y : C) (F : Set C) (hF : F.Finite)
    (h : ∀ k : ℕ, evalAdd (Fintype.card Fq) (phiAG φ (Polynomial.X ^ (m * k))) y ∈ F) :
    ∃ b : Polynomial Fq, b ≠ 0 ∧ evalAdd (Fintype.card Fq) (phiAG φ b) y = 0 := by
  obtain ⟨j, l, hjl, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem h hF
  have hlt : m * j < m * l := Nat.mul_lt_mul_of_pos_left hjl hm
  refine ⟨Polynomial.X ^ (m * l) - Polynomial.X ^ (m * j), fun h0 => ?_, ?_⟩
  · have := congrArg Polynomial.natDegree (sub_eq_zero.1 h0)
    simp only [Polynomial.natDegree_X_pow] at this
    omega
  · rw [evalAdd_phiAG_sub_poly]
    exact sub_eq_zero.2 heq.symm

open FormalCriterion in
/-- `apE` over `C` itself is `evalAdd`. -/
theorem apE_self_eq_evalAdd {C : Type u} [Field C] [Algebra Kb C] (Q : ℕ) {b : ℕ → Kb} {B : ℕ}
    (hb : ∀ i, B < i → b i = 0) (x : C) :
    apE C C Q b B x = evalAdd Q b x := by
  rw [Periodic.evalAdd_eq_range' Q hb x, apE]
  rfl

open FormalCriterion in
/-- The normalization factor as a polynomial over `C`, and its formal identity
`π_i(e_G(y)) = e_{ψ_{λ(i)}}(β_i y_i^{m_i})`. -/
theorem exists_normFactor_poly (G : ProdModule Fq Kb) (i : Fin G.n) (C : Type u) [Field C]
    [Algebra Kb C] :
    ∃ F : MvPolynomial (Fin G.n) C,
      (∀ y : Fin G.n → C, MvPolynomial.eval y F = normFactorVal Fq G i (y i)) ∧
      ∀ {N : ℕ} (y : Fin G.n → MvPowerSeries (Fin N) C),
        (∀ j, MvPowerSeries.constantCoeff (y j) = 0) →
        MvPolynomial.aeval (fun j => G.expSubst C j (y j)) F =
          DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (G.cd.ψ (G.cd.cls i)))
            (MvPowerSeries.C (algebraMap Kb C (G.β i)) * y i ^ G.m i) := by
  let : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  have hQm : IsMorphG (G.N i).φnat (G.cd.ψ (G.cd.cls i)) (G.cd.iso i) := G.cd.iso_morph i
  obtain ⟨BQ, hBQ⟩ := hQm.2.2.1
  obtain ⟨BP, hBP⟩ := (G.N i).P_morph.2.2.1
  obtain ⟨km, hkm⟩ := FormalCriterion.m_eq_pow G i
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n', hp, -⟩ := FiniteField.card (K := Fq) (ringChar Fq)
  let A := MvPolynomial (Fin G.n) C
  refine ⟨apE C A (Fintype.card Fq) (G.cd.iso i) BQ
      ((apE C A (Fintype.card Fq) (G.N i).P BP (MvPolynomial.X i)) ^ G.m i), ?_, ?_⟩
  · intro y
    rw [← MvPolynomial.coe_aeval_eq_eval]
    change (MvPolynomial.aeval y : A →ₐ[C] C) _ = _
    rw [apE_map, map_pow, apE_map]
    change apE C C _ _ _ ((apE C C _ _ _ (MvPolynomial.aeval y (MvPolynomial.X i : A))) ^ _) = _
    rw [MvPolynomial.aeval_X, apE_self_eq_evalAdd _ hBP, apE_self_eq_evalAdd _ hBQ, normFactorVal]
  · intro N y hy
    have hm0 : G.m i ≠ 0 := by rw [hkm]; exact pow_ne_zero _ hp.ne_zero
    have hy0 : MvPowerSeries.constantCoeff (y i ^ G.m i) = 0 := by
      rw [map_pow, hy, zero_pow hm0]
    have hn : (DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (C := C) (G.N i).φ') (y i)) ^
        G.m i = DenisAxSchanuel.addSubst (Fintype.card Fq) (eC (G.N i).φnat)
          (y i ^ G.m i) := addSubst_nat (G.N i) hkm (hy i)
    rw [apE_map, map_pow, apE_map, MvPolynomial.aeval_X, expSubst_eq,
      apE_addSubst_morph (G.N i).P_morph hBP (hy i), (G.N i).P_zero, map_one,
      map_one, one_mul, hn, apE_addSubst_morph hQm hBQ hy0]
    rfl

/-- The `p`-polynomial `π_i` over `C` is the polynomial of `exists_normFactor_poly`. -/
theorem normPoly_map_eq (G : ProdModule Fq Kb) (p : Fin G.n → ℕ → Kb)
    (hp : ∀ i, (Function.support (p i)).Finite) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hform : ∀ i (x : C), pEval Fq (p i) x = normFactorVal Fq G i x) (i : Fin G.n)
    (F : MvPolynomial (Fin G.n) C)
    (hF : ∀ y : Fin G.n → C, MvPolynomial.eval y F = normFactorVal Fq G i (y i)) :
    MvPolynomial.map (algebraMap Kb C) (normPoly Fq p i) = F := by
  apply MvPolynomial.funext
  intro y
  rw [MvPolynomial.eval_map, hF, ← hform, ← polyMap_normPoly p hp C y i]
  rfl

open FormalCriterion in
/-- **Helper (proved): `lem:pi`(b), images of special subgroups.** For the normalization
`π = (Q_i ∘ (·)^{m_i} ∘ P_i)_i` (`hform`), `π(H_R) = H^♮_R`, with the same relation system `R`
read on `G^♮ = normProd G` (same classes and representatives; on `G^♮` the map `ν` is the
identity, `β = 1`, `m = 1`). Proof (companion paper, Lemma 2.3): `π_i` is the polynomial of
`exists_normFactor_poly`, so formally `π_i(e_G(X)) = e_{ψ_{λ(i)}}(β_i X_i^{m_i})`. For a formal
family `(S, x)` of `G` satisfying `R`, the point `ν(x)` satisfies `R` on `G^♮`, so the formal
criterion on `G^♮` (`formal_criterion_mpr`) gives `f ∘ π ∈ specialIdeal R` for
`f ∈ specialIdeal^♮ R`, hence `π(H_R) ⊆ H^♮_R`. Equality: `π(H_R)` is closed
(`ZL3.isZarClosed_image_algSubgroup`), `π` is integral (`Infra.isIntegral_aeval_of_additive`), so
`dim π(H_R) = dim H_R = dim L = dim H^♮_R`, and `H^♮_R` is irreducible
(`ALProof.eq_of_subset_of_le_varDim`). -/
theorem normPoly_image_specialSet (G : ProdModule Fq Kb) (p : Fin G.n → ℕ → Kb)
    (hp0 : ∀ i, p i ≠ 0) (hp : ∀ i, (Function.support (p i)).Finite) (C : Type u) [Field C]
    [IsAlgClosed C] [Algebra Kb C]
    (hform : ∀ i (x : C), pEval Fq (p i) x = normFactorVal Fq G i x) (R : G.RelSys) :
    polyMap (normPoly Fq p) C '' R.specialSet C =
      (⟨fun lam => R.R lam⟩ : (normProd G).RelSys).specialSet C := by
  classical
  set π := normPoly Fq p with hπdef
  set R' : (normProd G).RelSys := ⟨fun lam => R.R lam⟩ with hR'
  choose F hFev hFexp using fun i => exists_normFactor_poly G i C
  have hmap : ∀ i, MvPolynomial.map (algebraMap Kb C) (π i) = F i := fun i =>
    normPoly_map_eq G p hp C hform i (F i) (hFev i)
  have hpoly : polyMap π C = WeakZilberPink.polyMap F := by
    rw [ZL3.polyMap_eq]
    simp only [hmap]
  have hpm : ∀ (y : Fin G.n → C) i, polyMap π C y i = pEval Fq (p i) (y i) := fun y i =>
    polyMap_normPoly p hp C y i
  have hadd : ∀ x y, polyMap π C (x + y) = polyMap π C x + polyMap π C y := fun x y =>
    funext fun i => by
      rw [Pi.add_apply, hpm, hpm, hpm, Pi.add_apply]
      exact pEval_add (Fq := Fq) (p i) (hp i) C _ _
  -- `π(H_R) ⊆ H^♮_R`
  have hsub : polyMap π C '' R.specialSet C ⊆ R'.specialSet C := by
    rintro _ ⟨h, hh, rfl⟩
    intro f₀ hf₀
    obtain ⟨f, hf, rfl⟩ : ∃ f : MvPolynomial (Fin G.n) C, f ∈ R'.specialIdeal C ∧ f = f₀ :=
      ⟨f₀, hf₀, rfl⟩
    change MvPolynomial.aeval (polyMap π C h) f = 0
    rw [hpoly]
    show MvPolynomial.eval (WeakZilberPink.polyMap F h) f = 0
    rw [← eval_aeval_polyMap]
    suffices hmem : MvPolynomial.aeval F f ∈ R.specialIdeal C from hh _ hmem
    refine (Submodule.mem_iInf _).2 fun 𝔭 => ?_
    obtain ⟨𝔭, h𝔭, hsat⟩ := 𝔭
    set y : Fin G.n → MvPowerSeries (Fin G.n) C := fun i =>
      MvPowerSeries.C (algebraMap Kb C (G.β i)) * MvPowerSeries.X i ^ G.m i with hy
    have hy0 : ∀ i, MvPowerSeries.constantCoeff (y i) = 0 := fun i => by
      simp only [hy, map_mul, map_pow, MvPowerSeries.constantCoeff_X,
        zero_pow (m_ne_zero' G i), mul_zero]
    have hE : G.eS C 𝔭 = fun j => Ideal.Quotient.mk 𝔭 (G.expSubst C j (MvPowerSeries.X j)) := by
      funext j; rw [FormalCriterion.expSubst_X G C]; rfl
    have key : ∀ i, MvPolynomial.aeval (G.eS C 𝔭) (F i) =
        Ideal.Quotient.mk 𝔭 ((normProd G).expSubst C i (y i)) := by
      intro i
      rw [hE, MvPolynomial.aeval_def, eval₂_mk G C 𝔭 _ (F i),
        hFexp i (fun j => MvPowerSeries.X j) (fun j => by simp)]
      exact congrArg _ (FormalCriterion.expSubst_eq (normProd G) C i (y i)).symm
    have hsat' : R'.Sat (fun i => Ideal.Quotient.mk 𝔭 (y i)) := by
      have hnu : (normProd G).nu (fun i => Ideal.Quotient.mk 𝔭 (y i)) = G.nu (G.xS C 𝔭) := by
        funext i
        simp only [ProdModule.nu, hy, xS, map_mul, map_pow, mk_C_algebraMap]
        show algebraMap Kb _ (addIdG 0) * _ ^ 1 = _
        simp [addIdG]
      show (normProd G).nu _ ∈ R'.subspace _
      rw [hnu]
      exact hsat
    rw [RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.aeval_def]
    change MvPolynomial.aeval (G.eS C 𝔭) (MvPolynomial.bind₁ F f) = 0
    rw [MvPolynomial.aeval_bind₁]
    simp only [key]
    rw [MvPolynomial.aeval_def]
    exact formal_criterion_mpr (normProd G) R' 𝔭 y hy0 hsat' f hf
  -- equality by dimension
  have hHc := (special_isConnAlgSubgroup_proof G (C := C) R)
  have hYc := (special_isConnAlgSubgroup_proof (normProd G) (C := C) R')
  have hX : IsZarClosed (polyMap π C '' R.specialSet C) :=
    ZL3.isZarClosed_image_algSubgroup π hadd _ hHc.1.1
  have : CharP C (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb C
  have : Fact (ringChar Fq).Prime := ⟨ringChar_prime⟩
  have hFe : ∀ i (y : Fin G.n → C), MvPolynomial.eval y (F i) = pEval Fq (p i) (y i) :=
    fun i y => by rw [hFev, hform]
  have hint := ZilberPinkLowDim.Infra.isIntegral_aeval_of_additive (ringChar Fq) le_rfl F
    (fun i x y => by rw [hFe, hFe, hFe, Pi.add_apply]; exact pEval_add (Fq := Fq) (p i) (hp i) C _ _)
    (fun z => by
      choose x hx using fun i => pEval_surj (Fq := Fq) (p i) (hp0 i) (hp i) C (z i)
      exact ⟨x, funext fun i => by rw [WeakZilberPink.polyMap, hFe]; exact hx i⟩)
  have hdim : varDim (polyMap π C '' R.specialSet C) = varDim (R.specialSet C) := by
    rw [hpoly]
    exact ZilberPinkLowDim.Infra.varDim_image_of_isIntegral F hint _
  exact ALProof.eq_of_subset_of_le_varDim hX ⟨hYc.1.1.closed, hYc.1.2⟩ hsub R'.dim hYc.2
    (by rw [hdim, hHc.2]; exact le_rfl)


/-- **Helper (proved): `lem:pi`(b).** The normalization maps
special subvarieties onto special subvarieties, and the components of preimages of special
subvarieties are special. Images: `π(t + H_R) = π(t) + H^♮_R` and `π(t)` is torsion (finite
`T^{m_i}`-orbits). Preimages: with `π(y₀) = t'` (`y₀` torsion by `normPoly_torsion`),
`π⁻¹(t' + H^♮_R) = ⋃_{k ∈ ker π} (y₀ + k + H_R)`, a finite union of irreducible closed sets, so a
component is one of them, and `y₀ + k` is torsion. -/
theorem normalization_special (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    (p : Fin G.n → ℕ → Kb) (hp0 : ∀ i, p i ≠ 0) (hp : ∀ i, (Function.support (p i)).Finite)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (hint : ∀ i (x : C),
        pEval Fq (p i) (evalAdd (Fintype.card Fq) (phiAG (G.φ i) Polynomial.X) x) =
          evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ G.m i))
            (pEval Fq (p i) x))
    (hform : ∀ i (x : C), pEval Fq (p i) x = normFactorVal Fq G i x) :
    (∀ S : Set (Fin G.n → C), IsSpecialVar G C S →
        IsSpecialVar (normProd G) C (polyMap (normPoly Fq p) C '' S)) ∧
      ∀ (S' : Set (Fin (normProd G).n → C)) (Z : Set (Fin G.n → C)),
        IsSpecialVar (normProd G) C S' → IsComponentOf Z (polyMap (normPoly Fq p) C ⁻¹' S') →
          IsSpecialVar G C Z := by
  classical
  set π := normPoly Fq p with hπdef
  have hpm : ∀ (y : Fin G.n → C) i, polyMap π C y i = pEval Fq (p i) (y i) := fun y i =>
    polyMap_normPoly p hp C y i
  have hadd : ∀ x y, polyMap π C (x + y) = polyMap π C x + polyMap π C y := fun x y =>
    funext fun i => by
      rw [Pi.add_apply, hpm, hpm, hpm, Pi.add_apply]
      exact pEval_add (Fq := Fq) (p i) (hp i) C _ _
  have hsub : ∀ x y, polyMap π C (x - y) = polyMap π C x - polyMap π C y := fun x y => by
    have h := hadd (x - y) y
    rw [sub_add_cancel] at h
    rw [h, add_sub_cancel_right]
  have hm0 : ∀ i, 0 < G.m i := fun i => by
    obtain ⟨μ, hμ⟩ := finInsepDegree_eq_ringChar_pow (endField (G.φ i))
      (endField_finiteDimensional_rel (G.φ i) (G.s_eq i))
    show 0 < (G.N i).m
    rw [(G.N i).m_eq, hμ]
    exact pow_pos (ringChar_pos (Fq := Fq)) _
  have htors : ∀ t, IsTorsion G C t → IsTorsion (normProd G) C (polyMap π C t) := by
    rintro t ⟨a, ha, hta⟩
    refine isTorsion_of_coord (normProd G) C _ fun (i : Fin G.n) => ?_
    rw [hpm]
    have hti : evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (t i) = 0 := congrFun hta i
    refine torsionPt_of_orbit_finite_m (G.cd.ψ (G.cd.cls i)) (hm0 i) _ _
      ((ker_phiAG_finite (G.φ i) ha C).image (pEval Fq (p i))) fun k => ?_
    rw [← pEval_iter (G.φ i) (G.cd.ψ (G.cd.cls i)) (G.m i) (p i) (hint i) k (t i)]
    refine ⟨_, ?_, rfl⟩
    show evalAdd (Fintype.card Fq) (phiAG (G.φ i) a)
      (evalAdd (Fintype.card Fq) (phiAG (G.φ i) (Polynomial.X ^ k)) (t i)) = 0
    rw [ZilberPink.Infra.evalAdd_phiAG_comm, hti, ZilberPink.Infra.evalAdd_phiAG_zero]
  refine ⟨?_, ?_⟩
  · rintro S ⟨t, R, ht, rfl⟩
    refine ⟨polyMap π C t, ⟨fun lam => R.R lam⟩, htors t ht, ?_⟩
    rw [← normPoly_image_specialSet G p hp0 hp C hform R]
    ext y
    constructor
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨polyMap π C h, ⟨h, hh, rfl⟩, (hadd t h).symm⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨t + h, ⟨h, hh, rfl⟩, hadd t h⟩
  · rintro S' Z ⟨t'₀, R', ht', rfl⟩ hZ
    obtain ⟨t', rfl⟩ : ∃ t' : Fin G.n → C, t' = t'₀ := ⟨t'₀, rfl⟩
    let R : G.RelSys := ⟨fun lam => R'.R lam⟩
    have himg : polyMap π C '' R.specialSet C = R'.specialSet C :=
      normPoly_image_specialSet G p hp0 hp C hform R
    choose y₀ hy₀ using fun i => pEval_surj (Fq := Fq) (p i) (hp0 i) (hp i) C (t' i)
    have hπy₀ : polyMap π C y₀ = t' := funext fun i => by rw [hpm]; exact hy₀ i
    have hy₀t : IsTorsion G C y₀ := normPoly_torsion G p hp0 hp C hint y₀ (hπy₀ ▸ ht')
    have hkerfin : {k : Fin G.n → C | polyMap π C k = 0}.Finite := by
      refine (Set.Finite.pi (t := fun i => {z : C | pEval Fq (p i) z = 0})
        fun i => pEval_zero_finite (Fq := Fq) (p i) (hp0 i) (hp i) C).subset fun x hx => ?_
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
      intro i
      have := congrFun (hx : polyMap π C x = 0) i
      rw [hpm] at this
      exact this
    have hkert : ∀ k, polyMap π C k = 0 → IsTorsion G C k := fun k hk =>
      normPoly_torsion G p hp0 hp C hint k (by rw [hk]; exact ZilberPink.Infra.isTorsion_zero)
    have hcover : polyMap π C ⁻¹' transl t' (R'.specialSet C) ⊆
        ⋃ k ∈ hkerfin.toFinset, transl (y₀ + k) (R.specialSet C) := by
      rintro y ⟨w, hw, hwy⟩
      rw [← himg] at hw
      obtain ⟨h, hh, hhe⟩ := hw
      have hwy' : polyMap π C y = t' + w := hwy.symm
      have hk : polyMap π C (y - y₀ - h) = 0 := by
        rw [hsub, hsub, hhe, hπy₀, hwy']
        abel
      refine Set.mem_biUnion (x := y - y₀ - h) (by simpa using hk) ⟨h, hh, ?_⟩
      abel
    obtain ⟨k, hk, hZk⟩ := ZL2.subset_of_subset_biUnion hZ.1 hkerfin.toFinset
      (fun k => transl (y₀ + k) (R.specialSet C))
      (fun k _ => ZilberPink.Infra.isZarClosed_transl _ ⟨R.specialIdeal C, rfl⟩)
      (hZ.2.1.trans hcover)
    have hk0 : polyMap π C k = 0 := by simpa using hk
    have hXsub : transl (y₀ + k) (R.specialSet C) ⊆
        polyMap π C ⁻¹' transl t' (R'.specialSet C) := by
      rintro _ ⟨h, hh, rfl⟩
      refine ⟨polyMap π C h, himg ▸ ⟨h, hh, rfl⟩, ?_⟩
      show t' + polyMap π C h = polyMap π C (y₀ + k + h)
      rw [hadd, hadd, hk0, hπy₀, add_zero]
    have hc := (special_isConnAlgSubgroup_proof G (C := C) R).1
    have hirr : IsIrred (transl (y₀ + k) (R.specialSet C)) :=
      Periodic.isIrred_transl ⟨hc.1.closed, hc.2⟩ _
    have hZeq := hZ.2.2 _ hirr hZk hXsub
    exact ⟨y₀ + k, R, ZilberPink.Infra.isTorsion_add hy₀t (hkert k hk0), hZeq.symm⟩

/-- **`lem:pi`(a), (b)** in the frozen (corrected) form, assembled from the helpers above. -/
theorem pi_normalization_proof (G : ProdModule Fq Kb) (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) :
    ∃ (Gn : ProdModule Fq Kb) (hn : Gn.n = G.n) (π : Fin Gn.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized Gn ∧ (∀ i, Gn.φ (Fin.cast hn.symm i) = G.cd.ψ (G.cd.cls i)) ∧
      (∀ i, ∃ p : ℕ → Kb, p ≠ 0 ∧ (Function.support p).Finite ∧
        π (Fin.cast hn.symm i) =
          ∑ᶠ e : ℕ, MvPolynomial.C (p e) * MvPolynomial.X i ^ (ringChar Fq ^ e)) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
        (∀ (y : Fin G.n → C) (i : Fin G.n),
          polyMap π C (G.Phi C Polynomial.X y) (Fin.cast hn.symm i) =
            evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls i)) (Polynomial.X ^ G.m i))
              (polyMap π C y (Fin.cast hn.symm i))) ∧
        IsAdmissible G Gn C π ∧
          ∀ y : Fin G.n → C, IsTorsion Gn C (polyMap π C y) → IsTorsion G C y := by
  choose p hp0 hp hform hint using exists_normFactor G
  refine ⟨normProd G, rfl, normPoly Fq p, normProd_normalized G, fun i => rfl,
    fun i => ⟨p i, hp0 i, hp i, rfl⟩, fun C _ _ _ => ⟨fun y i => ?_, ?_, ?_⟩⟩
  · show polyMap (normPoly Fq p) C (G.Phi C Polynomial.X y) i = _
    erw [polyMap_normPoly p hp, polyMap_normPoly p hp]
    exact hint i C (y i)
  · have hspec := normalization_special hP hT G p hp0 hp C (fun i x => hint i C x)
      (fun i x => hform i C x)
    refine ⟨rfl, fun x y => funext fun i => ?_, ?_, fun z => ?_, fun x hx => ?_, hspec.1,
      hspec.2⟩
    · erw [Pi.add_apply, polyMap_normPoly p hp, polyMap_normPoly p hp, polyMap_normPoly p hp]
      exact pEval_add (Fq := Fq) (p i) (hp i) C (x i) (y i)
    · refine (Set.Finite.pi (t := fun i => {z : C | pEval Fq (p i) z = 0})
        fun i => pEval_zero_finite (Fq := Fq) (p i) (hp0 i) (hp i) C).subset fun x hx => ?_
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_setOf_eq, forall_true_left]
      intro i
      have := congrFun (hx : polyMap (normPoly Fq p) C x = 0) i
      erw [polyMap_normPoly p hp] at this; exact this
    · choose x hx using fun i => pEval_surj (Fq := Fq) (p i) (hp0 i) (hp i) C (z i)
      exact ⟨x, funext fun i => by erw [polyMap_normPoly p hp]; exact hx i⟩
    · refine normPoly_torsion G p hp0 hp C (fun i x => hint i C x) x ⟨1, one_ne_zero, funext fun i => ?_⟩
      have hxi : polyMap (normPoly Fq p) C x i = 0 := congrFun hx i
      show evalAdd (Fintype.card Fq) (phiAG _ 1) (polyMap (normPoly Fq p) C x i) = 0
      rw [hxi]
      exact ZilberPink.Infra.evalAdd_phiAG_zero _ _ _
  · exact normPoly_torsion G p hp0 hp C (fun i x => hint i C x)

end PiNormalization

/-! ## `lem:maximal`, second part: `maximal_admissible`

Assembly from: the (corrected, see above) normalization `π : G → G^♮` being admissible
(`exists_normalization_admissible`, from `pi_normalization_proof`), the product `G'` of maximal-order modules
`ψ'_λ` isogenous to the `ψ_λ` (`exists_maxOrder_module`, proved from `maximal_isogeny_proof`),
admissibility of a coordinatewise isogeny between normalized products
(`isog_admissible`, proved; `lem:normalized`(d) plus finite kernel) and composition of admissible
maps (`admissible_comp`, proved, via `admissible_torsion_of_image` and
`admissible_preimage_comp`). -/

section MaximalAdmissible

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `lem:pi`(a), (b) without the coefficient form: from `pi_normalization_proof`. -/
theorem exists_normalization_admissible (G : ProdModule Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) :
    ∃ (Gn : ProdModule Fq Kb) (π : Fin Gn.n → MvPolynomial (Fin G.n) Kb), IsNormalized Gn ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], IsAdmissible G Gn C π := by
  obtain ⟨Gn, hn, π, hGn, _, _, h⟩ := pi_normalization_proof G hP hT
  exact ⟨Gn, π, hGn, fun C _ _ _ => (h C).2.1⟩

/-- The polynomial map `∏_i P_i` of a coordinatewise additive map (`P_i` coefficient sequences
of finite support). -/
def coordPoly {n : ℕ} (P : Fin n → ℕ → Kb) : Fin n → MvPolynomial (Fin n) Kb := fun i =>
  ∑ᶠ e : ℕ, MvPolynomial.C (P i e) * MvPolynomial.X i ^ (Fintype.card Fq ^ e)

theorem polyMap_coordPoly {n : ℕ} (P : Fin n → ℕ → Kb) (hP : ∀ i, (Function.support (P i)).Finite)
    (C : Type u) [Field C] [Algebra Kb C] (y : Fin n → C) (i : Fin n) :
    polyMap (coordPoly (Fq := Fq) P) C y i = evalAdd (Fintype.card Fq) (P i) (y i) := by
  simp only [polyMap, coordPoly, evalAdd]
  rw [map_finsum _ ((hP i).subset fun e he => by
    simp only [Function.mem_support, ne_eq] at he ⊢
    intro h; exact he (by rw [h, map_zero, zero_mul]))]
  simp

theorem evalAdd_at_zero {C : Type u} [Field C] [Algebra Kb C] (b : ℕ → Kb) :
    evalAdd (Fintype.card Fq) b (0 : C) = 0 := by
  unfold evalAdd
  simp [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

theorem evalAdd_sub_seq {C : Type u} [Field C] [Algebra Kb C] {a b : ℕ → Kb} {N : ℕ}
    (ha : ∀ i, N < i → a i = 0) (hb : ∀ i, N < i → b i = 0) (z : C) :
    evalAdd (Fintype.card Fq) (a - b) z =
      evalAdd (Fintype.card Fq) a z - evalAdd (Fintype.card Fq) b z := by
  have hab : ∀ i, N < i → (a - b) i = 0 := fun i hi => by simp [ha i hi, hb i hi]
  rw [Periodic.evalAdd_eq_range' _ hab, Periodic.evalAdd_eq_range' _ ha,
    Periodic.evalAdd_eq_range' _ hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, map_sub, sub_mul]

/-- **Helper (proved): a coordinatewise isogeny between normalized products is admissible**
(manuscript after `def:admissible`: finite surjective `A`-linear homomorphisms between normalized
products are admissible by `lem:normalized`(d)). `A`-linearity: `evalAdd_morph_phiAG`; finite
kernel and surjectivity: each `P_i ≠ 0` is a nonzero additive polynomial; torsion kernel: a reverse
isogeny `Q_i` with `Q_i ∘ P_i = φ_{T^l} - φ_{T^j}` (`exists_reverse_isogeny_phi`); the special
clauses: `normalized_map_proof` (ZL-3). -/
theorem isog_admissible (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G₁ G₂ : ProdModule Fq Kb)
    (h₁ : IsNormalized G₁) (h₂ : IsNormalized G₂) (hn : G₂.n = G₁.n) (P : Fin G₁.n → ℕ → Kb)
    (hPm : ∀ i, IsMorphG (G₁.φ i) (G₂.φ (Fin.cast hn.symm i)) (P i)) (hP0 : ∀ i, P i ≠ 0)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] :
    IsAdmissible G₁ G₂ C (fun j => coordPoly (Fq := Fq) P (Fin.cast hn j)) := by
  classical
  choose NP hNP using fun i => (hPm i).2.2.1
  have hfin : ∀ i, (Function.support (P i)).Finite := fun i =>
    (Set.finite_Iic (NP i)).subset fun e he =>
      Set.mem_Iic.2 (by by_contra h; exact he (hNP i e (by omega)))
  set f := (fun j => coordPoly (Fq := Fq) P (Fin.cast hn j)) with hfdef
  have hf : ∀ (x : Fin G₁.n → C) (j : Fin G₂.n),
      polyMap f C x j = evalAdd (Fintype.card Fq) (P (Fin.cast hn j)) (x (Fin.cast hn j)) :=
    fun x j => polyMap_coordPoly P hfin C x (Fin.cast hn j)
  have : CharP C (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb C
  have hadd : ∀ x y, polyMap f C (x + y) = polyMap f C x + polyMap f C y := fun x y =>
    funext fun j => by
      rw [Pi.add_apply, hf, hf, hf, Pi.add_apply]
      exact ZilberPink.Infra.evalAdd_add_of_supp C (hNP _) _ _
  have hsurj : Function.Surjective (polyMap f C) := by
    intro z
    choose x hx using fun i => evalAdd_surj (Fintype.one_lt_card (α := Fq)) (hP0 i) (hNP i) C
      (z (Fin.cast hn.symm i))
    exact ⟨x, funext fun j => by rw [hf, hx]; rfl⟩
  have hlinPhi : ∀ (a : Polynomial Fq) (x : Fin G₁.n → C),
      polyMap f C (G₁.Phi C a x) = G₂.Phi C a (polyMap f C x) := fun a x => funext fun j => by
    rw [hf]
    show evalAdd (Fintype.card Fq) (P (Fin.cast hn j))
        (evalAdd (Fintype.card Fq) (phiAG (G₁.φ (Fin.cast hn j)) a) (x (Fin.cast hn j))) =
      evalAdd (Fintype.card Fq) (phiAG (G₂.φ j) a) (polyMap f C x j)
    rw [hf]
    have hm := hPm (Fin.cast hn j)
    rw [show Fin.cast hn.symm (Fin.cast hn j) = j from Fin.ext rfl] at hm
    exact evalAdd_morph_phiAG hm a _
  have hlin : IsALinear G₁ G₂ C f := ⟨hadd, hlinPhi⟩
  have hker : ∀ x : Fin G₁.n → C, polyMap f C x = 0 → ∀ i,
      evalAdd (Fintype.card Fq) (P i) (x i) = 0 := fun x hx i => by
    have h := congrFun hx (Fin.cast hn.symm i)
    rw [hf] at h
    exact h
  obtain ⟨himg, hpre⟩ := normalized_map_proof hP hT G₁ G₂ h₁ h₂ f hlin hsurj
  refine ⟨hn.symm, hadd, ?_, hsurj, ?_, himg, hpre⟩
  · refine (Set.Finite.pi (t := fun i => {z : C | evalAdd (Fintype.card Fq) (P i) z = 0})
      fun i => evalAdd_fiber_finite (Fintype.one_lt_card (α := Fq)) (hP0 i) (hNP i) C 0).subset
        fun x hx => ?_
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left]
    exact hker x hx
  · intro x hx
    refine isTorsion_of_coord G₁ C x fun i => ?_
    obtain ⟨Q, j, l, hjl, hQ, -, hQP⟩ := exists_reverse_isogeny_phi (hPm i) (hP0 i)
    obtain ⟨NQ, hNQ⟩ := hQ.2.2.1
    refine ⟨Polynomial.X ^ l - Polynomial.X ^ j, fun h0 => ?_, ?_⟩
    · have := congrArg Polynomial.natDegree (sub_eq_zero.1 h0)
      simp only [Polynomial.natDegree_X_pow] at this
      omega
    have h1 : evalAdd (Fintype.card Fq) (addCompG (Fintype.card Fq) Q (P i)) (x i) = 0 := by
      rw [evalAdd_comp_C hNQ (hNP i), hker x hx i, evalAdd_at_zero]
    set φc := (G₁.φ i).phiCoeffsG
    have hbl : ∀ m, l * (G₁.φ i).r < m → addCompPowG (Fintype.card Fq) φc l m = 0 :=
      fun m hm => Invariant.addCompPowG_eq_zero_of_lt _ Fintype.card_pos φc (G₁.φ i).r
        (phiCoeffsG_support (G₁.φ i)) l m hm
    have hbj : ∀ m, l * (G₁.φ i).r < m → addCompPowG (Fintype.card Fq) φc j m = 0 :=
      fun m hm => Invariant.addCompPowG_eq_zero_of_lt _ Fintype.card_pos φc (G₁.φ i).r
        (phiCoeffsG_support (G₁.φ i)) j m
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hjl.le) hm)
    rw [hQP, evalAdd_sub_seq hbl hbj, ← phiAG_X_pow, ← phiAG_X_pow] at h1
    rw [evalAdd_phiAG_sub_poly]
    exact h1

theorem polyMap_bind₁ {l m n : ℕ} (P : Fin m → MvPolynomial (Fin n) Kb)
    (Q : Fin l → MvPolynomial (Fin m) Kb) (C : Type u) [Field C] [Algebra Kb C]
    (x : Fin n → C) :
    polyMap (fun i => MvPolynomial.bind₁ P (Q i)) C x = polyMap Q C (polyMap P C x) := by
  funext i
  simp only [polyMap, MvPolynomial.aeval_bind₁]
  rfl

/-- A finite irreducible set is a point. -/
theorem finite_irred_eq_singleton {σ : Type*} {C : Type*} [Field C] {X : Set (σ → C)}
    (hX : IsIrred X) (hfin : X.Finite) {x : σ → C} (hx : x ∈ X) : X = {x} := by
  classical
  refine Set.Subset.antisymm (fun b hb => ?_) (Set.singleton_subset_iff.2 hx)
  by_contra hbx'
  have hbx : b ≠ x := fun h => hbx' (Set.mem_singleton_iff.2 h)
  have hcoord : ∀ c : σ → C, c ≠ x → ∃ j, c j ≠ x j := fun c hc => by
    by_contra h; push Not at h; exact hc (funext h)
  have : Nonempty σ := ⟨(hcoord b hbx).choose⟩
  choose! J hJ using hcoord
  set F := hfin.toFinset.filter (fun c => c ≠ x)
  let g : MvPolynomial σ C := ∏ c ∈ F, (MvPolynomial.X (J c) - MvPolynomial.C (c (J c)))
  let h : MvPolynomial σ C := MvPolynomial.X (J b) - MvPolynomial.C (x (J b))
  have hgh : g * h ∈ MvPolynomial.vanishingIdeal C X := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro c hc
    rw [map_mul]
    by_cases hcx : c = x
    · subst hcx; simp [h]
    · have hcF : c ∈ F := by simp [F, hc, hcx]
      rw [mul_eq_zero]; left
      simp only [g, map_prod]
      exact Finset.prod_eq_zero hcF (by simp)
  rcases hX.2.mem_or_mem hgh with hg | hh
  · rw [MvPolynomial.mem_vanishingIdeal_iff] at hg
    have := hg x hx
    simp only [g, map_prod] at this
    obtain ⟨c, hcF, hc0⟩ := Finset.prod_eq_zero_iff.1 this
    have hcx : c ≠ x := (Finset.mem_filter.1 hcF).2
    simp [sub_eq_zero] at hc0
    exact hJ c hcx hc0.symm
  · rw [MvPolynomial.mem_vanishingIdeal_iff] at hh
    have := hh b hb
    simp [h, sub_eq_zero] at this
    exact hJ b hbx this

/-- `β_i ≠ 0`. -/
theorem beta_ne_zero (G : ProdModule Fq Kb) (i : Fin G.n) : G.β i ≠ 0 :=
  IsMorphG.coeff_zero_ne_zero (G.cd.iso_morph i) (G.cd.iso_ne i)

/-- An admissible map reflects torsion: if `f(x)` is torsion, then `x` is torsion (`{f(x)}` is
special, and its preimage component `{x}` is special). -/
theorem admissible_torsion_of_image (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (G G₁ : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (hPa : IsAdmissible G G₁ C P)
    (x : Fin G.n → C) (hx : IsTorsion G₁ C (polyMap P C x)) : IsTorsion G C x := by
  set y := polyMap P C x
  have h0 : (G₁.topRel).specialSet C = {0} := G₁.topRel_specialSet C (beta_ne_zero G₁)
  have hS : IsSpecialVar G₁ C {y} :=
    ⟨y, G₁.topRel, hx, by rw [h0]; simp [transl]⟩
  -- the fibre `f^{-1}(y)` is finite
  have hfib : (polyMap P C ⁻¹' {y}).Finite := by
    refine (hPa.finite_ker.image fun k => x + k).subset fun z hz => ?_
    refine ⟨z - x, ?_, by simp⟩
    have h := hPa.add (z - x) x
    rw [sub_add_cancel] at h
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    simp only [Set.mem_ofPred_eq]
    rw [hz] at h
    exact (add_eq_right (a := polyMap P C (z - x)) (b := y)).1 h.symm
  have hcomp : IsComponentOf {x} (polyMap P C ⁻¹' {y}) := by
    refine ⟨Anomalous.isIrred_singleton x, by simp [y], fun X' hX' hxX' hX'sub => ?_⟩
    exact finite_irred_eq_singleton hX' (hfib.subset hX'sub) (hxX' rfl)
  obtain ⟨t, R, ht, hxt⟩ := hPa.preimage_special {y} {x} hS hcomp
  have : t ∈ ({x} : Set (Fin G.n → C)) := by
    rw [hxt]; exact ⟨0, G.zero_mem_specialSet C R, add_zero t⟩
  rw [Set.mem_singleton_iff] at this
  exact this ▸ ht

/-- Preimages of closed sets under `polyMap` are closed. -/
theorem isZarClosed_preimage_polyMap {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) Kb)
    (C : Type u) [Field C] [Algebra Kb C] {X : Set (Fin m → C)} (hX : IsZarClosed X) :
    IsZarClosed (polyMap P C ⁻¹' X) := by
  obtain ⟨I, rfl⟩ := hX
  refine ⟨Ideal.span (MvPolynomial.aeval (fun i => MvPolynomial.map (algebraMap Kb C) (P i)) ''
    (I : Set (MvPolynomial (Fin m) C))), ?_⟩
  ext y
  rw [Set.mem_preimage, Anomalous.mem_zeroLocus_span_iff, MvPolynomial.mem_zeroLocus_iff]
  have key : ∀ f : MvPolynomial (Fin m) C, MvPolynomial.aeval y
      (MvPolynomial.aeval (fun i => MvPolynomial.map (algebraMap Kb C) (P i)) f) =
      MvPolynomial.aeval (polyMap P C y) f := by
    intro f
    rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
    have : (fun i => MvPolynomial.aeval y (MvPolynomial.map (algebraMap Kb C) (P i))) =
        polyMap P C y := by
      funext i
      simp [polyMap, MvPolynomial.aeval_map_algebraMap]
    rw [this]
  constructor
  · rintro h _ ⟨f, hf, rfl⟩
    rw [key]; exact h f hf
  · intro h f hf
    rw [← key]; exact h _ ⟨f, hf, rfl⟩

/-- An irreducible set contained in a finite union of closed sets lies in one of them. -/
theorem irred_subset_of_subset_biUnion {σ : Type*} {C : Type*} [Field C] {Z : Set (σ → C)}
    (hZ : IsIrred Z) {ι : Type*} (s : Finset ι) (Y : ι → Set (σ → C))
    (hY : ∀ i ∈ s, IsZarClosed (Y i)) (h : Z ⊆ ⋃ i ∈ s, Y i) : ∃ i ∈ s, Z ⊆ Y i := by
  classical
  by_contra hcon
  push Not at hcon
  have hf : ∀ i ∈ s, ∃ f ∈ MvPolynomial.vanishingIdeal C (Y i),
      f ∉ MvPolynomial.vanishingIdeal C Z := by
    intro i hi
    obtain ⟨z, hzZ, hzY⟩ := Set.not_subset.1 (hcon i hi)
    obtain ⟨I, hI⟩ := hY i hi
    rw [hI, MvPolynomial.mem_zeroLocus_iff] at hzY
    push Not at hzY
    obtain ⟨f, hfI, hfz⟩ := hzY
    refine ⟨f, ?_, fun hfZ => hfz ((MvPolynomial.mem_vanishingIdeal_iff.1 hfZ) z hzZ)⟩
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    rw [hI, MvPolynomial.mem_zeroLocus_iff] at hy
    exact hy f hfI
  choose! f hfY hfZ using hf
  have hprod : ∏ i ∈ s, f i ∈ MvPolynomial.vanishingIdeal C Z := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (h hz)
    rw [map_prod]
    exact Finset.prod_eq_zero hi ((MvPolynomial.mem_vanishingIdeal_iff.1 (hfY i hi)) z hzi)
  obtain ⟨i, hi, hfi⟩ := (hZ.2.prod_mem_iff).1 hprod
  exact hfZ i hi hfi

/-- Components of `f^{-1}(g^{-1}(S'))` are special: `g^{-1}(S')` is the finite union of its
(special) components `Y_j`, an irreducible `Z` lies in some `f^{-1}(Y_j)`, of which it is then a
component. -/
theorem admissible_preimage_comp (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (G G₁ G₂ : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (Q : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb)
    (hPa : IsAdmissible G G₁ C P) (hQa : IsAdmissible G₁ G₂ C Q) (S' : Set (Fin G₂.n → C))
    (Z : Set (Fin G.n → C)) (hS' : IsSpecialVar G₂ C S')
    (hZ : IsComponentOf Z (polyMap P C ⁻¹' (polyMap Q C ⁻¹' S'))) : IsSpecialVar G C Z := by
  classical
  set Y := polyMap Q C ⁻¹' S'
  have hS'c : IsZarClosed S' := by
    obtain ⟨t, R, -, rfl⟩ := hS'
    exact ZilberPink.Infra.isZarClosed_transl t ⟨R.specialIdeal C, rfl⟩
  have hYc : IsZarClosed Y := isZarClosed_preimage_polyMap Q C hS'c
  have hfin : {W | IsComponentOf W Y}.Finite := ZilberPink.Infra.setOf_isComponentOf_finite hYc
  have hcover : Y ⊆ ⋃ W ∈ hfin.toFinset, W := by
    intro y hy
    obtain ⟨W, hW, hyW⟩ := DimCoset.exists_component_superset' (Anomalous.isIrred_singleton y)
      hYc (Set.singleton_subset_iff.2 hy)
    exact Set.mem_iUnion₂.2 ⟨W, by simpa using hW, hyW rfl⟩
  have hZsub : Z ⊆ ⋃ W ∈ hfin.toFinset, polyMap P C ⁻¹' W := by
    intro z hz
    obtain ⟨W, hW, hzW⟩ := Set.mem_iUnion₂.1 (hcover (hZ.2.1 hz))
    exact Set.mem_iUnion₂.2 ⟨W, hW, hzW⟩
  obtain ⟨W, hW, hZW⟩ := irred_subset_of_subset_biUnion hZ.1 hfin.toFinset
    (fun W => polyMap P C ⁻¹' W)
    (fun W hW => isZarClosed_preimage_polyMap P C (by simpa using hW : IsComponentOf W Y).1.1)
    hZsub
  have hWc : IsComponentOf W Y := by simpa using hW
  have hWs : IsSpecialVar G₁ C W := hQa.preimage_special S' W hS' hWc
  refine hPa.preimage_special W Z hWs ⟨hZ.1, hZW, fun X' hX' hZX' hX'W => ?_⟩
  exact hZ.2.2 X' hX' hZX' (fun x hx => hWc.2.1 (hX'W hx))

/-- Compositions of admissible maps are admissible (from the two helpers above). -/
theorem admissible_comp (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G G₁ G₂ : ProdModule Fq Kb)
    (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (P : Fin G₁.n → MvPolynomial (Fin G.n) Kb) (Q : Fin G₂.n → MvPolynomial (Fin G₁.n) Kb)
    (hPa : IsAdmissible G G₁ C P) (hQa : IsAdmissible G₁ G₂ C Q) :
    IsAdmissible G G₂ C (fun i => MvPolynomial.bind₁ P (Q i)) := by
  have hc : ∀ x, polyMap (fun i => MvPolynomial.bind₁ P (Q i)) C x =
      polyMap Q C (polyMap P C x) := polyMap_bind₁ P Q C
  refine ⟨hPa.dim_eq.trans hQa.dim_eq, fun x y => by rw [hc, hc, hc, hPa.add, hQa.add], ?_,
    ?_, ?_, ?_, ?_⟩
  · -- finite kernel: `f^{-1}(ker g)` is a finite union of fibres, each a translate of `ker f`
    have hsub : {x : Fin G.n → C | polyMap (fun i => MvPolynomial.bind₁ P (Q i)) C x = 0} ⊆
        ⋃ t ∈ {y : Fin G₁.n → C | polyMap Q C y = 0}, {x | polyMap P C x = t} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, hc] at hx
      exact Set.mem_biUnion (x := polyMap P C x) hx rfl
    refine Set.Finite.subset (Set.Finite.biUnion hQa.finite_ker fun t _ => ?_) hsub
    by_cases hne : ∃ x₀, polyMap P C x₀ = t
    · obtain ⟨x₀, hx₀⟩ := hne
      refine (hPa.finite_ker.image fun k => x₀ + k).subset fun x hx => ?_
      refine ⟨x - x₀, ?_, by simp⟩
      have h := hPa.add (x - x₀) x₀
      rw [sub_add_cancel] at h
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hx, hx₀] at h
      have := congrArg (· - t) h
      simpa using this.symm
    · push Not at hne
      refine Set.finite_empty.subset fun x hx => hne x hx
  · intro z
    obtain ⟨y, rfl⟩ := hQa.surj z
    obtain ⟨x, rfl⟩ := hPa.surj y
    exact ⟨x, hc x⟩
  · intro x hx
    rw [hc] at hx
    exact admissible_torsion_of_image hP hT G G₁ C P hPa x (hQa.ker_torsion _ hx)
  · intro S hS
    have : polyMap (fun i => MvPolynomial.bind₁ P (Q i)) C '' S =
        polyMap Q C '' (polyMap P C '' S) := by
      rw [Set.image_image]; exact Set.image_congr fun x _ => hc x
    rw [this]
    exact hQa.image_special _ (hPa.image_special S hS)
  · intro S' Z hS' hZ
    have : polyMap (fun i => MvPolynomial.bind₁ P (Q i)) C ⁻¹' S' =
        polyMap P C ⁻¹' (polyMap Q C ⁻¹' S') := by
      ext x; simp [hc]
    rw [this] at hZ
    exact admissible_preimage_comp hP hT G G₁ G₂ C P Q hPa hQa S' Z hS' hZ

/-- For a normalized `Gn`, the product `G'` of maximal-order modules `ψ'_λ` with separable
isogenies `ψ_λ → ψ'_λ` (`maximal_isogeny_proof`), with trivial normalization data and identity
class isogenies. -/
theorem exists_maxOrder_module (Gn : ProdModule Fq Kb) (hGn : IsNormalized Gn) :
    ∃ (G' : ProdModule Fq Kb) (hn : G'.n = Gn.n) (P : Fin Gn.n → ℕ → Kb), IsNormalized G' ∧
      HasMaxOrders G' ∧ ∀ i, IsMorphG (Gn.φ i) (G'.φ (Fin.cast hn.symm i)) (P i) ∧ P i ≠ 0 := by
  choose ψ' P hP hP0 hmax hE using fun l => maximal_isogeny_proof (Gn.cd.ψ l) (Gn.cd.ψ_s l)
  have hPne : ∀ l, P l ≠ 0 := fun l h => hP0 l (by rw [h]; rfl)
  have hs : ∀ l, (ψ' l).s = 1 := fun l => (hP l).2.1
  have hsep : ∀ l, 1 = Field.finInsepDegree (RatFunc Fq) (endField (ψ' l)) := fun l => by
    rw [hE l]; exact one_eq_finInsepDegree_rep Gn l
  let G' : ProdModule Fq Kb :=
    { n := Gn.n
      φ := fun i => ψ' (Gn.cd.cls i)
      s_eq := fun i => hs _
      N := fun i => trivNormData _ (hs _) (hsep _)
      cd :=
        { ℓ := Gn.cd.ℓ
          cls := Gn.cd.cls
          cls_surj := Gn.cd.cls_surj
          ψ := ψ'
          ψ_s := hs
          iso := fun _ => addIdG
          iso_morph := fun i => (isMorphG_id (ψ' (Gn.cd.cls i)) (hs _)).1
          iso_ne := fun i => (isMorphG_id (ψ' (Gn.cd.cls i)) (hs _)).2
          sep := fun l l' hll' b hb => by
            by_contra hb0
            obtain ⟨Q, hQ, hQne⟩ := exists_reverse_isogeny (hP l') (hPne l')
            have h1 := isMorphG_comp (hP l) hb (hPne l) hb0
            have h2 := isMorphG_comp h1.1 hQ h1.2 hQne
            exact h2.2 (Gn.cd.sep l l' hll' _ h2.1) } }
  refine ⟨G', rfl, fun i => P (Gn.cd.cls i), ⟨fun i => rfl, fun i => rfl⟩, fun l => hmax l,
    fun i => ⟨?_, hPne _⟩⟩
  have h := hP (Gn.cd.cls i)
  rw [← hGn.2 i] at h
  exact h

/-- `lem:maximal`, second part, from the helpers. -/
theorem maximal_admissible_proof (G : ProdModule Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) :
    ∃ (G' : ProdModule Fq Kb) (h : Fin G'.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized G' ∧ HasMaxOrders G' ∧
        ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], IsAdmissible G G' C h := by
  obtain ⟨Gn, π, hGn, hπ⟩ := exists_normalization_admissible G hP hT
  obtain ⟨G', hn, P, hG', hmax, hPm⟩ := exists_maxOrder_module Gn hGn
  refine ⟨G', fun i => MvPolynomial.bind₁ π (coordPoly (Fq := Fq) P (Fin.cast hn i)), hG', hmax,
    fun C _ _ _ => ?_⟩
  exact admissible_comp hP hT G Gn G' C π _ (hπ C)
    (isog_admissible hP hT Gn G' hGn hG' hn P (fun i => (hPm i).1) (fun i => (hPm i).2) C)

end MaximalAdmissible

end ZL6

end

end ZilberPinkLowDim
