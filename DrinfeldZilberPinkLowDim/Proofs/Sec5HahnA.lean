module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnEps
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnTheta
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts
public import DrinfeldZilberPinkLowDim.Infra.HahnFibre
public import DrinfeldZilberPinkLowDim.Proofs.Sec5DeltaLmul

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `lem:hahn`(a) (task ZL-19, `opus-zpl-f5b`)

Manuscript `lem:hahn`(a): for `0 ≠ g_{λ₀} ∈ 𝒪^{n''}` we have `E_X(g) = |g|^r ε_X(g)`.

## Split

1. `twMul_twInv_self`, `thetaE_one`, `thetaE_of_endo`: `Θ(c) = ψ_c` for `c ∈ R_λ` (the defining
   recursion of `twInv` makes it a left inverse; `Θ(b) = ψ_b Θ(1)` by `thetaE_mul_endo`).
2. `addPolyK`, `polyToHahn`, `thetaSeries_coeE_endo`: for integral `c`, `Θ(c)(Y) = f_c(Y)` is the
   image of the additive polynomial `f_c(y) = ∑_e ψ_{c,e} y^{q^e} ∈ κ[y]`.
3. `polyEX`, `EX_eq_natDegree`: for integral `g`, `E_X(g)` is the `y`-degree of the polynomial
   `F(p + f_g(y)) ∈ κ[y]` (the largest exponent of the image of a polynomial in the Hahn series
   field is its degree).
4. `normDeg_kmat` (open, the geometric core of the manuscript proof): for the integral kernel
   matrix `M = kmat g` (rows `g_{i₀} e_t - g_t e_{i₀}` in block `λ₀`, identity elsewhere,
   `ω(M_{λ₀}) = ± g_{i₀}^{n''-2} g`), `Δ(M) |g|^r = |ω(M)|^r deg_y F(p + f_g(y))`. Manuscript: the
   index of `H_g = (ker f_M)^0 = f_g(ψ)` in `ker f_M` is `#(𝒪/𝔞)^{n'} |β|^r` (Fitting ideals),
   `deg_y F(p + f_g(y)) = #ψ[𝔞] ℓ` and `Δ(M) = [ker f_M : H_g] ℓ` (generic fibre lengths).
5. `hahn_a_proof`: assembly (`epsX_eq_ratio`, `continuity_gen` and `deltaE_eq_of_clearing` with
   the trivial clearing).
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

namespace HahnA

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

/-! ### 1. `Θ(c) = ψ_c` for `c ∈ R_λ` -/

section Theta

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`twInv P` is a left inverse of `P`** in `k̄((τ^{-1}))`. -/
theorem twMul_twInv_self (P : ℤ → Kb) (hP : BddAbove (Function.support P))
    (hP0 : (Function.support P).Nonempty) : twMul Fq (twInv Fq P) P = twTauPow 0 := by
  classical
  set k0 := sSup (Function.support P) with hk0
  have hmem : P k0 ≠ 0 := Int.csSup_mem hP0 hP
  have hle : ∀ k, k0 < k → P k = 0 := fun k hk => by
    by_contra h
    exact absurd (le_csSup hP h) (not_le.mpr hk)
  have htw : ∀ (k : ℤ) {a : Kb}, a ≠ 0 → twistPow Fq k a ≠ 0 := by
    intro k a ha
    unfold twistPow
    split_ifs with hk
    · exact pow_ne_zero _ ha
    · have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ (-k).toNat) = a :=
        IsAlgClosed.exists_pow_nat_eq a (pow_pos Fintype.card_pos _)
      intro h0
      have := Classical.epsilon_spec hex
      rw [h0, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)] at this
      exact ha this.symm
  have hQ : twInv Fq P = fun m => if m ≤ -k0 then twInvAux (Fq := Fq) P k0 (-k0 - m).toNat
      else 0 := by
    unfold twInv
    rw [dif_pos ⟨hP, hP0⟩]
  funext m
  rw [hQ]
  unfold twMul twTauPow
  by_cases hm : 0 < m
  · rw [if_neg (by omega)]
    refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
    by_cases hk : k ≤ -k0
    · rw [hle (m - k) (by omega)]
      unfold twistPow
      split_ifs
      · rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
      · have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ (-k).toNat) = 0 := ⟨0, by
          rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]⟩
        have := Classical.epsilon_spec hex
        rw [pow_eq_zero_iff (pow_ne_zero _ Fintype.card_ne_zero)] at this
        rw [this, mul_zero]
    · simp [hk]
  · obtain ⟨J, hJ⟩ : ∃ J : ℕ, m = -(J : ℤ) := ⟨(-m).toNat, by omega⟩
    subst hJ
    rw [finsum_eq_sum_of_support_subset (s := (Finset.range (J + 1)).image
      (fun j : ℕ => -k0 - (j : ℤ)))]
    · rw [Finset.sum_image (fun i _ j _ h => by
        have : (i : ℤ) = j := by linarith
        exact_mod_cast this)]
      rw [Finset.sum_range_succ]
      have hterm : ∀ j : ℕ, (if -k0 - (j : ℤ) ≤ -k0 then
          twInvAux (Fq := Fq) P k0 (-k0 - (-k0 - (j : ℤ))).toNat else 0) *
          twistPow Fq (-k0 - j) (P (-(J : ℤ) - (-k0 - j))) =
          twInvAux (Fq := Fq) P k0 j * twistPow Fq (-k0 - j) (P (k0 + j - J)) := by
        intro j
        rw [if_pos (by omega), show (-k0 - (-k0 - (j : ℤ))).toNat = j by omega,
          show -(J : ℤ) - (-k0 - j) = k0 + j - J by ring]
      simp only [hterm]
      rw [show twInvAux (Fq := Fq) P k0 J = ((if J = 0 then 1 else 0) -
          ∑ i : Fin J, twInvAux (Fq := Fq) P k0 i.1 * twistPow Fq (-k0 - i.1)
            (P (k0 + i.1 - J))) / twistPow Fq (-k0 - J) (P k0) by rw [twInvAux]]
      rw [show (k0 + (J : ℤ) - J) = k0 by ring, div_mul_cancel₀ _ (htw _ hmem),
        Fin.sum_univ_eq_sum_range (fun i => twInvAux (Fq := Fq) P k0 i *
          twistPow Fq (-k0 - i) (P (k0 + i - J))) J]
      by_cases hJ0 : J = 0
      · subst hJ0; simp
      · rw [if_neg hJ0, if_neg (by omega)]
        ring
    · intro k hk
      rw [Function.mem_support] at hk
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      by_cases hk1 : k ≤ -k0
      · by_cases hk2 : -(J : ℤ) - k ≤ k0
        · exact ⟨(-k0 - k).toNat, by omega, by omega⟩
        · exfalso; apply hk
          rw [hle _ (by omega)]
          unfold twistPow
          split_ifs
          · rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
          · have hex : ∃ y : Kb, y ^ (Fintype.card Fq ^ (-k).toNat) = 0 := ⟨0, by
              rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]⟩
            have := Classical.epsilon_spec hex
            rw [pow_eq_zero_iff (pow_ne_zero _ Fintype.card_ne_zero)] at this
            rw [this, mul_zero]
      · exfalso; apply hk; simp [hk1]

/-- **`Θ(1) = 1`.** -/
theorem one_mem_endDiffs' (lam : Fin G.cd.ℓ) : (1 : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  ⟨addIdG, (isMorphG_id _ (G.cd.ψ_s lam)).1, by simp [addIdG]⟩

theorem endoOf_one' (lam : Fin G.cd.ℓ) : endoOf G lam 1 = (addIdG : ℕ → Kb) :=
  Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam (one_mem_endDiffs' G lam)).1
    (isMorphG_id _ (G.cd.ψ_s lam)).1
    (by rw [(Sec5PolarProof.endoOf_spec G lam (one_mem_endDiffs' G lam)).2]; simp [addIdG])

theorem thetaE_one (lam : Fin G.cd.ℓ) : thetaE G lam 1 = twTauPow 0 := by
  classical
  have hspec : ∃ a : Polynomial Fq, a ≠ 0 ∧
      polyToK a * ((1 : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    ⟨1, one_ne_zero, by simpa using one_mem_endDiffs' G lam⟩
  have ha := Classical.epsilon_spec hspec
  set a := Classical.epsilon (fun a : Polynomial Fq => a ≠ 0 ∧
    polyToK a * ((1 : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam)) with hadef
  have hendo : endoOf G lam (polyToK a * ((1 : G.E lam) : Kb)) =
      WeakZilberPink.phiAG (G.cd.ψ lam) a := by
    rw [OneMemClass.coe_one, (endoOf_polySmul G lam a (one_mem_endDiffs' G lam)).2,
      endoOf_one' G lam, addCompG_addIdG_right]
  show twMul Fq (twInv Fq (twOfAdd (WeakZilberPink.phiAG (G.cd.ψ lam) a)))
    (twOfAdd (endoOf G lam (polyToK a * ((1 : G.E lam) : Kb)))) = _
  rw [hendo]
  apply twMul_twInv_self
  · refine ⟨(a.natDegree * (G.cd.ψ lam).r : ℕ), fun k hk => ?_⟩
    rw [Function.mem_support] at hk
    unfold twOfAdd at hk
    split_ifs at hk with h0
    · by_contra hlt
      exact hk (Invariant.phiAG_eq_zero_of_lt _ a (by omega))
    · exact absurd rfl hk
  · refine ⟨(a.natDegree * (G.cd.ψ lam).r : ℕ), ?_⟩
    rw [Function.mem_support]
    unfold twOfAdd
    rw [if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    exact Invariant.phiAG_top _ ha.1

/-- **`Θ(c) = ψ_c` for `c ∈ R_λ`.** -/
theorem thetaE_of_endo (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (hc : (c : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    thetaE G lam c = twOfAdd (endoOf G lam (c : Kb)) := by
  have h := ThetaFacts.thetaE_mul_endo G hG hmax c 1 hc
  rw [mul_one] at h
  rw [h, thetaE_one]
  obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (ringChar Fq).Prime := ⟨hp⟩
  have hinj : Function.Injective
      ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))) :=
    (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  haveI : CharP Kb (ringChar Fq) := charP_of_injective_ringHom hinj (ringChar Fq)
  funext m
  unfold twMul
  rw [finsum_eq_single _ m]
  · simp only [sub_self, twTauPow, Nat.cast_zero, if_true]
    rw [← qFrob_zpow_apply (ringChar Fq) (w := n) hcard, map_one, mul_one]
  · intro k hk
    have : m - k ≠ 0 := by omega
    simp only [twTauPow, Nat.cast_zero, this, if_false]
    rw [← qFrob_zpow_apply (ringChar Fq) (w := n) hcard, map_zero, mul_zero]

end Theta

/-! ### 2. `Θ(c)(Y) = f_c(Y)` -/

section Poly

variable (κ : Type*) [Field κ] [Algebra Kb κ]

/-- The additive polynomial `∑_e a_e y^{q^e} ∈ κ[y]` of a finitely supported `a`. -/
def addPolyK (a : ℕ → Kb) : Polynomial κ :=
  ∑ᶠ e : ℕ, Polynomial.C (algebraMap Kb κ (a e)) * Polynomial.X ^ (Fintype.card Fq ^ e)

/-- The embedding `κ[y] → 𝓗`, `y ↦ Y`. -/
def polyToHahn : Polynomial κ →+* HahnSeries ℚᵒᵈ κ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (OrderDual.toDual (1 : ℚ)) 1)

/-- **The largest exponent of the image of a polynomial is its degree.** -/
theorem polyToHahn_monomial (n : ℕ) (a : κ) :
    polyToHahn κ (Polynomial.monomial n a) = HahnSeries.single (OrderDual.toDual (n : ℚ)) a := by
  have h : (n • OrderDual.toDual (1 : ℚ)) = OrderDual.toDual (n : ℚ) := by
    change (n • (1 : ℚ)) = (n : ℚ)
    simp
  rw [polyToHahn, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, HahnSeries.single_pow,
    one_pow, h, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

theorem coeff_polyToHahn_nat (P : Polynomial κ) (n : ℕ) :
    (polyToHahn κ P).coeff (OrderDual.toDual (n : ℚ)) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, HahnSeries.coeff_add, hP, hQ, Polynomial.coeff_add]
  | monomial m a =>
    rw [polyToHahn_monomial, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · rw [if_neg (fun h' => h (by exact_mod_cast (OrderDual.toDual_inj.mp h').symm))]
      simp [h]

theorem coeff_polyToHahn_of_not (P : Polynomial κ) (x : ℚᵒᵈ)
    (hx : ∀ n : ℕ, x ≠ OrderDual.toDual (n : ℚ)) : (polyToHahn κ P).coeff x = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial m a => rw [polyToHahn_monomial, HahnSeries.coeff_single, if_neg (hx m)]

theorem order_polyToHahn (P : Polynomial κ) :
    OrderDual.ofDual (polyToHahn κ P).order = (P.natDegree : ℚ) := by
  classical
  by_cases hP : P = 0
  · subst hP; simp
  have hlead : (polyToHahn κ P).coeff (OrderDual.toDual (P.natDegree : ℚ)) ≠ 0 := by
    rw [coeff_polyToHahn_nat]; exact Polynomial.leadingCoeff_ne_zero.mpr hP
  have hne : polyToHahn κ P ≠ 0 := fun h => hlead (by rw [h, HahnSeries.coeff_zero])
  have h1 := HahnSeries.order_le_of_coeff_ne_zero hlead
  have h2 := HahnShift.coeff_order_ne_zero' hne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (polyToHahn κ P).order = OrderDual.toDual (n : ℚ) := by
    by_contra hc
    push_neg at hc
    exact h2 (coeff_polyToHahn_of_not κ P _ hc)
  rw [hn, coeff_polyToHahn_nat] at h2
  have h3 : n ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero h2
  have h4 : OrderDual.toDual (P.natDegree : ℚ) ≤ OrderDual.toDual (n : ℚ) :=
    OrderDual.toDual_le_toDual.mpr (by exact_mod_cast h3)
  rw [le_antisymm h1 (hn ▸ h4)]
  rfl

theorem two_le_q : 2 ≤ Fintype.card Fq := Fintype.one_lt_card

theorem addPolyK_eq_sum (a : ℕ → Kb) {A : ℕ} (hA : ∀ e, A < e → a e = 0) :
    addPolyK (Fq := Fq) κ a = ∑ e ∈ Finset.range (A + 1),
      Polynomial.C (algebraMap Kb κ (a e)) * Polynomial.X ^ (Fintype.card Fq ^ e) := by
  unfold addPolyK
  refine finsum_eq_sum_of_support_subset _ fun e he => ?_
  rw [Function.mem_support] at he
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact he (by rw [hA e (by omega), map_zero, map_zero, zero_mul])

theorem coeff_addPolyK_pow (a : ℕ → Kb) {A : ℕ} (hA : ∀ e, A < e → a e = 0) (k : ℕ) :
    (addPolyK (Fq := Fq) κ a).coeff (Fintype.card Fq ^ k) = algebraMap Kb κ (a k) := by
  classical
  rw [addPolyK_eq_sum κ a hA, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hinj : ∀ e, Fintype.card Fq ^ k = Fintype.card Fq ^ e ↔ e = k := fun e =>
    ⟨fun h => (Nat.pow_right_injective (two_le_q (Fq := Fq)) h).symm, fun h => h ▸ rfl⟩
  simp only [hinj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [hA k (by omega), map_zero]

theorem coeff_addPolyK_of_not (a : ℕ → Kb) {A : ℕ} (hA : ∀ e, A < e → a e = 0) (n : ℕ)
    (hn : ∀ e, n ≠ Fintype.card Fq ^ e) : (addPolyK (Fq := Fq) κ a).coeff n = 0 := by
  classical
  rw [addPolyK_eq_sum κ a hA, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (hn e), mul_zero]

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`Θ(c)(Y) = f_c(Y)`** for `c ∈ R_λ`. -/
theorem thetaSeries_coeE_endo (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (hc : (c : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    thetaSeries G κ (coeE G c) = polyToHahn κ (addPolyK (Fq := Fq) κ (endoOf G lam (c : Kb))) := by
  classical
  obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam hc
  set a := endoOf G lam (c : Kb) with hadef
  have hbdd : BddAbove (Function.support (twOfAdd a)) := by
    refine ⟨(A : ℤ), fun k hk => ?_⟩
    rw [Function.mem_support] at hk
    unfold twOfAdd at hk
    split_ifs at hk with h0
    · by_contra hlt
      exact hk (hA _ (by omega))
    · exact absurd rfl hk
  have hq1 : (1 : ℚ) < Fintype.card Fq := ThetaFacts.one_lt_q (Fq := Fq)
  have hq0 : (0 : ℚ) < Fintype.card Fq := zero_lt_one.trans hq1
  unfold thetaSeries
  rw [ThetaFacts.thetaCoeff_coeE G hG hmax, thetaE_of_endo G hG hmax c hc]
  ext x
  by_cases hx : ∃ k : ℤ, x = OrderDual.toDual ((Fintype.card Fq : ℚ) ^ k)
  · obtain ⟨k, rfl⟩ := hx
    rw [ThetaFacts.twSeriesHahn_coeff_pow κ _ hbdd]
    by_cases hk : 0 ≤ k
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have : OrderDual.toDual ((Fintype.card Fq : ℚ) ^ (k : ℤ)) =
          OrderDual.toDual (((Fintype.card Fq ^ k : ℕ) : ℕ) : ℚ) := by
        rw [zpow_natCast]; push_cast; rfl
      rw [this, coeff_polyToHahn_nat, coeff_addPolyK_pow κ a hA]
      simp [twOfAdd]
    · rw [show twOfAdd a k = 0 from if_neg hk, map_zero]
      refine (coeff_polyToHahn_of_not κ _ _ fun n hn => ?_).symm
      have h := OrderDual.toDual_inj.mp hn
      have hlt : (Fintype.card Fq : ℚ) ^ k < 1 := zpow_lt_one_of_neg₀ hq1 (by omega)
      have hpos : (0 : ℚ) < (Fintype.card Fq : ℚ) ^ k := zpow_pos hq0 k
      rw [h] at hlt hpos
      have h1 : n < 1 := by exact_mod_cast hlt
      have h2 : 0 < n := by exact_mod_cast hpos
      omega
  · push_neg at hx
    rw [ThetaFacts.twSeriesHahn_coeff_of_not κ _ x hx]
    by_cases hn : ∃ n : ℕ, x = OrderDual.toDual (n : ℚ)
    · obtain ⟨n, rfl⟩ := hn
      rw [coeff_polyToHahn_nat, coeff_addPolyK_of_not κ a hA]
      intro e he
      apply hx e
      rw [he]; push_cast; rw [zpow_natCast]
    · push_neg at hn
      rw [coeff_polyToHahn_of_not κ _ x hn]

end Poly

/-! ### 3. `E_X(g)` for integral `g` -/

section EXInt

/-- The blockwise vector with coordinates `ι(e_i)`. -/
def gOf {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (e : ∀ i : Fin N, G.E (β i)) :
    ∀ lam, BIdx G β lam → Einf G lam
  | _, ⟨i, rfl⟩ => coeE G (e i)

/-- **`F(p + f_g(y)) ∈ κ[y]`** for the additive polynomials `u_i` of the coordinates. -/
def polyEX {N : ℕ} (F : MvPolynomial (Fin N) Kb) (u : Fin N → ℕ → Kb) :
    Polynomial (kappa N Kb) :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap Kb (kappa N Kb)))
    (fun i => Polynomial.C (algebraMap (MvPolynomial (Fin N) Kb) (kappa N Kb) (MvPolynomial.X i)) +
      addPolyK (Fq := Fq) (kappa N Kb) (u i)) F

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`E_X(g) = deg_y F(p + f_g(y))` for integral `g`.** -/
theorem EX_eq_natDegree (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) (e : ∀ i : Fin N, G.E (β i))
    (he : ∀ i, (e i : Kb) ∈ endDiffs (G.cd.ψ (β i))) :
    EX G β F (gOf G β e) =
      ((polyEX (Fq := Fq) F fun i => endoOf G (β i) (e i : Kb)).natDegree : ℚ) := by
  rw [← order_polyToHahn]
  unfold EX polyEX
  congr 2
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp [polyToHahn]
  · funext i
    simp only [Function.comp_apply, map_add]
    rw [← thetaSeries_coeE_endo G _ hG hmax (e i) (he i)]
    simp only [polyToHahn, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl

end EXInt

/-! ### 4. The geometric core (open) -/

section Core

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! The proof of `normDeg_kmat` (`opus-zpl-f5e`) avoids the Fitting ideal and torsion count of the
manuscript: `kmat g = M' B` with `B = diag(g_{i₀})` on the coordinates `t ≠ i₀` of block `λ₀`, and
the field theory of `ZilberPinkLowDim.HahnFibre.finrank_mul_natDegree` (with `U = W_t = ψ_{g_{i₀}}`,
`V_t = ψ_{g_t}`) gives `Δ(M) |g_{i₀}|^r = |g_{i₀}|^{r(n''-1)} E`. -/

/-- The top `τ`-degree of `ψ_{λ,x}`. -/
def endoTop (lam : Fin G.cd.ℓ) (x : Kb) : ℕ := sSup {e : ℕ | endoOf G lam x e ≠ 0}

theorem endoTop_spec (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    ∀ i, endoTop G lam x < i → endoOf G lam x i = 0 := by
  obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam hx
  have hbdd : BddAbove {e : ℕ | endoOf G lam x e ≠ 0} := ⟨A, fun e he => by
    by_contra h; exact he (hA e (by omega))⟩
  intro i hi
  by_contra h
  exact absurd (le_csSup hbdd h) (by unfold endoTop at hi; omega)

theorem isTop_endoTop (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) (hx0 : x ≠ 0) :
    DeltaLmul.IsTop (endoOf G lam x) (endoTop G lam x) := by
  refine ⟨?_, endoTop_spec G lam hx⟩
  obtain ⟨A, hA⟩ := PolarScaling.endoOf_finite G lam hx
  have hbdd : BddAbove {e : ℕ | endoOf G lam x e ≠ 0} := ⟨A, fun e he => by
    by_contra h; exact he (hA e (by omega))⟩
  have hne : ({e : ℕ | endoOf G lam x e ≠ 0}).Nonempty :=
    ⟨0, by simp [(Sec5PolarProof.endoOf_spec G lam hx).2, hx0]⟩
  exact Nat.sSup_mem hne hbdd

/-- The additive polynomial `ψ_{λ,x}(y) ∈ k̄[y]`. -/
def endoP (lam : Fin G.cd.ℓ) (x : Kb) : Polynomial Kb := DeltaLmul.endoPolyN G lam x (endoTop G lam x)

variable {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (i0 : Fin N) (e : ∀ i : Fin N, G.E (β i))

/-- `u_i = ψ_{e_i}`. -/
def uK (i : Fin N) : Polynomial Kb := endoP G (β i) (e i : Kb)

open Classical in
/-- `W_t = ψ_{e_{i₀}}` in block `λ₀`, `W_s = y` elsewhere. -/
def WK (i : Fin N) : Polynomial Kb := if β i = β i0 then uK G β e i0 else Polynomial.X

open Classical in
/-- `V_t = ψ_{e_t}` in block `λ₀`, `V_s = 0` elsewhere. -/
def VK (i : Fin N) : Polynomial Kb := if β i = β i0 then uK G β e i else 0

/-- **`ψ_x` is additive** (open). -/
theorem isAddPoly_endoP (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    HahnFibre.IsAddPoly (endoP G lam x) := by
  intro Ω _ _ a b
  have := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Ω
  simp only [endoP, DeltaLmul.aeval_endoPolyN G lam x (endoTop_spec G lam hx)]
  exact ZilberPink.Infra.evalAdd_add_of_supp Ω (endoTop_spec G lam hx) a b

/-- **`ψ_x ∘ ψ_y = ψ_y ∘ ψ_x`** as polynomials (open). -/
theorem endoP_comp_comm (lam : Fin G.cd.ℓ) {x y : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hy : y ∈ endDiffs (G.cd.ψ lam)) : (endoP G lam x).comp (endoP G lam y) =
      (endoP G lam y).comp (endoP G lam x) := by
  refine Polynomial.funext fun z => ?_
  have hx' := Sec5PolarProof.endoOf_spec G lam hx
  have hy' := Sec5PolarProof.endoOf_spec G lam hy
  have hev : ∀ (w : Kb) {t : Kb}, t ∈ endDiffs (G.cd.ψ lam) →
      (endoP G lam t).eval w = evalAdd (Fintype.card Fq) (endoOf G lam t) w := fun w t ht => by
    rw [← Polynomial.coe_aeval_eq_eval, endoP, DeltaLmul.aeval_endoPolyN G lam t
      (endoTop_spec G lam ht)]
  rw [Polynomial.eval_comp, Polynomial.eval_comp, hev _ hy, hev _ hx, hev _ hx, hev _ hy,
    ← PointClosureProof.evalAdd_addCompG' ⟨_, endoTop_spec G lam hx⟩ ⟨_, endoTop_spec G lam hy⟩,
    ← PointClosureProof.evalAdd_addCompG' ⟨_, endoTop_spec G lam hy⟩ ⟨_, endoTop_spec G lam hx⟩,
    isMorphG_endo_comm hx'.1 hy'.1]

/-- **`ψ_0 = 0`** (open). -/
theorem endoP_zero (lam : Fin G.cd.ℓ) : endoP G lam 0 = 0 := by
  simp [endoP, DeltaLmul.endoPolyN, (TwoIneqB.zero_mem_endDiffs G lam).2]

/-- **`deg ψ_x = |x|^r`** for `0 ≠ x ∈ R_λ`. -/
theorem natDegree_endoP (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) {x : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) (hx0 : x ≠ 0) :
    ((endoP G lam x).natDegree : ℝ) = absE (G.E lam) x ^ (G.cd.ψ lam).r := by
  have ht := isTop_endoTop G lam hx hx0
  rw [endoP, DeltaLmul.natDegree_endoPolyN G lam x ht, Nat.cast_pow]
  exact DeltaLmul.pow_top_eq G hmax lam hx hx0 ht

/-- **`F(p + f_g(y)) = shiftPoly`** (open). -/
theorem polyEX_eq_shiftPoly (F : MvPolynomial (Fin N) Kb)
    (he : ∀ i, (e i : Kb) ∈ endDiffs (G.cd.ψ (β i))) :
    polyEX (Fq := Fq) F (fun i => endoOf G (β i) (e i : Kb)) =
      HahnFibre.shiftPoly F (uK G β e) := by
  unfold polyEX HahnFibre.shiftPoly
  congr 1
  funext i
  congr 1
  rw [addPolyK_eq_sum _ _ (endoTop_spec G (β i) (he i))]
  simp only [uK, endoP, DeltaLmul.endoPolyN, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]

theorem coeE_injective' (lam : Fin G.cd.ℓ) : Function.Injective (coeE G (lam := lam)) := by
  intro c c' h
  have h0 : ‖coeE G (c - c')‖ = 0 := by rw [ThetaFacts.coeE_sub', h, sub_self, norm_zero]
  rw [ThetaFacts.norm_coeE'] at h0
  exact sub_eq_zero.mp ((absE_eq_zero_iff (G.E lam) (c - c')).mp h0)

theorem gOf_val (lam : Fin G.cd.ℓ) (t : BIdx G β lam) :
    ∃ x : G.E lam, gOf G β e lam t = coeE G x ∧ (x : Kb) = (e t.1 : Kb) := by
  obtain ⟨t, rfl⟩ := t
  exact ⟨e t, rfl, rfl⟩

theorem endoOf_neg' (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    -x ∈ endDiffs (G.cd.ψ lam) ∧ endoOf G lam (-x) = -endoOf G lam x := by
  have h0 := TwoIneqB.zero_mem_endDiffs G lam
  have hz := (Sec5PolarProof.endoOf_spec G lam h0.1).1
  rw [h0.2] at hz
  have hx' := Sec5PolarProof.endoOf_spec G lam hx
  have hm := isMorphG_sub hz hx'.1
  have hmem : -x ∈ endDiffs (G.cd.ψ lam) := ⟨_, hm, by simp [hx'.2]⟩
  refine ⟨hmem, ?_⟩
  have := Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam hmem).1 hm
    (by simp [(Sec5PolarProof.endoOf_spec G lam hmem).2, hx'.2])
  rw [this, zero_sub]

theorem aeval_endoP {Ω : Type*} [Field Ω] [Algebra Kb Ω] (lam : Fin G.cd.ℓ) {x : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) (y : Ω) :
    Polynomial.aeval y (endoP G lam x) = evalAdd (Fintype.card Fq) (endoOf G lam x) y :=
  DeltaLmul.aeval_endoPolyN G lam x (endoTop_spec G lam hx) y

theorem evalAdd_addIdG' {Ω : Type*} [Field Ω] [Algebra Kb Ω] (y : Ω) :
    evalAdd (Fintype.card Fq) (addIdG : ℕ → Kb) y = y := by
  rw [DenisAxSchanuel.evalAdd_eq_sum (A := 0) (fun i hi => by simp [addIdG]; omega)]
  simp [addIdG]

theorem evalAdd_zero_coeff'' {Ω : Type*} [Field Ω] [Algebra Kb Ω] (y : Ω) :
    evalAdd (Fintype.card Fq) (0 : ℕ → Kb) y = 0 := by
  simp [evalAdd]

theorem evalAdd_neg_coeff'' {Ω : Type*} [Field Ω] [Algebra Kb Ω] {b : ℕ → Kb}
    (hb : ∃ B, ∀ i, B < i → b i = 0) (y : Ω) :
    evalAdd (Fintype.card Fq) (-b) y = -evalAdd (Fintype.card Fq) b y := by
  have hb' : ∃ B, ∀ i, B < i → (-b) i = 0 := by
    obtain ⟨B, hB⟩ := hb; exact ⟨B, fun i hi => by simp [hB i hi]⟩
  have h := PointClosureProof.evalAdd_add_coeff (Fq := Fq) hb' hb y
  rw [neg_add_cancel, evalAdd_zero_coeff'' (Fq := Fq)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The coordinate `t ≠ i₀` of the row `j` of `kmat`. -/
def rowIdx (j : Σ lam, Fin (HahnEps.kS G β i0 lam)) : {i // i ≠ i0} :=
  ⟨((Fintype.equivFin (HahnEps.kT G β i0 j.1)).symm j.2).1.1,
    ((Fintype.equivFin (HahnEps.kT G β i0 j.1)).symm j.2).2⟩

theorem rowIdx_surjective : Function.Surjective (rowIdx G β i0) := by
  intro i
  refine ⟨⟨β i.1, Fintype.equivFin (HahnEps.kT G β i0 (β i.1)) ⟨⟨i.1, rfl⟩, i.2⟩⟩, ?_⟩
  simp [rowIdx]

/-- **The row `j` of `kmat` in `k̄(X)`** is `W_t(x_t) - V_t(x_{i₀})`. -/
theorem toFun_row_kmat (X : Set (Fin N → Kb)) [hXp : (MvPolynomial.vanishingIdeal Kb X).IsPrime]
    (he : ∀ i, (e i : Kb) ∈ endDiffs (G.cd.ψ (β i)))
    (mE : ∀ j : (Σ lam, Fin (HahnEps.kS G β i0 lam)), BIdx G β j.1 → G.E j.1)
    (hmE : ∀ j i, coeE G (mE j i) = HahnEps.kmat G β i0 (gOf G β e) j.1 j.2 i)
    (j : Σ lam, Fin (HahnEps.kS G β i0 lam)) :
    haveI : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hXp⟩
    toFun X (rowPolyB G β (fun i => (mE j i : Kb))) =
      HahnFibre.rows (MvPolynomial.vanishingIdeal Kb X) i0 (WK G β i0 e) (VK G β i0 e)
        (rowIdx G β i0 j) := by
  classical
  haveI : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hXp⟩
  have hel : ∀ (i : Fin N) (l : Fin G.cd.ℓ), β i = l → (e i : Kb) ∈ endDiffs (G.cd.ψ l) := by
    intro i l h; subst h; exact he i
  obtain ⟨lam, a⟩ := j
  set t : BIdx G β lam := ((Fintype.equivFin (HahnEps.kT G β i0 lam)).symm a).1 with htdef
  have ht : t.1 ≠ i0 := ((Fintype.equivFin (HahnEps.kT G β i0 lam)).symm a).2
  obtain ⟨xA, hxA, hxAv⟩ : ∃ xA : G.E lam, HahnEps.kA G β i0 (gOf G β e) lam = coeE G xA ∧
      (xA : Kb) = if β i0 = lam then (e i0 : Kb) else 1 := by
    unfold HahnEps.kA
    split_ifs with h
    · obtain ⟨x, hx, hxv⟩ := gOf_val G β e lam ⟨i0, h⟩
      exact ⟨x, hx, hxv⟩
    · exact ⟨1, (map_one (coeEHom G lam)).symm, rfl⟩
  obtain ⟨xg, hxg, hxgv⟩ := gOf_val G β e lam t
  have hent : ∀ i, (mE ⟨lam, a⟩ i : Kb) =
      (if i = t then (xA : Kb) else 0) - (if i.1 = i0 then (xg : Kb) else 0) := by
    intro i
    have h := hmE ⟨lam, a⟩ i
    have : mE ⟨lam, a⟩ i = (if i = t then xA else 0) - (if i.1 = i0 then xg else 0) := by
      apply coeE_injective' G lam
      rw [h, ThetaFacts.coeE_sub']
      show (if i = t then HahnEps.kA G β i0 (gOf G β e) lam else 0) -
        (if i.1 = i0 then gOf G β e lam t else 0) = _
      rw [hxA, hxg]
      congr 1 <;> split_ifs <;> first | rfl | exact (map_zero (coeEHom G lam)).symm
    rw [this]
    split_ifs <;> simp
  have hA : (xA : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [hxAv]
    split_ifs with h
    · rw [← h]; exact he i0
    · exact one_mem_endDiffs' G lam
  have hg : (xg : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [hxgv]; exact hel t.1 _ t.2
  have hmem : ∀ i, (mE ⟨lam, a⟩ i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    intro i
    rw [hent i]
    split_ifs with h1 h2
    · exact absurd (h1 ▸ h2) ht
    · simpa using hA
    · simpa using (endoOf_neg' G lam hg).1
    · simpa using (TwoIneqB.zero_mem_endDiffs G lam).1
  rw [PolarScaling.toFun_rowPolyB_eq G X β _ (fun i => PolarScaling.endoOf_finite G lam (hmem i))]
  have hterm : ∀ i : BIdx G β lam,
      evalAdd (Fintype.card Fq) (endoOf G lam (mE ⟨lam, a⟩ i : Kb)) (toFun X (MvPolynomial.X i.1)) =
        (if i = t then evalAdd (Fintype.card Fq) (endoOf G lam (xA : Kb))
          (toFun X (MvPolynomial.X t.1)) else 0) -
        (if i.1 = i0 then evalAdd (Fintype.card Fq) (endoOf G lam (xg : Kb))
          (toFun X (MvPolynomial.X i0)) else 0) := by
    intro i
    rw [hent i]
    by_cases h1 : i = t
    · subst h1
      simp [ht]
    · by_cases h2 : i.1 = i0
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_sub, zero_sub,
          (endoOf_neg' G lam hg).2, evalAdd_neg_coeff''
            (PolarScaling.endoOf_finite G lam hg), h2]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, sub_zero, sub_zero,
          (TwoIneqB.zero_mem_endDiffs G lam).2, evalAdd_zero_coeff'']
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hr : HahnFibre.rows (MvPolynomial.vanishingIdeal Kb X) i0 (WK G β i0 e) (VK G β i0 e)
      (rowIdx G β i0 ⟨lam, a⟩) = Polynomial.aeval (toFun X (MvPolynomial.X t.1)) (WK G β i0 e t.1) -
        Polynomial.aeval (toFun X (MvPolynomial.X i0)) (VK G β i0 e t.1) := rfl
  rw [hr]
  unfold WK VK
  have htl : β t.1 = lam := t.2
  by_cases h : β i0 = lam
  · subst h
    have hsum : (∑ i : BIdx G β (β i0), if i.1 = i0 then
        evalAdd (Fintype.card Fq) (endoOf G (β i0) (xg : Kb)) (toFun X (MvPolynomial.X i0)) else 0) =
        evalAdd (Fintype.card Fq) (endoOf G (β i0) (xg : Kb)) (toFun X (MvPolynomial.X i0)) := by
      rw [Finset.sum_eq_single ⟨i0, rfl⟩]
      · simp
      · intro b _ hb
        rw [if_neg (fun h' => hb (Subtype.ext h'))]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum, if_pos htl, if_pos htl]
    rw [show uK G β e t.1 = endoP G (β i0) (e t.1 : Kb) from
      congrArg (fun l => endoP G l (e t.1 : Kb)) htl]
    rw [uK, aeval_endoP G _ (he i0), aeval_endoP G _ (hel t.1 _ htl)]
    rw [hxAv, if_pos rfl, hxgv]
  · have hsum : (∑ i : BIdx G β lam, if i.1 = i0 then
        evalAdd (Fintype.card Fq) (endoOf G lam (xg : Kb)) (toFun X (MvPolynomial.X i0)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => if_neg (fun h' => h (by rw [← h', i.2]))
    have hne : β t.1 ≠ β i0 := fun h' => h (by rw [← h', htl])
    rw [hsum, sub_zero, if_neg hne, if_neg hne]
    rw [hxAv, if_neg h, endoOf_one', evalAdd_addIdG']
    simp

/-- **`Δ(kmat g)` is the field degree of `HahnFibre`.** -/
theorem normDeg_eq_finrank_rows (X : Set (Fin N → Kb)) [hXp : (MvPolynomial.vanishingIdeal Kb X).IsPrime]
    (he : ∀ i, (e i : Kb) ∈ endDiffs (G.cd.ψ (β i))) (hsupp : ∀ i, β i ≠ β i0 → e i = 0)
    (mE : ∀ j : (Σ lam, Fin (HahnEps.kS G β i0 lam)), BIdx G β j.1 → G.E j.1)
    (hmE : ∀ j i, coeE G (mE j i) = HahnEps.kmat G β i0 (gOf G β e) j.1 j.2 i) :
    normDeg G β X (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1)
        (fun j i => (mE j i : Kb)) =
      Module.finrank (IntermediateField.adjoin Kb (Set.range
        (HahnFibre.rows (MvPolynomial.vanishingIdeal Kb X) i0 (WK G β i0 e) (VK G β i0 e))))
        (HahnFibre.FF (MvPolynomial.vanishingIdeal Kb X)) := by
  haveI : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hXp⟩
  have hset : Set.range (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) =>
      toFun X (rowPolyB G β (fun i => (mE j i : Kb)))) =
      Set.range (HahnFibre.rows (MvPolynomial.vanishingIdeal Kb X) i0 (WK G β i0 e)
        (VK G β i0 e)) := by
    rw [show (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) =>
        toFun X (rowPolyB G β (fun i => (mE j i : Kb)))) =
        (HahnFibre.rows (MvPolynomial.vanishingIdeal Kb X) i0 (WK G β i0 e) (VK G β i0 e)) ∘
          rowIdx G β i0 from funext fun j => toFun_row_kmat G β i0 e X he mE hmE j]
    exact (rowIdx_surjective G β i0).range_comp _
  unfold normDeg genDeg
  rw [dif_pos hXp]
  exact congrArg (fun S => Module.finrank (IntermediateField.adjoin Kb S) (funField X)) hset

/-- **`∏_{i ≠ i₀} deg W_i = (deg ψ_{e_{i₀}})^{n''-1}`.** -/
theorem prod_natDegree_WK :
    ∏ i : {i // i ≠ i0}, (WK G β i0 e i.1).natDegree =
      (uK G β e i0).natDegree ^ (Fintype.card (BIdx G β (β i0)) - 1) := by
  classical
  have h1 : ∀ i : {i // i ≠ i0}, (WK G β i0 e i.1).natDegree =
      if β i.1 = β i0 then (uK G β e i0).natDegree else 1 := fun i => by
    unfold WK; split_ifs <;> simp
  simp only [h1]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [← HahnEps.kS_self G β i0, Nat.add_sub_cancel, HahnEps.kS]
  refine Finset.card_bij (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, i.2⟩)
    ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro a _ b _ h
    exact Subtype.ext (congrArg (fun x : HahnEps.kT G β i0 (β i0) => x.1.1) h)
  · intro b _
    exact ⟨⟨b.1.1, b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.2⟩, rfl⟩

/-- The maximal minor norm of a permutation-type matrix is `1`. -/
theorem minorNorm_perm {lam : Fin G.cd.ℓ} {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : Fin s ≃ ι) (M : Fin s → ι → Einf G lam)
    (hM : ∀ a i, M a i = if i = τ a then 1 else 0) : minorNorm G M = 1 := by
  classical
  have hone : ∀ e : Fin s ↪ ι, ‖(Matrix.of fun a b => M a (e b)).det‖ = 1 := by
    intro e
    have hinj : Function.Injective (fun b => τ.symm (e b)) :=
      fun b b' h => e.injective (τ.symm.injective h)
    set σ : Equiv.Perm (Fin s) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    have hmat : (Matrix.of fun a b => M a (e b)) = (σ.permMatrix (Einf G lam)).transpose := by
      ext a b
      rw [Matrix.of_apply, hM, Matrix.transpose_apply]
      show _ = PEquiv.toMatrix σ.toPEquiv b a
      rw [PEquiv.toMatrix_apply]
      simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, σ,
        Equiv.ofBijective_apply]
      congr 1
      exact propext ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by
        rw [← h, Equiv.apply_symm_apply]⟩
    rw [hmat, Matrix.det_transpose, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  unfold minorNorm
  haveI : Nonempty (Fin s ↪ ι) := ⟨τ.toEmbedding⟩
  simp only [hone, ciSup_const]

/-- **`minorNorm(kmat_λ) = 1`** for `λ ≠ λ₀` (identity block). -/
theorem minorNorm_kmat_ne (u : BVec G β) {lam : Fin G.cd.ℓ} (hl : lam ≠ β i0) :
    minorNorm G (HahnEps.kmat G β i0 u lam) = 1 := by
  classical
  have hall : ∀ i : BIdx G β lam, i.1 ≠ i0 := fun i hi => hl (by rw [← i.2, hi])
  refine minorNorm_perm G ((Fintype.equivFin (HahnEps.kT G β i0 lam)).symm.trans
    (Equiv.subtypeUnivEquiv hall)) _ fun a i => ?_
  have hkA : HahnEps.kA G β i0 u lam = 1 := by
    unfold HahnEps.kA; rw [dif_neg (fun h => hl h.symm)]
  unfold HahnEps.kmat
  rw [hkA, if_neg (hall i), sub_zero]
  rfl

/-- An injective map `Fin s → ι` into a type of `s + 1` elements missing `x` hits every `y ≠ x`. -/
theorem kmatAux_exists_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι = s + 1) (h : Fin s → ι) (hinj : Function.Injective h) (x : ι)
    (hx : ∀ b, h b ≠ x) (y : ι) (hy : y ≠ x) : ∃ b, h b = y := by
  have hsub : Finset.univ.image h ⊆ Finset.univ.erase x := fun z hz => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_erase.mpr ⟨hx b, Finset.mem_univ _⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard, Finset.card_univ, Fintype.card_fin]; omega)
  have : y ∈ Finset.univ.image h := heq ▸ Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩
  obtain ⟨b, -, hb⟩ := Finset.mem_image.mp this
  exact ⟨b, hb⟩

/-- The matrix `[f b = τ a]` of two injective maps `Fin s → ι` with the same range has
determinant of norm `1`. -/
theorem kmatAux_norm_det_perm {K : Type*} [NormedField K] {ι : Type*} [DecidableEq ι] {s : ℕ}
    (f τ : Fin s → ι) (hf : Function.Injective f) (hτ : Function.Injective τ)
    (hr : ∀ b, ∃ a, τ a = f b) :
    ‖(Matrix.of fun a b => if f b = τ a then (1 : K) else 0).det‖ = 1 := by
  classical
  choose g hg using hr
  have hginj : Function.Injective g := fun b b' h => hf (by rw [← hg, ← hg, h])
  set σ : Equiv.Perm (Fin s) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hmat : (Matrix.of fun a b => if f b = τ a then (1 : K) else 0) =
      (σ.permMatrix K).transpose := by
    ext a b
    rw [Matrix.of_apply, Matrix.transpose_apply]
    show _ = PEquiv.toMatrix σ.toPEquiv b a
    rw [PEquiv.toMatrix_apply]
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, σ,
      Equiv.ofBijective_apply]
    congr 1
    exact propext ⟨fun h => hτ (by rw [hg, h]), fun h => by rw [← h, hg]⟩
  rw [hmat, Matrix.det_transpose, Matrix.det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **The maximal minors of the kernel matrix with rows `a e_t - u_t e_{i₀}`**: for columns `e`
missing `j`, `|det| |a| = |a|^s |u_j|` (`a = u_{i₀}`). -/
theorem kmatAux_norm_det_mul {K : Type*} [NormedField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i0 : ι) {s : ℕ} (hcard : Fintype.card ι = s + 1) (τ : Fin s → ι)
    (hτ : Function.Injective τ) (hτ0 : ∀ a, τ a ≠ i0) (u : ι → K) (M : Fin s → ι → K)
    (hM : ∀ a i, M a i = (if i = τ a then u i0 else 0) - (if i = i0 then u (τ a) else 0))
    (e : Fin s ↪ ι) (j : ι) (hj : ∀ b, e b ≠ j) :
    ‖(Matrix.of fun a b => M a (e b)).det‖ * ‖u i0‖ = ‖u i0‖ ^ s * ‖u j‖ := by
  classical
  set A := u i0
  set f : Fin s → ι := fun b => if e b = i0 then j else e b with hfdef
  have hf0 : ∀ b, f b ≠ i0 := fun b => by
    simp only [hfdef]
    split_ifs with h
    · exact fun hj0 => hj b (h.trans hj0.symm)
    · exact h
  have hfinj : Function.Injective f := fun b b' h => by
    simp only [hfdef] at h
    split_ifs at h with h1 h2 h2
    · exact e.injective (h1.trans h2.symm)
    · exact absurd h.symm (hj b')
    · exact absurd h (hj b)
    · exact e.injective h
  have hr : ∀ b, ∃ a, τ a = f b := fun b =>
    kmatAux_exists_eq hcard τ hτ i0 hτ0 (f b) (hf0 b)
  have hQ := kmatAux_norm_det_perm (K := K) f τ hfinj hτ hr
  set Q : Matrix (Fin s) (Fin s) K := Matrix.of fun a b => if f b = τ a then (1 : K) else 0
  have hdetD : ‖(A • Q).det‖ = ‖A‖ ^ s := by
    rw [Matrix.det_smul, norm_mul, hQ, mul_one, norm_pow, Fintype.card_fin]
  by_cases hji : j = i0
  · -- the columns avoid `i₀`
    subst hji
    have hmat : (Matrix.of fun a b => M a (e b)) = A • Q := by
      ext a b
      have hb : e b ≠ j := hj b
      simp only [Matrix.of_apply, hM, Matrix.smul_apply, Q, f, if_neg hb, smul_eq_mul, mul_ite,
        mul_one, mul_zero, sub_zero, A]
    rw [hmat, hdetD]
  · obtain ⟨b0, hb0⟩ := kmatAux_exists_eq hcard e e.injective j hj i0 (Ne.symm hji)
    have hfb0 : f b0 = j := by simp only [hfdef, if_pos hb0]
    have hmat : (Matrix.of fun a b => M a (e b)) =
        (A • Q).updateCol b0 (fun a => -u (τ a)) := by
      ext a b
      by_cases hb : b = b0
      · subst hb
        simp only [Matrix.of_apply, hM, Matrix.updateCol_self, hb0, if_neg (Ne.symm (hτ0 a)),
          if_true, zero_sub]
      · have hne : e b ≠ i0 := fun h => hb (e.injective (h.trans hb0.symm))
        simp only [Matrix.of_apply, hM, Matrix.updateCol_ne hb, Matrix.smul_apply, Q, f,
          if_neg hne, smul_eq_mul, mul_ite, mul_one, mul_zero, sub_zero, A]
    have hkey : A * (Matrix.of fun a b => M a (e b)).det = -u j * (A • Q).det := by
      rw [hmat, ← Matrix.det_updateCol_smul]
      have hcol : (A • fun a => -u (τ a)) =
          fun k => ∑ i, (-u (f i)) • (A • Q) k i := by
        funext k
        obtain ⟨b1, hb1⟩ : ∃ b1, f b1 = τ k :=
          kmatAux_exists_eq hcard f hfinj i0 hf0 (τ k) (hτ0 k)
        rw [Finset.sum_eq_single b1]
        · simp only [Pi.smul_apply, Matrix.smul_apply, Q, Matrix.of_apply, hb1,
            smul_eq_mul, if_true, mul_one]
          ring
        · intro b _ hb
          have : f b ≠ τ k := fun h => hb (hfinj (h.trans hb1.symm))
          simp only [Matrix.smul_apply, Q, Matrix.of_apply, if_neg this, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcol, Matrix.det_updateCol_sum, hfb0, smul_eq_mul]
    have := congrArg norm hkey
    rw [norm_mul, norm_mul, norm_neg, hdetD] at this
    rw [mul_comm, this, mul_comm]

/-- **`minorNorm` of the kernel matrix**: `sup_e |det M_e| |a| = |a|^s sup_j |u_j|`. -/
theorem kmatAux_iSup_norm_det_mul {K : Type*} [NormedField K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (i0 : ι) {s : ℕ} (hcard : Fintype.card ι = s + 1) (τ : Fin s → ι)
    (hτ : Function.Injective τ) (hτ0 : ∀ a, τ a ≠ i0) (u : ι → K) (M : Fin s → ι → K)
    (hM : ∀ a i, M a i = (if i = τ a then u i0 else 0) - (if i = i0 then u (τ a) else 0)) :
    (⨆ e : Fin s ↪ ι, ‖(Matrix.of fun a b => M a (e b)).det‖) * ‖u i0‖ =
      ‖u i0‖ ^ s * ⨆ j, ‖u j‖ := by
  classical
  -- columns missing a given `j`
  have hej : ∀ j : ι, ∃ e : Fin s ↪ ι, ∀ b, e b ≠ j := fun j => by
    have hc : Fintype.card {i // i ≠ j} = s := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; rfl
    exact ⟨(Fintype.equivFinOfCardEq hc).symm.toEmbedding.trans (Function.Embedding.subtype _),
      fun b => ((Fintype.equivFinOfCardEq hc).symm b).2⟩
  have hmiss : ∀ e : Fin s ↪ ι, ∃ j, ∀ b, e b ≠ j := fun e => by
    by_contra h
    push_neg at h
    have := Fintype.card_le_of_surjective e (fun j => (h j))
    rw [Fintype.card_fin, hcard] at this
    omega
  have : Nonempty (Fin s ↪ ι) := ⟨(hej i0).choose⟩
  have : Nonempty ι := ⟨i0⟩
  rw [Real.iSup_mul_of_nonneg (norm_nonneg _), Real.mul_iSup_of_nonneg (by positivity)]
  apply le_antisymm
  · refine ciSup_le fun e => ?_
    obtain ⟨j, hj⟩ := hmiss e
    rw [kmatAux_norm_det_mul i0 hcard τ hτ hτ0 u M hM e j hj]
    exact le_ciSup (f := fun j => ‖u i0‖ ^ s * ‖u j‖) (Set.finite_range _).bddAbove j
  · refine ciSup_le fun j => ?_
    obtain ⟨e, he⟩ := hej j
    rw [← kmatAux_norm_det_mul i0 hcard τ hτ hτ0 u M hM e j he]
    exact le_ciSup (f := fun e : Fin s ↪ ι => ‖(Matrix.of fun a b => M a (e b)).det‖ * ‖u i0‖)
      (Set.finite_range _).bddAbove e

/-- **`|ω(kmat_{λ₀})| |u_{i₀}| = |u_{i₀}|^{n''-1} |u_{λ₀}|`**: the maximal minors are
`± u_{i₀}^{n''-2} u_j`. -/
theorem minorNorm_kmat_self (u : BVec G β) :
    minorNorm G (HahnEps.kmat G β i0 u (β i0)) * ‖u (β i0) ⟨i0, rfl⟩‖ =
      ‖u (β i0) ⟨i0, rfl⟩‖ ^ (Fintype.card (BIdx G β (β i0)) - 1) * rowNorm G (u (β i0)) := by
  classical
  have hcard : Fintype.card (BIdx G β (β i0)) = HahnEps.kS G β i0 (β i0) + 1 :=
    (HahnEps.kS_self G β i0).symm
  rw [show Fintype.card (BIdx G β (β i0)) - 1 = HahnEps.kS G β i0 (β i0) by omega]
  unfold minorNorm rowNorm
  refine kmatAux_iSup_norm_det_mul (⟨i0, rfl⟩ : BIdx G β (β i0)) hcard
    (fun a => ((Fintype.equivFin (HahnEps.kT G β i0 (β i0))).symm a).1)
    (fun a b h => (Fintype.equivFin (HahnEps.kT G β i0 (β i0))).symm.injective (Subtype.ext h))
    (fun a h => ((Fintype.equivFin (HahnEps.kT G β i0 (β i0))).symm a).2 (congrArg Subtype.val h))
    (u (β i0)) _ fun a i => ?_
  simp only [HahnEps.kmat, HahnEps.kA, dif_pos rfl]
  congr 1
  exact if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl

open HahnEps in
/-- **`Δ(M) |g|^r = |ω(M)|^r deg_y F(p + f_g(y))`** for an integral `g = (g_{λ₀}, 0)` with
`g_{i₀} ≠ 0` and the integral kernel matrix `M = kmat g` (open). Manuscript `lem:hahn`(a): with
`𝔞` the ideal of the coordinates of `g` and `ω(M_{λ₀}) = β g`, the index of
`H_g = (ker f_M)^0 = f_g(ψ_{λ₀})` in `ker f_M` is `#(𝒪/𝔞)^{n'} |β|^r ∏_{λ ≠ λ₀} |det M_λ|^{r_λ}`
(`ker f_{M_0} ≅ Hom_𝒪(𝒪^{n''}/Λ', ψ)`, `Fitt_1 = Fitt_0 T_Q = β 𝔞`, the torsion of `ψ`), the zero
scheme of `F(p + f_g(y))` is the pullback under the étale `f_g` (kernel `ψ[𝔞]`) of
`X ∩ (p + H_g)`, so `deg_y F(p + f_g(y)) = #ψ[𝔞] ℓ`, and the generic fibre of `f_M|_X` is the union
of the `[ker f_M : H_g]` translates of `X ∩ (p + H_g)`, so `Δ(M) = [ker f_M : H_g] ℓ`. -/
theorem normDeg_kmat (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (i0 : Fin N) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb))
    (hX : IsIrred X) (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    (hdim : vdim X + 1 = N) (e : ∀ i : Fin N, G.E (β i)) (he : ∀ i, e i ∈ intE G (β i))
    (hsupp : ∀ i, β i ≠ β i0 → e i = 0) (hi0 : e i0 ≠ 0)
    (mE : ∀ j : (Σ lam, Fin (kS G β i0 lam)), BIdx G β j.1 → G.E j.1)
    (hmE : ∀ j i, coeE G (mE j i) = kmat G β i0 (gOf G β e) j.1 j.2 i) :
    (normDeg G β X (fun j : (Σ lam, Fin (kS G β i0 lam)) => j.1)
        (fun j i => (mE j i : Kb)) : ℝ) * rowNorm G (gOf G β e (β i0)) ^ (G.cd.ψ (β i0)).r =
      (∏ lam, minorNorm G (kmat G β i0 (gOf G β e) lam) ^ (G.cd.ψ lam).r) *
        ((polyEX (Fq := Fq) F fun i => endoOf G (β i) (e i : Kb)).natDegree : ℝ) := by
  classical
  haveI hXp : (MvPolynomial.vanishingIdeal Kb X).IsPrime := hX.2
  have hend : ∀ i, (e i : Kb) ∈ endDiffs (G.cd.ψ (β i)) := fun i => hmax (β i) _ (e i).2 (he i)
  have hi0K : (e i0 : Kb) ≠ 0 := fun h => hi0 (Subtype.ext h)
  have hlam : ∀ i, β i = β i0 → uK G β e i = endoP G (β i0) (e i : Kb) := fun i h =>
    congrArg (fun l => endoP G l (e i : Kb)) h
  have hU : 0 < (uK G β e i0).natDegree := by
    unfold uK endoP
    rw [DeltaLmul.natDegree_endoPolyN G _ _ (isTop_endoTop G _ (hend i0) hi0K)]
    exact pow_pos Fintype.card_pos _
  have hW : ∀ i, i ≠ i0 → 0 < (WK G β i0 e i).natDegree := fun i _ => by
    unfold WK; split_ifs
    · exact hU
    · simp
  have haddX : HahnFibre.IsAddPoly (Polynomial.X : Polynomial Kb) := fun Ω _ _ a b => by simp
  have hadd0 : HahnFibre.IsAddPoly (0 : Polynomial Kb) := fun Ω _ _ a b => by simp
  have haddu : ∀ i, HahnFibre.IsAddPoly (uK G β e i) := fun i => isAddPoly_endoP G _ (hend i)
  have haddW : ∀ i, HahnFibre.IsAddPoly (WK G β i0 e i) := fun i => by
    unfold WK; split_ifs
    · exact haddu i0
    · exact haddX
  have haddV : ∀ i, HahnFibre.IsAddPoly (VK G β i0 e i) := fun i => by
    unfold VK; split_ifs
    · exact haddu i
    · exact hadd0
  have hcomp : ∀ i, i ≠ i0 → (WK G β i0 e i).comp (uK G β e i) =
      (VK G β i0 e i).comp (uK G β e i0) := fun i _ => by
    unfold WK VK
    split_ifs with h
    · rw [hlam i h]
      exact endoP_comp_comm G (β i0) (hend i0) (h ▸ hend i)
    · have : (e i : Kb) = 0 := by rw [hsupp i h]; rfl
      rw [Polynomial.X_comp, Polynomial.zero_comp, uK, this, endoP_zero]
  have hcore := HahnFibre.finrank_mul_natDegree (MvPolynomial.vanishingIdeal Kb X) F hXF i0
    (uK G β e) (WK G β i0 e) (VK G β i0 e) hU hW haddu haddW haddV hcomp
  rw [← normDeg_eq_finrank_rows G β i0 e X hend hsupp mE hmE, prod_natDegree_WK,
    ← polyEX_eq_shiftPoly G β e F hend] at hcore
  -- real arithmetic
  set g := gOf G β e with hg
  set r := (G.cd.ψ (β i0)).r with hr
  set n := Fintype.card (BIdx G β (β i0)) with hn
  have hd : ((uK G β e i0).natDegree : ℝ) = ‖g (β i0) ⟨i0, rfl⟩‖ ^ r := by
    rw [uK, natDegree_endoP G hmax _ (hend i0) hi0K]
    show _ = ‖coeE G (e i0)‖ ^ _
    rw [ThetaFacts.norm_coeE']
  have hprod : ∏ lam, minorNorm G (HahnEps.kmat G β i0 g lam) ^ (G.cd.ψ lam).r =
      minorNorm G (HahnEps.kmat G β i0 g (β i0)) ^ r := by
    rw [Finset.prod_eq_single (β i0)]
    · intro lam _ hl
      rw [minorNorm_kmat_ne G β i0 g hl, one_pow]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm := minorNorm_kmat_self G β i0 g
  have hm' := congrArg (fun t : ℝ => t ^ r) hm
  simp only [mul_pow] at hm'
  have hcoreR : (normDeg G β X (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1)
      (fun j i => (mE j i : Kb)) : ℝ) * ((uK G β e i0).natDegree : ℝ) =
      ((uK G β e i0).natDegree : ℝ) ^ (n - 1) *
        ((polyEX (Fq := Fq) F fun i => endoOf G (β i) (e i : Kb)).natDegree : ℝ) := by
    exact_mod_cast hcore
  rw [hd] at hcoreR
  rw [hprod]
  have hpos : 0 < ‖g (β i0) ⟨i0, rfl⟩‖ ^ r := by
    refine pow_pos (norm_pos_iff.mpr ?_) _
    show coeE G (e i0) ≠ 0
    rw [← norm_ne_zero_iff, ThetaFacts.norm_coeE']
    exact (absE_eq_zero_iff (G.E (β i0)) (e i0)).not.mpr hi0
  refine mul_right_cancel₀ hpos.ne' ?_
  have key : (‖g (β i0) ⟨i0, rfl⟩‖ ^ r) ^ (n - 1) = (‖g (β i0) ⟨i0, rfl⟩‖ ^ (n - 1)) ^ r := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [key] at hcoreR
  set D := (normDeg G β X (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1)
    (fun j i => (mE j i : Kb)) : ℝ)
  set E := ((polyEX (Fq := Fq) F fun i => endoOf G (β i) (e i : Kb)).natDegree : ℝ)
  calc D * rowNorm G (g (β i0)) ^ r * ‖g (β i0) ⟨i0, rfl⟩‖ ^ r =
        (D * ‖g (β i0) ⟨i0, rfl⟩‖ ^ r) * rowNorm G (g (β i0)) ^ r := by ring
    _ = ((‖g (β i0) ⟨i0, rfl⟩‖ ^ (n - 1)) ^ r * rowNorm G (g (β i0)) ^ r) * E := by
        rw [hcoreR]; ring
    _ = _ := by rw [← hm']; ring

end Core

/-! ### 5. Assembly -/

theorem deltaExt_coeRows_of_isEmpty {N : ℕ} (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb))
    {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ) (m : ∀ j, BIdx G β (blk j) → G.E (blk j))
    (hι : IsEmpty ι) : deltaExt G β X blk (coeRows G β blk m) = deltaE G β X blk m := by
  unfold deltaExt
  have hsub : ∀ m' : (∀ j, BIdx G β (blk j) → G.E (blk j)), m' = m :=
    fun m' => funext fun j => isEmptyElim j
  haveI : (Filter.comap (coeRows G β blk) (nhds (coeRows G β blk m))).NeBot := by
    refine Filter.comap_neBot fun t ht => ⟨m, mem_of_mem_nhds ht⟩
  refine Filter.Tendsto.limUnder_eq ?_
  have : deltaE G β X blk = fun _ => deltaE G β X blk m := funext fun m' => by rw [hsub m']
  rw [this]
  exact tendsto_const_nhds

/-- **`lem:hahn`(a).** -/
theorem hahn_a_proof [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    (lam0 : Fin G.cd.ℓ) (F : MvPolynomial (Fin N) Kb) (X : Set (Fin N → Kb))
    (hX : IsIrred X) (hXF : MvPolynomial.vanishingIdeal Kb X = Ideal.span {F})
    (hdim : vdim X + 1 = N) :
    ∀ g : BVec G β, (∀ lam, lam ≠ lam0 → g lam = 0) → g lam0 ≠ 0 →
      (∀ i, ∃ c ∈ intE G lam0, g lam0 i = coeE G c) →
      (EX G β F g : ℝ) = (rowNorm G (g lam0)) ^ (G.cd.ψ lam0).r * epsX G β X lam0 g := by
  classical
  intro g hg hg0 hint
  obtain ⟨⟨i0, rfl⟩, hi0⟩ : ∃ i, g lam0 i ≠ 0 := by
    by_contra hc; push_neg at hc; exact hg0 (funext hc)
  -- the integral coordinates `e_i`
  have hcoord : ∀ i : Fin N, ∃ x : G.E (β i), x ∈ intE G (β i) ∧
      g (β i) ⟨i, rfl⟩ = coeE G x ∧ (β i ≠ β i0 → x = 0) := by
    intro i
    by_cases hb : β i = β i0
    · have key : ∀ (lam : Fin G.cd.ℓ) (hl : β i = lam),
          (∀ j : BIdx G β lam, ∃ c ∈ intE G lam, g lam j = coeE G c) →
          ∃ x : G.E (β i), x ∈ intE G (β i) ∧ g (β i) ⟨i, rfl⟩ = coeE G x := by
        rintro lam rfl H
        exact H _
      obtain ⟨x, hx, hgx⟩ := key _ hb hint
      exact ⟨x, hx, hgx, fun h => absurd hb h⟩
    · have hz : (0 : G.E (β i)) ∈ intE G (β i) := by
        have := intE_sub G (β i) (x := 1) (y := 1) (by
          letI := polyAlg (G.E (β i))
          exact (isIntegral_iff_elem _ 1).mp isIntegral_one) (by
          letI := polyAlg (G.E (β i))
          exact (isIntegral_iff_elem _ 1).mp isIntegral_one)
        rwa [sub_self] at this
      refine ⟨0, hz, ?_, fun _ => rfl⟩
      rw [hg _ hb]
      exact (map_zero (coeEHom G (β i))).symm
  choose e he hge hes using hcoord
  have hgeq : g = gOf G β e := by
    funext lam j
    obtain ⟨j, rfl⟩ := j
    exact hge j
  subst hgeq
  have hend : ∀ i, (e i : Kb) ∈ endDiffs (G.cd.ψ (β i)) := fun i => hmax (β i) _ (e i).2 (he i)
  have hi0' : gOf G β e (β i0) ⟨i0, rfl⟩ ≠ 0 := hi0
  have hsupp : ∀ lam, lam ≠ β i0 → gOf G β e lam = 0 := hg
  have hK := HahnEps.isKernelMat_kmat G β i0 (gOf G β e) hi0' hsupp
  rw [HahnEps.epsX_eq_ratio G hG hmax β (β i0) X hX hdim _ _ hg0 hK, EX_eq_natDegree G hG hmax β F e hend]
  -- the entries of `kmat g` are integral
  have hint' : ∀ (lam : Fin G.cd.ℓ) (a : Fin (HahnEps.kS G β i0 lam)) (i : BIdx G β lam),
      ∃ x : G.E lam, (x : Kb) ∈ endDiffs (G.cd.ψ lam) ∧
        HahnEps.kmat G β i0 (gOf G β e) lam a i = coeE G x := by
    intro lam a i
    let P : Einf G lam → Prop := fun z => ∃ x : G.E lam, x ∈ intE G lam ∧ z = coeE G x
    have h1 : P 1 := ⟨1, by
      letI := polyAlg (G.E lam)
      exact (isIntegral_iff_elem _ 1).mp isIntegral_one, (map_one (coeEHom G lam)).symm⟩
    have h0 : P 0 := by
      obtain ⟨x, hx, hx1⟩ := h1
      refine ⟨x - x, intE_sub G lam hx hx, ?_⟩
      rw [sub_self]; exact (map_zero (coeEHom G lam)).symm
    have hsub : ∀ z z', P z → P z' → P (z - z') := by
      rintro z z' ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
      exact ⟨x - x', intE_sub G lam hx hx', (map_sub (coeEHom G lam) x x').symm⟩
    have hgP : ∀ t : BIdx G β lam, P (gOf G β e lam t) := by
      rintro ⟨t, rfl⟩
      exact ⟨e t, he t, rfl⟩
    have hkA : P (HahnEps.kA G β i0 (gOf G β e) lam) := by
      unfold HahnEps.kA
      split_ifs with h
      · exact hgP _
      · exact h1
    have : P (HahnEps.kmat G β i0 (gOf G β e) lam a i) := by
      unfold HahnEps.kmat
      refine hsub _ _ ?_ ?_
      · split_ifs
        · exact hkA
        · exact h0
      · split_ifs
        · exact hgP _
        · exact h0
    obtain ⟨x, hx, hxe⟩ := this
    exact ⟨x, hmax lam _ x.2 hx, hxe⟩
  choose mE hmEend hmE using fun (j : Σ lam, Fin (HahnEps.kS G β i0 lam)) => hint' j.1 j.2
  have hrows : allRows G (HahnEps.kmat G β i0 (gOf G β e)) =
      coeRows G β (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1) mE := by
    funext j i
    exact hmE j i
  have hcard : Fintype.card (Σ lam, Fin (HahnEps.kS G β i0 lam)) = vdim X := by
    have := HahnEps.card_kSigma G β i0
    omega
  have hext : deltaExt G β X (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1)
      (coeRows G β (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1) mE) =
      deltaE G β X (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1) mE := by
    by_cases hd : 1 ≤ vdim X
    · exact (continuity_gen G hG hmax β X hX hd hcard _).2.2.1 mE
    · exact deltaExt_coeRows_of_isEmpty G β X _ mE
        (Fintype.card_eq_zero_iff.mp (by omega))
  have hclr : IsClearing G β (fun j : (Σ lam, Fin (HahnEps.kS G β i0 lam)) => j.1) mE
      (fun _ => 1) := fun j => ⟨one_ne_zero, fun i => by rw [map_one, one_mul]; exact hmEend j i⟩
  have hdE := deltaE_eq_of_clearing G β X hX hcard _ mE _ hclr
  have habs : ∀ lam, absApow G lam (1 : Polynomial Fq) = 1 := fun lam => by
    simp [absApow]
  simp only [map_one, one_mul, habs, Finset.prod_const_one, div_one] at hdE
  have hcore := normDeg_kmat G hG hmax β i0 F X hX hXF hdim e he hes
    (fun h => hi0 (by show coeE G (e i0) = 0; rw [h]; exact map_zero (coeEHom G (β i0)))) mE (fun j i => (hmE j i).symm)
  have hprod : ∏ lam, minorNorm G (HahnEps.kmat G β i0 (gOf G β e) lam) ^ (G.cd.ψ lam).r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun lam _ => pow_ne_zero _ (hK.2.2.1 lam)
  unfold HahnEps.ratio
  rw [hrows, hext, hdE]
  push_cast
  field_simp
  linarith [hcore]

end HahnA

end

end ZilberPinkLowDim.Sec5

