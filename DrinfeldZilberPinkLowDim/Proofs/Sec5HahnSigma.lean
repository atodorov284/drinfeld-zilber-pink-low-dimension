module

public import DrinfeldZilberPinkLowDim.Infra.HahnSubst
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The substitution `σ : Y ↦ Θ(a)(Y) = ψ_a(Y)` (`lem:hahn`(b), helper `exists_sigma`)

Task ZL-19 (`opus-zpl-f5d`). For `0 ≠ a ∈ A`, `Infra/HahnSubst.lean` gives a ring homomorphism
`σ` on the subring of `κ((Y^ℚ))` of series whose exponents are sums of a bounded number of powers
`q^k`, with `σ(Y^{q^k}) = ψ_a(Y)^{q^k}` and `deg σ(S) = q^{r deg a} deg S`. Here:

* `twMul_comm_thetaCoeff`: `Θ(x) ψ_a = ψ_a Θ(x)` in `k̄((τ^{-1}))` (for `x ∈ E_λ` from
  `Θ(c) = ψ_{a₀}^{-1} ψ_{a₀ c}`, then coefficientwise along `c → x`);
* `sigma_thetaSeries`: `σ(Θ(x)(Y)) = (Θ(x) ψ_a)(Y) = Θ(a x)(Y)`;
* `exists_sigma`: the packaged statement used for `EX_tsmul`.

No `sorry`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open HahnSeries OrderDual

noncomputable section

namespace HahnSigma

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-- `a ∈ A` as an element of `E_λ`. -/
def polyE' (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)

theorem polyE'_coe (lam : Fin G.cd.ℓ) (a : Polynomial Fq) :
    ((polyE' G lam a : G.E lam) : Kb) = polyToK a := rfl

theorem polyE'_mem (lam : Fin G.cd.ℓ) (a : Polynomial Fq) :
    ((polyE' G lam a : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  ThetaAlg.polyToK_mem G lam a

/-- **`Θ(c) ψ_a = ψ_a Θ(c)`** for `c ∈ E_λ`. -/
theorem twMul_comm_thetaE (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (c : G.E lam)
    (a : Polynomial Fq) :
    twMul Fq (thetaE G lam c) (twOfAdd (phiAG (G.cd.ψ lam) a)) =
      twMul Fq (twOfAdd (phiAG (G.cd.ψ lam) a)) (thetaE G lam c) := by
  obtain ⟨p, w, hp, hc', hq⟩ := ThetaAlg.exists_char_data (Fq := Fq) (Kb := Kb)
  have := hp; have := hc'
  obtain ⟨a0, ha0, hac⟩ := ThetaAlg.exists_clear G hmax c
  rw [ThetaAlg.thetaE_eq G p hq hmax c ha0 hac]
  set X := ThetaAlg.Ea G p w lam (polyToK a0)
  set Y := ThetaAlg.Ea G p w lam (polyToK a0 * (c : Kb))
  have hP : twOfAdd (phiAG (G.cd.ψ lam) a) = twOfAdd (endoOf G lam (polyToK a)) := by
    rw [ThetaAlg.endoOf_polyToK]
  have hb := ThetaAlg.polyToK_mem G lam a
  have hPb : BddAbove (Function.support (twOfAdd (phiAG (G.cd.ψ lam) a))) := by
    rw [hP]; exact twOfAdd_bdd (ThetaAlg.endo_bdd G hb)
  rw [twMul_eq_coeff_mul p hq (X⁻¹ * Y).bddAbove_support hPb,
    twMul_eq_coeff_mul p hq hPb (X⁻¹ * Y).bddAbove_support, skewOf_coeff_self, hP]
  change ((X⁻¹ * Y) * ThetaAlg.Ea G p w lam (polyToK a)).coeff =
    (ThetaAlg.Ea G p w lam (polyToK a) * (X⁻¹ * Y)).coeff
  have h1 : Commute X (ThetaAlg.Ea G p w lam (polyToK a)) :=
    ThetaAlg.Ea_comm G p hq (ThetaAlg.polyToK_mem G lam a0) hb
  have h2 : Commute Y (ThetaAlg.Ea G p w lam (polyToK a)) := ThetaAlg.Ea_comm G p hq hac hb
  rw [(h1.inv_left₀.mul_left h2).eq]

/-- The degree bound of `ψ_a`. -/
theorem phiAG_eq_zero_of_gt (lam : Fin G.cd.ℓ) {a : Polynomial Fq} (ha : a ≠ 0) (j : ℕ)
    (hj : a.natDegree * (G.cd.ψ lam).r < j) : phiAG (G.cd.ψ lam) a j = 0 := by
  obtain ⟨p, w, hp, hc', hq⟩ := ThetaAlg.exists_char_data (Fq := Fq) (Kb := Kb)
  have := hp; have := hc'
  have hl := ThetaAlg.Ea_polyToK_lead G p (w := w) lam ha
  have := hl.2 (j : ℤ) (by exact_mod_cast hj)
  rw [ThetaAlg.Ea_coeff G p (ThetaAlg.polyToK_mem G lam a), ThetaAlg.endoOf_polyToK] at this
  simpa [twOfAdd] using this

theorem twistPow_zero_K (k : ℤ) : twistPow Fq k (0 : Kb) = 0 := by
  obtain ⟨p, w, hp, hc', hq⟩ := ThetaAlg.exists_char_data (Fq := Fq) (Kb := Kb)
  have := hp; have := hc'
  exact twistPow_zero' p hq k

theorem twOfAdd_phiAG_eq_zero (lam : Fin G.cd.ℓ) {a : Polynomial Fq} (ha : a ≠ 0) (k : ℤ)
    (hk : ¬ (0 ≤ k ∧ k ≤ (a.natDegree * (G.cd.ψ lam).r : ℕ))) :
    twOfAdd (phiAG (G.cd.ψ lam) a) k = 0 := by
  unfold twOfAdd
  split_ifs with h0
  · exact phiAG_eq_zero_of_gt G lam ha _ (by omega)
  · rfl

/-- **`Θ(x) ψ_a = ψ_a Θ(x)`** for `x ∈ E_{λ,∞}`. -/
theorem twMul_comm_thetaCoeff (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (x : Einf G lam) {a : Polynomial Fq} (ha : a ≠ 0) :
    twMul Fq (thetaCoeff G x) (twOfAdd (phiAG (G.cd.ψ lam) a)) =
      twMul Fq (twOfAdd (phiAG (G.cd.ψ lam) a)) (thetaCoeff G x) := by
  funext m
  set d : ℕ := a.natDegree * (G.cd.ψ lam).r
  set P := twOfAdd (phiAG (G.cd.ψ lam) a)
  have hst : ∀ k : ℤ, ∃ ε > 0, ∀ c : G.E lam, ‖coeE G c - x‖ < ε →
      thetaCoeff G x k = thetaE G lam c k :=
    fun k => ThetaFacts.thetaCoeff_stab G hG hmax x k
  choose εf hεf hεf' using hst
  set s : Finset ℤ := Finset.Icc (m - d) m
  have hs : s.Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  set ε1 := s.inf' hs εf
  have hε1 : 0 < ε1 := (Finset.lt_inf'_iff hs).mpr fun k _ => hεf k
  obtain ⟨c, hc⟩ := ThetaFacts.exists_coeE_near' G x hε1
  have hcs : ∀ k ∈ s, thetaCoeff G x k = thetaE G lam c k := fun k hk =>
    hεf' k c (hc.trans_le (Finset.inf'_le _ hk))
  have hL : twMul Fq (thetaCoeff G x) P m = twMul Fq (thetaE G lam c) P m := by
    unfold twMul
    refine finsum_congr fun k => ?_
    by_cases hk : k ∈ s
    · rw [hcs k hk]
    · have : P (m - k) = 0 := twOfAdd_phiAG_eq_zero G lam ha _ (by
        rw [Finset.mem_Icc] at hk; omega)
      rw [this, twistPow_zero_K, mul_zero, mul_zero]
  have hR : twMul Fq P (thetaCoeff G x) m = twMul Fq P (thetaE G lam c) m := by
    unfold twMul
    refine finsum_congr fun k => ?_
    by_cases hk : 0 ≤ k ∧ k ≤ (d : ℤ)
    · rw [hcs (m - k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    · have : P k = 0 := twOfAdd_phiAG_eq_zero G lam ha _ hk
      rw [this, zero_mul, zero_mul]
  rw [hL, hR, twMul_comm_thetaE G hmax c a]

/-- **The substitution `σ : Y ↦ Θ(a)(Y) = ψ_a(Y)`** for `0 ≠ a ∈ A`, on a subring of
`κ((Y^ℚ))` containing the constants and every `Θ(x)(Y)`: a ring homomorphism fixing the constants,
multiplying the degree by `|a|^r = q^{r deg a}`, with `σ(Θ(x)(Y)) = Θ(a x)(Y)`. -/
theorem exists_sigma (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam0 : Fin G.cd.ℓ)
    (κ : Type*) [Field κ] [Algebra Kb κ] {a : Polynomial Fq} (ha : a ≠ 0) :
    ∃ (A : Subring (HahnSeries ℚᵒᵈ κ)) (σ : A →+* HahnSeries ℚᵒᵈ κ),
      (∀ c : κ, ∃ h : HahnSeries.C c ∈ A, σ ⟨_, h⟩ = HahnSeries.C c) ∧
      (∀ S : A, ofDual (σ S).order =
        (Fintype.card Fq : ℚ) ^ (a.natDegree * (G.cd.ψ lam0).r) *
          ofDual (S : HahnSeries ℚᵒᵈ κ).order) ∧
      ∀ x : Einf G lam0, ∃ h : thetaSeries G κ x ∈ A,
        σ ⟨_, h⟩ = thetaSeries G κ (coeE G (polyE' G lam0 a) * x) := by
  classical
  obtain ⟨p, w, hp, hc', hq⟩ := ThetaAlg.exists_char_data (Fq := Fq) (Kb := Kb)
  have := hp; have := hc'
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap Kb κ).injective p
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · have := Fintype.one_lt_card (α := Fq)
      rw [hq, h, pow_zero] at this
      exact absurd this (lt_irrefl _)
    · exact h
  set ψ := G.cd.ψ lam0
  set d : ℕ := a.natDegree * ψ.r
  let D : HahnSubst.Data κ p :=
    { w := w
      hw := hw
      d := d
      b := fun k j => algebraMap Kb κ (twistPow Fq k (phiAG ψ a j))
      hb := by
        intro k j
        rw [← map_pow, ← qFrob_zpow_apply p hq, ← qFrob_zpow_apply p hq, zpow_add_one,
          RingAut.mul_apply]
        congr 1
        rw [← map_pow]
        congr 1
        have := qFrob_pow_apply (Kb := Kb) p w 1 (phiAG ψ a j)
        rw [pow_one, mul_one] at this
        exact this
      hbd := fun k => (map_ne_zero _).mpr (twistPow_ne_zero p hq k
        (WeakZilberPink.Invariant.phiAG_top ψ ha)) }
  have hqq : HahnSubst.qq D = (Fintype.card Fq : ℚ) := by
    change (((p ^ w : ℕ)) : ℚ) = _
    rw [hq]
  refine ⟨HahnSubst.subA D, HahnSubst.sigmaHom D, fun c => ⟨HahnSubst.inA_C D c,
    HahnSubst.sig_C D c⟩, fun S => ?_, fun x => ?_⟩
  · rw [HahnSubst.sigmaHom_apply, HahnSubst.ee_sig D S S.2]
    change HahnSubst.qq D ^ (d : ℤ) * _ = _
    rw [hqq, zpow_natCast]
  · have hsupp : ∀ e ∈ (thetaSeries G κ x).support,
        ∃ k : ℤ, e = toDual (HahnSubst.qq D ^ k) := by
      intro e he
      obtain ⟨k, hk, -⟩ := ThetaFacts.twSeriesHahn_support κ _ e he
      exact ⟨k, by rw [hqq]; exact hk⟩
    refine ⟨HahnSubst.inA_of_qpow D _ hsupp, ?_⟩
    have hbx := ThetaFacts.thetaCoeff_bddAbove G hG hmax (coeE G (polyE' G lam0 a) * x)
    have hθ := ThetaFacts.thetaCoeff_bddAbove G hG hmax x
    have hmul : thetaCoeff G (coeE G (polyE' G lam0 a) * x) =
        twMul Fq (thetaCoeff G x) (twOfAdd (phiAG ψ a)) := by
      rw [ThetaFacts.thetaCoeff_mul_endo G hG hmax _ (polyE'_mem G lam0 a) x, polyE'_coe,
        ThetaAlg.endoOf_polyToK, twMul_comm_thetaCoeff G hG hmax x ha]
    ext g
    rw [HahnSubst.sigmaHom_apply, HahnSubst.coeff_sig_qpow D _ hsupp g]
    by_cases hg : ∃ m : ℤ, g = toDual ((Fintype.card Fq : ℚ) ^ m)
    · obtain ⟨m, rfl⟩ := hg
      rw [ThetaFacts.thetaSeries_coeff_pow G κ _ hbx m, hmul]
      unfold twMul
      rw [map_finsum (algebraMap Kb κ) ?_]
      · refine finsum_congr fun k => ?_
        rw [← hqq, HahnSubst.coeff_Q_eq, hqq, ThetaFacts.thetaSeries_coeff_pow G κ _ hθ k, map_mul]
        congr 1
        change _ = algebraMap Kb κ (twistPow Fq k (twOfAdd (phiAG ψ a) (m - k)))
        by_cases h1 : 0 ≤ m - k ∧ m - k ≤ d
        · rw [if_pos h1]
          simp only [D, twOfAdd, if_pos h1.1]
        · rw [if_neg h1, twOfAdd_phiAG_eq_zero G lam0 ha _ h1, twistPow_zero_K, map_zero]
      · refine (Set.finite_Icc (m - d) m).subset fun k hk => ?_
        rw [Function.mem_support] at hk
        by_contra hc
        apply hk
        rw [twOfAdd_phiAG_eq_zero G lam0 ha _
          (show ¬ (0 ≤ m - k ∧ m - k ≤ (d : ℤ)) by rw [Set.mem_Icc] at hc; omega),
          twistPow_zero_K, mul_zero]
    · push_neg at hg
      rw [show (thetaSeries G κ (coeE G (polyE' G lam0 a) * x)).coeff g = 0 from
        ThetaFacts.twSeriesHahn_coeff_of_not κ _ g hg]
      refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
      rw [HahnSubst.coeff_Q_not D k g (by rw [hqq]; exact hg), mul_zero]

end HahnSigma

end

end ZilberPinkLowDim.Sec5
