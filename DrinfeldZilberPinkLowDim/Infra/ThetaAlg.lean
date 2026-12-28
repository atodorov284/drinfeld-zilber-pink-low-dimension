module

public import DrinfeldZilberPinkLowDim.Infra.ThetaSkew
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Infra.EndoHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `Θ` on `E_λ` inside the division ring `k̄((τ^{-1}))` (task ZL-19, for `Infra/ThetaFacts.lean`)

Manuscript `sec:height`, "Hahn series": `Θ(c) = ψ_a^{-1} ψ_{ac}` for `a ∈ A ∖ 0` with `ac ∈ R_λ`.
We work in `L = SkewLaurent (qFrob p w)`, a division ring (`Infra/SkewDivision.lean`).

* `Ea_mul`, `Ea_sub`: `x ↦ ψ_x` is a ring map `R_λ → L`, hence `ψ_x` and `ψ_y` commute.
* `thetaE_eq`: `Θ(c) = ψ_a^{-1} ψ_{ac}` for every admissible `a` (independence of `a`).
* `Ea_lead_eq`: `deg_τ ψ_x = r log_q |x|` (`≤` is `card_pow_le_absE_pow`; `≥` follows from
  `ψ_y ψ_x = ψ_a` for `y = a x^{-1} ∈ R_λ`).
* `thetaE_sub'`, `thetaE_eq_zero_of_lt'`, `thetaE_lead'`, `thetaE_mul_endo'`: the four
  finite-level facts of `Infra/ThetaFacts.lean`.

No `sorry`.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

namespace ThetaAlg

/-! ### Leading terms in `K((τ^{-1}))_s` -/

section Lead

variable {K : Type*} [Field K] {s : RingAut K}

/-- `f` has leading exponent `N`. -/
def IsLead (f : SkewLaurent s) (N : ℤ) : Prop := f.coeff N ≠ 0 ∧ ∀ k, N < k → f.coeff k = 0

theorem IsLead.mul {f g : SkewLaurent s} {N M : ℤ} (hf : IsLead f N) (hg : IsLead g M) :
    IsLead (f * g) (N + M) :=
  ⟨SkewLaurent.lead_mul_ne hf.2 hg.2 hf.1 hg.1, (SkewLaurent.lead_mul hf.2 hg.2).2⟩

theorem IsLead.unique {f : SkewLaurent s} {N M : ℤ} (hf : IsLead f N) (hg : IsLead f M) : N = M :=
  SkewLaurent.lead_unique hf.2 hf.1 hg.2 hg.1

theorem IsLead.ne_zero {f : SkewLaurent s} {N : ℤ} (hf : IsLead f N) : f ≠ 0 := by
  rintro rfl
  exact hf.1 rfl

theorem isLead_one : IsLead (1 : SkewLaurent s) 0 := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [SkewLaurent.coeff_one]; simp
  · rw [SkewLaurent.coeff_one]; simp [hk.ne']

theorem IsLead.inv {f : SkewLaurent s} {N : ℤ} (hf : IsLead f N) : IsLead f⁻¹ (-N) := by
  have hf0 := hf.ne_zero
  have hi0 : f⁻¹ ≠ 0 := inv_ne_zero hf0
  obtain ⟨M, hM, hM'⟩ := SkewLaurent.exists_lead _ hi0
  have h1 : IsLead (f⁻¹ * f) (M + N) := IsLead.mul ⟨hM, hM'⟩ hf
  rw [inv_mul_cancel₀ hf0] at h1
  have := h1.unique isLead_one
  have hMN : M = -N := by omega
  exact hMN ▸ ⟨hM, hM'⟩

end Lead

variable {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
  [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-! ### Elementary facts on `R_λ` -/

theorem exists_clear (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (c : G.E lam) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ polyToK a * (c : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel _ (G.cd.ψ_s _)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a, ha0, ha⟩ := exists_integral_multiples (Polynomial Fq) (RatFunc Fq) {c}
  have hint := (isIntegral_iff_elem _ (algebraMap (Polynomial Fq) (G.E lam) a * c)).mp (by
    rw [← Algebra.smul_def]; exact ha _ (Finset.mem_singleton_self c))
  exact ⟨a, ha0, hmax lam _ (algebraMap (Polynomial Fq) (G.E lam) a * c).2 hint⟩

theorem polyToK_mem (lam : Fin G.cd.ℓ) (a : Polynomial Fq) :
    polyToK a ∈ endDiffs (G.cd.ψ lam) :=
  ⟨_, WeakZilberPink.SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) (G.cd.ψ_s lam) a,
    WeakZilberPink.Invariant.phiAG_zero (G.cd.ψ lam) a⟩

theorem endoOf_polyToK (lam : Fin G.cd.ℓ) (a : Polynomial Fq) :
    endoOf G lam (polyToK a) = phiAG (G.cd.ψ lam) a :=
  Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam (polyToK_mem G lam a)).1
    (WeakZilberPink.SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) (G.cd.ψ_s lam) a)
    (by rw [(Sec5PolarProof.endoOf_spec G lam (polyToK_mem G lam a)).2]
        exact (WeakZilberPink.Invariant.phiAG_zero (G.cd.ψ lam) a).symm)

theorem sub_mem {lam : Fin G.cd.ℓ} {x y : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hy : y ∈ endDiffs (G.cd.ψ lam)) : x - y ∈ endDiffs (G.cd.ψ lam) :=
  ⟨_, isMorphG_sub (Sec5PolarProof.endoOf_spec G lam hx).1 (Sec5PolarProof.endoOf_spec G lam hy).1,
    by simp [(Sec5PolarProof.endoOf_spec G lam hx).2, (Sec5PolarProof.endoOf_spec G lam hy).2]⟩

theorem endoOf_sub {lam : Fin G.cd.ℓ} {x y : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hy : y ∈ endDiffs (G.cd.ψ lam)) :
    endoOf G lam (x - y) = endoOf G lam x - endoOf G lam y := by
  have hxy := sub_mem G hx hy
  refine Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam hxy).1
    (isMorphG_sub (Sec5PolarProof.endoOf_spec G lam hx).1 (Sec5PolarProof.endoOf_spec G lam hy).1) ?_
  simp [(Sec5PolarProof.endoOf_spec G lam hx).2, (Sec5PolarProof.endoOf_spec G lam hy).2,
    (Sec5PolarProof.endoOf_spec G lam hxy).2]

theorem endo_bdd {lam : Fin G.cd.ℓ} {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    ∃ N, ∀ i, N < i → endoOf G lam x i = 0 :=
  (Sec5PolarProof.endoOf_spec G lam hx).1.2.2.1

theorem polyToK_ne_zero {a : Polynomial Fq} (ha : a ≠ 0) : (polyToK a : Kb) ≠ 0 :=
  WeakZilberPink.Invariant.alpha_ne_zero ha

/-! ### The ring map `x ↦ ψ_x` into `L` -/

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] {w : ℕ}

/-- `ψ_{λ,x}` in `L = k̄((τ^{-1}))`. -/
def Ea (w : ℕ) (lam : Fin G.cd.ℓ) (x : Kb) : SkewLaurent (qFrob (Kb := Kb) p w) :=
  skewOf (twOfAdd (endoOf G lam x))

theorem skewOf_twMul (hq : Fintype.card Fq = p ^ w) {f g : ℤ → Kb}
    (hf : BddAbove (Function.support f)) (hg : BddAbove (Function.support g)) :
    skewOf (s := qFrob p w) (twMul Fq f g) = skewOf f * skewOf g := by
  rw [twMul_eq_coeff_mul p hq hf hg, skewOf_coeff_self]

theorem skewOf_sub' {f g : ℤ → Kb}
    (hf : BddAbove (Function.support f)) (hg : BddAbove (Function.support g)) :
    skewOf (s := qFrob p w) (f - g) = skewOf f - skewOf g := by
  have : f - g = (skewOf (s := qFrob p w) f - skewOf g).coeff := by
    rw [SkewLaurent.coeff_sub, skewOf_coeff p hf, skewOf_coeff p hg]
  rw [this, skewOf_coeff_self]

theorem Ea_coeff {lam : Fin G.cd.ℓ} {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    (Ea G p w lam x).coeff = twOfAdd (endoOf G lam x) :=
  skewOf_coeff p (twOfAdd_bdd (endo_bdd G hx))

theorem Ea_mul (hq : Fintype.card Fq = p ^ w) {lam : Fin G.cd.ℓ} {x y : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) (hy : y ∈ endDiffs (G.cd.ψ lam)) :
    Ea G p w lam (x * y) = Ea G p w lam x * Ea G p w lam y := by
  unfold Ea
  rw [(endoOf_mul G lam hx hy).2, twOfAdd_addCompG p hq,
    skewOf_twMul p hq (twOfAdd_bdd (endo_bdd G hx)) (twOfAdd_bdd (endo_bdd G hy))]

theorem Ea_sub {lam : Fin G.cd.ℓ} {x y : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) (hy : y ∈ endDiffs (G.cd.ψ lam)) :
    Ea G p w lam (x - y) = Ea G p w lam x - Ea G p w lam y := by
  unfold Ea
  rw [endoOf_sub G hx hy, twOfAdd_sub,
    skewOf_sub' p (twOfAdd_bdd (endo_bdd G hx)) (twOfAdd_bdd (endo_bdd G hy))]

theorem Ea_zero (lam : Fin G.cd.ℓ) : Ea G p w lam 0 = 0 := by
  have h0 : (0 : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    simpa using polyToK_mem G lam 0
  have := Ea_sub G p (w := w) h0 h0
  rwa [sub_self, sub_self] at this

theorem Ea_comm (hq : Fintype.card Fq = p ^ w) {lam : Fin G.cd.ℓ} {x y : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) (hy : y ∈ endDiffs (G.cd.ψ lam)) :
    Ea G p w lam x * Ea G p w lam y = Ea G p w lam y * Ea G p w lam x := by
  rw [← Ea_mul G p hq hx hy, ← Ea_mul G p hq hy hx, mul_comm]

theorem Ea_polyToK_lead (lam : Fin G.cd.ℓ) {a : Polynomial Fq} (ha : a ≠ 0) :
    IsLead (Ea G p w lam (polyToK a)) ((a.natDegree * (G.cd.ψ lam).r : ℕ) : ℤ) := by
  rw [IsLead, Ea_coeff G p (polyToK_mem G lam a), endoOf_polyToK]
  refine ⟨?_, fun k hk => ?_⟩
  · simp only [twOfAdd, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    exact WeakZilberPink.Invariant.phiAG_top (G.cd.ψ lam) ha
  · simp only [twOfAdd]
    split_ifs with h
    · exact WeakZilberPink.Invariant.phiAG_eq_zero_of_lt (G.cd.ψ lam) a (by omega)
    · rfl

theorem Ea_polyToK_ne_zero (lam : Fin G.cd.ℓ) {a : Polynomial Fq} (ha : a ≠ 0) :
    Ea G p w lam (polyToK a) ≠ 0 :=
  (Ea_polyToK_lead G p lam ha).ne_zero

/-! ### `Θ(c) = ψ_a^{-1} ψ_{ac}` -/

/-- Independence of `a`. -/
theorem inv_mul_indep (hq : Fintype.card Fq = p ^ w) {lam : Fin G.cd.ℓ} (c : Kb)
    {a a' : Polynomial Fq} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hac : polyToK a * c ∈ endDiffs (G.cd.ψ lam)) (hac' : polyToK a' * c ∈ endDiffs (G.cd.ψ lam)) :
    (Ea G p w lam (polyToK a))⁻¹ * Ea G p w lam (polyToK a * c) =
      (Ea G p w lam (polyToK a'))⁻¹ * Ea G p w lam (polyToK a' * c) := by
  set X := Ea G p w lam (polyToK a)
  set X' := Ea G p w lam (polyToK a')
  have hX : X ≠ 0 := Ea_polyToK_ne_zero G p lam ha
  have hX' : X' ≠ 0 := Ea_polyToK_ne_zero G p lam ha'
  have hXY : X' * Ea G p w lam (polyToK a * c) = X * Ea G p w lam (polyToK a' * c) := by
    rw [← Ea_mul G p hq (polyToK_mem G lam a') hac, ← Ea_mul G p hq (polyToK_mem G lam a) hac']
    congr 1; ring
  have hXX : X * X' = X' * X := Ea_comm G p hq (polyToK_mem G lam a) (polyToK_mem G lam a')
  calc X⁻¹ * Ea G p w lam (polyToK a * c)
      = X⁻¹ * (X'⁻¹ * (X' * Ea G p w lam (polyToK a * c))) := by
        rw [← mul_assoc X'⁻¹, inv_mul_cancel₀ hX', one_mul]
    _ = (X' * X)⁻¹ * X * Ea G p w lam (polyToK a' * c) := by
        rw [hXY, mul_inv_rev]; noncomm_ring
    _ = X'⁻¹ * (X⁻¹ * X) * Ea G p w lam (polyToK a' * c) := by
        rw [← hXX, mul_inv_rev]; noncomm_ring
    _ = _ := by rw [inv_mul_cancel₀ hX, mul_one]

theorem thetaE_eq_of_chosen (hq : Fintype.card Fq = p ^ w) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (c : G.E lam) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ polyToK a * (c : Kb) ∈ endDiffs (G.cd.ψ lam) ∧
      thetaE G lam c =
        ((Ea G p w lam (polyToK a))⁻¹ * Ea G p w lam (polyToK a * (c : Kb))).coeff := by
  set a := Classical.epsilon fun a : Polynomial Fq =>
    a ≠ 0 ∧ polyToK a * (c : Kb) ∈ endDiffs (G.cd.ψ lam) with hadef
  have hspec : a ≠ 0 ∧ polyToK a * (c : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    Classical.epsilon_spec (exists_clear G hmax c)
  refine ⟨a, hspec.1, hspec.2, ?_⟩
  have hth : thetaE G lam c = twMul Fq (twInv Fq (twOfAdd (phiAG (G.cd.ψ lam) a)))
      (twOfAdd (endoOf G lam (polyToK a * (c : Kb)))) := rfl
  set P := twOfAdd (phiAG (G.cd.ψ lam) a) with hPdef
  have hPeq : P = twOfAdd (endoOf G lam (polyToK a)) := by rw [endoOf_polyToK]
  have hP : BddAbove (Function.support P) := by
    rw [hPeq]; exact twOfAdd_bdd (endo_bdd G (polyToK_mem G lam a))
  have hP0 : (Function.support P).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Function.mem_support]
    simp only [hPdef, twOfAdd, le_refl, if_true, Int.toNat_zero]
    rw [show phiAG (G.cd.ψ lam) a 0 = polyToK a from
      WeakZilberPink.Invariant.phiAG_zero (G.cd.ψ lam) a]
    exact polyToK_ne_zero hspec.1
  rw [hth, twMul_eq_coeff_mul p hq (twInv_bdd P hP hP0)
    (twOfAdd_bdd (endo_bdd G hspec.2)), skewOf_twInv p P hP hP0 hq, hPeq]
  rfl

theorem thetaE_eq (hq : Fintype.card Fq = p ^ w) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (c : G.E lam) {a : Polynomial Fq} (ha : a ≠ 0)
    (hac : polyToK a * (c : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    thetaE G lam c =
      ((Ea G p w lam (polyToK a))⁻¹ * Ea G p w lam (polyToK a * (c : Kb))).coeff := by
  obtain ⟨a0, ha0, hac0, h⟩ := thetaE_eq_of_chosen G p hq hmax c
  rw [h, inv_mul_indep G p hq (c : Kb) ha0 ha hac0 hac]

/-! ### `deg_τ ψ_x = r log_q |x|` -/

theorem Ea_lead_le {lam : Fin G.cd.ℓ} {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) (hx0 : x ≠ 0) :
    ∃ e : ℕ, IsLead (Ea G p w lam x) e ∧
      (Fintype.card Fq : ℝ) ^ e ≤ absE (G.E lam) x ^ (G.cd.ψ lam).r := by
  classical
  set b := endoOf G lam x
  have hb := (Sec5PolarProof.endoOf_spec G lam hx)
  obtain ⟨N, hN⟩ := endo_bdd G hx
  have h0 : b 0 ≠ 0 := by intro h; apply hx0; rw [← hb.2]; exact h
  set e := Nat.findGreatest (fun i => b i ≠ 0) N with he_def
  have he : b e ≠ 0 := Nat.findGreatest_spec (P := fun i => b i ≠ 0) (Nat.zero_le N) h0
  have htop : ∀ i, e < i → b i = 0 := by
    intro i hi
    by_cases hiN : i ≤ N
    · by_contra hne
      exact Nat.findGreatest_is_greatest (P := fun i => b i ≠ 0) hi hiN hne
    · exact hN i (by omega)
  refine ⟨e, ⟨?_, fun k hk => ?_⟩, ?_⟩
  · rw [Ea_coeff G p hx]
    simpa [twOfAdd] using he
  · rw [Ea_coeff G p hx]
    simp only [twOfAdd]
    split_ifs with h
    · exact htop _ (by omega)
    · rfl
  · have := Infra.EndoHeight.card_pow_le_absE_pow (G.cd.ψ lam) hb.1 htop he
    rwa [hb.2] at this

theorem Ea_lead_eq (hq : Fintype.card Fq = p ^ w) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) (hx0 : x ≠ 0) :
    ∃ N : ℤ, IsLead (Ea G p w lam x) N ∧
      (Fintype.card Fq : ℝ) ^ N = absE (G.E lam) x ^ (G.cd.ψ lam).r := by
  obtain ⟨e, he, hle⟩ := Ea_lead_le G p (w := w) hx hx0
  refine ⟨e, he, ?_⟩
  rw [zpow_natCast]
  refine le_antisymm hle ?_
  have hxE : x ∈ G.E lam := IntermediateField.subset_adjoin _ _ hx
  set xe : G.E lam := ⟨x, hxE⟩
  have hxe0 : xe ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨a, ha, hay⟩ := exists_clear G hmax (xe⁻¹)
  set y : Kb := polyToK a * ((xe⁻¹ : G.E lam) : Kb)
  have hyx : y * x = polyToK a := by
    have : ((xe⁻¹ : G.E lam) : Kb) * x = 1 := by
      have h := congrArg Subtype.val (inv_mul_cancel₀ hxe0)
      simpa using h
    simp only [y]; rw [mul_assoc, this, mul_one]
  have hy0 : y ≠ 0 := by
    intro h; rw [h, zero_mul] at hyx; exact polyToK_ne_zero ha hyx.symm
  obtain ⟨e', he', hle'⟩ := Ea_lead_le G p (w := w) hay hy0
  have hprod := he'.mul he
  rw [← Ea_mul G p hq hay hx, hyx] at hprod
  have hdeg := hprod.unique (Ea_polyToK_lead G p lam ha)
  -- absolute values
  have habs : absE (G.E lam) y * absE (G.E lam) x = (Fintype.card Fq : ℝ) ^ a.natDegree := by
    have h1 := absE_polyToK_mul G lam ha (xe⁻¹)
    have h2 : absEAbv G lam (xe⁻¹) * absEAbv G lam xe = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hxe0, map_one]
    change absE (G.E lam) y = _ at h1
    rw [h1, mul_assoc]
    change _ * (absEAbv G lam (xe⁻¹) * absEAbv G lam xe) = _
    rw [h2, mul_one]
  set r := (G.cd.ψ lam).r
  have hq0 : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hqe : (Fintype.card Fq : ℝ) ^ e' * (Fintype.card Fq : ℝ) ^ e =
      absE (G.E lam) y ^ r * absE (G.E lam) x ^ r := by
    rw [← mul_pow, habs, ← pow_add, ← pow_mul]
    congr 1
    omega
  by_contra hlt
  push_neg at hlt
  have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ e' := pow_pos hq0 _
  have := mul_lt_mul' hle' hlt (pow_nonneg hq0.le _)
    (hpos.trans_le hle')
  linarith

/-- **The leading exponent of `Θ(c)`.** -/
theorem thetaE_isLead (hq : Fintype.card Fq = p ^ w) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (hc : c ≠ 0) :
    ∃ N : ℤ, (Fintype.card Fq : ℝ) ^ N = absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r ∧
      thetaE G lam c N ≠ 0 ∧ ∀ k, N < k → thetaE G lam c k = 0 := by
  obtain ⟨a, ha, hac⟩ := exists_clear G hmax c
  have hc0 : (c : Kb) ≠ 0 := fun h => hc (Subtype.ext h)
  have hac0 : polyToK a * (c : Kb) ≠ 0 := mul_ne_zero (polyToK_ne_zero ha) hc0
  obtain ⟨M, hM, hMeq⟩ := Ea_lead_eq G p hq hmax hac hac0
  have hl := (Ea_polyToK_lead G p (w := w) lam ha).inv.mul hM
  have hth := thetaE_eq G p hq hmax c ha hac
  refine ⟨_, ?_, by rw [hth]; exact hl.1, by rw [hth]; exact hl.2⟩
  have hq0 : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  rw [zpow_add₀ hq0.ne', hMeq, absE_polyToK_mul G lam ha c, zpow_neg, mul_pow, ← pow_mul,
    zpow_natCast, mul_comm a.natDegree, ← mul_assoc, inv_mul_cancel₀ (pow_pos hq0 _).ne', one_mul]
  rfl

/-! ### The four finite-level facts -/

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem exists_char_data : ∃ p w : ℕ, Fact p.Prime ∧ CharP Kb p ∧ Fintype.card Fq = p ^ w := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  let φ : Fq →+* Kb := (algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))
  exact ⟨ringChar Fq, n, ⟨hp⟩, charP_of_injective_ringHom φ.injective _, hcard⟩

theorem thetaE_sub' (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c c' : G.E lam) : thetaE G lam (c - c') = thetaE G lam c - thetaE G lam c' := by
  obtain ⟨p, w, hp, hc, hq⟩ := exists_char_data (Fq := Fq) (Kb := Kb)
  haveI := hp; haveI := hc
  obtain ⟨a1, ha1, h1⟩ := exists_clear G hmax c
  obtain ⟨a2, ha2, h2⟩ := exists_clear G hmax c'
  have ha : a2 * a1 ≠ 0 := mul_ne_zero ha2 ha1
  have hac : polyToK (a2 * a1) * (c : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    have := (endoOf_polySmul G lam a2 h1).1
    rwa [map_mul, mul_assoc]
  have hac' : polyToK (a2 * a1) * (c' : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    have := (endoOf_polySmul G lam a1 h2).1
    rwa [map_mul, mul_comm (polyToK a2), mul_assoc]
  have hsub : polyToK (a2 * a1) * ((c - c' : G.E lam) : Kb) =
      polyToK (a2 * a1) * (c : Kb) - polyToK (a2 * a1) * (c' : Kb) := by
    push_cast; ring
  have hm : polyToK (a2 * a1) * ((c - c' : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [hsub]; exact sub_mem G hac hac'
  rw [thetaE_eq G p hq hmax c ha hac, thetaE_eq G p hq hmax c' ha hac',
    thetaE_eq G p hq hmax (c - c') ha hm, hsub, Ea_sub G p hac hac', mul_sub,
    SkewLaurent.coeff_sub]

theorem thetaE_eq_zero_of_lt' (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (k : ℤ)
    (hk : absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r < (Fintype.card Fq : ℝ) ^ k) :
    thetaE G lam c k = 0 := by
  obtain ⟨p, w, hp, hc, hq⟩ := exists_char_data (Fq := Fq) (Kb := Kb)
  haveI := hp; haveI := hc
  by_cases hc0 : c = 0
  · subst hc0
    have hm : polyToK (1 : Polynomial Fq) * ((0 : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
      simpa using polyToK_mem G lam 0
    rw [thetaE_eq G p hq hmax 0 one_ne_zero hm, ZeroMemClass.coe_zero, mul_zero,
      Ea_zero, mul_zero, SkewLaurent.coeff_zero, Pi.zero_apply]
  · obtain ⟨N, hN, -, htop⟩ := thetaE_isLead G p hq hmax c hc0
    apply htop
    rw [← hN] at hk
    have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    exact (zpow_lt_zpow_iff_right₀ hq1).mp hk

theorem thetaE_lead' (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (hc : c ≠ 0) :
    ∃ k : ℤ, (Fintype.card Fq : ℝ) ^ k = absE (G.E lam) (c : Kb) ^ (G.cd.ψ lam).r ∧
      thetaE G lam c k ≠ 0 := by
  obtain ⟨p, w, hp, hc', hq⟩ := exists_char_data (Fq := Fq) (Kb := Kb)
  haveI := hp; haveI := hc'
  obtain ⟨N, hN, h0, -⟩ := thetaE_isLead G p hq hmax c hc
  exact ⟨N, hN, h0⟩

theorem thetaE_mul_endo' (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (b c : G.E lam) (hb : (b : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    thetaE G lam (b * c) = twMul Fq (twOfAdd (endoOf G lam (b : Kb))) (thetaE G lam c) := by
  obtain ⟨p, w, hp, hc', hq⟩ := exists_char_data (Fq := Fq) (Kb := Kb)
  haveI := hp; haveI := hc'
  obtain ⟨a, ha, hac⟩ := exists_clear G hmax c
  have hbc : polyToK a * ((b * c : G.E lam) : Kb) = (b : Kb) * (polyToK a * (c : Kb)) := by
    push_cast; ring
  have hm : polyToK a * ((b * c : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [hbc]; exact (endoOf_mul G lam hb hac).1
  rw [thetaE_eq G p hq hmax (b * c) ha hm, thetaE_eq G p hq hmax c ha hac, hbc,
    Ea_mul G p hq hb hac]
  set X := Ea G p w lam (polyToK a)
  set Y := Ea G p w lam (polyToK a * (c : Kb))
  rw [twMul_eq_coeff_mul p hq (twOfAdd_bdd (endo_bdd G hb)) (X⁻¹ * Y).bddAbove_support,
    skewOf_coeff_self]
  have hcomm : Commute X (Ea G p w lam (b : Kb)) := Ea_comm G p hq (polyToK_mem G lam a) hb
  change (X⁻¹ * (Ea G p w lam (b : Kb) * Y)).coeff = (Ea G p w lam (b : Kb) * (X⁻¹ * Y)).coeff
  rw [← mul_assoc, hcomm.inv_left₀.eq, mul_assoc]

end ThetaAlg

end

end ZilberPinkLowDim.Sec5
