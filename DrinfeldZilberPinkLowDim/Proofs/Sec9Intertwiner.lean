module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Infra.SkewInverse
public import DrinfeldZilberPinkLowDim.Proofs.Sec9FrobNorm
public import DrinfeldZilberPinkLowDim.Infra.SkewMap
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Infra.SkewPU
public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.Infra.EndFieldDvd
public import DrinfeldZilberPinkLowDim.Infra.FrobCharPoly
public import DrinfeldZilberPinkLowDim.Infra.DivisorUnit
public import DrinfeldZilberPinkLowDim.Infra.PlaceDivisor
public import DrinfeldZilberPinkLowDim.Infra.FrobValuation
public import DrinfeldZilberPinkLowDim.Infra.ReducedChi
public import DrinfeldZilberPinkLowDim.Infra.EndDiffAlg
public import DrinfeldZilberPinkLowDim.Infra.FrobCharPolyCore

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:intertwiner` (Section 9)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1,
`lem:intertwiner`. Frozen target: `ZilberPinkLowDim.Sec9Draft.intertwiner`
(`StatementSec9Draft.lean`), discharged by `intertwiner_proof`.

Split along the manuscript proof:

* `lf_inv` (proved, `skew_inv`): `F((τ_0^{-1}))` is a division ring, so `R ≠ 0` has a two-sided
  inverse `R'` and `c(y) = R y R'` is a ring automorphism.
* Section 2 (proved): `embedL` is the injective ring hom `embRing` (`Infra/SkewMap.lean`:
  coefficient maps and `expand`), composition of additive polynomials is the product
  (`addSkew_addCompG`), endomorphisms commute with `Φ`, `ρ(σ) ∈ 𝔇` for `σ ∈ W''`
  (`rho_mem_frakD`, Zywina Lemma 2.2(v) in degree `0`).
* `conj_frakD` (proved): `c` maps `𝔇_μ` into `𝔇_λ`. `H_ZywinaOpen` in `k̄((τ^{-1}))`
  (`zywina_open_Lk`) gives `b = P(ρ_j(σ_b) - 1)` for integral `b ∈ 𝔇_μ`, with `P^{-1} = ρ_j(σ_1) - 1`;
  every `y ∈ 𝔇_μ` is `Φ^B (Φ^{-B} y)` with `Φ^{-1}` and `Φ^{-B} y` integral; the set of `y` with
  `c(y) ∈ 𝔇_λ` is closed under products, differences and inverses and contains `ρ_j(W'')`.
* `conj_phi` (assembled, three sorried leaves): centres correspond (`conj_central`, proved),
  `[𝔇_λ : Z] = [𝔇_μ : Z]` (`finrank_conj`, proved), norms are transported (`norm_conj`,
  proved via `Algebra.norm_eq_of_equiv_equiv`), `simultaneous_divisor` (data `SimDivisor`;
  assembled by `opus-zpl-f9a` in section `SimDivisor`: `norm_rel_of_frob` (proved: Weil pairs
  `weilSub`, `ρ` as a monoid hom `rhoHom`, `H_ZywinaNorm` at each Frobenius, units of `B` are
  roots of unity `unit_root_of_unity`), from three sorried leaves with exact statements:
  `frob_exists` (decomposition group onto residue automorphisms), `frob_charpoly` (characteristic
  polynomial of the reduced Frobenius, Drinfeld/Gekeler) and `divisor_core` (places above the
  primes of `A` dividing `A d`, product formula, `lem:frobnorm`); proved: the choice of `n, d`
  (`choose_nd`) and the bad primes (`bad_primes`, via `endo_mem_of_good`: endomorphisms of a
  module with good reduction are integral)),
  `comparison` (proved by `opus-zpl-s9q` via `Infra/SkewPU.lean`: roots of unity, principal
  units, `p`-parts, giving `c(Φ_μ^{p^{b_μ}}) = Φ_λ^{p^{b_λ}}`), and `no_twist` (no central `p`-th
  root of `Φ`; proved by `opus-zpl-s9p` from the centre clause of `H_ZywinaNorm`, Zywina Lemma
  2.2(ii), and the separability of `E/k`, via `no_twist_core`); then Frobenius injectivity on
  commuting pairs gives
  `c(Φ_μ) = Φ_λ`, and comparing `τ_0`-degrees in `R Φ_μ = Φ_λ R` gives `r_λ = r_μ` (proved).

Author: `opus-zpl-s9f` (2026-12-26); `conj_frakD`, the `conj_phi` split and its assembly:
`opus-zpl-s9k` (2026-12-26); `comparison`, `rho_mul`: `opus-zpl-s9q` (2026-12-26).
-/

universe u v w

namespace ZilberPinkLowDim.Sec9Intertwiner

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim.Sec9Draft
  SkewLaurent

noncomputable section

/-! ## 1. `F((τ_0^{-1}))` is a division ring -/

section Inv

variable {F : Type*} [Field F] {s : RingAut F}

theorem exists_top {f : SkewLaurent s} (hf : f ≠ 0) :
    ∃ a : ℤ, f.coeff a ≠ 0 ∧ ∀ k, a < k → f.coeff k = 0 := by
  obtain ⟨B, hB⟩ := f.bdd
  have hinh : ∃ z : ℤ, f.coeff z ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf (SkewLaurent.ext (funext hc))
  obtain ⟨a, ha, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => f.coeff z ≠ 0)
    ⟨B, fun z hz => by by_contra hlt; exact hz (hB z (by omega))⟩ hinh
  exact ⟨a, ha, fun k hk => by by_contra hne; exact absurd (hmax k hne) (by omega)⟩

/-- Every nonzero skew Laurent series over a field is a two-sided unit. -/
theorem skew_inv {f : SkewLaurent s} (hf : f ≠ 0) : ∃ g : SkewLaurent s, f * g = 1 ∧ g * f = 1 := by
  obtain ⟨a, ha, hta⟩ := exists_top hf
  set f' := single (-a) 1 * f with hf'
  have hord : OrdGe 0 f' := by
    intro k hk
    rw [hf', coeff_single_mul, hta _ (by omega), map_zero, mul_zero]
  have hc0 : f'.coeff 0 ≠ 0 := by
    rw [hf', coeff_single_mul, one_mul, sub_neg_eq_add, zero_add]
    exact fun h => ha ((s ^ (-a)).injective (by rw [h, map_zero]))
  obtain ⟨-, h1, h2⟩ := inv_of_ordGe_zero hord (c := (f'.coeff 0)⁻¹) (inv_mul_cancel₀ hc0)
  set g' := geom (oneSubC (f'.coeff 0)⁻¹ f') (ordGe_oneSubC hord (inv_mul_cancel₀ hc0)) *
    C s (f'.coeff 0)⁻¹
  have hss : single (s := s) a 1 * single (-a) 1 = 1 := by
    rw [single_mul_single, map_one, mul_one, add_neg_cancel]; rfl
  have hss' : single (s := s) (-a) 1 * single a 1 = 1 := by
    rw [single_mul_single, map_one, mul_one, neg_add_cancel]; rfl
  have hff : f = single a 1 * f' := by rw [hf', ← mul_assoc, hss, one_mul]
  refine ⟨g' * single (-a) 1, ?_, ?_⟩
  · calc f * (g' * single (-a) 1) = single a 1 * (f' * g') * single (-a) 1 := by
          rw [hff]; simp only [mul_assoc]
      _ = 1 := by rw [h1, mul_one, hss]
  · calc g' * single (-a) 1 * f = g' * f' := by rw [hf', mul_assoc]
      _ = 1 := h2

end Inv

/-! ## 2. Algebra in `k̄((τ^{-1}))` and `F((τ_0^{-1}))` -/

section LkAlg

open SkewLaurent

variable {Fq' : Type*} [Field Fq'] [Fintype Fq']
variable {Kb' : Type*} [Field Kb'] [Algebra (RatFunc Fq') Kb']
variable (p : ℕ) [Fact p.Prime] [CharP Kb' p] [PerfectRing Kb' p] (w : ℕ)

theorem skewOf_coeff' {K : Type*} [CommRing K] {s : RingAut K} (f : ℤ → K)
    (hf : BddAbove (Function.support f)) : (skewOf (s := s) f).coeff = f := by
  unfold skewOf; rw [dif_pos hf]; rfl

theorem bddAbove_of_le' {K : Type*} [Zero K] (f : ℤ → K) (B : ℤ) (hf : ∀ k, B < k → f k = 0) :
    BddAbove (Function.support f) :=
  ⟨B, fun k hk => by by_contra h; exact hk (hf k (lt_of_not_ge h))⟩

theorem qFrob_apply' (x : Kb') : qFrob p w x = x ^ (p ^ w) := by
  have := qFrob_pow_apply (Kb := Kb') p w 1 x
  rwa [pow_one, mul_one] at this

theorem w_pos_of_card (hq : Fintype.card Fq' = p ^ w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; have := Fintype.one_lt_card (α := Fq'); rw [hq, pow_zero] at this; omega
  · exact h

/-- The coefficients of `addSkew e` for finitely supported `e`. -/
theorem addSkew_coeff {e : ℕ → Kb'} (he : ∃ N, ∀ i, N < i → e i = 0) :
    (addSkew (Kb := Kb') p w e).coeff = twOfAdd e := by
  obtain ⟨N, hN⟩ := he
  apply skewOf_coeff'
  refine bddAbove_of_le' _ N fun k hk => ?_
  simp only [twOfAdd, show (0 : ℤ) ≤ k by omega, if_true]
  exact hN _ (by omega)

theorem addCompG_fin {Q : ℕ} (hQ : 0 < Q) {a b : ℕ → Kb'} {Na Nb : ℕ} (ha : ∀ i, Na < i → a i = 0)
    (hb : ∀ i, Nb < i → b i = 0) : ∀ n, Na + Nb < n → addCompG Q a b n = 0 := by
  intro n hn
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hi' : Na < i
  · rw [ha i hi', zero_mul]
  · rw [hb (n - i) (by omega), zero_pow (pow_pos hQ _).ne', mul_zero]

/-- Composition of finitely supported additive polynomials is the product in `k̄((τ^{-1}))`. -/
theorem addSkew_addCompG (hq : Fintype.card Fq' = p ^ w) {a b : ℕ → Kb'} {Na Nb : ℕ}
    (ha : ∀ i, Na < i → a i = 0) (hb : ∀ i, Nb < i → b i = 0) :
    addSkew (Kb := Kb') p w (addCompG (Fintype.card Fq') a b) = addSkew p w a * addSkew p w b := by
  have hQ : 0 < Fintype.card Fq' := Fintype.card_pos
  ext m
  rw [addSkew_coeff p w ⟨_, addCompG_fin hQ ha hb⟩, coeff_mul, addSkew_coeff p w ⟨_, ha⟩,
    addSkew_coeff p w ⟨_, hb⟩, mulCoeff]
  rcases lt_or_ge m 0 with hm | hm
  · rw [twOfAdd, if_neg (by omega)]
    symm; apply finsum_eq_zero_of_forall_eq_zero; intro k
    simp only [twOfAdd]
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [twOfAdd, if_pos hm, Int.toNat_natCast, addCompG]
    rw [finsum_eq_sum_of_support_subset (s := (Finset.range (n + 1)).map Nat.castEmbedding)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      simp only [Nat.castEmbedding_apply, twOfAdd, Nat.cast_nonneg, if_true, Int.toNat_natCast,
        show (0 : ℤ) ≤ (n : ℤ) - i by omega]
      rw [show ((n : ℤ) - i).toNat = n - i by omega, zpow_natCast, qFrob_pow_apply, hq, ← pow_mul]
    · intro k hk
      rw [Function.mem_support] at hk
      simp only [twOfAdd] at hk
      split_ifs at hk with h1 h2
      · simp only [Finset.coe_map, Nat.castEmbedding_apply, Finset.coe_range, Set.mem_image,
          Set.mem_Iio]
        exact ⟨k.toNat, by omega, by omega⟩
      · simp at hk
      · simp at hk
      · simp at hk

theorem skew_one_ne_zero {K : Type*} [Field K] {s : RingAut K} : (1 : SkewLaurent s) ≠ 0 := by
  intro h
  have := congrArg (fun f : SkewLaurent s => f.coeff 0) h
  simp [coeff_one] at this

theorem skewOf_coeff_self {K : Type*} [CommRing K] {s : RingAut K} (g : SkewLaurent s) :
    skewOf (s := s) g.coeff = g := by
  ext k; rw [skewOf_coeff' _ g.bddAbove_support]

section Embed

variable (F : Type*) [Field F] [Algebra Kb' F] [CharP F p] [PerfectRing F p]

theorem algebraMap_qFrob (x : Kb') :
    algebraMap Kb' F (qFrob p w x) = ((frobeniusEquiv F p : RingAut F) ^ w) (algebraMap Kb' F x) := by
  rw [qFrob_apply', frob_pow_apply, map_pow]

/-- `a τ^m ↦ a τ_0^{wm}` as a ring hom. -/
def embRing (hw : 0 < w) : Lk (Kb := Kb') p w →+* SkewLaurent (frobeniusEquiv F p : RingAut F) :=
  (expand (frobeniusEquiv F p : RingAut F) w hw).comp
    (mapC (qFrob p w) ((frobeniusEquiv F p : RingAut F) ^ w) (algebraMap Kb' F)
      (algebraMap_qFrob p w F))

theorem embRing_coeff (hw : 0 < w) (f : Lk (Kb := Kb') p w) (n : ℤ) :
    (embRing p w F hw f).coeff n = if (w : ℤ) ∣ n then algebraMap Kb' F (f.coeff (n / w)) else 0 :=
  rfl

theorem embRing_injective (hw : 0 < w) : Function.Injective (embRing (Kb' := Kb') p w F hw) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  have h := congrArg (fun g : SkewLaurent (frobeniusEquiv F p : RingAut F) => g.coeff (w * n)) hf
  simp only [embRing_coeff, dvd_mul_right, if_true,
    Int.mul_ediv_cancel_left _ (show (w : ℤ) ≠ 0 by exact_mod_cast hw.ne'), coeff_zero,
    Pi.zero_apply] at h
  rw [coeff_zero, Pi.zero_apply]
  exact (algebraMap Kb' F).injective (by rw [h, map_zero])

end Embed

section Endo

variable {Fq'' : Type*} [Field Fq''] [Fintype Fq''] {Kb'' : Type*} [Field Kb'']
  [Algebra (RatFunc Fq'') Kb''] [CharP Kb'' p] [PerfectRing Kb'' p]

theorem phiCoeffsG_fin (ψ : DrinfeldData Fq'' Kb'') : ∀ i, ψ.r < i → ψ.phiCoeffsG i = 0 :=
  fun _ hi => WeakZilberPink.Invariant.phiCoeffsG_eq_zero_of_lt ψ hi

/-- An endomorphism commutes with `Φ = ψ_T` in `k̄((τ^{-1}))`. -/
theorem endo_comm (hq : Fintype.card Fq'' = p ^ w) {ψ : DrinfeldData Fq'' Kb''} {e : ℕ → Kb''}
    (he : IsMorphG ψ ψ e) :
    addSkew p w e * addSkew p w ψ.phiCoeffsG = addSkew p w ψ.phiCoeffsG * addSkew p w e := by
  obtain ⟨-, -, ⟨N, hN⟩, hc⟩ := he
  rw [← addSkew_addCompG p w hq hN (phiCoeffsG_fin ψ), ← addSkew_addCompG p w hq (phiCoeffsG_fin ψ) hN, hc]

theorem endo_fin {ψ : DrinfeldData Fq'' Kb''} {e : ℕ → Kb''} (he : IsMorphG ψ ψ e) :
    ∃ N, ∀ i, N < i → e i = 0 := he.2.2.1

theorem phi_mem_frakD (hq : Fintype.card Fq'' = p ^ w) (ψ : DrinfeldData Fq'' Kb'') :
    addSkew p w ψ.phiCoeffsG ∈ frakD p w ψ := by
  rw [frakD, Subring.mem_centralizer_iff]
  rintro g ⟨e, he, rfl⟩
  exact endo_comm p w hq he

/-- `Φ = ψ_T` has degree exactly `r` with leading coefficient `κ_r`. -/
theorem phi_coeff_r (ψ : DrinfeldData Fq'' Kb'') :
    (addSkew p w ψ.phiCoeffsG).coeff ψ.r = ψ.κ ψ.r := by
  rw [addSkew_coeff p w ⟨_, phiCoeffsG_fin ψ⟩, twOfAdd, if_pos (by positivity), Int.toNat_natCast,
    DrinfeldData.phiCoeffsG, if_neg ψ.r_pos.ne']

theorem phi_coeff_gt (ψ : DrinfeldData Fq'' Kb'') :
    ∀ k : ℤ, (ψ.r : ℤ) < k → (addSkew p w ψ.phiCoeffsG).coeff k = 0 := by
  intro k hk
  rw [addSkew_coeff p w ⟨_, phiCoeffsG_fin ψ⟩, twOfAdd, if_pos (by omega)]
  exact phiCoeffsG_fin ψ _ (by omega)

end Endo

section Rho

variable {Fq'' : Type*} [Field Fq''] [Fintype Fq''] {Kb'' : Type*} [Field Kb'']
  [Algebra (RatFunc Fq'') Kb''] [CharP Kb'' p] [PerfectRing Kb'' p]

/-- A field automorphism acting on coefficients of `k̄((τ^{-1}))`. -/
def sigmaL {K'' : IntermediateField (RatFunc Fq'') Kb''} (σ : Kb'' ≃ₐ[K''] Kb'') :
    Lk (Kb := Kb'') p w →+* Lk (Kb := Kb'') p w :=
  mapC (qFrob p w) (qFrob p w) (σ : Kb'' →+* Kb'') (fun x => by
    rw [qFrob_apply', qFrob_apply', map_pow])

theorem single_zero_one' {K : Type*} [CommRing K] {s : RingAut K} :
    (single (s := s) 0 (1 : K)) = 1 := by
  ext k; simp [coeff_single, coeff_one]

theorem ring_inverse_eq {R : Type*} [Ring R] {x y : R} (h1 : x * y = 1) (h2 : y * x = 1) :
    Ring.inverse x = y := by
  have hu : IsUnit x := ⟨⟨x, y, h1, h2⟩, rfl⟩
  calc Ring.inverse x = Ring.inverse x * (x * y) := by rw [h1, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel x hu, one_mul]

/-- Admissibility `ψ_T Z = Z τ^r` in `k̄((τ^{-1}))`. -/
theorem admissible_eq (hq : Fintype.card Fq'' = p ^ w) {ψ : DrinfeldData Fq'' Kb''}
    {K : IntermediateField (RatFunc Fq'') Kb''} {Z : ℤ → Kb''} (hZ : IsAdmissibleSeries ψ K Z) :
    addSkew p w ψ.phiCoeffsG * skewOf Z = skewOf Z * single (ψ.r : ℤ) 1 := by
  have hZb : BddAbove (Function.support Z) := bddAbove_of_le' Z 0 hZ.1
  have h := hZ.2.2.2
  rw [twMul_eq_mulCoeff p hq, twMul_eq_mulCoeff p hq] at h
  ext m
  rw [coeff_mul, coeff_mul, addSkew_coeff p w ⟨_, phiCoeffsG_fin ψ⟩, skewOf_coeff' Z hZb]
  have ht : (single (s := qFrob (Kb := Kb'') p w) (ψ.r : ℤ) 1).coeff = twTauPow ψ.r := by
    funext k; rfl
  rw [ht]
  exact congrFun h m

/-- **`ρ(σ) ∈ 𝔇`** (Zywina Lemma 2.2(v) for Weil degree `0`): `σ(Z) Z^{-1}` commutes with every
endomorphism defined over `K''`. -/
theorem rho_mem_frakD (hq : Fintype.card Fq'' = p ^ w) (ψ : DrinfeldData Fq'' Kb'')
    (K K'' : IntermediateField (RatFunc Fq'') Kb'') (hKK : K ≤ K'')
    (hend : ∀ e : ℕ → Kb'', IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (Z : ℤ → Kb'') (hZ : IsAdmissibleSeries ψ K Z) (σ : Kb'' ≃ₐ[K''] Kb'')
    (hσ : ∀ x : Kb'', (∃ j : ℕ, 0 < j ∧ x ^ (Fintype.card Fq'' ^ j) = x) → σ x = x) :
    rho p w Z σ 0 ∈ frakD p w ψ := by
  have hZb : BddAbove (Function.support Z) := bddAbove_of_le' Z 0 hZ.1
  set zS : Lk (Kb := Kb'') p w := skewOf Z with hzS
  have hzS0 : zS ≠ 0 := by
    intro h0
    have := congrArg (fun f : Lk (Kb := Kb'') p w => f.coeff 0) h0
    simp only [hzS, skewOf_coeff' Z hZb, coeff_zero, Pi.zero_apply] at this
    exact hZ.2.1 this
  obtain ⟨zI, h1, h2⟩ := skew_inv hzS0
  have hinv : Ring.inverse zS = zI := ring_inverse_eq h1 h2
  set σZ : Lk (Kb := Kb'') p w := skewOf (fun m => σ (Z m)) with hσZ
  have hσZ' : sigmaL p w σ zS = σZ := by
    have hb : BddAbove (Function.support fun m => σ (Z m)) :=
      bddAbove_of_le' _ 0 fun k hk => by rw [hZ.1 k hk, map_zero]
    ext k
    rw [hσZ, skewOf_coeff' _ hb, sigmaL, mapC_coeff, hzS, skewOf_coeff' Z hZb]
    rfl
  have hrho : rho p w Z σ 0 = σZ * zI := by
    rw [rho, single_zero_one', mul_one, hinv]
  set Φ' := addSkew (Kb := Kb'') p w ψ.phiCoeffsG with hΦ'
  set T : Lk (Kb := Kb'') p w := single (ψ.r : ℤ) 1 with hT
  have hadm : Φ' * zS = zS * T := admissible_eq p w hq hZ
  have hIΦ : zI * Φ' = T * zI := by
    calc zI * Φ' = zI * Φ' * (zS * zI) := by rw [h1, mul_one]
      _ = zI * (Φ' * zS) * zI := by simp only [mul_assoc]
      _ = zI * (zS * T) * zI := by rw [hadm]
      _ = T * zI := by rw [← mul_assoc, h2, one_mul]
  rw [hrho, frakD, Subring.mem_centralizer_iff]
  rintro E ⟨e, he, rfl⟩
  set E := addSkew (Kb := Kb'') p w e with hE
  have hEΦ : E * Φ' = Φ' * E := endo_comm p w hq he
  set g := zI * E * zS with hg
  have hgT : g * T = T * g := by
    calc g * T = zI * E * (zS * T) := by rw [hg]; simp only [mul_assoc]
      _ = zI * (E * Φ') * zS := by rw [← hadm]; simp only [mul_assoc]
      _ = (zI * Φ') * E * zS := by rw [hEΦ]; simp only [mul_assoc]
      _ = T * g := by rw [hIΦ, hg]; simp only [mul_assoc]
  have hgfix : sigmaL p w σ g = g := by
    ext k
    have hc := congrArg (fun f : Lk (Kb := Kb'') p w => f.coeff (k + ψ.r)) hgT
    simp only [hT, coeff_mul_single, coeff_single_mul, add_sub_cancel_right, map_one, mul_one,
      one_mul] at hc
    rw [sigmaL, mapC_coeff]
    apply hσ
    refine ⟨ψ.r, ψ.r_pos, ?_⟩
    rw [zpow_natCast, qFrob_pow_apply, pow_mul, ← hq] at hc
    exact hc.symm
  have hEfix : sigmaL p w σ E = E := by
    obtain ⟨N, hN⟩ := endo_fin he
    ext k
    rw [sigmaL, mapC_coeff, hE, addSkew_coeff p w ⟨N, hN⟩]
    simp only [twOfAdd]
    split_ifs
    · exact σ.commutes ⟨e k.toNat, hKK (hend e he _)⟩
    · exact map_zero σ
  have hEz : E * zS = zS * g := by
    rw [hg, ← mul_assoc, ← mul_assoc, h1, one_mul]
  have hEz' : E * σZ = σZ * g := by
    have := congrArg (sigmaL p w σ) hEz
    rwa [map_mul, map_mul, hEfix, hgfix, hσZ'] at this
  calc E * (σZ * zI) = σZ * g * zI := by rw [← mul_assoc, hEz']
    _ = σZ * zI * E * (zS * zI) := by rw [hg]; simp only [mul_assoc]
    _ = σZ * zI * E := by rw [h1, mul_one]

end Rho

end LkAlg

/-! ## 3. The manuscript steps -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ)

theorem weil0_fix {K'' : IntermediateField (RatFunc Fq) Kb} {σ : Kb ≃ₐ[K''] Kb}
    (hσ : IsWeilDeg Fq σ 0) :
    ∀ x : Kb, (∃ j : ℕ, 0 < j ∧ x ^ (Fintype.card Fq ^ j) = x) → σ x = x := by
  intro x hx
  rw [hσ x hx]
  simp [twistPow]

theorem isIntegral_of_ordGe {f : Lk (Kb := Kb) p w} (h : SkewLaurent.OrdGe 0 f) :
    SkewLaurent.IsIntegral f := fun k hk => h k (by simpa using hk)

/-- `H_ZywinaOpen` in `k̄((τ^{-1}))`: there is `P` (`= Φ^m`) such that every integral `b ∈ 𝔇` has
`b Z = P (σ(Z) - Z)` for some `σ ∈ W''`. -/
theorem zywina_open_Lk (hO : H_ZywinaOpen Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) (hs : ψ.s = 1)
    (hmψ : IsMaxOrder ψ) (hKf : FiniteDimensional (RatFunc Fq) K) (hκ : ∀ j, ψ.κ j ∈ K)
    (hend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) (Z : ℤ → Kb)
    (hZ : IsAdmissibleSeries ψ K Z) (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') :
    ∃ PM : Lk (Kb := Kb) p w, ∀ b ∈ frakD p w ψ, SkewLaurent.IsIntegral b →
      ∃ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 ∧
        b * skewOf Z = PM * (skewOf (fun m => σ (Z m)) - skewOf Z) := by
  obtain ⟨m, hm⟩ := hO ψ K hs hmψ hKf hκ hend Z hZ K'' hKK hK''
  have hPMf : ∃ N, ∀ i, N < i → phiAG ψ (Polynomial.X ^ m) i = 0 :=
    ⟨_, fun i hi => WeakZilberPink.Invariant.phiAG_eq_zero_of_lt ψ _ hi⟩
  refine ⟨addSkew p w (phiAG ψ (Polynomial.X ^ m)), fun b hb hbi => ?_⟩
  have hcomm : ∀ e : ℕ → Kb, IsMorphG ψ ψ e →
      twMul Fq b.coeff (twOfAdd e) = twMul Fq (twOfAdd e) b.coeff := by
    intro e he
    rw [twMul_eq_mulCoeff p hq, twMul_eq_mulCoeff p hq, ← addSkew_coeff p w (endo_fin he),
      ← SkewLaurent.coeff_mul, ← SkewLaurent.coeff_mul]
    rw [frakD, Subring.mem_centralizer_iff] at hb
    rw [hb _ ⟨e, he, rfl⟩]
  obtain ⟨σ, hσ, heq⟩ := hm b.coeff b.bddAbove_support hbi hcomm
  refine ⟨σ, fun x hx => by rw [hσ x hx]; simp [twistPow], ?_⟩
  have hZb : BddAbove (Function.support Z) := bddAbove_of_le' Z 0 hZ.1
  have hb' : BddAbove (Function.support fun m => σ (Z m)) :=
    bddAbove_of_le' _ 0 fun k hk => by rw [hZ.1 k hk, map_zero]
  rw [twMul_eq_mulCoeff p hq, twMul_eq_mulCoeff p hq] at heq
  ext k
  rw [SkewLaurent.coeff_mul, SkewLaurent.coeff_mul, skewOf_coeff' Z hZb, addSkew_coeff p w hPMf,
    SkewLaurent.coeff_sub, skewOf_coeff' _ hb', skewOf_coeff' Z hZb]
  exact congrFun heq k

theorem rho_eq_mul {K'' : IntermediateField (RatFunc Fq) Kb} (Z : ℤ → Kb) (σ : Kb ≃ₐ[K''] Kb)
    (zI : Lk (Kb := Kb) p w) (h1 : skewOf Z * zI = 1) (h2 : zI * skewOf Z = 1) :
    rho p w Z σ 0 = skewOf (fun m => σ (Z m)) * zI := by
  rw [rho, single_zero_one', mul_one, ring_inverse_eq h1 h2]

theorem skewOf_adm_ne_zero {ψ : DrinfeldData Fq Kb} {K : IntermediateField (RatFunc Fq) Kb}
    {Z : ℤ → Kb} (hZ : IsAdmissibleSeries ψ K Z) : (skewOf Z : Lk (Kb := Kb) p w) ≠ 0 := by
  intro h0
  have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff 0) h0
  simp only [skewOf_coeff' Z (bddAbove_of_le' Z 0 hZ.1), SkewLaurent.coeff_zero,
    Pi.zero_apply] at this
  exact hZ.2.1 this

/-- `embedL` is the ring hom `embRing`. -/
theorem embedL_eq (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p] (hw : 0 < w)
    (f : Lk (Kb := Kb) p w) : embedL p w F f = embRing p w F hw f := by
  rw [← skewOf_coeff_self (embRing p w F hw f), embedL]
  rfl

/-- **Conjugation of the division algebras.** If an invertible `R` intertwines `ρ_j` and `ρ_i`
on `W''`, then `c(y) = R y R'` maps `𝔇_{μ}` into `𝔇_{λ}` (`μ = λ(j)`, `λ = λ(i)`). Proof:
`H_ZywinaOpen` gives `1 + Φ^{-m} b ∈ ρ_j(W'')` for all `b ∈ 𝒪_{𝔇_μ}`, hence `𝔇_μ` is generated as a
division ring by `ρ_j(W'')`, and `c(ρ_j(W'')) = ρ_i(W'') ⊆ 𝔇_λ`. -/
theorem conj_frakD (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (R R' : LF p F) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R) :
    ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls j)), ∃ y' ∈ frakD p w (G.cd.ψ (G.cd.cls i)),
      R * embedL p w F y * R' = embedL p w F y' := by
  classical
  have hw := w_pos_of_card p w hq
  have hsj : (G.cd.ψ (G.cd.cls j)).s = 1 := by rw [← hG.2 j]; exact G.s_eq j
  set ψj := G.cd.ψ (G.cd.cls j) with hψj
  set ψi := G.cd.ψ (G.cd.cls i) with hψi
  set emb := embRing (Kb' := Kb) p w F hw with hemb
  simp only [embedL_eq p w F hw] at hcomm ⊢
  -- the set of elements whose conjugate comes from `𝔇_λ`
  set P : Lk (Kb := Kb) p w → Prop :=
    fun x => ∃ x' ∈ frakD p w ψi, R * emb x * R' = emb x' with hP
  have Pmul : ∀ x y, P x → P y → P (x * y) := by
    rintro x y ⟨x', hx', hx⟩ ⟨y', hy', hy⟩
    refine ⟨x' * y', Subring.mul_mem _ hx' hy', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    calc R * (emb x * emb y) * R' = R * emb x * (R' * R) * emb y * R' := by
          rw [hR'R, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have Psub : ∀ x y, P x → P y → P (x - y) := by
    rintro x y ⟨x', hx', hx⟩ ⟨y', hy', hy⟩
    refine ⟨x' - y', Subring.sub_mem _ hx' hy', ?_⟩
    rw [map_sub, map_sub, ← hx, ← hy, mul_sub, sub_mul]
  have Pone : P 1 := ⟨1, Subring.one_mem _, by simp only [map_one, mul_one, hRR']⟩
  have Ppow : ∀ x, P x → ∀ n : ℕ, P (x ^ n) := by
    intro x hx n
    induction n with
    | zero => rw [pow_zero]; exact Pone
    | succ n ih => rw [pow_succ]; exact Pmul _ _ ih hx
  have Pinv : ∀ x xi, P x → x * xi = 1 → xi * x = 1 → P xi := by
    rintro x xi ⟨x', hx', hx⟩ h1 h2
    have hx'0 : x' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      have : emb x = 0 := by
        calc emb x = R' * (R * emb x * R') * R := by
              simp only [← mul_assoc, hR'R, one_mul]; rw [mul_assoc, hR'R, mul_one]
          _ = 0 := by rw [hx, mul_zero, zero_mul]
      have hx0 : x = 0 := (embRing_injective p w F hw) (by rw [this, map_zero])
      rw [hx0, mul_zero] at h2
      exact skew_one_ne_zero h2.symm
    obtain ⟨xi', a1, a2⟩ := skew_inv hx'0
    refine ⟨xi', mem_centralizer_of_inv hx' a1 a2, ?_⟩
    have e1 : R * emb xi * R' * emb x' = 1 := by
      rw [← hx]
      calc R * emb xi * R' * (R * emb x * R') = R * (emb xi * emb x) * R' := by
            simp only [mul_assoc]; rw [← mul_assoc R' R, hR'R, one_mul]
        _ = 1 := by rw [← map_mul, h2, map_one, mul_one, hRR']
    calc R * emb xi * R' = R * emb xi * R' * (emb x' * emb xi') := by
          rw [← map_mul, a1, map_one, mul_one]
      _ = emb xi' := by rw [← mul_assoc, e1, one_mul]
  have Prho : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 → P (rho p w (Zc (G.cd.cls j)) σ 0) := by
    intro σ hσ
    refine ⟨rho p w (Zc (G.cd.cls i)) σ 0, rho_mem_frakD p w hq ψi K K'' hKK
      (fun e he => hK.2.2 _ e he) _ (hZc _) σ (weil0_fix hσ), ?_⟩
    rw [hcomm σ hσ, mul_assoc, hRR', mul_one]
  -- integral elements of `𝔇_μ`
  obtain ⟨PM, hPM⟩ := zywina_open_Lk p w hZ.1 hq ψj K hsj (hmax _) hK.1 (hK.2.1 _)
    (fun b hb => hK.2.2 _ b hb) (Zc (G.cd.cls j)) (hZc _) K'' hKK hK''
  have hzS0 := skewOf_adm_ne_zero p w (hZc (G.cd.cls j))
  obtain ⟨zI, z1, z2⟩ := skew_inv hzS0
  have hbρ : ∀ b ∈ frakD p w ψj, SkewLaurent.IsIntegral b →
      ∃ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 ∧ b = PM * (rho p w (Zc (G.cd.cls j)) σ 0 - 1) := by
    intro b hb hbi
    obtain ⟨σ, hσ, heq⟩ := hPM b hb hbi
    refine ⟨σ, hσ, ?_⟩
    rw [rho_eq_mul p w _ σ zI z1 z2]
    calc b = b * skewOf (Zc (G.cd.cls j)) * zI := by rw [mul_assoc, z1, mul_one]
      _ = _ := by rw [heq, mul_assoc, sub_mul, z1]
  obtain ⟨σ0, hσ0, h0⟩ := hbρ 1 (Subring.one_mem _) (fun k hk => by
    rw [SkewLaurent.coeff_one]; exact if_neg hk.ne')
  set u := rho p w (Zc (G.cd.cls j)) σ0 0 - 1 with hu
  have hPM0 : PM ≠ 0 := by rintro rfl; rw [zero_mul] at h0; exact skew_one_ne_zero h0
  obtain ⟨PMi, c1, c2⟩ := skew_inv hPM0
  have huPM : u = PMi := by
    calc u = PMi * PM * u := by rw [c2, one_mul]
      _ = PMi := by rw [mul_assoc, ← h0, mul_one]
  have hPu : P u := Psub _ _ (Prho σ0 hσ0) Pone
  have hPPM : P PM := Pinv u PM hPu (by rw [huPM, c2]) (by rw [huPM, c1])
  have Pint : ∀ b ∈ frakD p w ψj, SkewLaurent.IsIntegral b → P b := by
    intro b hb hbi
    obtain ⟨σ, hσ, rfl⟩ := hbρ b hb hbi
    exact Pmul _ _ hPPM (Psub _ _ (Prho σ hσ) Pone)
  -- `Φ` and `Φ^{-1}`
  set Φ' := addSkew (Kb := Kb) p w ψj.phiCoeffsG with hΦ'
  have hΦmem : Φ' ∈ frakD p w ψj := phi_mem_frakD p w hq ψj
  have hΦ0 : Φ' ≠ 0 := by
    intro h; have := phi_coeff_r p w ψj; rw [← hΦ', h] at this
    exact ψj.κ_top (by rw [← this]; rfl)
  obtain ⟨ΦI, d1, d2⟩ := skew_inv hΦ0
  have hΦImem : ΦI ∈ frakD p w ψj := mem_centralizer_of_inv hΦmem d1 d2
  have hΦIord : SkewLaurent.OrdGe ψj.r ΦI :=
    SkewLaurent.ordGe_of_mul_eq_one (by rw [phi_coeff_r]; exact ψj.κ_top) (phi_coeff_gt p w ψj) d1
  have hPΦI : P ΦI := Pint ΦI hΦImem (isIntegral_of_ordGe p w (hΦIord.mono (by positivity)))
  have hPΦ : P Φ' := Pinv ΦI Φ' hPΦI d2 d1
  intro y hy
  obtain ⟨B, hB0, hB⟩ := y.bdd_nonneg
  obtain ⟨B', rfl⟩ := Int.eq_ofNat_of_zero_le hB0
  have hyord : SkewLaurent.OrdGe (-(B' : ℤ)) y := fun k hk => hB k (by omega)
  have hpow : SkewLaurent.OrdGe B' (ΦI ^ B') :=
    SkewLaurent.OrdGe.pow (hΦIord.mono (by exact_mod_cast ψj.r_pos)) B'
  have hbint : SkewLaurent.IsIntegral (ΦI ^ B' * y) :=
    isIntegral_of_ordGe p w (by simpa using hpow.mul hyord)
  have hPb : P (ΦI ^ B' * y) :=
    Pint _ (Subring.mul_mem _ (Subring.pow_mem _ hΦImem _) hy) hbint
  have hcomm' : Commute Φ' ΦI := by rw [Commute, SemiconjBy, d1, d2]
  have hyeq : y = Φ' ^ B' * (ΦI ^ B' * y) := by
    rw [← mul_assoc, ← hcomm'.mul_pow, d1, one_pow, one_mul]
  rw [hyeq]
  exact Pmul _ _ (Ppow _ hPΦ _) hPb

/-! ### Helpers for `conj_phi` -/

/-- `Φ = ψ_T` is `addSkew ψ.phiCoeffsG`. -/
theorem psiSkew_X (ψ : DrinfeldData Fq Kb) :
    psiSkew p w ψ Polynomial.X = addSkew p w ψ.phiCoeffsG := by
  rw [psiSkew, addSkew]
  congr 2
  funext m
  unfold phiAG
  rw [Polynomial.support_X, Finset.sum_singleton, Polynomial.coeff_X_one,
    map_one, map_one, one_mul]
  simp only [addCompPowG, addCompG, addIdG]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b hbm hb
    have := Finset.mem_range.1 hbm
    rw [if_neg (by omega), zero_pow (pow_pos Fintype.card_pos _).ne', mul_zero]
  · intro h; simp at h

/-- `ψ_T` is an endomorphism of `ψ` (for `s = 1`). -/
theorem isMorphG_phi (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) : IsMorphG ψ ψ ψ.phiCoeffsG :=
  ⟨hs, hs, ⟨_, phiCoeffsG_fin ψ⟩, rfl⟩

theorem phi_comm_frakD {ψ : DrinfeldData Fq Kb} (hs : ψ.s = 1) {y : Lk (Kb := Kb) p w}
    (hy : y ∈ frakD p w ψ) : psiSkew p w ψ Polynomial.X * y = y * psiSkew p w ψ Polynomial.X := by
  rw [frakD, Subring.mem_centralizer_iff] at hy
  rw [psiSkew_X]
  exact hy _ ⟨_, isMorphG_phi ψ hs, rfl⟩

instance charP_Lk : CharP (Lk (Kb := Kb) p w) p :=
  charP_of_injective_ringHom (f := SkewLaurent.C (qFrob (Kb := Kb) p w))
    (fun a b h => by
      have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff 0) h
      simpa [SkewLaurent.C_apply, SkewLaurent.coeff_single] using this) p

theorem pow_eq_zero_Lk {f : Lk (Kb := Kb) p w} {n : ℕ} (h : f ^ n = 0) : f = 0 := by
  by_contra hf
  obtain ⟨g, h1, h2⟩ := skew_inv hf
  have hc : Commute f g := by rw [Commute, SemiconjBy, h1, h2]
  have : f ^ n * g ^ n = 1 := by rw [← hc.mul_pow, h1, one_pow]
  rw [h, zero_mul] at this
  exact skew_one_ne_zero this.symm

/-- Frobenius is injective on commuting pairs. -/
theorem eq_of_pow_char_pow {x y : Lk (Kb := Kb) p w} (hxy : Commute x y) (n : ℕ)
    (h : x ^ p ^ n = y ^ p ^ n) : x = y := by
  have : (x - y) ^ p ^ n = 0 := by rw [sub_pow_char_pow_of_commute p n hxy, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_Lk p w this)

/-- **Centres correspond.** If `c(y) = R y R'` maps `A` onto `B` (both directions), the image of a
central element of `A` is central in `B`. -/
theorem conj_central (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (hw : 0 < w) (A B : Subring (Lk (Kb := Kb) p w)) (R R' : LF p F) (hRR' : R * R' = 1)
    (hR'R : R' * R = 1)
    (hbw : ∀ y ∈ B, ∃ y' ∈ A, R' * embedL p w F y * R = embedL p w F y')
    {z z' : Lk (Kb := Kb) p w} (hzc : ∀ y ∈ A, z * y = y * z)
    (hz : R * embedL p w F z * R' = embedL p w F z') : ∀ y ∈ B, z' * y = y * z' := by
  intro y hy
  obtain ⟨y0, hy0, hyy⟩ := hbw y hy
  apply embRing_injective p w F hw
  simp only [embedL_eq p w F hw] at hz hyy
  have hy' : embRing p w F hw y = R * embRing p w F hw y0 * R' := by
    rw [← hyy]; simp only [← mul_assoc, hRR', one_mul]; rw [mul_assoc, hRR', mul_one]
  rw [map_mul, map_mul, ← hz, hy']
  calc R * embRing p w F hw z * R' * (R * embRing p w F hw y0 * R')
      = R * embRing p w F hw (z * y0) * R' := by
        rw [map_mul]; simp only [mul_assoc]; rw [← mul_assoc R' R, hR'R, one_mul]
    _ = R * embRing p w F hw (y0 * z) * R' := by rw [hzc y0 hy0]
    _ = _ := by rw [map_mul]; simp only [mul_assoc]; rw [← mul_assoc R' R, hR'R, one_mul]

/-- Conjugation commutes with powers. -/
theorem conj_pow {S : Type*} [Ring S] (R R' x : S) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (n : ℕ) : R * x ^ n * R' = (R * x * R') ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, hRR']
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    simp only [mul_assoc]; rw [← mul_assoc R' R, hR'R, one_mul]


/-- The data of the simultaneous principal divisor (`lem:intertwiner`, second paragraph), for the
classes `λ = λ(i)`, `μ = λ(j)`: `s = n/d ∈ 𝔽_p(T)` (coefficients fixed by `x ↦ x^p`) with a zero of
order `≥ 2` at `∞`, exponents `N_i, N_j > 0` with `N_l e_l^2 r_{l'} = N_{l'} e_{l'}^2 r_l`
(`N_l = d_l N' [M:E_l] = N' [M:k] r_l / e_l^2` with the algebra norm `N = Nrd^{d_l}`), and for
`a = d + n` and `a = d + T n` (i.e. `1 + s`, `1 + Ts` times `d`) an element `γ_a ∈ W''` with
`N_{𝔇_l/Z}(ρ_l(γ_a)) d(Φ_l)^{N_l} = ε_l a(Φ_l)^{N_l}` for a central root of unity `ε_l`. -/
def SimDivisor (G : ProdModule Fq Kb) (Zc : Fin G.cd.ℓ → ℤ → Kb)
    (K'' : IntermediateField (RatFunc Fq) Kb) (i j : Fin G.n) (n d : Polynomial Fq) (Ni Nj : ℕ) :
    Prop :=
  n ≠ 0 ∧ d ≠ 0 ∧ n.natDegree + 2 ≤ d.natDegree ∧ (∀ k, n.coeff k ^ p = n.coeff k) ∧
    (∀ k, d.coeff k ^ p = d.coeff k) ∧ 0 < Ni ∧ 0 < Nj ∧
    Ni * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) ^ 2 *
        (G.cd.ψ (G.cd.cls j)).r =
      Nj * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j))) ^ 2 *
        (G.cd.ψ (G.cd.cls i)).r ∧
    ∀ A ∈ ({d + n, d + Polynomial.X * n} : Set (Polynomial Fq)),
      ∃ γ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq γ 0 ∧
        ∀ (l : Fin G.n) (N : ℕ), (l = i ∧ N = Ni) ∨ (l = j ∧ N = Nj) →
          ∃ ε : Lk (Kb := Kb) p w, ε ∈ frakD p w (G.cd.ψ (G.cd.cls l)) ∧
            (∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls l)), ε * y = y * ε) ∧ (∃ k : ℕ, 0 < k ∧ ε ^ k = 1) ∧
            ∀ y : frakD p w (G.cd.ψ (G.cd.cls l)), (y : Lk (Kb := Kb) p w) =
                rho p w (Zc (G.cd.cls l)) γ 0 →
              ((Algebra.norm (Subring.center (frakD p w (G.cd.ψ (G.cd.cls l)))) y :
                  frakD p w (G.cd.ψ (G.cd.cls l))) : Lk (Kb := Kb) p w) *
                  psiSkew p w (G.cd.ψ (G.cd.cls l)) d ^ N =
                ε * psiSkew p w (G.cd.ψ (G.cd.cls l)) A ^ N

/-! ### Helpers for `simultaneous_divisor` (`opus-zpl-s9q`) -/

theorem sigmaL_single {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (n : ℤ) :
    sigmaL p w σ (SkewLaurent.single n 1) = SkewLaurent.single n 1 := by
  ext k
  rw [sigmaL, SkewLaurent.mapC_coeff, SkewLaurent.coeff_single]
  split_ifs <;> simp

theorem sigmaL_mul {K'' : IntermediateField (RatFunc Fq) Kb} (σ τ : Kb ≃ₐ[K''] Kb)
    (f : Lk (Kb := Kb) p w) : sigmaL p w (σ * τ) f = sigmaL p w σ (sigmaL p w τ f) := by
  ext k
  simp only [sigmaL, SkewLaurent.mapC_coeff]
  rfl

theorem rho_eq_sigmaL (Z : ℤ → Kb) (hZ : ∀ m, 0 < m → Z m = 0)
    {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (d : ℤ) :
    rho p w Z σ d = sigmaL p w σ (skewOf Z) * SkewLaurent.single d 1 * Ring.inverse (skewOf Z) := by
  have hZb : BddAbove (Function.support Z) := bddAbove_of_le' Z 0 hZ
  have hb : BddAbove (Function.support fun m => σ (Z m)) :=
    bddAbove_of_le' _ 0 fun k hk => by rw [hZ k hk, map_zero]
  rw [rho]
  congr 2
  ext k
  rw [skewOf_coeff' _ hb, sigmaL, SkewLaurent.mapC_coeff, skewOf_coeff' Z hZb]
  rfl

open SkewLaurent in
/-- **`ρ` is multiplicative** (Zywina Lemma 2.2(v)): `ρ(στ) = ρ(σ) ρ(τ)` for `σ` of Weil degree
`a` and any `τ`, with Weil degrees adding. The point is that `u = Z^{-1} τ(Z) τ^b` commutes with
`τ^r`, so its coefficients lie in `𝔽_{q^r}`, on which `σ` acts as `x ↦ x^{q^a}`. -/
theorem rho_mul (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (K K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (hκ : ∀ j, ψ.κ j ∈ K)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z) (σ τ : Kb ≃ₐ[K''] Kb) (a b : ℤ)
    (hσ : IsWeilDeg Fq σ a) :
    rho p w Z (σ * τ) (a + b) = rho p w Z σ a * rho p w Z τ b := by
  rw [rho_eq_sigmaL p w Z hZ.1, rho_eq_sigmaL p w Z hZ.1, rho_eq_sigmaL p w Z hZ.1, sigmaL_mul]
  have hZb : BddAbove (Function.support Z) := bddAbove_of_le' Z 0 hZ.1
  set zS : Lk (Kb := Kb) p w := skewOf Z with hzS
  have hzS0 : zS ≠ 0 := by
    intro h0
    have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff 0) h0
    simp only [hzS, skewOf_coeff' Z hZb, coeff_zero, Pi.zero_apply] at this
    exact hZ.2.1 this
  obtain ⟨zI, h1, h2⟩ := skew_inv hzS0
  have hinv : Ring.inverse zS = zI := ring_inverse_eq h1 h2
  rw [hinv]
  set σZ := sigmaL p w σ zS with hσZ
  set τZ := sigmaL p w τ zS with hτZ
  set Ta : Lk (Kb := Kb) p w := single a 1 with hTa
  set Tb : Lk (Kb := Kb) p w := single b 1 with hTb
  set Tb' : Lk (Kb := Kb) p w := single (-b) 1 with hTb'
  have sing : ∀ m n : ℤ, (single m 1 * single n 1 : Lk (Kb := Kb) p w) = single (m + n) 1 := by
    intro m n; rw [single_mul_single, map_one, one_mul]
  have hTbb : Tb * Tb' = 1 := by rw [hTb, hTb', sing, add_neg_cancel, single_zero_one']
  have hTab : single (a + b) 1 = Ta * Tb := (sing a b).symm
  -- `Φ τ(Z) = τ(Z) τ^r`
  set Φ := addSkew (Kb := Kb) p w ψ.phiCoeffsG with hΦ
  set T : Lk (Kb := Kb) p w := single (ψ.r : ℤ) 1 with hT
  have hadm : Φ * zS = zS * T := admissible_eq p w hq hZ
  have hθ : ∀ j, ψ.phiCoeffsG j ∈ K := by
    intro j
    unfold DrinfeldData.phiCoeffsG
    split_ifs
    · exact IntermediateField.algebraMap_mem K _
    · exact hκ j
  have hΦfix : sigmaL p w τ Φ = Φ := by
    ext k
    rw [sigmaL, mapC_coeff, hΦ, addSkew_coeff p w ⟨_, phiCoeffsG_fin ψ⟩]
    simp only [twOfAdd]
    split_ifs
    · exact τ.commutes ⟨_, hKK (hθ _)⟩
    · exact map_zero τ
  have hadmτ : Φ * τZ = τZ * T := by
    have := congrArg (sigmaL p w τ) hadm
    rwa [map_mul, map_mul, hΦfix, hT, sigmaL_single] at this
  have hIΦ : zI * Φ = T * zI := by
    calc zI * Φ = zI * Φ * (zS * zI) := by rw [h1, mul_one]
      _ = zI * (Φ * zS) * zI := by simp only [mul_assoc]
      _ = zI * (zS * T) * zI := by rw [hadm]
      _ = T * zI := by rw [← mul_assoc, h2, one_mul]
  -- `u = Z^{-1} τ(Z) τ^b` commutes with `τ^r`
  set u := zI * τZ * Tb with hu
  have hTbT : Tb * T = T * Tb := by rw [hTb, hT, sing, sing, add_comm]
  have huT : u * T = T * u := by
    calc u * T = zI * (τZ * T) * Tb := by rw [hu, mul_assoc, hTbT]; simp only [mul_assoc]
      _ = (zI * Φ) * τZ * Tb := by rw [← hadmτ]; simp only [mul_assoc]
      _ = T * u := by rw [hIΦ, hu]; simp only [mul_assoc]
  -- hence `σ(u) τ^a = τ^a u`
  have hσu : sigmaL p w σ u * Ta = Ta * u := by
    ext m
    rw [hTa, coeff_mul_single, coeff_single_mul, map_one, mul_one, one_mul, sigmaL, mapC_coeff,
      qFrob_zpow_apply p hq]
    apply hσ
    refine ⟨ψ.r, ψ.r_pos, ?_⟩
    have hc := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff (m - a + ψ.r)) huT
    simp only [hT, coeff_mul_single, coeff_single_mul, add_sub_cancel_right, map_one, mul_one,
      one_mul] at hc
    rw [zpow_natCast, qFrob_pow_apply, pow_mul, ← hq] at hc
    exact hc.symm
  -- conclusion
  have hτZ' : τZ = zS * u * Tb' := by
    calc τZ = (zS * zI) * τZ * (Tb * Tb') := by rw [h1, hTbb, one_mul, mul_one]
      _ = zS * u * Tb' := by rw [hu]; simp only [mul_assoc]
  have hστZ : sigmaL p w σ τZ = σZ * sigmaL p w σ u * Tb' := by
    rw [hτZ', map_mul, map_mul, hTb', sigmaL_single]
  rw [hστZ, hTab]
  have hTb'aTb : Tb' * (Ta * Tb) = Ta := by
    rw [hTb', hTa, hTb, sing, sing, show -b + (a + b) = a by ring]
  calc σZ * sigmaL p w σ u * Tb' * (Ta * Tb) * zI
      = σZ * (sigmaL p w σ u * (Tb' * (Ta * Tb))) * zI := by simp only [mul_assoc]
    _ = σZ * (sigmaL p w σ u * Ta) * zI := by rw [hTb'aTb]
    _ = σZ * Ta * u * zI := by rw [hσu]; simp only [mul_assoc]
    _ = σZ * Ta * zI * (τZ * Tb * zI) := by rw [hu]; simp only [mul_assoc]

open SkewLaurent in
/-- If `u` commutes with `τ^r` (`r > 0`), its coefficients lie in `𝔽_{q^r}`, so `σ` of Weil degree
`a` acts on them as `x ↦ x^{q^a}`: `σ(u) τ^a = τ^a u`. -/
theorem sigmaL_comm_of_commT (hq : Fintype.card Fq = p ^ w)
    {K'' : IntermediateField (RatFunc Fq) Kb} (σ : Kb ≃ₐ[K''] Kb) (a : ℤ) (hσ : IsWeilDeg Fq σ a)
    (r : ℕ) (hr : 0 < r) (u : Lk (Kb := Kb) p w)
    (hu : u * single (r : ℤ) 1 = single (r : ℤ) 1 * u) :
    sigmaL p w σ u * single a 1 = single a 1 * u := by
  ext m
  rw [coeff_mul_single, coeff_single_mul, map_one, mul_one, one_mul, sigmaL, mapC_coeff,
    qFrob_zpow_apply p hq]
  apply hσ
  refine ⟨r, hr, ?_⟩
  have hc := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff (m - a + r)) hu
  simp only [coeff_mul_single, coeff_single_mul, add_sub_cancel_right, map_one, mul_one,
    one_mul] at hc
  rw [zpow_natCast, qFrob_pow_apply, pow_mul, ← hq] at hc
  exact hc.symm

open SkewLaurent in
/-- **`ρ(σ) ∈ 𝔇` in every Weil degree** (Zywina Lemma 2.2(v)): for `σ` of Weil degree `a`,
`ρ(σ) = σ(Z) τ^a Z^{-1}` commutes with every endomorphism (used with Frobenius elements in
`H_ZywinaNorm`). -/
theorem rho_mem_frakD_deg (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (K K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z) (σ : Kb ≃ₐ[K''] Kb) (a : ℤ)
    (hσ : IsWeilDeg Fq σ a) :
    rho p w Z σ a ∈ frakD p w ψ := by
  rw [rho_eq_sigmaL p w Z hZ.1]
  have hZb : BddAbove (Function.support Z) := bddAbove_of_le' Z 0 hZ.1
  set zS : Lk (Kb := Kb) p w := skewOf Z with hzS
  have hzS0 : zS ≠ 0 := by
    intro h0
    have := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff 0) h0
    simp only [hzS, skewOf_coeff' Z hZb, coeff_zero, Pi.zero_apply] at this
    exact hZ.2.1 this
  obtain ⟨zI, h1, h2⟩ := skew_inv hzS0
  have hinv : Ring.inverse zS = zI := ring_inverse_eq h1 h2
  rw [hinv]
  set σZ := sigmaL p w σ zS with hσZ
  set Φ' := addSkew (Kb := Kb) p w ψ.phiCoeffsG with hΦ'
  set T : Lk (Kb := Kb) p w := single (ψ.r : ℤ) 1 with hT
  have hadm : Φ' * zS = zS * T := admissible_eq p w hq hZ
  have hIΦ : zI * Φ' = T * zI := by
    calc zI * Φ' = zI * Φ' * (zS * zI) := by rw [h1, mul_one]
      _ = zI * (Φ' * zS) * zI := by simp only [mul_assoc]
      _ = zI * (zS * T) * zI := by rw [hadm]
      _ = T * zI := by rw [← mul_assoc, h2, one_mul]
  rw [frakD, Subring.mem_centralizer_iff]
  rintro E ⟨e, he, rfl⟩
  set E := addSkew (Kb := Kb) p w e with hE
  have hEΦ : E * Φ' = Φ' * E := endo_comm p w hq he
  set g := zI * E * zS with hg
  have hgT : g * T = T * g := by
    calc g * T = zI * E * (zS * T) := by rw [hg]; simp only [mul_assoc]
      _ = zI * (E * Φ') * zS := by rw [← hadm]; simp only [mul_assoc]
      _ = (zI * Φ') * E * zS := by rw [hEΦ]; simp only [mul_assoc]
      _ = T * g := by rw [hIΦ, hg]; simp only [mul_assoc]
  have hσg := sigmaL_comm_of_commT p w hq σ a hσ ψ.r ψ.r_pos g hgT
  have hEfix : sigmaL p w σ E = E := by
    obtain ⟨N, hN⟩ := endo_fin he
    ext k
    rw [sigmaL, mapC_coeff, hE, addSkew_coeff p w ⟨N, hN⟩]
    simp only [twOfAdd]
    split_ifs
    · exact σ.commutes ⟨e k.toNat, hKK (hend e he _)⟩
    · exact map_zero σ
  have hEz : E * zS = zS * g := by
    rw [hg, ← mul_assoc, ← mul_assoc, h1, one_mul]
  have hEz' : E * σZ = σZ * sigmaL p w σ g := by
    have := congrArg (sigmaL p w σ) hEz
    rwa [map_mul, map_mul, hEfix] at this
  calc E * (σZ * single a 1 * zI) = σZ * (sigmaL p w σ g * single a 1) * zI := by
        rw [← mul_assoc, ← mul_assoc, hEz']; simp only [mul_assoc]
    _ = σZ * single a 1 * g * zI := by rw [hσg]; simp only [mul_assoc]
    _ = σZ * single a 1 * zI * E * (zS * zI) := by rw [hg]; simp only [mul_assoc]
    _ = σZ * single a 1 * zI * E := by rw [h1, mul_one]

/- `simultaneous_divisor` is proved below, after `NoTwist` (it uses `endHomZ`), see
`norm_rel_of_frob`. -/

section ConjEquiv

variable {S T : Type*} [Ring S] [Ring T] (emb : S →+* T) (hemb : Function.Injective emb)
  (A B : Subring S) (R R' : T) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
  (hD : ∀ y ∈ A, ∃ y' ∈ B, R * emb y * R' = emb y')
  (hD' : ∀ y ∈ B, ∃ y' ∈ A, R' * emb y * R = emb y')

include hemb hRR' hR'R hD hD' in
/-- Conjugation by `R` as a ring isomorphism `A ≃+* B`. -/
theorem exists_conjEquiv : ∃ e : A ≃+* B, ∀ y : A, R * emb (y : S) * R' = emb (e y : S) := by
  classical
  let f : A → B := fun y => ⟨(hD y y.2).choose, (hD y y.2).choose_spec.1⟩
  have hf : ∀ y : A, R * emb (y : S) * R' = emb (f y : S) := fun y => (hD y y.2).choose_spec.2
  let g : B → A := fun y => ⟨(hD' y y.2).choose, (hD' y y.2).choose_spec.1⟩
  have hg : ∀ y : B, R' * emb (y : S) * R = emb (g y : S) := fun y => (hD' y y.2).choose_spec.2
  have conj_mul : ∀ (U U' a b : T), U' * U = 1 → U * (a * b) * U' = U * a * U' * (U * b * U') := by
    intro U U' a b h
    calc U * (a * b) * U' = U * a * (U' * U) * b * U' := by rw [h, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  refine ⟨RingEquiv.mk (Equiv.mk f g ?_ ?_) ?_ ?_, hf⟩
  · intro y
    apply Subtype.ext; apply hemb
    rw [← hg, ← hf]
    simp only [← mul_assoc, hR'R, one_mul]; rw [mul_assoc, hR'R, mul_one]
  · intro y
    apply Subtype.ext; apply hemb
    rw [← hf, ← hg]
    simp only [← mul_assoc, hRR', one_mul]; rw [mul_assoc, hRR', mul_one]
  · intro x y
    apply Subtype.ext; apply hemb
    simp only [Subring.coe_mul, map_mul]
    rw [← hf, ← hf, ← hf, Subring.coe_mul, map_mul, conj_mul R R' _ _ hR'R]
  · intro x y
    apply Subtype.ext; apply hemb
    simp only [Subring.coe_add, map_add]
    rw [← hf, ← hf, ← hf, Subring.coe_add, map_add, mul_add, add_mul]

/-- A ring isomorphism restricts to the centres. -/
def centerEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    Subring.center A ≃+* Subring.center B where
  toFun z := ⟨e z, Subring.mem_center_iff.2 fun b => by
    have := Subring.mem_center_iff.1 z.2 (e.symm b)
    have h2 := congrArg e this
    rwa [map_mul, map_mul, e.apply_symm_apply] at h2⟩
  invFun z := ⟨e.symm z, Subring.mem_center_iff.2 fun b => by
    have := Subring.mem_center_iff.1 z.2 (e b)
    have h2 := congrArg e.symm this
    rwa [map_mul, map_mul, e.symm_apply_apply] at h2⟩
  left_inv z := Subtype.ext (e.symm_apply_apply _)
  right_inv z := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  map_add' x y := Subtype.ext (map_add e _ _)

include hemb hRR' hR'R hD hD' in
/-- Norms over the centres are transported by conjugation. -/
theorem conj_norm (y : A) (y' : B) (hy : R * emb (y : S) * R' = emb (y' : S)) :
    R * emb ((Algebra.norm (Subring.center A) y : A) : S) * R' =
      emb ((Algebra.norm (Subring.center B) y' : B) : S) := by
  obtain ⟨e, he⟩ := exists_conjEquiv emb hemb A B R R' hRR' hR'R hD hD'
  have hey : e y = y' := by
    apply Subtype.ext; apply hemb; rw [← he, hy]
  have key := Algebra.norm_eq_of_equiv_equiv (centerEquiv e) e (by ext z; rfl) y
  rw [hey] at key
  have : (Algebra.norm (Subring.center B) y') = centerEquiv e (Algebra.norm (Subring.center A) y) := by
    rw [key, RingEquiv.apply_symm_apply]
  rw [this, he]
  rfl

end ConjEquiv

/-- **Norms are transported by `c`** (`Nrd_{𝔇_λ}(c(y)) = ϑ(Nrd_{𝔇_μ}(y))`, for the algebra norm
over the centre; sorried): `c` is a ring isomorphism `𝔇_μ → 𝔇_λ` mapping `Z(𝔇_μ)` onto `Z(𝔇_λ)`. -/
theorem norm_conj (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (hw : 0 < w)
    (ψi ψj : DrinfeldData Fq Kb) (R R' : LF p F) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (hD : ∀ y ∈ frakD p w ψj, ∃ y' ∈ frakD p w ψi, R * embedL p w F y * R' = embedL p w F y')
    (hD' : ∀ y ∈ frakD p w ψi, ∃ y' ∈ frakD p w ψj, R' * embedL p w F y * R = embedL p w F y')
    (y : frakD p w ψj) (y' : frakD p w ψi)
    (hy : R * embedL p w F (y : Lk (Kb := Kb) p w) * R' = embedL p w F (y' : Lk (Kb := Kb) p w)) :
    R * embedL p w F ((Algebra.norm (Subring.center (frakD p w ψj)) y : frakD p w ψj) :
        Lk (Kb := Kb) p w) * R' =
      embedL p w F ((Algebra.norm (Subring.center (frakD p w ψi)) y' : frakD p w ψi) :
        Lk (Kb := Kb) p w) := by
  simp only [embedL_eq p w F hw] at hD hD' hy ⊢
  exact conj_norm (embRing p w F hw) (embRing_injective p w F hw) _ _ R R' hRR' hR'R hD hD' y y' hy

/-- **Equal degrees over the centres** (`lem:intertwiner`, first paragraph): `c` is a ring
isomorphism `𝔇_μ → 𝔇_λ` restricting to an isomorphism `ϑ` of centres, so
`[𝔇_λ : Z(𝔇_λ)] = [𝔇_μ : Z(𝔇_μ)]` (with `H_ZywinaNorm` this is `d_λ^2 = d_μ^2`). -/
theorem finrank_conj (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p] (hw : 0 < w)
    (ψi ψj : DrinfeldData Fq Kb) (R R' : LF p F) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (hD : ∀ y ∈ frakD p w ψj, ∃ y' ∈ frakD p w ψi, R * embedL p w F y * R' = embedL p w F y')
    (hD' : ∀ y ∈ frakD p w ψi, ∃ y' ∈ frakD p w ψj, R' * embedL p w F y * R = embedL p w F y') :
    Module.finrank (Subring.center (frakD p w ψj)) (frakD p w ψj) =
      Module.finrank (Subring.center (frakD p w ψi)) (frakD p w ψi) := by
  simp only [embedL_eq p w F hw] at hD hD'
  obtain ⟨e, -⟩ := exists_conjEquiv (embRing p w F hw) (embRing_injective p w F hw) _ _ R R' hRR'
    hR'R hD hD'
  exact Algebra.finrank_eq_of_equiv_equiv (centerEquiv e) e (by ext z; rfl)

/-! ### Helpers for `comparison` (`opus-zpl-s9q`) -/

/-- **`e_l ∣ r_l`** (`Infra/EndFieldDvd.lean`, `opus-zpl-s9p`): the degree `[E_l : k]` of the
endomorphism field divides the rank. -/
theorem finrank_endField_dvd_r (G : ProdModule Fq Kb) (hG : IsNormalized G) (i : Fin G.n) :
    Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) ∣ (G.cd.ψ (G.cd.cls i)).r :=
  Infra.EndFieldDvd.finrank_endField_dvd _ (by rw [← hG.2 i]; exact G.s_eq i)

/-- A constant fixed by the twist is central. -/
theorem C_comm_of_fixed {K : Type*} [CommRing K] {s : RingAut K} {a : K} (ha : s a = a)
    (f : SkewLaurent s) : SkewLaurent.C s a * f = f * SkewLaurent.C s a := by
  have hinv : s⁻¹ a = a := by
    calc s⁻¹ a = s⁻¹ (s a) := by rw [ha]
      _ = a := by rw [← RingAut.mul_apply, inv_mul_cancel]; rfl
  have hz : ∀ m : ℤ, (s ^ m) a = a := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [zpow_add_one, RingAut.mul_apply, ha, ih]
    | pred n ih => rw [zpow_sub_one, RingAut.mul_apply, hinv, ih]
  ext m
  rw [SkewLaurent.coeff_C_mul, SkewLaurent.C_apply, SkewLaurent.coeff_mul_single, sub_zero, hz,
    mul_comm]

/-- `𝔽_q → k̄`. -/
abbrev iotaF : Fq →+* Kb := (algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))

theorem iotaF_qFrob [PerfectRing Kb p] (hq : Fintype.card Fq = p ^ w) (c : Fq) :
    qFrob p w (iotaF (Kb := Kb) c) = iotaF c := by
  rw [qFrob_apply', ← map_pow, ← hq, FiniteField.pow_card]

/-- Composite additive polynomials: `addSkew (φ^{∘k}) = (addSkew φ)^k`. -/
theorem addSkew_addCompPowG [PerfectRing Kb p] (hq : Fintype.card Fq = p ^ w)
    (ψ : DrinfeldData Fq Kb) (k : ℕ) :
    addSkew p w (addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k) = addSkew p w ψ.phiCoeffsG ^ k := by
  induction k with
  | zero =>
    ext m
    rw [pow_zero, addSkew_coeff p w ⟨0, fun i hi => by simp [addCompPowG, addIdG]; omega⟩]
    simp only [twOfAdd, addCompPowG, addIdG, SkewLaurent.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ k ih =>
    rw [pow_succ', ← ih]
    exact addSkew_addCompG p w hq (phiCoeffsG_fin ψ)
      (Invariant.addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ ψ.r (phiCoeffsG_fin ψ) k)

/-- `ψ_a = a(Φ)` in `k̄((τ^{-1}))`. -/
theorem psiSkew_eval [PerfectRing Kb p] (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (a : Polynomial Fq) :
    psiSkew p w ψ a = a.eval₂ ((SkewLaurent.C _).comp iotaF) (psiSkew p w ψ Polynomial.X) := by
  have hfin : ∀ k, ∃ N, ∀ i, N < i → addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k i = 0 :=
    fun k => ⟨k * ψ.r, Invariant.addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ ψ.r
      (phiCoeffsG_fin ψ) k⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, psiSkew_X]
  simp_rw [← addSkew_addCompPowG p w hq]
  have hsum : phiAG ψ a = fun m => ∑ k ∈ a.support, iotaF (a.coeff k) *
      addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k m := rfl
  rw [psiSkew, hsum]
  ext m
  have hbd : ∃ N, ∀ i, N < i → (fun m => ∑ k ∈ a.support, iotaF (Kb := Kb) (a.coeff k) *
      addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k m) i = 0 := by
    refine ⟨a.natDegree * ψ.r, fun i hi => Finset.sum_eq_zero fun k hk => ?_⟩
    rw [Invariant.addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ ψ.r (phiCoeffsG_fin ψ) k i
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Polynomial.le_natDegree_of_mem_supp k hk)) hi),
      mul_zero]
  rw [show skewOf (twOfAdd fun m => ∑ k ∈ a.support, iotaF (Kb := Kb) (a.coeff k) *
      addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k m) = addSkew p w (fun m => ∑ k ∈ a.support,
      iotaF (Kb := Kb) (a.coeff k) * addCompPowG (Fintype.card Fq) ψ.phiCoeffsG k m) from rfl,
    addSkew_coeff p w hbd, SkewLaurent.coeff_sum]
  simp only [RingHom.comp_apply, SkewLaurent.coeff_C_mul, addSkew_coeff p w (hfin _), twOfAdd]
  split_ifs
  · rfl
  · simp


/-- Conjugation by a two-sided unit as a ring hom. -/
def conjHom {T : Type*} [Ring T] (R R' : T) (h1 : R * R' = 1) (h2 : R' * R = 1) : T →+* T where
  toFun x := R * x * R'
  map_one' := by rw [mul_one, h1]
  map_mul' x y := by
    show R * (x * y) * R' = R * x * R' * (R * y * R')
    calc R * (x * y) * R' = R * x * (R' * R) * y * R' := by rw [h2, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]

theorem embRing_C [PerfectRing Kb p] (F : Type u) [Field F] [Algebra Kb F] [CharP F p]
    [PerfectRing F p] (hw : 0 < w) (b : Kb) :
    embRing p w F hw (SkewLaurent.C _ b) = SkewLaurent.C _ (algebraMap Kb F b) := by
  have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  ext n
  simp only [embRing_coeff, SkewLaurent.coeff_C]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    split_ifs with h h'
    · obtain ⟨c, rfl⟩ := h
      rw [Int.mul_ediv_cancel_left _ hw'] at h'
      exact absurd (by rw [h', mul_zero]) hn
    · exact map_zero _
    · rfl

theorem isTop_embRing [PerfectRing Kb p] (F : Type u) [Field F] [Algebra Kb F] [CharP F p]
    [PerfectRing F p] (hw : 0 < w) {f : Lk (Kb := Kb) p w} {a : ℤ}
    (h : SkewLaurent.IsTop a f) : SkewLaurent.IsTop ((w : ℤ) * a) (embRing p w F hw f) := by
  have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  refine ⟨?_, fun k hk => ?_⟩
  · rw [embRing_coeff, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hw']
    exact fun h0 => h.1 ((algebraMap Kb F).injective (by rw [h0, map_zero]))
  · rw [embRing_coeff]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hw', h.2 c ?_, map_zero]
      by_contra hc; push_neg at hc
      have : (w : ℤ) * c ≤ w * a := mul_le_mul_of_nonneg_left hc (by positivity)
      omega
    · rfl

theorem isTop_of_embRing [PerfectRing Kb p] (F : Type u) [Field F] [Algebra Kb F] [CharP F p]
    [PerfectRing F p] (hw : 0 < w) {f : Lk (Kb := Kb) p w} {a : ℤ}
    (h : SkewLaurent.IsTop ((w : ℤ) * a) (embRing p w F hw f)) : SkewLaurent.IsTop a f := by
  have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  refine ⟨fun h0 => h.1 ?_, fun k hk => ?_⟩
  · rw [embRing_coeff, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hw', h0, map_zero]
  · have := h.2 ((w : ℤ) * k) (mul_lt_mul_of_pos_left hk (by exact_mod_cast hw))
    rw [embRing_coeff, if_pos (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hw'] at this
    exact (algebraMap Kb F).injective (by rw [this, map_zero])

theorem isTop_eval₂ {K : Type*} [Field K] {s : RingAut K} (g : Fq →+* K) {y : SkewLaurent s}
    {D : ℤ} (hD : 0 < D) (hy : SkewLaurent.IsTop D y) {a : Polynomial Fq} (ha : a ≠ 0) :
    SkewLaurent.IsTop (D * a.natDegree) (a.eval₂ ((SkewLaurent.C s).comp g) y) := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  have hlead : g (a.coeff a.natDegree) ≠ 0 := by
    rw [map_ne_zero_iff _ g.injective]; exact Polynomial.leadingCoeff_ne_zero.2 ha
  have h1 := (hy.pow a.natDegree).C_mul hlead
  rw [mul_comm] at h1
  refine h1.add_of_lt (b := D * a.natDegree - D) (fun k hk => ?_) (by omega)
  rw [SkewLaurent.coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [RingHom.comp_apply, SkewLaurent.coeff_C_mul, (hy.pow i).2 k ?_, mul_zero]
  have : (i : ℤ) ≤ a.natDegree - 1 := by omega
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Comparison** (`lem:intertwiner`, third paragraph; proved, `opus-zpl-s9q`): from the simultaneous principal
divisor, the transport of norms and `d_λ = d_μ` (from `hfin` and the rank clause of
`H_ZywinaNorm`, applied with `d_l = r_l / e_l`; that `e_l ∣ r_l` is a standard fact on Drinfeld
modules, `E_{l,∞} ⊆ 𝔇_l`, not among the hypotheses): the roots of unity cancel (principal units are
torsion free), `N_l = p^{b_l} u_l` with `p^{b_λ} r_λ = p^{b_μ} r_μ` (orders at `τ^{-1}`), `u_λ = u_μ`,
and prime-to-`p` powers are injective on principal units, so `a(Φ_λ)^{p^{b_λ}} = a(ϑΦ_μ)^{p^{b_μ}}`
for `a = 1 + s, 1 + Ts`, whence `Φ_λ^{p^{b_λ}} = c(Φ_μ)^{p^{b_μ}}`. -/
theorem comparison (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (R R' : LF p F) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R)
    (hD : ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls j)), ∃ y' ∈ frakD p w (G.cd.ψ (G.cd.cls i)),
      R * embedL p w F y * R' = embedL p w F y')
    (hD' : ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls i)), ∃ y' ∈ frakD p w (G.cd.ψ (G.cd.cls j)),
      R' * embedL p w F y * R = embedL p w F y')
    (hnorm : ∀ (y : frakD p w (G.cd.ψ (G.cd.cls j))) (y' : frakD p w (G.cd.ψ (G.cd.cls i))),
      R * embedL p w F (y : Lk (Kb := Kb) p w) * R' = embedL p w F (y' : Lk (Kb := Kb) p w) →
      R * embedL p w F ((Algebra.norm (Subring.center (frakD p w (G.cd.ψ (G.cd.cls j)))) y :
          frakD p w (G.cd.ψ (G.cd.cls j))) : Lk (Kb := Kb) p w) * R' =
        embedL p w F ((Algebra.norm (Subring.center (frakD p w (G.cd.ψ (G.cd.cls i)))) y' :
          frakD p w (G.cd.ψ (G.cd.cls i))) : Lk (Kb := Kb) p w))
    (hfin : Module.finrank (Subring.center (frakD p w (G.cd.ψ (G.cd.cls j))))
        (frakD p w (G.cd.ψ (G.cd.cls j))) =
      Module.finrank (Subring.center (frakD p w (G.cd.ψ (G.cd.cls i))))
        (frakD p w (G.cd.ψ (G.cd.cls i))))
    (n d : Polynomial Fq) (Ni Nj : ℕ) (hsd : SimDivisor p w G Zc K'' i j n d Ni Nj) :
    ∃ bi bj : ℕ, R * embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X ^ p ^ bj) * R' =
      embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X ^ p ^ bi) := by
  classical
  have hw := w_pos_of_card p w hq
  have hp := (Fact.out : p.Prime)
  haveI : CharP Fq p := ⟨fun x => by
    rw [← map_eq_zero_iff (iotaF (Fq := Fq) (Kb := Kb)) (iotaF (Fq := Fq) (Kb := Kb)).injective,
      map_natCast, CharP.cast_eq_zero_iff Kb p]⟩
  obtain ⟨hn0, hd0, hdeg, hnp, hdp, hNi, hNj, hNrel, hA⟩ := hsd
  have hsi : (G.cd.ψ (G.cd.cls i)).s = 1 := by rw [← hG.2 i]; exact G.s_eq i
  have hsj : (G.cd.ψ (G.cd.cls j)).s = 1 := by rw [← hG.2 j]; exact G.s_eq j
  -- `N_i r_i = N_j r_j`, from `d_i = d_j`
  have hN : Ni * (G.cd.ψ (G.cd.cls i)).r = Nj * (G.cd.ψ (G.cd.cls j)).r := by
    obtain ⟨di, hdi⟩ := finrank_endField_dvd_r G hG i
    obtain ⟨dj, hdj⟩ := finrank_endField_dvd_r G hG j
    have hfi := ((hZ.2 p w hq _ K hsi (hmax _) hK.1 (hK.2.1 _) (hK.2.2 _)).2 (Zc _) (hZc _) K'' hKK
      hK'' di (by rw [hdi, mul_comm])).1.2
    have hfj := ((hZ.2 p w hq _ K hsj (hmax _) hK.1 (hK.2.1 _) (hK.2.2 _)).2 (Zc _) (hZc _) K'' hKK
      hK'' dj (by rw [hdj, mul_comm])).1.2
    rw [hfi, hfj] at hfin
    have hd : dj = di := Nat.pow_left_injective two_ne_zero hfin
    subst hd
    have hri := (G.cd.ψ (G.cd.cls i)).r_pos
    have hrj := (G.cd.ψ (G.cd.cls j)).r_pos
    rw [hdi] at hNrel hri ⊢
    rw [hdj] at hNrel hrj ⊢
    set ei := Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i)))
    set ej := Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j)))
    have hei : 0 < ei := Nat.pos_of_mul_pos_right hri
    have hej : 0 < ej := Nat.pos_of_mul_pos_right hrj
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hei hej) ?_
    calc Ni * (ei * dj) * (ei * ej) = Ni * ei ^ 2 * (ej * dj) := by ring
      _ = Nj * ej ^ 2 * (ei * dj) := hNrel
      _ = _ := by ring
  set ψi := G.cd.ψ (G.cd.cls i) with hψi
  set ψj := G.cd.ψ (G.cd.cls j) with hψj
  set D := frakD p w ψi with hDdef
  simp only [embedL_eq p w F hw] at hcomm hD hD' hnorm ⊢
  set E := embRing (Kb' := Kb) p w F hw with hE
  -- the centre `Z(𝔇_λ)` as a commutative ring with inverses
  let ι : Subring.center D →+* Lk (Kb := Kb) p w := D.subtype.comp (Subring.center D).subtype
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have mkZ : ∀ y : Lk (Kb := Kb) p w, y ∈ D → (∀ y' ∈ D, y * y' = y' * y) →
      ∃ z : Subring.center D, ι z = y := fun y hy hc =>
    ⟨⟨⟨y, hy⟩, Subring.mem_center_iff.2 fun g => Subtype.ext (hc g g.2).symm⟩, rfl⟩
  have cenD : ∀ z : Subring.center D, ∀ y' ∈ D, ι z * y' = y' * ι z := by
    intro z y' hy'
    exact (congrArg Subtype.val (Subring.mem_center_iff.1 z.2 ⟨y', hy'⟩)).symm
  have hinv : ∀ z : Subring.center D, z ≠ 0 → ∃ z', z * z' = 1 := by
    intro z hz
    have hz' : ι z ≠ 0 := fun h => hz (hι (by rw [h, map_zero]))
    obtain ⟨g, h1, h2⟩ := skew_inv hz'
    have hgD : g ∈ D := mem_centralizer_of_inv (show ι z ∈ D from z.1.2) h1 h2
    have hgc : ∀ y' ∈ D, g * y' = y' * g := by
      intro y' hy'
      calc g * y' = g * y' * (ι z * g) := by rw [h1, mul_one]
        _ = g * (y' * ι z) * g := by simp only [mul_assoc]
        _ = g * (ι z * y') * g := by rw [cenD z y' hy']
        _ = (g * ι z) * y' * g := by simp only [mul_assoc]
        _ = y' * g := by rw [h2, one_mul]
    obtain ⟨z', hz'⟩ := mkZ g hgD hgc
    exact ⟨z', hι (by rw [map_mul, hz', h1, map_one])⟩
  have hιcoe : ∀ z : Subring.center D, ι z = ((z : D) : Lk (Kb := Kb) p w) := fun z => rfl
  haveI : NoZeroDivisors (Subring.center D) :=
    Function.Injective.noZeroDivisors ι hι (map_zero ι) (map_mul ι)
  -- constants and polynomial evaluation
  have hCcen : ∀ (c : Fq) (y : Lk (Kb := Kb) p w),
      SkewLaurent.C _ (iotaF c) * y = y * SkewLaurent.C _ (iotaF c) :=
    fun c y => C_comm_of_fixed (iotaF_qFrob p w hq c) y
  have hCD : ∀ c : Fq, (SkewLaurent.C _).comp iotaF c ∈ D :=
    fun c => Subring.mem_centralizer_iff.2 fun g _ => (hCcen c g).symm
  let f0 : Fq →+* D := ((SkewLaurent.C _).comp iotaF).codRestrict D hCD
  let f : Fq →+* Subring.center D := f0.codRestrict (Subring.center D)
    (fun c => Subring.mem_center_iff.2 fun g => Subtype.ext (hCcen c g).symm)
  have hf : ι.comp f = (SkewLaurent.C _).comp iotaF := RingHom.ext fun c => rfl
  have hev : ∀ (z : Subring.center D) (a : Polynomial Fq),
      ι (a.eval₂ f z) = a.eval₂ ((SkewLaurent.C _).comp iotaF) (ι z) := by
    intro z a; rw [Polynomial.hom_eval₂, hf]
  clear_value ι f f0
  -- `Φ_λ` and `x = c(Φ_μ)` in the centre
  have hΦjD : psiSkew p w ψj Polynomial.X ∈ frakD p w ψj := by
    rw [psiSkew_X]; exact phi_mem_frakD p w hq _
  obtain ⟨Φz, hΦz⟩ := mkZ (psiSkew p w ψi Polynomial.X) (by rw [psiSkew_X]; exact phi_mem_frakD p w hq _)
    (fun y hy => phi_comm_frakD p w hsi hy)
  obtain ⟨x, hxD, hx⟩ := hD _ hΦjD
  have hxc : ∀ y ∈ D, x * y = y * x :=
    conj_central p w F hw _ _ R R' hRR' hR'R (by simpa only [embedL_eq p w F hw] using hD')
      (fun y hy => phi_comm_frakD p w hsj hy) (by simpa only [embedL_eq p w F hw] using hx)
  obtain ⟨xz, hxz⟩ := mkZ x hxD hxc
  -- degrees
  have hri := ψi.r_pos
  have hrj := ψj.r_pos
  have hΦT : SkewLaurent.IsTop (ψi.r : ℤ) (ι Φz) := by
    rw [hΦz, psiSkew_X]; exact ⟨by rw [phi_coeff_r]; exact ψi.κ_top, phi_coeff_gt p w ψi⟩
  have hxT : SkewLaurent.IsTop (ψj.r : ℤ) (ι xz) := by
    apply isTop_of_embRing p w F hw
    have hR0 : R ≠ 0 := by rintro rfl; rw [zero_mul] at hRR'; exact skew_one_ne_zero hRR'.symm
    have hR'0 : R' ≠ 0 := by rintro rfl; rw [mul_zero] at hRR'; exact skew_one_ne_zero hRR'.symm
    obtain ⟨aR, haR⟩ := SkewLaurent.exists_isTop hR0
    obtain ⟨aR', haR'⟩ := SkewLaurent.exists_isTop hR'0
    have h0 : aR + aR' = 0 := by
      have := haR.mul haR'; rw [hRR'] at this; exact this.unique SkewLaurent.isTop_one
    have hΦjT : SkewLaurent.IsTop (ψj.r : ℤ) (psiSkew p w ψj Polynomial.X) := by
      rw [psiSkew_X]; exact ⟨by rw [phi_coeff_r]; exact ψj.κ_top, phi_coeff_gt p w ψj⟩
    have := (haR.mul (isTop_embRing p w F hw hΦjT)).mul haR'
    rw [hx] at this
    rw [hxz]
    convert this using 1
    linarith
  have hevT : ∀ (z : Subring.center D) (r : ℕ), 0 < r → SkewLaurent.IsTop (r : ℤ) (ι z) →
      ∀ a : Polynomial Fq, a ≠ 0 → SkewLaurent.IsTop ((r : ℤ) * a.natDegree) (ι (a.eval₂ f z)) := by
    intro z r hr hz a ha
    rw [hev]; exact isTop_eval₂ iotaF (by exact_mod_cast hr) hz ha
  -- the conjugation
  let c := conjHom R R' hRR' hR'R
  have hcC : ∀ b : Fq, b ^ p = b → c (E (SkewLaurent.C _ (iotaF b))) = E (SkewLaurent.C _ (iotaF b)) := by
    intro b hb
    show R * _ * R' = _
    rw [embRing_C p w F hw]
    have hfix : (frobeniusEquiv F p : RingAut F) (algebraMap Kb F (iotaF b)) =
        algebraMap Kb F (iotaF b) := by
      show (frobeniusEquiv F p) _ = _
      rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ← map_pow, hb]
    rw [← C_comm_of_fixed hfix R, mul_assoc, hRR', mul_one]
  have hcpoly : ∀ a : Polynomial Fq, (∀ k, a.coeff k ^ p = a.coeff k) →
      c (E (psiSkew p w ψj a)) = E (ι (a.eval₂ f xz)) := by
    intro a ha
    rw [psiSkew_eval p w hq, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hev, Polynomial.hom_eval₂,
      hxz]
    have hcx : c (E (psiSkew p w ψj Polynomial.X)) = E x := hx
    rw [hcx, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RingHom.comp_apply]
    congr 1
    exact hcC _ (ha k)
  have hfixadd : ∀ a b : Polynomial Fq, (∀ k, a.coeff k ^ p = a.coeff k) →
      (∀ k, b.coeff k ^ p = b.coeff k) → ∀ k, (a + b).coeff k ^ p = (a + b).coeff k := by
    intro a b ha hb k
    rw [Polynomial.coeff_add, add_pow_char, ha, hb]
  -- the comparison for `A = d + n'`
  set bi := Ni.factorization p
  set bj := Nj.factorization p
  have key : ∀ n' : Polynomial Fq,
      d + n' ∈ ({d + n, d + Polynomial.X * n} : Set (Polynomial Fq)) → n' ≠ 0 →
      n'.natDegree < d.natDegree → (∀ k, n'.coeff k ^ p = n'.coeff k) →
      ∀ Dx' DΦ' : Subring.center D, d.eval₂ f xz * Dx' = 1 → d.eval₂ f Φz * DΦ' = 1 →
      (n'.eval₂ f xz * Dx') ^ p ^ bj = (n'.eval₂ f Φz * DΦ') ^ p ^ bi := by
    intro n' hA' hn' hdeg' hn'p Dx' DΦ' hDx' hDΦ'
    obtain ⟨γ, hγ0, hl⟩ := hA (d + n') hA'
    obtain ⟨εi, hεiD, hεic, ⟨ki, hki, hεik⟩, heqi⟩ := hl i Ni (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨εj, hεjD, hεjc, ⟨kj, hkj, hεjk⟩, heqj⟩ := hl j Nj (Or.inr ⟨rfl, rfl⟩)
    have hρi : rho p w (Zc (G.cd.cls i)) γ 0 ∈ D :=
      rho_mem_frakD p w hq _ K K'' hKK (hK.2.2 _) _ (hZc _) γ (weil0_fix hγ0)
    have hρj : rho p w (Zc (G.cd.cls j)) γ 0 ∈ frakD p w ψj :=
      rho_mem_frakD p w hq _ K K'' hKK (hK.2.2 _) _ (hZc _) γ (weil0_fix hγ0)
    have e2 := heqi ⟨_, hρi⟩ rfl
    have e1 := heqj ⟨_, hρj⟩ rfl
    have hRρ : R * E (rho p w (Zc (G.cd.cls j)) γ 0) * R' = E (rho p w (Zc (G.cd.cls i)) γ 0) := by
      rw [hcomm γ hγ0, mul_assoc, hRR', mul_one]
    have hnm := hnorm ⟨_, hρj⟩ ⟨_, hρi⟩ hRρ
    set nm := Algebra.norm (Subring.center D) (⟨_, hρi⟩ : D)
    obtain ⟨ε', hε'D, hε'⟩ := hD εj hεjD
    have hε'c : ∀ y ∈ D, ε' * y = y * ε' :=
      conj_central p w F hw _ _ R R' hRR' hR'R (by simpa only [embedL_eq p w F hw] using hD')
        hεjc (by simpa only [embedL_eq p w F hw] using hε')
    obtain ⟨ε'z, hε'z⟩ := mkZ ε' hε'D hε'c
    obtain ⟨εiz, hεiz⟩ := mkZ εi hεiD hεic
    have hdA : ∀ k, (d + n').coeff k ^ p = (d + n').coeff k := hfixadd d n' hdp hn'p
    -- the `μ`-equation transported by `c`
    have h1 : nm * d.eval₂ f xz ^ Nj = ε'z * (d.eval₂ f xz + n'.eval₂ f xz) ^ Nj := by
      apply hι; apply embRing_injective p w F hw
      have := congrArg (fun y => c (E y)) e1
      simp only [map_mul, map_pow] at this
      rw [hcpoly d hdp, hcpoly _ hdA] at this
      rw [← Polynomial.eval₂_add]
      simp only [map_mul, map_pow]
      rw [hιcoe nm, ← hnm, hε'z, ← hε']
      exact this
    have h2 : nm * d.eval₂ f Φz ^ Ni = εiz * (d.eval₂ f Φz + n'.eval₂ f Φz) ^ Ni := by
      apply hι
      rw [← Polynomial.eval₂_add]
      simp only [map_mul, map_pow]
      rw [hev, hev, hΦz, ← psiSkew_eval p w hq, ← psiSkew_eval p w hq, hεiz, hιcoe]
      exact e2
    have hε'k : ε'z ^ kj = 1 := by
      apply hι; apply embRing_injective p w F hw
      rw [map_pow, map_pow, hε'z, ← hε', map_one, map_one]
      have := conj_pow R R' (E εj) hRR' hR'R kj
      rw [← this, ← map_pow, hεjk, map_one, mul_one, hRR']
    have hεik' : εiz ^ ki = 1 := by
      apply hι; rw [map_pow, hεiz, hεik, map_one]
    have hdeg'' : (n'.natDegree : ℤ) < d.natDegree := by exact_mod_cast hdeg'
    exact SkewLaurent.ratio_comparison p ι hι hinv nm εiz ε'z (d.eval₂ f xz) (n'.eval₂ f xz)
      (d.eval₂ f Φz) (n'.eval₂ f Φz) _ _ _ _ (hevT xz _ hrj hxT d hd0) (hevT xz _ hrj hxT n' hn')
      (hevT Φz _ hri hΦT d hd0) (hevT Φz _ hri hΦT n' hn') Ni Nj ψi.r ψj.r
      ((d.natDegree : ℤ) - n'.natDegree) (by omega) hri hrj hNi hNj (by ring) (by ring) hN
      ki kj hki hkj hεik' hε'k h1 h2 Dx' DΦ' hDx' hDΦ'
  -- both values of `A`
  have hdeg1 : n.natDegree < d.natDegree := by omega
  have hXn0 : Polynomial.X * n ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hn0
  have hdeg2 : (Polynomial.X * n).natDegree < d.natDegree := by
    rw [Polynomial.natDegree_X_mul hn0]; omega
  have hXnp : ∀ k, (Polynomial.X * n).coeff k ^ p = (Polynomial.X * n).coeff k := by
    intro k
    cases k with
    | zero => rw [Polynomial.coeff_X_mul_zero, zero_pow hp.ne_zero]
    | succ k => rw [Polynomial.coeff_X_mul, hnp]
  have hdx0 : d.eval₂ f xz ≠ 0 := fun h => (hevT xz _ hrj hxT d hd0).ne_zero (by rw [h, map_zero])
  have hdΦ0 : d.eval₂ f Φz ≠ 0 := fun h => (hevT Φz _ hri hΦT d hd0).ne_zero (by rw [h, map_zero])
  obtain ⟨Dx', hDx'⟩ := hinv _ hdx0
  obtain ⟨DΦ', hDΦ'⟩ := hinv _ hdΦ0
  have k1 := key n (Set.mem_insert _ _) hn0 hdeg1 hnp Dx' DΦ' hDx' hDΦ'
  have k2 := key (Polynomial.X * n) (Set.mem_insert_of_mem _ rfl) hXn0 hdeg2 hXnp Dx' DΦ' hDx'
    hDΦ'
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_X,
    mul_assoc, mul_assoc, mul_pow xz, mul_pow Φz, k1] at k2
  have hQ : (n.eval₂ f Φz * DΦ') ^ p ^ bi ≠ 0 := by
    refine pow_ne_zero _ (mul_ne_zero (fun h => (hevT Φz _ hri hΦT n hn0).ne_zero (by rw [h, map_zero]))
      (fun h => by
        rw [h, mul_zero] at hDΦ'
        have := congrArg ι hDΦ'
        rw [map_zero, map_one] at this
        exact skew_one_ne_zero this.symm))
  have hxΦ := mul_right_cancel₀ hQ k2
  refine ⟨bi, bj, ?_⟩
  rw [map_pow, conj_pow R R' _ hRR' hR'R, hx, ← hxz, ← map_pow, ← map_pow, hxΦ, map_pow, hΦz,
    map_pow]

/-! ### Helpers for `no_twist` (opus-zpl-s9p)

Endomorphisms as a ring hom `endHom : ∂End ψ → k̄((τ^{-1}))` with values in the centre `ZD` of
`𝔇_ψ`; the separability step `exists_pow_eq` (`E = k E^p`); the degree argument `no_twist_core`
from the closure clause of `H_ZywinaNorm` (centre part of Zywina Lemma 2.2(ii)). -/

section NoTwist

open ZilberPinkLowDim.Infra.EndoDegree

section NoTwistHelpers

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

theorem endOf_spec' {d : Kb} (hd : d ∈ endDiffs ψ) :
    IsMorphG ψ ψ (endOf ψ d) ∧ endOf ψ d 0 = d := by
  obtain ⟨e, he, h0⟩ := hd
  exact Classical.epsilon_spec (p := fun e : ℕ → Kb => IsMorphG ψ ψ e ∧ e 0 = d) ⟨e, he, h0⟩

theorem endOf_eq' {e : ℕ → Kb} (he : IsMorphG ψ ψ e) : endOf ψ (e 0) = e :=
  morph_eq_of_diff ψ (endOf_spec' ψ ⟨e, he, rfl⟩).1 he (endOf_spec' ψ ⟨e, he, rfl⟩).2

theorem addSkew_add' {a b : ℕ → Kb} (ha : ∃ N, ∀ i, N < i → a i = 0)
    (hb : ∃ N, ∀ i, N < i → b i = 0) :
    addSkew (Kb := Kb) p w (a + b) = addSkew p w a + addSkew p w b := by
  obtain ⟨Na, hNa⟩ := ha
  obtain ⟨Nb, hNb⟩ := hb
  ext m
  rw [coeff_add, addSkew_coeff p w ⟨Na + Nb, fun i hi => by
      simp [hNa i (by omega), hNb i (by omega)]⟩, addSkew_coeff p w ⟨Na, hNa⟩,
    addSkew_coeff p w ⟨Nb, hNb⟩]
  simp only [twOfAdd, Pi.add_apply]
  split_ifs <;> simp

theorem addSkew_zero' : addSkew (Kb := Kb) p w (0 : ℕ → Kb) = 0 := by
  ext m
  rw [addSkew_coeff p w (e := (0 : ℕ → Kb)) ⟨0, fun _ _ => rfl⟩]
  simp only [twOfAdd, Pi.zero_apply, coeff_zero]
  split_ifs <;> rfl

theorem addSkew_addIdG' : addSkew (Kb := Kb) p w (addIdG : ℕ → Kb) = 1 := by
  ext m
  rw [addSkew_coeff p w ⟨0, fun i hi => by simp [addIdG]; omega⟩, coeff_one]
  simp only [twOfAdd, addIdG]
  by_cases h0 : m = 0
  · subst h0; simp
  · rw [if_neg h0]
    split_ifs with h1 h2
    · omega
    · rfl
    · rfl

/-- Endomorphisms commute in `k̄((τ^{-1}))` (their differentials commute). -/
theorem endo_comm' (hq : Fintype.card Fq = p ^ w) {e e' : ℕ → Kb} (he : IsMorphG ψ ψ e)
    (he' : IsMorphG ψ ψ e') :
    addSkew p w e * addSkew p w e' = addSkew p w e' * addSkew p w e := by
  rw [← addSkew_addCompG p w hq (endo_fin he).choose_spec (endo_fin he').choose_spec,
    ← addSkew_addCompG p w hq (endo_fin he').choose_spec (endo_fin he).choose_spec,
    morph_eq_of_diff ψ (isMorphG_addCompG_self ψ he he') (isMorphG_addCompG_self ψ he' he)
      (by simp [addCompG, mul_comm])]

/-- `∂e ↦ e ∈ k̄((τ^{-1}))` as a ring homomorphism on the ring of differentials. -/
def endHom (hq : Fintype.card Fq = p ^ w) : endDiffSubring ψ hs →+* Lk (Kb := Kb) p w where
  toFun d := addSkew p w (endOf ψ d)
  map_one' := by
    show addSkew p w (endOf ψ 1) = 1
    have h := endOf_eq' ψ (isMorphG_addIdG_self ψ hs)
    rw [show (addIdG : ℕ → Kb) 0 = 1 by simp [addIdG]] at h
    rw [h, addSkew_addIdG']
  map_mul' d d' := by
    obtain ⟨he, h0⟩ := endOf_spec' ψ d.2
    obtain ⟨he', h0'⟩ := endOf_spec' ψ d'.2
    have hc := endOf_eq' ψ (isMorphG_addCompG_self ψ he he')
    rw [show addCompG (Fintype.card Fq) (endOf ψ d) (endOf ψ d') 0 = d * d' by
      simp [addCompG, h0, h0']] at hc
    show addSkew p w (endOf ψ ((d : Kb) * d')) = _
    rw [hc, addSkew_addCompG p w hq (endo_fin he).choose_spec (endo_fin he').choose_spec]
  map_zero' := by
    show addSkew p w (endOf ψ 0) = 0
    have h := endOf_eq' ψ (isMorphG_zero_self ψ hs)
    rw [Pi.zero_apply] at h
    rw [h, addSkew_zero']
  map_add' d d' := by
    obtain ⟨he, h0⟩ := endOf_spec' ψ d.2
    obtain ⟨he', h0'⟩ := endOf_spec' ψ d'.2
    have hc := endOf_eq' ψ (isMorphG_add he he')
    rw [show (endOf ψ d + endOf ψ d') 0 = d + d' by simp [h0, h0']] at hc
    show addSkew p w (endOf ψ ((d : Kb) + d')) = _
    rw [hc, addSkew_add' p w (endo_fin he) (endo_fin he')]

theorem endHom_apply (hq : Fintype.card Fq = p ^ w) (d : endDiffSubring ψ hs) :
    endHom p w ψ hs hq d = addSkew p w (endOf ψ d) := rfl

theorem endHom_coeff_zero (hq : Fintype.card Fq = p ^ w) (d : endDiffSubring ψ hs) :
    (endHom p w ψ hs hq d).coeff 0 = d := by
  obtain ⟨he, h0⟩ := endOf_spec' ψ d.2
  rw [endHom_apply, addSkew_coeff p w (endo_fin he), twOfAdd, if_pos le_rfl]
  exact h0

theorem endHom_injective (hq : Fintype.card Fq = p ^ w) :
    Function.Injective (endHom p w ψ hs hq) := by
  intro d d' h
  apply Subtype.ext
  rw [← endHom_coeff_zero p w ψ hs hq d, ← endHom_coeff_zero p w ψ hs hq d', h]

theorem endHom_polyD (hq : Fintype.card Fq = p ^ w) (a : Polynomial Fq) :
    endHom p w ψ hs hq (polyD ψ hs a) = psiSkew p w ψ a := by
  have h := endOf_eq' ψ (SubmoduleLinear.isMorphG_phiAG ψ hs a)
  have h0 : phiAG ψ a 0 = (polyD ψ hs a : Kb) := Invariant.phiAG_zero ψ a
  rw [h0] at h
  rw [endHom_apply]
  erw [h]
  rfl

theorem endHom_mem_frakD (hq : Fintype.card Fq = p ^ w) (d : endDiffSubring ψ hs) :
    endHom p w ψ hs hq d ∈ frakD p w ψ := by
  rw [frakD, Subring.mem_centralizer_iff]
  rintro g ⟨e, he, rfl⟩
  exact endo_comm' p w ψ hq he (endOf_spec' ψ d.2).1

theorem endHom_central (hq : Fintype.card Fq = p ^ w) (d : endDiffSubring ψ hs) :
    ∀ y ∈ frakD p w ψ, endHom p w ψ hs hq d * y = y * endHom p w ψ hs hq d := by
  intro y hy
  rw [frakD, Subring.mem_centralizer_iff] at hy
  show addSkew p w (endOf ψ d) * y = y * addSkew p w (endOf ψ d)
  exact hy _ ⟨_, (endOf_spec' ψ d.2).1, rfl⟩

/-- The centre `Z(𝔇_ψ)`. -/
abbrev ZD : Subring (frakD p w ψ) := Subring.center (frakD p w ψ)

theorem mem_ZD_iff (z : frakD p w ψ) :
    z ∈ ZD p w ψ ↔ ∀ y ∈ frakD p w ψ, (z : Lk (Kb := Kb) p w) * y = y * z := by
  rw [Subring.mem_center_iff]
  constructor
  · intro h y hy
    exact (congrArg Subtype.val (h ⟨y, hy⟩)).symm
  · intro h g
    exact Subtype.ext (h g g.2).symm

/-- `∂e ↦ e` with values in the centre `Z(𝔇_ψ)`. -/
def endHomZ (hq : Fintype.card Fq = p ^ w) : endDiffSubring ψ hs →+* ZD p w ψ :=
  ((endHom p w ψ hs hq).codRestrict (frakD p w ψ) (endHom_mem_frakD p w ψ hs hq)).codRestrict
    (ZD p w ψ) (fun d => (mem_ZD_iff p w ψ _).2 (endHom_central p w ψ hs hq d))

theorem endHomZ_coe (hq : Fintype.card Fq = p ^ w) (d : endDiffSubring ψ hs) :
    (((endHomZ p w ψ hs hq d : ZD p w ψ) : frakD p w ψ) : Lk (Kb := Kb) p w) =
      endHom p w ψ hs hq d := rfl

instance charP_ZD : CharP (ZD p w ψ) p :=
  RingHom.charP ((frakD p w ψ).subtype.comp (ZD p w ψ).subtype)
    (fun a b h => Subtype.ext (Subtype.ext h)) p

/-- Nonzero central elements are invertible in the centre. -/
theorem ZD_inv {z : ZD p w ψ} (hz : z ≠ 0) : ∃ z' : ZD p w ψ, z * z' = 1 := by
  have hz0 : ((z : frakD p w ψ) : Lk (Kb := Kb) p w) ≠ 0 := fun h => hz (Subtype.ext (Subtype.ext h))
  obtain ⟨g, h1, h2⟩ := skew_inv hz0
  have hgD : g ∈ frakD p w ψ := mem_centralizer_of_inv (z : frakD p w ψ).2 h1 h2
  have hzc := (mem_ZD_iff p w ψ _).1 z.2
  have hgc : ∀ y ∈ frakD p w ψ, g * y = y * g := by
    intro y hy
    calc g * y = g * y * ((z : frakD p w ψ) * g) := by rw [h1, mul_one]
      _ = g * (y * (z : frakD p w ψ)) * g := by simp only [mul_assoc]
      _ = g * ((z : frakD p w ψ) * y) * g := by rw [hzc y hy]
      _ = y * g := by rw [← mul_assoc g, h2, one_mul]
  refine ⟨⟨⟨g, hgD⟩, (mem_ZD_iff p w ψ _).2 hgc⟩, ?_⟩
  exact Subtype.ext (Subtype.ext h1)

theorem charP_Fq' (K' : Type*) [Field K'] [Algebra (RatFunc Fq) K'] [CharP K' p] : CharP Fq p :=
  RingHom.charP ((algebraMap (RatFunc Fq) K').comp (algebraMap Fq (RatFunc Fq)))
    (RingHom.injective _) p

/-- With a central `x`, `x^p = Φ`, every `ψ_a` is a `p`-th power in the centre:
`ψ_a = (a^{(1/p)}(x))^p`, `a^{(1/p)}` with coefficients `c^{1/p}`. -/
theorem polyD_eq_pow [CharP Fq p] (hq : Fintype.card Fq = p ^ w) (x : ZD p w ψ)
    (hx : ((x : frakD p w ψ) : Lk (Kb := Kb) p w) ^ p = psiSkew p w ψ Polynomial.X)
    (a : Polynomial Fq) :
    endHomZ p w ψ hs hq (polyD ψ hs a) =
      (Polynomial.eval₂RingHom ((endHomZ p w ψ hs hq).comp ((polyD ψ hs).comp Polynomial.C)) x
        (a.map ((frobeniusEquiv Fq p).symm : Fq →+* Fq))) ^ p := by
  set hx' := Polynomial.eval₂RingHom ((endHomZ p w ψ hs hq).comp ((polyD ψ hs).comp
    Polynomial.C)) x with hx'def
  have hext : (endHomZ p w ψ hs hq).comp (polyD ψ hs) =
      hx'.comp (Polynomial.expand Fq p : Polynomial Fq →ₐ[Fq] Polynomial Fq).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [hx'def]
    · apply Subtype.ext; apply Subtype.ext
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.expand_X, map_pow, hx'def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rw [endHomZ_coe, endHom_polyD]
      simp only [SubmonoidClass.coe_pow]
      exact hx.symm
  have h1 := congrArg (fun f : Polynomial Fq →+* ZD p w ψ => f a) hext
  simp only [RingHom.comp_apply] at h1
  rw [h1, ← map_pow]
  congr 1
  rw [← Polynomial.map_frobenius_expand, Polynomial.map_expand, Polynomial.map_map,
    frobenius_comp_frobeniusEquiv_symm, Polynomial.map_id]
  rfl

end NoTwistHelpers

section NoTwistTop

variable {K : Type*} [Field K] {s : RingAut K}

theorem top_mul_exact' {f g : SkewLaurent s} {a b : ℤ}
    (hfa : f.coeff a ≠ 0) (hf : ∀ k, a < k → f.coeff k = 0) (hgb : g.coeff b ≠ 0)
    (hg : ∀ k, b < k → g.coeff k = 0) :
    (f * g).coeff (a + b) ≠ 0 ∧ ∀ k, a + b < k → (f * g).coeff k = 0 := by
  refine ⟨?_, fun k hk => SkewLaurent.OrdGe.mul (a := -a) (b := -b) (fun k hk => hf k (by omega))
    (fun k hk => hg k (by omega)) k (by omega)⟩
  rw [SkewLaurent.coeff_mul_top f g hf hg]
  exact mul_ne_zero hfa fun h => hgb ((s ^ a).injective (by rw [h, map_zero]))

theorem top_unique' {f : SkewLaurent s} {a b : ℤ}
    (ha : f.coeff a ≠ 0) (hfa : ∀ k, a < k → f.coeff k = 0) (hb : f.coeff b ≠ 0)
    (hfb : ∀ k, b < k → f.coeff k = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hfa b h) hb
  · exact h
  · exact absurd (hfb a h) ha

theorem top_pow' {f : SkewLaurent s} {a : ℤ} (ha : f.coeff a ≠ 0)
    (hfa : ∀ k, a < k → f.coeff k = 0) (n : ℕ) :
    (f ^ n).coeff (n * a) ≠ 0 ∧ ∀ k, n * a < k → (f ^ n).coeff k = 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, coeff_one]
    exact ⟨by simp, fun k hk => if_neg (by omega)⟩
  | succ n ih =>
    rw [pow_succ, show ((n + 1 : ℕ) : ℤ) * a = n * a + a by push_cast; ring]
    exact top_mul_exact' ih.1 ih.2 ha hfa

/-- A two-sided inverse of a series of exact degree `a` has exact degree `-a`. -/
theorem top_inv' {f g : SkewLaurent s} {a : ℤ} (ha : f.coeff a ≠ 0)
    (hfa : ∀ k, a < k → f.coeff k = 0) (hfg : f * g = 1) :
    g.coeff (-a) ≠ 0 ∧ ∀ k, -a < k → g.coeff k = 0 := by
  have hord : OrdGe a g := ordGe_of_mul_eq_one ha hfa hfg
  refine ⟨?_, fun k hk => hord k hk⟩
  have := coeff_mul_top f g hfa (fun k hk => hord k hk)
  rw [hfg, add_neg_cancel] at this
  simp only [coeff_one, ite_true] at this
  intro h
  rw [h, map_zero, mul_zero] at this
  exact one_ne_zero this

theorem ne_zero_of_top {f : SkewLaurent s} {a : ℤ} (ha : f.coeff a ≠ 0) : f ≠ 0 := by
  rintro rfl; exact ha rfl

end NoTwistTop

section NoTwistMain

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

/-- The `τ^{-1}`-adic closure clause of `H_ZywinaNorm` (centre part of Zywina Lemma 2.2(ii)):
the degree of a nonzero central element is a difference of degrees of endomorphisms. -/
theorem central_top_diff
    (hcl : ∀ z ∈ frakD p w ψ, (∀ y ∈ frakD p w ψ, z * y = y * z) → ∀ N : ℤ, ∃ f g : ℕ → Kb,
      IsMorphG ψ ψ f ∧ IsMorphG ψ ψ g ∧ g ≠ 0 ∧
      SkewLaurent.OrdGe N (z - addSkew p w f * Ring.inverse (addSkew p w g)))
    {z : Lk (Kb := Kb) p w} (hzD : z ∈ frakD p w ψ) (hzc : ∀ y ∈ frakD p w ψ, z * y = y * z)
    {a : ℤ} (ha : z.coeff a ≠ 0) (hat : ∀ k, a < k → z.coeff k = 0) :
    ∃ (f g : ℕ → Kb) (a1 a2 : ℤ), IsMorphG ψ ψ f ∧ IsMorphG ψ ψ g ∧
      (addSkew p w f).coeff a1 ≠ 0 ∧ (∀ k, a1 < k → (addSkew p w f).coeff k = 0) ∧
      (addSkew p w g).coeff a2 ≠ 0 ∧ (∀ k, a2 < k → (addSkew p w g).coeff k = 0) ∧
      a = a1 - a2 := by
  obtain ⟨f, g, hf, hg, hg0, hord⟩ := hcl z hzD hzc (-a + 1)
  have hG0 : addSkew p w g ≠ 0 := by
    intro h
    apply hg0
    funext i
    have := congrArg (fun F : Lk (Kb := Kb) p w => F.coeff i) h
    simp only [addSkew_coeff p w (endo_fin hg), coeff_zero, Pi.zero_apply, twOfAdd] at this
    simpa using this
  obtain ⟨G', h1, h2⟩ := skew_inv hG0
  rw [ring_inverse_eq h1 h2] at hord
  obtain ⟨a2, ha2, ha2t⟩ := exists_top' hG0
  obtain ⟨hG'1, hG'2⟩ := top_inv' ha2 ha2t h1
  have hu : ∀ k, a ≤ k → (addSkew p w f * G').coeff k = z.coeff k := by
    intro k hk
    have := hord k (by omega)
    rw [coeff_sub, Pi.sub_apply, sub_eq_zero] at this
    exact this.symm
  have hF0 : addSkew p w f ≠ 0 := by
    intro h
    apply ha
    rw [← hu a le_rfl, h, zero_mul]
    rfl
  obtain ⟨a1, ha1, ha1t⟩ := exists_top' hF0
  obtain ⟨hu1, hu2⟩ := top_mul_exact' ha1 ha1t hG'1 hG'2
  have heq : a = a1 + -a2 := top_unique' (by rw [hu a le_rfl]; exact ha)
    (fun k hk => by rw [hu k hk.le]; exact hat k hk) hu1 hu2
  exact ⟨f, g, a1, a2, hf, hg, ha1, ha1t, ha2, ha2t, by omega⟩

include hs in
/-- `E_ψ` is spanned over `k` by the differentials of endomorphisms. -/
theorem span_endDiffs : Submodule.span (RatFunc Fq) (Set.range (fun d : endDiffs ψ =>
    (⟨d.1, IntermediateField.subset_adjoin _ _ d.2⟩ : endField ψ))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin (RatFunc Fq) (endDiffs ψ)) := by
    have : x ∈ (endField ψ).toSubalgebra := hx
    rwa [endField, IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)] at this
  rw [Algebra.adjoin_eq_span] at hx'
  have hcl : (Submonoid.closure (endDiffs ψ) : Set Kb) = endDiffs ψ :=
    congrArg (fun S : Submonoid Kb => (S : Set Kb))
      (Submonoid.closure_eq (endDiffSubring ψ hs).toSubmonoid)
  rw [hcl] at hx'
  have hmap : Submodule.span (RatFunc Fq) (endDiffs ψ) =
      (Submodule.span (RatFunc Fq) (Set.range (fun d : endDiffs ψ =>
        (⟨d.1, IntermediateField.subset_adjoin _ _ d.2⟩ : endField ψ)))).map
          (endField ψ).val.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext y
    simp
  rw [hmap] at hx'
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 hx'
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← this]

/-- **Separability step.** With a central `p`-th root `x` of `Φ` and `E_ψ/k` separable, every
endomorphism becomes a `p`-th power in `Z(𝔇_ψ)` after multiplying by a nonzero `ψ_b`:
`E = k E^p` (`Field.span_map_pow_expChar_pow_eq_top_of_isSeparable`), and `ψ_a = (a^{(1/p)}(x))^p`. -/
theorem exists_pow_eq [CharP Fq p] (hq : Fintype.card Fq = p ^ w)
    [Algebra.IsSeparable (RatFunc Fq) (endField ψ)] (x : ZD p w ψ)
    (hx : ((x : frakD p w ψ) : Lk (Kb := Kb) p w) ^ p = psiSkew p w ψ Polynomial.X)
    (d : endDiffSubring ψ hs) :
    ∃ b : Polynomial Fq, b ≠ 0 ∧ ∃ y : ZD p w ψ,
      endHomZ p w ψ hs hq (polyD ψ hs b) * endHomZ p w ψ hs hq d = y ^ p := by
  classical
  haveI : CharP (RatFunc Fq) p :=
    RingHom.charP (algebraMap (RatFunc Fq) Kb) (RingHom.injective _) p
  haveI : ExpChar (RatFunc Fq) p := ExpChar.prime Fact.out
  have hsp := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (span_endDiffs ψ hs)
  have hd : (⟨d.1, IntermediateField.subset_adjoin _ _ d.2⟩ : endField ψ) ∈
      Submodule.span (RatFunc Fq) (Set.range (fun i : endDiffs ψ =>
        (⟨i.1, IntermediateField.subset_adjoin _ _ i.2⟩ : endField ψ) ^ p ^ 1)) := by
    rw [hsp]; trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hd
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (Polynomial Fq))
    c.support c
  have hb' : ∀ i ∈ c.support, ∃ r : Polynomial Fq,
      algebraMap (Polynomial Fq) (RatFunc Fq) r = (b : Polynomial Fq) • c i :=
    fun i hi => RingHom.mem_rangeS.1 (hb i hi)
  choose! n hn using hb'
  have hKb : polyToK (Fq := Fq) (Kb := Kb) b * (d : Kb) =
      ∑ i ∈ c.support, polyToK (Fq := Fq) (Kb := Kb) (n i) * ((i : Kb)) ^ p := by
    have h := congrArg (fun y : endField ψ => (y : Kb)) hc
    simp only [Finsupp.sum, pow_one] at h
    rw [← h]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    congr 1
    simp only [polyToK, RingHom.comp_apply]
    rw [hn i hi, Algebra.smul_def, map_mul]
  have hR : polyD ψ hs b * d =
      ∑ i ∈ c.support, polyD ψ hs (n i) * (⟨i.1, i.2⟩ : endDiffSubring ψ hs) ^ p := by
    apply Subtype.ext
    push_cast
    exact hKb
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, ∑ i ∈ c.support,
    Polynomial.eval₂RingHom ((endHomZ p w ψ hs hq).comp ((polyD ψ hs).comp Polynomial.C)) x
      ((n i).map ((frobeniusEquiv Fq p).symm : Fq →+* Fq)) *
      endHomZ p w ψ hs hq ⟨i.1, i.2⟩, ?_⟩
  rw [← map_mul, hR, map_sum, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, polyD_eq_pow p w ψ hs hq x hx, mul_pow]

/-- The coercion `Z(𝔇_ψ) → k̄((τ^{-1}))` as a ring homomorphism. -/
abbrev ZDval : ZD p w ψ →+* Lk (Kb := Kb) p w := (frakD p w ψ).subtype.comp (ZD p w ψ).subtype

include hs in
/-- **No twist, core.** Under the closure clause of `H_ZywinaNorm` and `E_ψ/k` separable, `Φ`
has no `p`-th root in `Z(𝔇_ψ)`. Proof: let `Γ` be the set of degree differences
`deg ψ_f - deg ψ_g`; every nonzero central element has degree in `Γ` (closure clause); pick
`c ∈ Γ ∖ {0}` of least absolute value; by the separability step both degrees are `p` times degrees
of central elements, so `c = p δ` with `δ ∈ Γ ∖ {0}` of smaller absolute value. -/
theorem no_twist_core (hq : Fintype.card Fq = p ^ w)
    [Algebra.IsSeparable (RatFunc Fq) (endField ψ)]
    (hcl : ∀ z ∈ frakD p w ψ, (∀ y ∈ frakD p w ψ, z * y = y * z) → ∀ N : ℤ, ∃ f g : ℕ → Kb,
      IsMorphG ψ ψ f ∧ IsMorphG ψ ψ g ∧ g ≠ 0 ∧
      SkewLaurent.OrdGe N (z - addSkew p w f * Ring.inverse (addSkew p w g))) :
    ¬ ∃ x ∈ frakD p w ψ, (∀ y ∈ frakD p w ψ, x * y = y * x) ∧
      x ^ p = psiSkew p w ψ Polynomial.X := by
  classical
  rintro ⟨x0, hx0D, hx0c, hx0⟩
  haveI := charP_Fq' (Fq := Fq) p Kb
  set x : ZD p w ψ := ⟨⟨x0, hx0D⟩, (mem_ZD_iff p w ψ _).2 hx0c⟩ with hxdef
  have hx : ((x : frakD p w ψ) : Lk (Kb := Kb) p w) ^ p = psiSkew p w ψ Polynomial.X := hx0
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- the degree differences
  let Γ : ℤ → Prop := fun c => ∃ (f g : ℕ → Kb) (a1 a2 : ℤ), IsMorphG ψ ψ f ∧ IsMorphG ψ ψ g ∧
    (addSkew p w f).coeff a1 ≠ 0 ∧ (∀ k, a1 < k → (addSkew p w f).coeff k = 0) ∧
    (addSkew p w g).coeff a2 ≠ 0 ∧ (∀ k, a2 < k → (addSkew p w g).coeff k = 0) ∧ c = a1 - a2
  have hΓr : Γ ψ.r := ⟨ψ.phiCoeffsG, addIdG, ψ.r, 0, isMorphG_phi ψ hs,
    isMorphG_addIdG_self ψ hs, by rw [phi_coeff_r]; exact ψ.κ_top, phi_coeff_gt p w ψ,
    by rw [addSkew_addIdG', coeff_one]; simp,
    fun k hk => by rw [addSkew_addIdG', coeff_one]; exact if_neg (by omega), by ring⟩
  have hex : ∃ n : ℕ, ∃ c, Γ c ∧ c ≠ 0 ∧ c.natAbs = n :=
    ⟨_, _, hΓr, by exact_mod_cast ψ.r_pos.ne', rfl⟩
  obtain ⟨c, hc, hc0, hcn⟩ := Nat.find_spec hex
  obtain ⟨f, g, a1, a2, hf, hg, ha1, ha1t, ha2, ha2t, hca⟩ := hc
  -- each endomorphism: `M^p ψ_e = Y^p` in the centre
  have key : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ a : ℤ, (addSkew p w e).coeff a ≠ 0 →
      (∀ k, a < k → (addSkew p w e).coeff k = 0) →
      ∃ (Y M : ZD p w ψ) (s t : ℤ), (ZDval p w ψ Y).coeff s ≠ 0 ∧
        (∀ k, s < k → (ZDval p w ψ Y).coeff k = 0) ∧ (ZDval p w ψ M).coeff t ≠ 0 ∧
        (∀ k, t < k → (ZDval p w ψ M).coeff k = 0) ∧ p * t + a = p * s := by
    intro e he a hea heat
    set d : endDiffSubring ψ hs := ⟨e 0, ⟨e, he, rfl⟩⟩
    have hdv : ZDval p w ψ (endHomZ p w ψ hs hq d) = addSkew p w e := by
      show addSkew p w (endOf ψ (e 0)) = _
      rw [endOf_eq' ψ he]
    obtain ⟨b, hb0, Y, hY⟩ := exists_pow_eq p w ψ hs hq x hx d
    rw [polyD_eq_pow p w ψ hs hq x hx] at hY
    set M := Polynomial.eval₂RingHom ((endHomZ p w ψ hs hq).comp ((polyD ψ hs).comp
      Polynomial.C)) x (b.map ((frobeniusEquiv Fq p).symm : Fq →+* Fq))
    have hYv := congrArg (ZDval p w ψ) hY
    rw [map_mul, map_pow, map_pow, hdv] at hYv
    have hM0 : ZDval p w ψ M ≠ 0 := by
      intro h0
      have h1 : ZDval p w ψ (endHomZ p w ψ hs hq (polyD ψ hs b)) = 0 := by
        rw [polyD_eq_pow p w ψ hs hq x hx, map_pow, h0, zero_pow (by omega)]
      have h2 : (endHom p w ψ hs hq (polyD ψ hs b)).coeff 0 = 0 := by
        have := congrArg (fun F : Lk (Kb := Kb) p w => F.coeff 0) h1
        exact this
      rw [endHom_coeff_zero] at h2
      apply hb0
      have h3 : polyToK (Fq := Fq) (Kb := Kb) b = 0 := h2
      simp only [polyToK, RingHom.comp_apply, map_eq_zero_iff _ (RingHom.injective _)] at h3
      exact (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)) (by rw [h3, map_zero])
    obtain ⟨t, ht, htt⟩ := exists_top' hM0
    obtain ⟨hl1, hl2⟩ := top_mul_exact' (top_pow' ht htt p).1 (top_pow' ht htt p).2 hea heat
    rw [hYv] at hl1 hl2
    have hY0 : ZDval p w ψ Y ≠ 0 := by
      intro h0; rw [h0, zero_pow (by omega)] at hl1; exact hl1 rfl
    obtain ⟨s, hs', hst⟩ := exists_top' hY0
    obtain ⟨hr1, hr2⟩ := top_pow' hs' hst p
    exact ⟨Y, M, s, t, hs', hst, ht, htt, (top_unique' hl1 hl2 hr1 hr2)⟩
  obtain ⟨Y1, M1, s1, t1, hY1, hY1t, hM1, hM1t, h1⟩ := key f hf a1 ha1 ha1t
  obtain ⟨Y2, M2, s2, t2, hY2, hY2t, hM2, hM2t, h2⟩ := key g hg a2 ha2 ha2t
  -- inverses in the centre
  have hinv : ∀ (Z : ZD p w ψ) (t : ℤ), (ZDval p w ψ Z).coeff t ≠ 0 →
      (∀ k, t < k → (ZDval p w ψ Z).coeff k = 0) → ∃ Z' : ZD p w ψ,
        (ZDval p w ψ Z').coeff (-t) ≠ 0 ∧ ∀ k, -t < k → (ZDval p w ψ Z').coeff k = 0 := by
    intro Z t ht htt
    have hZ0 : Z ≠ 0 := by rintro rfl; exact ht (by simp)
    obtain ⟨Z', hZZ'⟩ := ZD_inv p w ψ hZ0
    have := congrArg (ZDval p w ψ) hZZ'
    rw [map_mul, map_one] at this
    exact ⟨Z', top_inv' ht htt this⟩
  obtain ⟨M1', hM1', hM1't⟩ := hinv M1 t1 hM1 hM1t
  obtain ⟨Y2', hY2', hY2't⟩ := hinv Y2 s2 hY2 hY2t
  set W := Y1 * M1' * Y2' * M2 with hW
  obtain ⟨e1, e1'⟩ := top_mul_exact' hY1 hY1t hM1' hM1't
  obtain ⟨e2, e2'⟩ := top_mul_exact' e1 e1' hY2' hY2't
  obtain ⟨e3, e3'⟩ := top_mul_exact' e2 e2' hM2 hM2t
  have hWv : ZDval p w ψ W = ZDval p w ψ Y1 * ZDval p w ψ M1' * ZDval p w ψ Y2' *
      ZDval p w ψ M2 := by simp only [hW, map_mul]
  rw [← hWv] at e3 e3'
  have hWc := (mem_ZD_iff p w ψ _).1 W.2
  obtain ⟨f', g', b1, b2, hf', hg', hb1, hb1t, hb2, hb2t, hδ⟩ :=
    central_top_diff p w ψ hcl (W : frakD p w ψ).2 hWc e3 e3'
  set δ := s1 + -t1 + -s2 + t2 with hδdef
  have hcδ : c = p * δ := by rw [hca, hδdef]; linarith
  have hδ0 : δ ≠ 0 := by rintro h; rw [h, mul_zero] at hcδ; exact hc0 hcδ
  have hΓδ : Γ δ := ⟨f', g', b1, b2, hf', hg', hb1, hb1t, hb2, hb2t, hδ⟩
  have hmin := Nat.find_min' hex ⟨δ, hΓδ, hδ0, rfl⟩
  rw [← hcn, hcδ, Int.natAbs_mul] at hmin
  have hpos : 0 < δ.natAbs := Int.natAbs_pos.2 hδ0
  have : (p : ℤ).natAbs = p := Int.natAbs_natCast p
  rw [this] at hmin
  nlinarith

end NoTwistMain

end NoTwist

/-- **No twist** (`lem:intertwiner`, last paragraph): `Φ = ψ_T` has no `p`-th root in the
centre of `𝔇_ψ`. The centre is `ψ(E_{ψ,∞})` (closure clause of `H_ZywinaNorm`, Zywina
Lemma 2.2(ii)) and `E_ψ/k` is separable (`IsNormalized`: `m = [E:k]_i = 1`); `no_twist_core`
replaces the manuscript's inseparability argument by a degree count (`E = k E^p`). -/
theorem no_twist (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (i : Fin G.n) :
    ¬ ∃ x ∈ frakD p w (G.cd.ψ (G.cd.cls i)), (∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls i)), x * y = y * x) ∧
      x ^ p = psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X := by
  have hs : (G.cd.ψ (G.cd.cls i)).s = 1 := by rw [← hG.2 i]; exact G.s_eq i
  haveI : Algebra.IsSeparable (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) := by
    rw [isSeparable_iff_finInsepDegree_eq_one, ← hG.2 i, ← (G.N i).m_eq]
    exact hG.1 i
  exact no_twist_core p w _ hs hq fun z hzD hzc =>
    ((hZ.2 p w hq _ K hs (hmax _) hK.1 (hK.2.1 _) (hK.2.2 _)).1 z).1 ⟨hzD, hzc⟩

/-- Exact degrees add in a skew Laurent series ring over a field. -/
theorem top_mul_exact {K : Type*} [Field K] {s : RingAut K} {f g : SkewLaurent s} {a b : ℤ}
    (hfa : f.coeff a ≠ 0) (hf : ∀ k, a < k → f.coeff k = 0) (hgb : g.coeff b ≠ 0)
    (hg : ∀ k, b < k → g.coeff k = 0) :
    (f * g).coeff (a + b) ≠ 0 ∧ ∀ k, a + b < k → (f * g).coeff k = 0 := by
  refine ⟨?_, fun k hk => SkewLaurent.OrdGe.mul (a := -a) (b := -b) (fun k hk => hf k (by omega))
    (fun k hk => hg k (by omega)) k (by omega)⟩
  rw [SkewLaurent.coeff_mul_top f g hf hg]
  exact mul_ne_zero hfa fun h => hgb ((s ^ a).injective (by rw [h, map_zero]))

theorem top_unique {K : Type*} [Field K] {s : RingAut K} {f : SkewLaurent s} {a b : ℤ}
    (ha : f.coeff a ≠ 0) (hfa : ∀ k, a < k → f.coeff k = 0) (hb : f.coeff b ≠ 0)
    (hfb : ∀ k, b < k → f.coeff k = 0) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (hfa b h) hb
  · exact h
  · exact absurd (hfb a h) ha

/-- `embRing Φ` has degree exactly `w r` in `τ_0`. -/
theorem emb_phi_top (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (hw : 0 < w) (ψ : DrinfeldData Fq Kb) :
    (embRing p w F hw (psiSkew p w ψ Polynomial.X)).coeff ((w : ℤ) * ψ.r) ≠ 0 ∧
      ∀ k, (w : ℤ) * ψ.r < k → (embRing p w F hw (psiSkew p w ψ Polynomial.X)).coeff k = 0 := by
  have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [psiSkew_X]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [embRing_coeff, if_pos ⟨_, rfl⟩, Int.mul_ediv_cancel_left _ hw', phi_coeff_r]
    exact fun h => ψ.κ_top ((algebraMap Kb F).injective (by rw [h, map_zero]))
  · rw [embRing_coeff]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hw', phi_coeff_gt p w ψ c (by
        by_contra hc; push_neg at hc
        have : (w : ℤ) * c ≤ w * ψ.r := mul_le_mul_of_nonneg_left hc (by positivity)
        omega), map_zero]
    · rfl

section SimDivisor

open ZilberPinkLowDim.Infra.EndoDegree

/-! ### `simultaneous_divisor`: data at good places (`opus-zpl-f9a`) -/

variable (Fq) in
/-- `σ` is a Frobenius element at the place `O ∩ K''` of `K''` with `#κ(O ∩ K'') = q^h`, in the
form of `H_ZywinaNorm`: `σ(O) ⊆ O` and `σ y ≡ y^{q^h}` modulo `𝔪_O`. -/
def IsFrobAt (K'' : IntermediateField (RatFunc Fq) Kb) (O : ValuationSubring Kb) (h : ℕ)
    (σ : Kb ≃ₐ[K''] Kb) : Prop :=
  Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) = Fintype.card Fq ^ h ∧
    ∀ y ∈ O, σ y ∈ O ∧ σ y - y ^ (Fintype.card Fq ^ h) ∈ O.nonunits

/-- `ψ` has good reduction at `O` with integral endomorphisms (the hypotheses of `H_ZywinaNorm`). -/
def IsGoodRedAt (ψ : DrinfeldData Fq Kb) (O : ValuationSubring Kb) : Prop :=
  algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O ∧ (∀ j, ψ.κ j ∈ O) ∧ (ψ.κ ψ.r)⁻¹ ∈ O ∧
    ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O

/-- `P` is the characteristic polynomial of the reduced Frobenius `τ^h` of `ψ'` at `O`, in the form
of `H_ZywinaNorm`: monic of degree `D` over `B`, a power of an irreducible polynomial over `E`,
killing `τ^h` on the residue field. -/
def IsFrobCharPoly (ψ : DrinfeldData Fq Kb) (O : ValuationSubring Kb) (h D : ℕ)
    (P : Polynomial Kb) : Prop :=
  P.Monic ∧ P.natDegree = D ∧ (∀ i, P.coeff i ∈ endDiffs ψ) ∧
    (∃ (m : Polynomial (endField ψ)) (k : ℕ), Irreducible m ∧ m.Monic ∧
      P = (m.map (endField ψ).val.toRingHom) ^ k) ∧
    ∀ y : IsLocalRing.ResidueField O, ∑ i ∈ Finset.range (D + 1),
      evalAdd (Fintype.card Fq) (fun j => resO O (endOf ψ (P.coeff i) j))
        (y ^ (Fintype.card Fq ^ (h * i))) = 0

/-- A root of unity in the sense of `IsWeilDeg` lies in every valuation subring. -/
theorem rootOfUnity_mem (O : ValuationSubring Kb) {x : Kb}
    (hx : ∃ j : ℕ, 0 < j ∧ x ^ (Fintype.card Fq ^ j) = x) : x ∈ O := by
  obtain ⟨j, hj, hxj⟩ := hx
  by_cases hx0 : x = 0
  · rw [hx0]; exact O.zero_mem
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  have hq2 : 2 ≤ Fintype.card Fq ^ j := by
    have h1 : 1 < Fintype.card Fq := Fintype.one_lt_card
    calc 2 ≤ Fintype.card Fq := h1
      _ = Fintype.card Fq ^ 1 := (pow_one _).symm
      _ ≤ Fintype.card Fq ^ j := Nat.pow_le_pow_right (by omega) hj
  have hpow : x ^ (Fintype.card Fq ^ j - 1) = 1 := by
    have : x ^ (Fintype.card Fq ^ j - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, hxj]
    exact mul_right_cancel₀ hx0 this
  have : x = x⁻¹ ^ (Fintype.card Fq ^ j - 2) := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ', show Fintype.card Fq ^ j - 2 + 1 =
      Fintype.card Fq ^ j - 1 by omega, hpow])
  rw [this]
  exact O.pow_mem h _

/-- **Existence of Frobenius elements** (proved by `opus-zpl-f9e` via
`FrobValuation.exists_frob_algClosed`, `Infra/FrobValuation.lean`; Bourbaki, *Commutative Algebra* V §2.3 Prop. 6
and VI §8: for the normal algebraic extension `k̄/K''` and a valuation ring `O` of `k̄`, the
decomposition group `{σ : σ O = O}` maps onto `Aut(κ(O)/κ(O ∩ K''))`). If the place `O ∩ K''` has
`q^h` residue elements, the `q^h`-power Frobenius of the algebraic extension `κ(O)` of `κ(O ∩ K'')`
lifts to `σ ∈ Aut(k̄/K'')` with `σ O = O`. -/
theorem frob_exists (K'' : IntermediateField (RatFunc Fq) Kb)
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (O : ValuationSubring Kb) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h) :
    ∃ σ : Kb ≃ₐ[K''] Kb, IsFrobAt Fq K'' O h σ := by
  have : Algebra.IsAlgebraic K'' Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K''
  obtain ⟨σ, hσ⟩ := FrobValuation.exists_frob_algClosed (K := K'') O _ hcard
    (pow_ne_zero _ Fintype.card_ne_zero)
  exact ⟨σ, hcard, hσ⟩

/-- **The characteristic polynomial of Frobenius** (sorried; Drinfeld, Gekeler *Frobenius
distributions of Drinfeld modules over finite fields* (1991) §3, Zywina Example 2.4): at a place
of good reduction of `ψ' ` (a Drinfeld `B`-module of rank `D = r/e`, `B = End ψ` maximal) over a
residue field of `q^h` elements, the reduced Frobenius `π = τ^h` satisfies `P(π) = 0` with
`P = m^{D / deg m}`, `m` its minimal polynomial over `E`, monic with coefficients in `B`; and
`P(0) ≠ 0` since `π ≠ 0`. -/
theorem frob_charpoly (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (O : ValuationSubring Kb)
    (hgood : IsGoodRedAt ψ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) :
    ∃ P : Polynomial Kb, IsFrobCharPoly ψ O h D P ∧ P.coeff 0 ≠ 0 :=
  ZilberPinkLowDim.Infra.FrobCharPoly.frob_charpoly_core ψ hs hmψ K hKf hκ hend K'' hKK hK'' O
    hgood h hcard D hD

open Polynomial in
/-- **The choice of `s = n/d`** (proved): for `g ≠ 0` there are `n, d ∈ 𝔽_p[T]` with `g ∣ n`,
`d ≡ 1 mod g` and `deg d ≥ deg n + 2`: `T^a ≡ T^b` mod `g` for some `a < b` (`𝔽_q[T]/(g)` is finite),
`n = T^b - T^a`, `d = 1 + T^2 n`. -/
theorem choose_nd [CharP Fq p]
    (g : Polynomial Fq) (hg : g ≠ 0) :
    ∃ n d : Polynomial Fq, n ≠ 0 ∧ d ≠ 0 ∧ n.natDegree + 2 ≤ d.natDegree ∧
      (∀ k, n.coeff k ^ p = n.coeff k) ∧ (∀ k, d.coeff k ^ p = d.coeff k) ∧ g ∣ n ∧
      g ∣ d - 1 := by
  classical
  have : Module.Finite Fq (AdjoinRoot g) := (AdjoinRoot.powerBasis hg).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite Fq
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (AdjoinRoot.root g) ^ k)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hfab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  have hcoef : ∀ (f : Polynomial ℤ) (k : ℕ), ((f.map (Int.castRingHom Fq)).coeff k) ^ p =
      (f.map (Int.castRingHom Fq)).coeff k := by
    intro f k
    simp only [Polynomial.coeff_map, eq_intCast]
    rw [← frobenius_def, map_intCast]
  set n : Polynomial Fq := ((Polynomial.X : Polynomial ℤ) ^ b - X ^ a).map (Int.castRingHom Fq) with hn
  set d : Polynomial Fq := ((1 : Polynomial ℤ) + X ^ 2 * (X ^ b - X ^ a)).map (Int.castRingHom Fq)
    with hd
  have hn' : n = X ^ b - X ^ a := by simp [hn, Polynomial.map_sub]
  have hd' : d = 1 + X ^ 2 * n := by simp [hd, hn', Polynomial.map_sub]
  have hnb : n.coeff b = 1 := by
    rw [hn', Polynomial.coeff_sub, coeff_X_pow_self, coeff_X_pow, if_neg (by omega), sub_zero]
  have hn0 : n ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hnb; exact zero_ne_one hnb
  have hdb : d.coeff (b + 2) = 1 := by
    rw [hd', Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega), zero_add, coeff_X_pow_mul', if_pos (by omega),
      show b + 2 - 2 = b by omega, hnb]
  have hd0 : d ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hdb; exact zero_ne_one hdb
  have hnle : n.natDegree ≤ b := by
    rw [hn']
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_X_pow]
    omega
  have hdle : b + 2 ≤ d.natDegree := le_natDegree_of_ne_zero (by rw [hdb]; exact one_ne_zero)
  have hgn : g ∣ n := by
    rw [hn', ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_pow, AdjoinRoot.mk_X]
    exact sub_eq_zero.2 hfab.symm
  refine ⟨n, d, hn0, hd0, by omega, hcoef _, hcoef _, hgn, ?_⟩
  rw [hd', add_sub_cancel_left]
  exact dvd_mul_of_dvd_right hgn _

/-- A root of a monic polynomial with coefficients in a valuation ring lies in it. -/
theorem mem_of_monic_root (O : ValuationSubring Kb) (f : Polynomial Kb) (hf : f.Monic)
    (hco : ∀ i, f.coeff i ∈ O) {z : Kb} (hz : f.eval z = 0) : z ∈ O := by
  by_contra hzO
  set v := O.valuation
  have hv : 1 < v z := by
    by_contra h; exact hzO ((O.valuation_le_one_iff z).1 (not_lt.1 h))
  have hz0 : z ≠ 0 := fun h => hzO (by rw [h]; exact O.zero_mem)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_mul] at hz
  have hlt : v (∑ i ∈ Finset.range f.natDegree, f.coeff i * z ^ i) < v (z ^ f.natDegree) := by
    apply Valuation.map_sum_lt _ (by rw [map_pow]; exact pow_ne_zero _ ((map_ne_zero v).2 hz0))
    intro i hi
    rw [map_mul, map_pow, map_pow]
    calc v (f.coeff i) * v z ^ i ≤ v z ^ i :=
          mul_le_of_le_one_left zero_le' ((O.valuation_le_one_iff _).2 (hco i))
      _ < v z ^ f.natDegree := pow_lt_pow_right₀ hv (Finset.mem_range.1 hi)
  have := Valuation.map_add_eq_of_lt_right v hlt
  rw [hz, map_zero, map_pow] at this
  exact pow_ne_zero _ ((map_ne_zero v).2 hz0) this.symm

/-- `κ_r x^{Q} - κ_r^{e} x ∈ O` with `κ_r` a unit of `O` and `Q > 1` forces `x ∈ O`. -/
theorem mem_of_frob_eq (O : ValuationSubring Kb) {a x s : Kb} {Q e : ℕ} (hQ : 1 < Q)
    (ha0 : a ≠ 0) (ha : a ∈ O) (ha' : a⁻¹ ∈ O) (hs : s ∈ O) (heq : a * x ^ Q - a ^ e * x = s) :
    x ∈ O := by
  by_contra hxO
  set v := O.valuation
  have hv : 1 < v x := by
    by_contra h; exact hxO ((O.valuation_le_one_iff x).1 (not_lt.1 h))
  have hva : v a = 1 := by
    have h1 := (O.valuation_le_one_iff a).2 ha
    have h2 := (O.valuation_le_one_iff a⁻¹).2 ha'
    rw [map_inv₀] at h2
    have hpos : 0 < v a := zero_lt_iff.2 ((map_ne_zero v).2 ha0)
    exact le_antisymm h1 (by
      by_contra hlt; push_neg at hlt
      exact absurd h2 (not_le.2 (one_lt_inv₀ hpos |>.2 hlt)))
  have hlt : v (a ^ e * x) < v (a * x ^ Q) := by
    rw [map_mul, map_mul, map_pow, map_pow, hva, one_pow, one_mul, one_mul]
    simpa using pow_lt_pow_right₀ hv hQ
  have := Valuation.map_sub_eq_of_lt_right v hlt
  rw [Valuation.map_sub_swap, heq, map_mul, map_pow, hva, one_mul] at this
  have hs1 := (O.valuation_le_one_iff s).2 hs
  rw [this] at hs1
  have : v x ^ 1 < v x ^ Q := pow_lt_pow_right₀ hv hQ
  rw [pow_one] at this
  exact absurd (lt_of_lt_of_le hv (le_trans this.le hs1)) (lt_irrefl 1)

/-- **Endomorphisms of a module with good reduction are integral**: if `θ`, the coefficients of
`ψ_T` and `κ_r^{-1}` lie in `O`, so do the coefficients of every endomorphism (downward induction
on the coefficient index, comparing coefficients of `τ^{j+r}` in `b ψ_T = ψ_T b`). -/
theorem endo_mem_of_good (ψ : DrinfeldData Fq Kb) (O : ValuationSubring Kb)
    (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O) (hκ : ∀ j, ψ.κ j ∈ O)
    (hr : (ψ.κ ψ.r)⁻¹ ∈ O) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) : ∀ j, b j ∈ O := by
  classical
  obtain ⟨-, -, ⟨N, hN⟩, hcomm⟩ := hb
  set c := ψ.phiCoeffsG with hc
  set Q := Fintype.card Fq with hQ
  have hcO : ∀ i, c i ∈ O := by
    intro i
    simp only [hc, DrinfeldData.phiCoeffsG]
    split_ifs
    · exact hX
    · exact hκ i
  have hc0 : ∀ i, ψ.r < i → c i = 0 := phiCoeffsG_fin ψ
  have hcr : c ψ.r = ψ.κ ψ.r := by
    simp only [hc, DrinfeldData.phiCoeffsG, if_neg ψ.r_pos.ne']
  have hQ1 : 1 < Q := Fintype.one_lt_card
  have key : ∀ m j, N + 1 ≤ j + m → b j ∈ O := by
    intro m
    induction m with
    | zero => intro j hj; rw [hN j (by omega)]; exact O.zero_mem
    | succ m ih =>
      intro j hj
      by_cases h : N + 1 ≤ j + m
      · exact ih j h
      have hgt : ∀ i, j < i → b i ∈ O := fun i hi => ih i (by omega)
      have hE := congrFun hcomm (j + ψ.r)
      simp only [addCompG] at hE
      have hjm : j ∈ Finset.range (j + ψ.r + 1) := Finset.mem_range.2 (by omega)
      have hrm : ψ.r ∈ Finset.range (j + ψ.r + 1) := Finset.mem_range.2 (by omega)
      rw [← Finset.add_sum_erase _ _ hjm, ← Finset.add_sum_erase _ _ hrm,
        show j + ψ.r - j = ψ.r by omega, show j + ψ.r - ψ.r = j by omega] at hE
      set SL := ∑ i ∈ (Finset.range (j + ψ.r + 1)).erase j, b i * c (j + ψ.r - i) ^ Q ^ i
      set SR := ∑ i ∈ (Finset.range (j + ψ.r + 1)).erase ψ.r, c i * b (j + ψ.r - i) ^ Q ^ i
      have hSL : SL ∈ O := by
        apply sum_mem
        intro i hi
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hlt
        · rw [hc0 _ (by omega), zero_pow (pow_ne_zero _ (by omega)), mul_zero]
          exact O.zero_mem
        · exact mul_mem (hgt i hlt) (pow_mem (hcO _) _)
      have hSR : SR ∈ O := by
        apply sum_mem
        intro i hi
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hlt
        · exact mul_mem (hcO i) (pow_mem (hgt (j + ψ.r - i) (by omega)) _)
        · rw [hc0 i hlt, zero_mul]; exact O.zero_mem
      rw [hcr] at hE
      refine mem_of_frob_eq O (Q := Q ^ ψ.r) (e := Q ^ j) (Nat.one_lt_pow ψ.r_pos.ne' hQ1)
        ψ.κ_top (hκ _) hr (sub_mem hSL hSR) ?_
      linear_combination -hE
  exact fun j => key (N + 1) j (by omega)

theorem nonunits_mul_mem (O : ValuationSubring Kb) {x y : Kb} (hx : x ∈ O.nonunits) (hy : y ∈ O) :
    x * y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hx ⊢
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' ((O.valuation_le_one_iff y).2 hy)) hx

theorem polyToK_mem (O : ValuationSubring Kb) (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O)
    (a : Polynomial Fq) : polyToK (Fq := Fq) (Kb := Kb) a ∈ O := by
  induction a using Polynomial.induction_on with
  | C c =>
    apply rootOfUnity_mem (Fq := Fq) O
    refine ⟨1, one_pos, ?_⟩
    rw [pow_one, ← map_pow, ← Polynomial.C_pow, FiniteField.pow_card]
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul]
    refine mul_mem ih ?_
    show algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) ∈ O
    rw [RatFunc.algebraMap_X]
    exact hX

/-- An element of `k̄` is integral at all but finitely many primes of `A`. -/
theorem alg_mem (c : Kb) : ∃ g : Polynomial Fq, g ≠ 0 ∧ ∀ O : ValuationSubring Kb,
    algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O → polyToK g ∉ O.nonunits → c ∈ O := by
  classical
  set f := minpoly (RatFunc Fq) c with hf
  have hint : IsIntegral (RatFunc Fq) c := (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have hmon : f.Monic := minpoly.monic hint
  refine ⟨∏ i ∈ Finset.range (f.natDegree + 1), (f.coeff i).denom,
    Finset.prod_ne_zero_iff.2 fun i _ => RatFunc.denom_ne_zero _, ?_⟩
  intro O hX hg
  have hcoef : ∀ i ∈ Finset.range (f.natDegree + 1), algebraMap (RatFunc Fq) Kb (f.coeff i) ∈ O := by
    intro i hi
    have hden : polyToK (Fq := Fq) (Kb := Kb) (f.coeff i).denom ∉ O.nonunits := by
      intro hmem
      apply hg
      rw [← Finset.mul_prod_erase _ _ hi, map_mul]
      exact nonunits_mul_mem O hmem (polyToK_mem O hX _)
    rcases not_or.1 (mt (ValuationSubring.mem_nonunits_iff_or O).2 hden) with ⟨h0, hinv⟩
    rw [not_not] at hinv
    rw [← RatFunc.num_div_denom (f.coeff i), map_div₀, div_eq_mul_inv]
    exact mul_mem (polyToK_mem O hX _) hinv
  apply mem_of_monic_root O (f.map (algebraMap (RatFunc Fq) Kb)) (hmon.map _)
  · intro i
    rw [Polynomial.coeff_map]
    by_cases hi : i ≤ f.natDegree
    · exact hcoef i (Finset.mem_range.2 (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact zero_mem _
  · rw [Polynomial.eval_map_algebraMap, hf, minpoly.aeval]

theorem alg_mem_finset (S : Finset Kb) : ∃ g : Polynomial Fq, g ≠ 0 ∧ ∀ O : ValuationSubring Kb,
    algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O → polyToK g ∉ O.nonunits → ∀ c ∈ S, c ∈ O := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ _ c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert a S _ ih =>
    obtain ⟨g1, hg1, h1⟩ := alg_mem (Fq := Fq) a
    obtain ⟨g2, hg2, h2⟩ := ih
    refine ⟨g1 * g2, mul_ne_zero hg1 hg2, fun O hX hg c hc => ?_⟩
    rw [map_mul] at hg
    have hu1 : polyToK g1 ∉ O.nonunits := fun hm => hg (nonunits_mul_mem O hm (polyToK_mem O hX _))
    have hu2 : polyToK g2 ∉ O.nonunits := fun hm => hg (by
      rw [mul_comm]; exact nonunits_mul_mem O hm (polyToK_mem O hX _))
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact h1 O hX hu1
    · exact h2 O hX hu2 c hc

theorem good_of_mem (ψ : DrinfeldData Fq Kb) (O : ValuationSubring Kb)
    (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O) (hκ : ∀ t ≤ ψ.r, ψ.κ t ∈ O)
    (hr : (ψ.κ ψ.r)⁻¹ ∈ O) : IsGoodRedAt ψ O := by
  have hκ' : ∀ t, ψ.κ t ∈ O := by
    intro t
    by_cases ht : t ≤ ψ.r
    · exact hκ t ht
    · rw [ψ.κ_supp t (Or.inr (by omega))]; exact zero_mem _
  exact ⟨hX, hκ', hr, fun b hb => endo_mem_of_good ψ O hX hκ' hr hb⟩

/-- **Bad places**: there is `g ∈ A ∖ {0}` such that `ψ_λ`, `ψ_μ` have good reduction with
integral endomorphisms at every valuation ring `O ∋ θ` of `k̄` at which `g(θ)` is a unit (the
coefficients of `ψ_T`, of finitely many generators of the `A`-module `End ψ` and `κ_r^{-1}` are
algebraic, hence integral outside finitely many primes of `A`; every endomorphism is an
`A`-combination of the generators). -/
theorem bad_primes (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (i j : Fin G.n) :
    ∃ g : Polynomial Fq, g ≠ 0 ∧ ∀ l : Fin G.n, (l = i ∨ l = j) → ∀ O : ValuationSubring Kb,
      algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O → polyToK g ∉ O.nonunits →
      IsGoodRedAt (G.cd.ψ (G.cd.cls l)) O := by
  classical
  set ψi := G.cd.ψ (G.cd.cls i)
  set ψj := G.cd.ψ (G.cd.cls j)
  obtain ⟨g, hg0, hg⟩ := alg_mem_finset (Fq := Fq)
    (((Finset.range (ψi.r + 1)).image ψi.κ ∪ (Finset.range (ψj.r + 1)).image ψj.κ) ∪
      {(ψi.κ ψi.r)⁻¹, (ψj.κ ψj.r)⁻¹})
  refine ⟨g, hg0, fun l hl O hX hgO => ?_⟩
  have hS := hg O hX hgO
  rcases hl with h | h <;> subst h
  · exact good_of_mem _ O hX (fun t ht => hS _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le ht))))))
      (hS _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  · exact good_of_mem _ O hX (fun t ht => hS _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le ht))))))
      (hS _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

/-! ### `divisor_core` (`opus-zpl-f9g`)

Split: `frob_ideal` (`lem:frobnorm` at one place of good reduction: `(P(0)) = 𝔭^f` in
`B = End ψ`, for every characteristic polynomial `P` of Frobenius), `place_divisor` (the places of
`K''` above the primes of `A` dividing `A d`, the product formula and the divisor identity
`∏ 𝔭_t^{f_t n_t} = (A/d)^M` as ideals of `B_l`), and the assembly (principal ideals with the same
generator up to a unit, `Infra/DivisorUnit.lean`). -/

section EndDiffAlg

attribute [local instance] algBE algAB algAE

attribute [local instance] endDiff_tower_AKE endDiff_tower_ABE

/-- **The characteristic polynomial over `B`**: for `P = m^k` as in `IsFrobCharPoly`,
`m` has coefficients in `B` (its roots are integral over `A`, its coefficients lie in `E`, and `B`
is the maximal order), stays irreducible over `Frac B = E`, and `k deg m = D`. -/
theorem charpoly_factor (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    [Algebra.IsSeparable (RatFunc Fq) (endField ψ)] [FiniteDimensional (RatFunc Fq) (endField ψ)]
    (O : ValuationSubring Kb) (h D : ℕ) (P : Polynomial Kb) (hP : IsFrobCharPoly ψ O h D P) :
    ∃ (m : Polynomial (endDiffSubring ψ hs)) (k : ℕ), m.Monic ∧
      Irreducible (m.map (algebraMap (endDiffSubring ψ hs) (FractionRing (endDiffSubring ψ hs)))) ∧
      k * m.natDegree = D ∧ (m ^ k).map (endDiffSubring ψ hs).subtype = P := by
  classical
  haveI := endDiff_isDedekind ψ hs hmψ
  haveI := endDiff_isFractionRing ψ hs hmψ
  obtain ⟨hmon, hdeg, hcoef, ⟨m', k, hirr, hm'mon, hPm⟩, -⟩ := hP
  have hcomp : ((endField ψ).val.toRingHom).comp (algebraMap (endDiffSubring ψ hs) (endField ψ)) =
      (endDiffSubring ψ hs).subtype := RingHom.ext fun _ => rfl
  have hinjE : Function.Injective ((endField ψ).val.toRingHom) := (endField ψ).val.toRingHom.injective
  have hinjB : Function.Injective (algebraMap (endDiffSubring ψ hs) (endField ψ)) := fun a b hab =>
    Subtype.ext (congrArg (fun z : endField ψ => (z : Kb)) hab)
  -- the lift of `P` to `B[X]`
  have hlift : P ∈ Polynomial.lifts (endDiffSubring ψ hs).subtype :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨f, hf⟩ := (Polynomial.lifts_iff_set_range _).1 hlift
  have hfmon : f.Monic := Polynomial.monic_of_injective (endDiffSubring ψ hs).subtype_injective (by rw [hf]; exact hmon)
  have hfE : f.map (algebraMap (endDiffSubring ψ hs) (endField ψ)) = m' ^ k := by
    apply Polynomial.map_injective _ hinjE
    rw [Polynomial.map_map, hcomp, hf, hPm, Polynomial.map_pow]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨Polynomial.X, 0, Polynomial.monic_X, ?_, ?_, ?_⟩
    · rw [Polynomial.map_X]; exact Polynomial.irreducible_X
    · rw [zero_mul, ← hdeg, hPm, hk, pow_zero, Polynomial.natDegree_one]
    · rw [pow_zero, Polynomial.map_one, hPm, hk, pow_zero]
  have hdvd : m' ∣ f.map (algebraMap (endDiffSubring ψ hs) (endField ψ)) := by
    rw [hfE]; exact dvd_pow_self m' hk.ne'
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (endField ψ) hfmon hdvd
  rw [hm'mon.leadingCoeff, Polynomial.C_1, mul_one] at hg
  have hgmon : g.Monic := Polynomial.monic_of_injective hinjB (by rw [hg]; exact hm'mon)
  have hgP : (g ^ k).map (endDiffSubring ψ hs).subtype = P := by
    rw [← hcomp, ← Polynomial.map_map, Polynomial.map_pow, hg, hPm, Polynomial.map_pow]
  refine ⟨g, k, hgmon, ?_, ?_, hgP⟩
  · let e : FractionRing (endDiffSubring ψ hs) ≃ₐ[endDiffSubring ψ hs] endField ψ := IsLocalization.algEquiv (nonZeroDivisors (endDiffSubring ψ hs)) _ _
    have hmap : (g.map (algebraMap (endDiffSubring ψ hs) (FractionRing (endDiffSubring ψ hs)))).map e.toRingEquiv.toRingHom = m' := by
      rw [Polynomial.map_map]
      rw [show e.toRingEquiv.toRingHom.comp (algebraMap (endDiffSubring ψ hs) (FractionRing (endDiffSubring ψ hs))) = algebraMap (endDiffSubring ψ hs) (endField ψ) from
        RingHom.ext fun x => e.commutes x]
      exact hg
    rw [← hmap] at hirr
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv).toMulEquiv).1 hirr
  · rw [← hdeg, ← hgP, Polynomial.natDegree_map_eq_of_injective (endDiffSubring ψ hs).subtype_injective,
      hgmon.natDegree_pow]

end EndDiffAlg

/-- **The reduction of `ψ` at a good place** (sorried): `κ = κ(O ∩ K'')` (`q^h` elements; the
coefficients of `ψ` and of its endomorphisms lie in `O ∩ K''`), `χ_b` the reduction of the
endomorphism `ψ_b` (a ring homomorphism into `κ{τ}`, `𝔽_q`-linear), `(χ_b)_0 = b mod 𝔪_O`. It has
rank `D = r/[E:k]`: the leading coefficient of `ψ_b` is a unit at `O` and
`q^{deg_τ ψ_b} = #(B/b)^D`. A characteristic polynomial of Frobenius kills `τ^h` (an additive
polynomial vanishing on the infinite field `κ(O)` is zero). -/
theorem reduced_module (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)
    (hmψ : IsMaxOrder ψ) (K'' : IntermediateField (RatFunc Fq) Kb)
    (hκ : ∀ j, ψ.κ j ∈ K'') (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (O : ValuationSubring Kb) (hgood : IsGoodRedAt ψ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) :
    ∃ (κ : Type v) (_ : Field κ) (_ : Fintype κ) (_ : CharP κ p) (_ : Algebra Fq κ)
      (χ : endDiffSubring ψ hs →+* SkewLaurent (qFrob (Kb := κ) p w)),
      Fintype.card κ = Fintype.card Fq ^ h ∧
      (∀ b, (χ b).IsPoly) ∧
      (∀ c : Fq, χ (polyD ψ hs (Polynomial.C c)) = SkewLaurent.C _ (algebraMap Fq κ c)) ∧
      (∀ b, (χ b).coeff 0 = 0 ↔ (b : Kb) ∈ O.nonunits) ∧
      (∀ b : endDiffSubring ψ hs, b ≠ 0 → ∃ dg : ℕ, (χ b).coeff dg ≠ 0 ∧
        (∀ k : ℤ, (dg : ℤ) < k → (χ b).coeff k = 0) ∧
        Fintype.card Fq ^ dg = Nat.card (endDiffSubring ψ hs ⧸ Ideal.span {b}) ^ D) ∧
      ∀ P : Polynomial Kb, IsFrobCharPoly ψ O h D P → ∀ Q : Polynomial (endDiffSubring ψ hs),
        Q.map (endDiffSubring ψ hs).subtype = P →
        Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) Q = 0 := by
  obtain ⟨hX, hκO, hr, hint⟩ := hgood
  have hfin : Finite (IsLocalRing.ResidueField (Infra.ReducedChi.Opp O K'')) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ Fintype.card_ne_zero)
  letI : Fintype (IsLocalRing.ResidueField (Infra.ReducedChi.Opp O K'')) := Fintype.ofFinite _
  have hpw := Infra.ReducedChi.ringChar_eq (Fq := Fq) (Kb := Kb) p w hq
  have hc0 : CharP (IsLocalRing.ResidueField (Infra.ReducedChi.Opp O K'')) p :=
    hpw ▸ Infra.FrobCharPoly.charP_residue Fq (Infra.ReducedChi.Opp O K'')
  have hcO : CharP (IsLocalRing.ResidueField O) p := hpw ▸ Infra.FrobCharPoly.charP_residue Fq O
  letI : Algebra Fq (IsLocalRing.ResidueField (Infra.ReducedChi.Opp O K'')) :=
    (Infra.ReducedChi.algFq O K'').toAlgebra
  refine ⟨IsLocalRing.ResidueField (Infra.ReducedChi.Opp O K''), inferInstance, inferInstance, hc0,
    inferInstance, Infra.ReducedChi.chi O K'' ψ hs p w hq hint hend, ?_,
    fun b => Infra.ReducedChi.chiFun_isPoly O K'' ψ hs p w b,
    fun c => Infra.ReducedChi.chi_C O K'' ψ hs p w hq hint hend c,
    fun b => Infra.ReducedChi.chi_coeff_zero O K'' ψ hs p w hq hint hend b,
    fun b hb => Infra.ReducedChi.chi_rank O K'' ψ hs p w hq hκO hr hint hend hmψ D hD b hb, ?_⟩
  · rw [Fintype.card_eq_nat_card]; exact hcard
  · intro P hP Q hQP
    apply Infra.ReducedChi.chi_eval_frob O K'' ψ hs p w hq hint hend h Q
    have hdeg : Q.natDegree ≤ D := by
      rw [← hP.2.1, ← hQP,
        Polynomial.natDegree_map_eq_of_injective (endDiffSubring ψ hs).subtype_injective]
    refine DFunLike.ext _ _ fun y => ?_
    have := Infra.FrobCharPoly.evalFrob_apply hs hint K'' hend h hcard Q hdeg y
    refine this.trans ((Finset.sum_congr rfl fun i _ => ?_).trans (hP.2.2.2.2 y))
    rw [← hQP, Polynomial.coeff_map]
    rfl

/-- **`lem:frobnorm` at a place of good reduction**. Let `ψ` have good reduction at `O`,
`B = End ψ` the maximal order (a Dedekind domain), `𝔭 = 𝔪_O ∩ B`, `κ = κ(O ∩ K'')` with `q^h`
elements and `#κ = #(B/𝔭)^f`. The reduction `χ : B → κ{τ}` of `ψ` is a Drinfeld `B`-module of rank
`D = r/[E:k]` over `κ` with Frobenius `π = τ^h`. For `P = m^k` (`IsFrobCharPoly`), `m ∈ B[X]` (`B`
integrally closed) and `m(π) = 0`; `frobnorm_proof` gives `(m(0)^D) = 𝔭^{f deg m}`, so
`(P(0))^D = 𝔭^{f D}` and `(P(0)) = 𝔭^f`. -/
theorem frob_ideal (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)
    (hmψ : IsMaxOrder ψ) [Algebra.IsSeparable (RatFunc Fq) (endField ψ)]
    (K'' : IntermediateField (RatFunc Fq) Kb)
    (hκ : ∀ j, ψ.κ j ∈ K'') (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (O : ValuationSubring Kb) (hgood : IsGoodRedAt ψ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) :
    ∃ (𝔭 : Ideal (endDiffSubring ψ hs)) (f : ℕ),
      (∀ b : endDiffSubring ψ hs, b ∈ 𝔭 ↔ (b : Kb) ∈ O.nonunits) ∧
      Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
        Nat.card (endDiffSubring ψ hs ⧸ 𝔭) ^ f ∧
      ∀ (P : Polynomial Kb) (hP : IsFrobCharPoly ψ O h D P),
        Ideal.span {(⟨P.coeff 0, hP.2.2.1 0⟩ : endDiffSubring ψ hs)} = 𝔭 ^ f := by
  classical
  have hr0 := ψ.r_pos
  have hfr : 0 < Module.finrank (RatFunc Fq) (endField ψ) := by
    rcases Nat.eq_zero_or_pos (Module.finrank (RatFunc Fq) (endField ψ)) with h0 | h0
    · rw [h0, mul_zero] at hD; omega
    · exact h0
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, zero_mul] at hD; omega
    · exact h0
  haveI : FiniteDimensional (RatFunc Fq) (endField ψ) := Module.finite_of_finrank_pos hfr
  haveI := endDiff_isDedekind ψ hs hmψ
  letI : Algebra Fq (endDiffSubring ψ hs) := ((polyD ψ hs).comp Polynomial.C).toAlgebra
  obtain ⟨κ, _, _, _, _, χ, hκcard, hpoly, hlin, h0, hrank, hfrob⟩ :=
    reduced_module p w hq ψ hs hmψ K'' hκ hend O hgood h hcard D hD
  set 𝔭 := RingHom.ker (Sec9FrobNorm.gammaHom χ hpoly) with h𝔭_def
  have h𝔭 : ∀ b, b ∈ 𝔭 ↔ (χ b).coeff 0 = 0 := fun b => RingHom.mem_ker
  obtain ⟨hmax𝔭, hfin⟩ := Sec9FrobNorm.ideal_maximal_finite χ hpoly 𝔭 h𝔭
  obtain ⟨f, hf⟩ : ∃ f, Fintype.card κ = Nat.card (endDiffSubring ψ hs ⧸ 𝔭) ^ f := by
    letI : Field (endDiffSubring ψ hs ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    letI : Algebra (endDiffSubring ψ hs ⧸ 𝔭) κ :=
      (RingHom.kerLift (Sec9FrobNorm.gammaHom χ hpoly)).toAlgebra
    haveI : Module.Finite (endDiffSubring ψ hs ⧸ 𝔭) κ := Module.Finite.of_finite
    exact ⟨_, by rw [← Nat.card_eq_fintype_card]; exact Module.natCard_eq_pow_finrank⟩
  refine ⟨𝔭, f, fun b => (h𝔭 b).trans (h0 b), by rw [hcard, ← hκcard, hf], fun P hP => ?_⟩
  obtain ⟨m, k, hm, hirr, hkD, hmP⟩ := charpoly_factor ψ hs hmψ O h D P hP
  have hcomm : ∀ b, Commute (χ b) (SkewLaurent.single (h : ℤ) 1) := fun b =>
    (Sec9FrobNorm.single_central (q := Fintype.card Fq) hq hκcard (χ b)).symm
  have hQ := hfrob P hP (m ^ k) hmP
  have hmπ : Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0 := by
    have hpow : (Polynomial.eval₂RingHom' χ _ hcomm) (m ^ k) =
        ((Polynomial.eval₂RingHom' χ _ hcomm) m) ^ k := map_pow _ _ _
    change (Polynomial.eval₂RingHom' χ _ hcomm) (m ^ k) = 0 at hQ
    rw [hpow] at hQ
    by_contra hne
    have : ∀ n : ℕ, ((Polynomial.eval₂RingHom' χ _ hcomm) m) ^ n ≠ 0 := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero]
        intro h1
        have := congrArg (fun g => SkewLaurent.coeff g 0) h1
        simp only [coeff_one, coeff_zero] at this
        simp at this
      | succ n ih => rw [pow_succ]; exact Sec9FrobNorm.mul_ne_zero' ih hne
    exact this k hQ
  have key := Sec9FrobNorm.frobnorm_proof p w (Fintype.card Fq) rfl hq (endDiffSubring ψ hs) κ χ
    hpoly hlin D hD0 hrank h hκcard 𝔭 h𝔭 m hm hmπ hirr f hf
  have hc : (⟨P.coeff 0, hP.2.2.1 0⟩ : endDiffSubring ψ hs) = m.coeff 0 ^ k := by
    apply Subtype.ext
    show P.coeff 0 = ((m.coeff 0 ^ k : endDiffSubring ψ hs) : Kb)
    rw [← hmP, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero (m ^ k),
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero]
    rfl
  rw [hc]
  apply Sec9FrobNorm.ideal_eq_of_pow_eq hD0.ne'
  rw [Ideal.span_singleton_pow, ← pow_mul, mul_comm k D, pow_mul, ← Ideal.span_singleton_pow, key,
    ← pow_mul, ← pow_mul, ← hkD]
  ring_nf

/-- **Places above the primes dividing `A d`** (proved by `opus-zpl-f9j` via
`Infra/PlaceDivisor.lean`: places = prime factors `Q` of `(A d) C` in the integral closure `C` of
`A` in the separable part `L` of `K''`, `n⁺ = v_Q(A)`, `n⁻ = v_Q(d)`, `M_l = [L : E_l]`; the
identity and the product formula come from relative norms `N_{C/B_l}` and `N_{C/A}`, so the
fundamental identity is not used). With `n, d` as in `choose_nd` relative to
the bad polynomial `g`: `a = A/d` is a unit at the primes dividing `g`. Take for every prime `𝔮` of
`A` dividing `A d` and every place `x` of `K''` above `𝔮` a valuation ring `O_x` of `k̄` above `x`
(good reduction: `𝔮 ∤ g`), `h_x = log_q #κ(x)`, `n_x = e(x/𝔮) ord_𝔮(a)` split into positive and
negative parts, `M_l = [K'' : E_l]`. Then `∑ n_x h_x = [K'':k] (deg A - deg d) = 0`, and in `B_l`,
with `𝔭_x = 𝔪_{O_x} ∩ B_l`, `#κ(x) = #(B_l/𝔭_x)^{f_x}`: `∑_{x | 𝔭} e(x/𝔭) f(x/𝔭) = [K'':E_l]`
(`Ideal.sum_ramification_inertia`) gives `∏_x 𝔭_x^{f_x n_x} = (a)^{M_l}`. -/
theorem place_divisor (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (i j : Fin G.n) (g : Polynomial Fq) (hg0 : g ≠ 0)
    (hg : ∀ l : Fin G.n, (l = i ∨ l = j) → ∀ O : ValuationSubring Kb,
      algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O → polyToK g ∉ O.nonunits →
      IsGoodRedAt (G.cd.ψ (G.cd.cls l)) O)
    (n d : Polynomial Fq) (hn : n ≠ 0) (hd : d ≠ 0) (hdeg : n.natDegree + 2 ≤ d.natDegree)
    (hgn : g ∣ n) (hgd : g ∣ d - 1) :
    ∃ (Mi Mj : ℕ), 0 < Mi ∧ 0 < Mj ∧
      Mi * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) =
        Mj * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j))) ∧
      ∀ A ∈ ({d + n, d + Polynomial.X * n} : Set (Polynomial Fq)),
        ∃ (T : ℕ) (O : Fin T → ValuationSubring Kb) (h : Fin T → ℕ) (npos nneg : Fin T → ℕ),
          (∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Kb))) =
            Fintype.card Fq ^ h t) ∧
          ∑ t, npos t * h t = ∑ t, nneg t * h t ∧
          ∀ (l : Fin G.n) (M : ℕ) (hsl : (G.cd.ψ (G.cd.cls l)).s = 1),
            (l = i ∧ M = Mi) ∨ (l = j ∧ M = Mj) →
            (∀ t, IsGoodRedAt (G.cd.ψ (G.cd.cls l)) (O t)) ∧
            ∀ (𝔭 : Fin T → Ideal (endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl)) (f : Fin T → ℕ),
              (∀ t b, b ∈ 𝔭 t ↔ (b : Kb) ∈ (O t).nonunits) →
              (∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Kb))) =
                Nat.card (endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl ⧸ 𝔭 t) ^ f t) →
              (∏ t, (𝔭 t ^ f t) ^ npos t) *
                  Ideal.span {polyD (G.cd.ψ (G.cd.cls l)) hsl d} ^ M =
                Ideal.span {polyD (G.cd.ψ (G.cd.cls l)) hsl A} ^ M *
                  ∏ t, (𝔭 t ^ f t) ^ nneg t := by
  classical
  haveI := hK''
  obtain ⟨L, hLfin, hLsep, hLK, hpi, hEL⟩ := Infra.PlaceDivisor.exists_sep_part p K''
  have hsep : ∀ l, Algebra.IsSeparable (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls l))) := fun l => by
    rw [isSeparable_iff_finInsepDegree_eq_one, ← hG.2 l, ← (G.N l).m_eq]
    exact hG.1 l
  have hEK : ∀ l, endField (G.cd.ψ (G.cd.cls l)) ≤ K'' := fun l => by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hKK (hK.2.2 _ b hb 0)
  have hELl : ∀ l, endField (G.cd.ψ (G.cd.cls l)) ≤ L := fun l => hEL _ (hEK l) (hsep l)
  obtain ⟨Mi, hMi0, hMi⟩ := Infra.PlaceDivisor.exists_mul_finrank _ L (hELl i)
  obtain ⟨Mj, hMj0, hMj⟩ := Infra.PlaceDivisor.exists_mul_finrank _ L (hELl j)
  refine ⟨Mi, Mj, hMi0, hMj0, by rw [hMi, hMj], fun A hAm => ?_⟩
  have hnd : n.natDegree < d.natDegree := by omega
  have hdegA : A.natDegree = d.natDegree := by
    rcases hAm with rfl | rfl
    · rw [add_comm]; exact Polynomial.natDegree_add_eq_right_of_natDegree_lt hnd
    · rw [add_comm]
      refine Polynomial.natDegree_add_eq_right_of_natDegree_lt
        (lt_of_le_of_lt Polynomial.natDegree_mul_le ?_)
      rw [Polynomial.natDegree_X]; omega
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdegA; omega
  have hcopd : IsCoprime g d := by
    obtain ⟨c, hc⟩ := hgd
    exact ⟨-c, 1, by linear_combination hc⟩
  have hcopA : IsCoprime g A := by
    obtain ⟨c, hc⟩ := hgd
    obtain ⟨m, hm⟩ := hgn
    rcases hAm with rfl | rfl
    · exact ⟨-(c + m), 1, by linear_combination hc + hm⟩
    · exact ⟨-(c + Polynomial.X * m), 1, by linear_combination hc + Polynomial.X * hm⟩
  obtain ⟨T, O, h, npos, nneg, hcard, hsum, hOint, hcop, hB⟩ :=
    Infra.PlaceDivisor.place_divisor_general p L K'' hLK hpi A d hA0 hd hdegA
  refine ⟨T, O, h, npos, nneg, hcard, hsum, fun l M hsl hlM => ⟨fun t => ?_, ?_⟩⟩
  · have hl : l = i ∨ l = j := by rcases hlM with ⟨h1, -⟩ | ⟨h1, -⟩ <;> [exact Or.inl h1; exact Or.inr h1]
    refine hg l hl (O t) ?_ (hcop t g (hcopA.mul_right hcopd))
    have hX : algebraMap (RatFunc Fq) Kb RatFunc.X =
        Infra.PlaceDivisor.polyMap Fq Kb Polynomial.X := by
      simp [Infra.PlaceDivisor.polyMap, RatFunc.algebraMap_X]
    rw [hX]
    exact hOint t _ (L.algebraMap_mem _)
      ((Infra.PlaceDivisor.polyMap Fq Kb).isIntegralElem_map (x := Polynomial.X))
  · intro 𝔭 f h𝔭 hf
    have hM : M * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls l))) =
        Module.finrank (RatFunc Fq) L := by
      rcases hlM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hMi
      · exact hMj
    exact hB (endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl) (endField (G.cd.ψ (G.cd.cls l))) (hELl l)
      (fun b hb => IntermediateField.subset_adjoin _ _ hb)
      (fun b hb => by
        obtain ⟨e, he, rfl⟩ := hb
        exact endDiff_isIntegral _ hsl he)
      (fun x hx hint => hmax _ x hx hint)
      (fun a => (polyD (G.cd.ψ (G.cd.cls l)) hsl a).2) M hM 𝔭 f h𝔭 hf

/-- **Divisor bookkeeping proper** (sorried; see `divisor_bookkeeping`), for `n, d` chosen by
`choose_nd` relative to the bad polynomial `g` of `bad_primes`: then `A/d` (`A = d + n`, `d + T n`)
is a unit at the bad primes, and all places of `K''` above the primes dividing `A d` are good. -/
theorem divisor_core (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (i j : Fin G.n) (g : Polynomial Fq) (hg0 : g ≠ 0)
    (hg : ∀ l : Fin G.n, (l = i ∨ l = j) → ∀ O : ValuationSubring Kb,
      algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O → polyToK g ∉ O.nonunits →
      IsGoodRedAt (G.cd.ψ (G.cd.cls l)) O)
    (n d : Polynomial Fq) (hn : n ≠ 0) (hd : d ≠ 0) (hdeg : n.natDegree + 2 ≤ d.natDegree)
    (hgn : g ∣ n) (hgd : g ∣ d - 1) :
    ∃ (Mi Mj : ℕ), 0 < Mi ∧ 0 < Mj ∧
      Mi * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) =
        Mj * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j))) ∧
      ∀ A ∈ ({d + n, d + Polynomial.X * n} : Set (Polynomial Fq)),
        ∃ (T : ℕ) (O : Fin T → ValuationSubring Kb) (h : Fin T → ℕ) (npos nneg : Fin T → ℕ),
          (∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Kb))) =
            Fintype.card Fq ^ h t) ∧
          ∑ t, npos t * h t = ∑ t, nneg t * h t ∧
          ∀ (l : Fin G.n) (M D : ℕ), (l = i ∧ M = Mi) ∨ (l = j ∧ M = Mj) →
            D * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls l))) =
              (G.cd.ψ (G.cd.cls l)).r →
            (∀ t, IsGoodRedAt (G.cd.ψ (G.cd.cls l)) (O t)) ∧
            ∀ P : Fin T → Polynomial Kb,
              (∀ t, IsFrobCharPoly (G.cd.ψ (G.cd.cls l)) (O t) (h t) D (P t)) →
              (∀ t, (P t).coeff 0 ≠ 0) →
              ∃ u : Kb, u ≠ 0 ∧ u ∈ endDiffs (G.cd.ψ (G.cd.cls l)) ∧
                u⁻¹ ∈ endDiffs (G.cd.ψ (G.cd.cls l)) ∧
                (∏ t, (P t).coeff 0 ^ npos t) * polyToK d ^ M =
                  u * polyToK A ^ M * ∏ t, (P t).coeff 0 ^ nneg t := by
  obtain ⟨Mi, Mj, hMi, hMj, hMe, hA⟩ :=
    place_divisor p w hq G hG hmax K hK K'' hKK hK'' i j g hg0 hg n d hn hd hdeg hgn hgd
  refine ⟨Mi, Mj, hMi, hMj, hMe, fun A hAm => ?_⟩
  obtain ⟨T, O, h, npos, nneg, hcard, hsum, hl⟩ := hA A hAm
  refine ⟨T, O, h, npos, nneg, hcard, hsum, fun l M D hlM hD => ?_⟩
  have hsl : (G.cd.ψ (G.cd.cls l)).s = 1 := by rw [← hG.2 l]; exact G.s_eq l
  obtain ⟨hgood, hid⟩ := hl l M hsl hlM
  refine ⟨hgood, fun P hP _ => ?_⟩
  have hκ : ∀ j', (G.cd.ψ (G.cd.cls l)).κ j' ∈ K'' := fun j' => hKK (hK.2.1 _ j')
  have hend : ∀ e : ℕ → Kb, IsMorphG (G.cd.ψ (G.cd.cls l)) (G.cd.ψ (G.cd.cls l)) e →
      ∀ j', e j' ∈ K'' := fun e he j' => hKK (hK.2.2 _ e he j')
  haveI : Algebra.IsSeparable (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls l))) := by
    rw [isSeparable_iff_finInsepDegree_eq_one, ← hG.2 l, ← (G.N l).m_eq]
    exact hG.1 l
  choose 𝔭 f h𝔭 hf hspan using fun t => frob_ideal p w hq _ hsl (hmax _) K'' hκ hend (O t) (hgood t)
    (h t) (hcard t) D hD
  have key := hid 𝔭 f h𝔭 hf
  set c : Fin T → endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl :=
    fun t => ⟨(P t).coeff 0, (hP t).2.2.1 0⟩ with hc_def
  have hc : ∀ t, 𝔭 t ^ f t = Ideal.span {c t} := fun t => (hspan t (P t) (hP t)).symm
  simp only [hc] at key
  rw [Infra.DivisorUnit.span_prod_pow, Infra.DivisorUnit.span_prod_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton] at key
  obtain ⟨u, hu0, hu, hu', hrel⟩ := Infra.DivisorUnit.exists_unit_of_span_eq _ key.symm
  refine ⟨u, hu0, hu, hu', ?_⟩
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow] at hrel
  have e1 : ∀ a : Polynomial Fq, ((polyD (G.cd.ψ (G.cd.cls l)) hsl a :
      endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl) : Kb) = polyToK a := fun _ => rfl
  have e2 : ∀ k : Fin T → ℕ, ((∏ t, c t ^ k t : endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl) : Kb) =
      ∏ t, (P t).coeff 0 ^ k t := fun k =>
    (map_prod (endDiffSubring (G.cd.ψ (G.cd.cls l)) hsl).subtype _ _).trans rfl
  rw [e1, e1, e2, e2] at hrel
  rw [hrel, mul_assoc]

/-- **Divisor bookkeeping** (from `bad_primes`, `choose_nd`, `divisor_core`; manuscript `lem:intertwiner`, second paragraph, see
`frob_places`): the choice of `n, d`, of the places `O_t` (all places of `K''` above the primes of
`A` dividing `A d`, all of good reduction), of `h_t = log_q #κ(O_t ∩ K'')` and of the exponents
`n_t = e(x_t/𝔮) ord_𝔮(A/d)`, with the product formula `∑ n_t h_t = 0`, and, for *every* choice of
characteristic polynomials `P_t` of Frobenius, `lem:frobnorm` (`frobnorm_proof`) giving
`(P_t(0)) = 𝔴_t^{f(x_t/𝔴_t)}` in `B_l`, hence `∏ P_t(0)^{n_t} = u (A/d)^{[K'':E_l]}` with
`u ∈ B_l^×`. -/
theorem divisor_bookkeeping (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (i j : Fin G.n) :
    ∃ (n d : Polynomial Fq) (Mi Mj : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ n.natDegree + 2 ≤ d.natDegree ∧
      (∀ k, n.coeff k ^ p = n.coeff k) ∧ (∀ k, d.coeff k ^ p = d.coeff k) ∧ 0 < Mi ∧ 0 < Mj ∧
      Mi * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) =
        Mj * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j))) ∧
      ∀ A ∈ ({d + n, d + Polynomial.X * n} : Set (Polynomial Fq)),
        ∃ (T : ℕ) (O : Fin T → ValuationSubring Kb) (h : Fin T → ℕ) (npos nneg : Fin T → ℕ),
          (∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Kb))) =
            Fintype.card Fq ^ h t) ∧
          ∑ t, npos t * h t = ∑ t, nneg t * h t ∧
          ∀ (l : Fin G.n) (M D : ℕ), (l = i ∧ M = Mi) ∨ (l = j ∧ M = Mj) →
            D * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls l))) =
              (G.cd.ψ (G.cd.cls l)).r →
            (∀ t, IsGoodRedAt (G.cd.ψ (G.cd.cls l)) (O t)) ∧
            ∀ P : Fin T → Polynomial Kb,
              (∀ t, IsFrobCharPoly (G.cd.ψ (G.cd.cls l)) (O t) (h t) D (P t)) →
              (∀ t, (P t).coeff 0 ≠ 0) →
              ∃ u : Kb, u ≠ 0 ∧ u ∈ endDiffs (G.cd.ψ (G.cd.cls l)) ∧
                u⁻¹ ∈ endDiffs (G.cd.ψ (G.cd.cls l)) ∧
                (∏ t, (P t).coeff 0 ^ npos t) * polyToK d ^ M =
                  u * polyToK A ^ M * ∏ t, (P t).coeff 0 ^ nneg t := by
  haveI := charP_Fq' (Fq := Fq) p Kb
  obtain ⟨g, hg0, hg⟩ := bad_primes G hG hmax K hK i j
  obtain ⟨n, d, hn, hd, hdeg, hnp, hdp, hgn, hgd⟩ := choose_nd p g hg0
  obtain ⟨Mi, Mj, hMi, hMj, hMe, hA⟩ :=
    divisor_core p w hq G hG hmax K hK K'' hKK hK'' i j g hg0 hg n d hn hd hdeg hgn hgd
  exact ⟨n, d, Mi, Mj, hn, hd, hdeg, hnp, hdp, hMi, hMj, hMe, hA⟩

/-- **Arithmetic input of `simultaneous_divisor`** (sorried). Manuscript `lem:intertwiner`, second
paragraph, with the places of `M = E_λ E_μ` replaced by the primes of `A`: choose `n, d ∈ 𝔽_p[T]`,
`n` divisible by every prime of `A` below a place of bad reduction of `ψ_λ` or `ψ_μ`, `d ≡ 1` modulo
these primes, `deg d ≥ deg n + 2` (e.g. `n = T^b - T^a` with `T^a ≡ T^b` modulo the bad primes and
`d = 1 + T^2 n`), so `a = A/d` (`A = d + n` or `d + T n`) is a unit at the bad primes and at `∞`.
For each prime `𝔮` of `A` dividing `A d` and each place `x` of `K''` above `𝔮` (all of good
reduction), take a valuation ring `O_x` of `k̄` above `x`, a Frobenius `F_x` (decomposition group
onto the residue automorphisms) of residue degree `h_x = f(x/𝔮) deg 𝔮`, the exponent
`n_x = e(x/𝔮) ord_𝔮(a)` (split into positive and negative parts), and for `l ∈ {λ, μ}` the
characteristic polynomial `P_{l,x}` of the reduced Frobenius (Drinfeld; Gekeler). Then:
`∑ n_x h_x = [K'' : k] ∑_𝔮 ord_𝔮(a) deg 𝔮 = [K'':k] (deg A - deg d) = 0` (`∑_{x|𝔮} e f = [K'':k]`);
`lem:frobnorm` (`frobnorm_proof`) gives `(P_{l,x}(0)) = 𝔴^{f(x/𝔴)}` in `B_l`, `𝔴 = x ∩ B_l`, so
`∏ P_{l,x}(0)^{n_x}` has divisor `∑_𝔴 ∑_{x|𝔴} e(x/𝔴) f(x/𝔴) ord_𝔴(a) 𝔴 = M_l div(a)` with
`M_l = [K'' : E_l]` (so `M_l e_l = [K'' : k]`), hence equals `u a^{M_l}` with `u ∈ B_l^×`. -/
theorem frob_places (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (i j : Fin G.n) :
    ∃ (n d : Polynomial Fq) (Mi Mj : ℕ), n ≠ 0 ∧ d ≠ 0 ∧ n.natDegree + 2 ≤ d.natDegree ∧
      (∀ k, n.coeff k ^ p = n.coeff k) ∧ (∀ k, d.coeff k ^ p = d.coeff k) ∧ 0 < Mi ∧ 0 < Mj ∧
      Mi * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) =
        Mj * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j))) ∧
      ∀ A ∈ ({d + n, d + Polynomial.X * n} : Set (Polynomial Fq)),
        ∃ (T : ℕ) (O : Fin T → ValuationSubring Kb) (h : Fin T → ℕ)
          (F : Fin T → Kb ≃ₐ[K''] Kb) (npos nneg : Fin T → ℕ),
          (∀ t, IsFrobAt Fq K'' (O t) (h t) (F t)) ∧
          ∑ t, npos t * h t = ∑ t, nneg t * h t ∧
          ∀ (l : Fin G.n) (M D : ℕ), (l = i ∧ M = Mi) ∨ (l = j ∧ M = Mj) →
            D * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls l))) =
              (G.cd.ψ (G.cd.cls l)).r →
            (∀ t, IsGoodRedAt (G.cd.ψ (G.cd.cls l)) (O t)) ∧
            ∃ (P : Fin T → Polynomial Kb) (u : Kb),
              (∀ t, IsFrobCharPoly (G.cd.ψ (G.cd.cls l)) (O t) (h t) D (P t)) ∧
              (∀ t, (P t).coeff 0 ≠ 0) ∧
              u ≠ 0 ∧ u ∈ endDiffs (G.cd.ψ (G.cd.cls l)) ∧ u⁻¹ ∈ endDiffs (G.cd.ψ (G.cd.cls l)) ∧
              (∏ t, (P t).coeff 0 ^ npos t) * polyToK d ^ M =
                u * polyToK A ^ M * ∏ t, (P t).coeff 0 ^ nneg t := by
  obtain ⟨n, d, Mi, Mj, hn, hd, hdeg, hnp, hdp, hMi, hMj, hMe, hA⟩ :=
    divisor_bookkeeping p w hq G hG hmax K hK K'' hKK hK'' i j
  refine ⟨n, d, Mi, Mj, hn, hd, hdeg, hnp, hdp, hMi, hMj, hMe, fun A hAm => ?_⟩
  obtain ⟨T, O, h, npos, nneg, hcard, hsum, hl⟩ := hA A hAm
  choose F hF using fun t => frob_exists K'' hK'' (O t) (h t) (hcard t)
  refine ⟨T, O, h, F, npos, nneg, hF, hsum, fun l M D hlM hD => ?_⟩
  obtain ⟨hgood, hP⟩ := hl l M D hlM hD
  have hsl : (G.cd.ψ (G.cd.cls l)).s = 1 := by rw [← hG.2 l]; exact G.s_eq l
  choose P hP' hP0 using fun t => frob_charpoly _ hsl (hmax _) K hK.1 (hK.2.1 _) (hK.2.2 _)
    K'' hKK hK'' (O t) (hgood t) (h t) (hcard t) D hD
  obtain ⟨u, hu0, hu, hu', hrel⟩ := hP P hP' hP0
  exact ⟨hgood, P, u, hP', hP0, hu0, hu, hu', hrel⟩

/-- **Units of `B` are roots of unity**: if `u ≠ 0` and `u^{-1}` are differentials of
endomorphisms, then `ψ_u` is bijective on `k̄`, so (being separable) it has `τ`-degree `0`,
`ψ_u = u`, and `u ψ_T = ψ_T u` forces `u^{q^r} = u`. -/
theorem unit_root_of_unity (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (hs : ψ.s = 1) {u : Kb} (hu0 : u ≠ 0)
    (hu : u ∈ endDiffs ψ) (hu' : u⁻¹ ∈ endDiffs ψ) : ∃ k : ℕ, 0 < k ∧ u ^ k = 1 := by
  classical
  obtain ⟨he, he0⟩ := endOf_spec' ψ hu
  set e := endOf ψ u with he_def
  set U1 : endDiffSubring ψ hs := ⟨u, hu⟩ with hU1
  set U2 : endDiffSubring ψ hs := ⟨u⁻¹, hu'⟩ with hU2
  have hU12 : U2 * U1 = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
  have hker : ∀ z : Kb, evalAdd (Fintype.card Fq) e z = 0 → z = 0 := by
    intro z hz
    have h1 : evalEnd ψ hs (U2 * U1) z = z := by
      rw [hU12, map_one]
      rfl
    have h2 : evalEnd ψ hs (U2 * U1) z = evalEnd ψ hs U2 (evalEnd ψ hs U1 z) := by
      rw [map_mul]; rfl
    have h3 : evalEnd ψ hs U1 z = evalAdd (Fintype.card Fq) e z :=
      evalEnd_apply_of ψ hs he U1 he0 z
    rw [h2, h3, hz, map_zero] at h1
    exact h1.symm
  have hcard : Nat.card {z : Kb // evalAdd (Fintype.card Fq) e z = 0} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((hker a a.2).trans (hker b b.2).symm)⟩,
      ⟨⟨0, evalAdd_endo_zero ψ he⟩⟩⟩
  have hdeg : ∀ a, 0 < a → e a = 0 := by
    intro a ha
    by_contra hne
    have h := pow_le_natCard_ker ψ he (by rw [he0]; exact hu0) hne
    rw [hcard] at h
    have h1 : 1 < Fintype.card Fq := Fintype.one_lt_card
    have : 1 < Fintype.card Fq ^ a := Nat.one_lt_pow ha.ne' h1
    omega
  have hC : addSkew p w e = SkewLaurent.C _ u := by
    ext m
    rw [addSkew_coeff p w (endo_fin he)]
    show twOfAdd e m = (single 0 u : Lk (Kb := Kb) p w).coeff m
    rw [coeff_single, twOfAdd]
    by_cases hm : m = 0
    · subst hm; simp [he0]
    · rw [if_neg hm]
      split_ifs with h1
      · exact hdeg _ (by omega)
      · rfl
  have hcomm := endo_comm' p w ψ hq he (isMorphG_phi ψ hs)
  rw [hC] at hcomm
  have hc := congrArg (fun f : Lk (Kb := Kb) p w => f.coeff ψ.r) hcomm
  change (single 0 u * addSkew p w ψ.phiCoeffsG).coeff ψ.r =
    (addSkew p w ψ.phiCoeffsG * single 0 u).coeff ψ.r at hc
  rw [coeff_single_mul, coeff_mul_single, sub_zero, phi_coeff_r, zpow_zero,
    RingAut.one_apply, zpow_natCast, qFrob_pow_apply] at hc
  have hr0 : ψ.κ ψ.r ≠ 0 := ψ.κ_top
  have hpow : u ^ (p ^ (w * ψ.r)) = u := by
    have := hc.symm
    rw [mul_comm] at this
    exact mul_right_cancel₀ hr0 this
  refine ⟨p ^ (w * ψ.r) - 1, ?_, ?_⟩
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hw : 0 < w * ψ.r := by
      have h1 : 1 < Fintype.card Fq := Fintype.one_lt_card
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [hq, h0, pow_zero] at h1; omega
      · exact Nat.mul_pos h0 ψ.r_pos
    have : 1 < p ^ (w * ψ.r) := Nat.one_lt_pow hw.ne' hp
    omega
  · have hpos : 1 ≤ p ^ (w * ψ.r) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have : u ^ (p ^ (w * ψ.r) - 1) * u = 1 * u := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul, hpow]
    exact mul_right_cancel₀ hu0 this

theorem twistPow_natCast (a : ℕ) (x : Kb) :
    twistPow Fq (a : ℤ) x = x ^ (Fintype.card Fq ^ a) := by
  simp [twistPow]

/-- **A Frobenius element has Weil degree `h`**: on roots of unity (which lie in `O` and have
distinct residues) `σ x ≡ x^{q^h}` forces `σ x = x^{q^h}`. -/
theorem isWeilDeg_of_frob (hq : Fintype.card Fq = p ^ w)
    {K'' : IntermediateField (RatFunc Fq) Kb} {O : ValuationSubring Kb} {h : ℕ}
    {σ : Kb ≃ₐ[K''] Kb} (hσ : IsFrobAt Fq K'' O h σ) : IsWeilDeg Fq σ (h : ℤ) := by
  intro x hx
  rw [twistPow_natCast]
  obtain ⟨j, hj, hxj⟩ := hx
  have hxO := rootOfUnity_mem O ⟨j, hj, hxj⟩
  obtain ⟨-, hnu⟩ := hσ.2 x hxO
  set δ := σ x - x ^ (Fintype.card Fq ^ h) with hδ
  have hδj : δ ^ (Fintype.card Fq ^ j) = δ := by
    have hfr : ∀ a b : Kb, (a - b) ^ (Fintype.card Fq ^ j) =
        a ^ (Fintype.card Fq ^ j) - b ^ (Fintype.card Fq ^ j) := by
      intro a b
      rw [hq, ← pow_mul]
      exact sub_pow_char_pow a b _
    rw [hδ, hfr, ← map_pow, hxj, ← pow_mul, mul_comm, pow_mul, hxj]
  by_contra hne
  have hδ0 : δ ≠ 0 := sub_ne_zero.2 hne
  rcases (ValuationSubring.mem_nonunits_iff_or O).1 hnu with h0 | hinv
  · exact hδ0 h0
  · exact hinv (rootOfUnity_mem O ⟨j, hj, by rw [inv_pow, hδj]⟩)

theorem isWeilDeg_one {K'' : IntermediateField (RatFunc Fq) Kb} :
    IsWeilDeg Fq (1 : Kb ≃ₐ[K''] Kb) ((0 : ℕ) : ℤ) := by
  intro x _
  rw [twistPow_natCast]; simp

theorem isWeilDeg_mul {K'' : IntermediateField (RatFunc Fq) Kb} {σ τ : Kb ≃ₐ[K''] Kb} {a b : ℕ}
    (hσ : IsWeilDeg Fq σ (a : ℤ)) (hτ : IsWeilDeg Fq τ (b : ℤ)) :
    IsWeilDeg Fq (σ * τ) ((a + b : ℕ) : ℤ) := by
  intro x hx
  rw [twistPow_natCast, AlgEquiv.mul_apply, hτ x hx, twistPow_natCast, map_pow, hσ x hx,
    twistPow_natCast, ← pow_mul, ← pow_add, add_comm a b]

/-- `σ τ^{-1}` has Weil degree `0` if `σ` and `τ` have the same Weil degree. -/
theorem isWeilDeg_mul_inv {K'' : IntermediateField (RatFunc Fq) Kb} {σ τ : Kb ≃ₐ[K''] Kb} {H : ℕ}
    (hσ : IsWeilDeg Fq σ (H : ℤ)) (hτ : IsWeilDeg Fq τ (H : ℤ)) :
    IsWeilDeg Fq (σ * τ⁻¹) 0 := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := hx
  have h0 : twistPow Fq (0 : ℤ) x = x := by
    have := twistPow_natCast (Fq := Fq) 0 x
    simpa using this
  rw [h0, AlgEquiv.mul_apply]
  set y := τ⁻¹ x with hy
  have hyj : y ^ (Fintype.card Fq ^ j) = y := by rw [hy, ← map_pow, hxj]
  have hτy : τ y = x := by rw [hy]; exact AlgEquiv.apply_symm_apply τ x
  have h1 := hτ y ⟨j, hj, hyj⟩
  have h2 := hσ y ⟨j, hj, hyj⟩
  rw [h2, ← h1, hτy]

variable (Fq) in
/-- Pairs `(σ, a)` with `σ` of Weil degree `a ≥ 0`, a monoid under `(σ, a)(τ, b) = (στ, a + b)`. -/
def weilSub (K'' : IntermediateField (RatFunc Fq) Kb) :
    Submonoid ((Kb ≃ₐ[K''] Kb) × Multiplicative ℕ) where
  carrier := {x | IsWeilDeg Fq x.1 ((Multiplicative.toAdd x.2 : ℕ) : ℤ)}
  one_mem' := isWeilDeg_one
  mul_mem' := fun ha hb => isWeilDeg_mul ha hb

theorem rho_one' (ψ : DrinfeldData Fq Kb) (K K'' : IntermediateField (RatFunc Fq) Kb)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z) :
    rho p w Z (1 : Kb ≃ₐ[K''] Kb) 0 = 1 := by
  obtain ⟨zI, h1, h2⟩ := skew_inv (skewOf_adm_ne_zero p w hZ)
  unfold rho
  rw [single_zero_one', mul_one, ring_inverse_eq h1 h2]
  have : skewOf (s := qFrob (Kb := Kb) p w) (fun m => (1 : Kb ≃ₐ[K''] Kb) (Z m)) = skewOf Z := rfl
  rw [this, h1]

/-- `ρ` as a monoid homomorphism from Weil pairs to `𝔇_ψ` (Zywina Lemma 2.2(v)). -/
def rhoHom (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (K K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (hκ : ∀ j, ψ.κ j ∈ K)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z) : weilSub Fq K'' →* frakD p w ψ where
  toFun x := ⟨rho p w Z x.1.1 ((Multiplicative.toAdd x.1.2 : ℕ) : ℤ),
    rho_mem_frakD_deg p w hq ψ K K'' hKK hend Z hZ _ _ x.2⟩
  map_one' := Subtype.ext (rho_one' p w ψ K K'' Z hZ)
  map_mul' x y := by
    apply Subtype.ext
    have := rho_mul p w hq ψ K K'' hKK hκ Z hZ x.1.1 y.1.1
      ((Multiplicative.toAdd x.1.2 : ℕ) : ℤ) ((Multiplicative.toAdd y.1.2 : ℕ) : ℤ) x.2
    show rho p w Z (x.1.1 * y.1.1) (((Multiplicative.toAdd x.1.2 + Multiplicative.toAdd y.1.2 : ℕ)) : ℤ) =
      rho p w Z x.1.1 ((Multiplicative.toAdd x.1.2 : ℕ) : ℤ) * rho p w Z y.1.1 ((Multiplicative.toAdd y.1.2 : ℕ) : ℤ)
    rw [Nat.cast_add]
    exact this

theorem rhoHom_coe (hq : Fintype.card Fq = p ^ w) (ψ : DrinfeldData Fq Kb)
    (K K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (hκ : ∀ j, ψ.κ j ∈ K)
    (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z) (x : weilSub Fq K'') :
    ((rhoHom p w hq ψ K K'' hKK hκ hend Z hZ x : frakD p w ψ) : Lk (Kb := Kb) p w) =
      rho p w Z x.1.1 ((Multiplicative.toAdd x.1.2 : ℕ) : ℤ) := rfl

theorem weil_list_fst {K'' : IntermediateField (RatFunc Fq) Kb} {T : ℕ} (W : Fin T → weilSub Fq K'')
    (e : Fin T → ℕ) :
    (((List.finRange T).map fun t => W t ^ e t).prod : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).1 =
      ((List.finRange T).map fun t => (W t : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).1 ^ e t).prod := by
  have := map_list_prod ((MonoidHom.fst _ _).comp (weilSub Fq K'').subtype)
    ((List.finRange T).map fun t => W t ^ e t)
  rw [List.map_map] at this
  exact this

theorem weil_list_snd {K'' : IntermediateField (RatFunc Fq) Kb} {T : ℕ} (W : Fin T → weilSub Fq K'')
    (e : Fin T → ℕ) :
    Multiplicative.toAdd
        (((List.finRange T).map fun t => W t ^ e t).prod : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).2 =
      ∑ t, e t * Multiplicative.toAdd (W t : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).2 := by
  have := map_list_prod ((MonoidHom.snd _ _).comp (weilSub Fq K'').subtype)
    ((List.finRange T).map fun t => W t ^ e t)
  rw [List.map_map] at this
  change Multiplicative.toAdd (((MonoidHom.snd _ _).comp (weilSub Fq K'').subtype) _) = _
  rw [this, ← Fin.prod_univ_def, toAdd_prod]
  apply Finset.sum_congr rfl
  intro t _
  rw [Function.comp_apply, map_pow, toAdd_pow, smul_eq_mul]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Norm relation for one class** (assembly of `lem:intertwiner`, second paragraph): from
Frobenius data at good places (`frob_places`), `H_ZywinaNorm` gives `N(ρ(F_x)) = ((-1)^D ψ_{P_x(0)})^D`,
`γ = γ_+ γ_-^{-1}` has Weil degree `0`, `ρ(γ) ρ(γ_-) = ρ(γ_+)`, and the relation
`∏ P_x(0)^{n_x^+} d^M = u A^M ∏ P_x(0)^{n_x^-}` in `B` gives
`N(ρ(γ)) ψ_d^{MD} = ε ψ_A^{MD}`, `ε = ± ψ_u^D` a central root of unity. -/
theorem norm_rel_of_frob (hZN : H_ZywinaNorm Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (Z : ℤ → Kb) (hZ : IsAdmissibleSeries ψ K Z)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) (M : ℕ)
    {T : ℕ} (O : Fin T → ValuationSubring Kb) (h : Fin T → ℕ) (F : Fin T → Kb ≃ₐ[K''] Kb)
    (npos nneg : Fin T → ℕ) (hF : ∀ t, IsFrobAt Fq K'' (O t) (h t) (F t))
    (hgood : ∀ t, IsGoodRedAt ψ (O t))
    (P : Fin T → Polynomial Kb) (hP : ∀ t, IsFrobCharPoly ψ (O t) (h t) D (P t))
    (hP0 : ∀ t, (P t).coeff 0 ≠ 0)
    (u : Kb) (hu0 : u ≠ 0) (hu : u ∈ endDiffs ψ) (hu' : u⁻¹ ∈ endDiffs ψ) (d A : Polynomial Fq)
    (hrel : (∏ t, (P t).coeff 0 ^ npos t) * polyToK d ^ M =
      u * polyToK A ^ M * ∏ t, (P t).coeff 0 ^ nneg t)
    (hdeg : ∑ t, npos t * h t = ∑ t, nneg t * h t) :
    IsWeilDeg Fq (((List.finRange T).map fun t => F t ^ npos t).prod *
      (((List.finRange T).map fun t => F t ^ nneg t).prod)⁻¹) 0 ∧
    ∃ ε : Lk (Kb := Kb) p w, ε ∈ frakD p w ψ ∧ (∀ y ∈ frakD p w ψ, ε * y = y * ε) ∧
      (∃ k : ℕ, 0 < k ∧ ε ^ k = 1) ∧
      ∀ y : frakD p w ψ, (y : Lk (Kb := Kb) p w) = rho p w Z
          (((List.finRange T).map fun t => F t ^ npos t).prod *
            (((List.finRange T).map fun t => F t ^ nneg t).prod)⁻¹) 0 →
        ((Algebra.norm (Subring.center (frakD p w ψ)) y : frakD p w ψ) : Lk (Kb := Kb) p w) *
            psiSkew p w ψ d ^ (M * D) =
          ε * psiSkew p w ψ A ^ (M * D) := by
  classical
  set W : Fin T → weilSub Fq K'' := fun t =>
    ⟨(F t, Multiplicative.ofAdd (h t)), isWeilDeg_of_frob p w hq (hF t)⟩ with hW
  set wp := ((List.finRange T).map fun t => W t ^ npos t).prod with hwp
  set wn := ((List.finRange T).map fun t => W t ^ nneg t).prod with hwn
  set γp := ((List.finRange T).map fun t => F t ^ npos t).prod with hγp
  set γn := ((List.finRange T).map fun t => F t ^ nneg t).prod with hγn
  set H := ∑ t, npos t * h t with hH
  have hp1 : (wp : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).1 = γp := weil_list_fst W npos
  have hn1 : (wn : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).1 = γn := weil_list_fst W nneg
  have hp2 : Multiplicative.toAdd (wp : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).2 = H :=
    weil_list_snd W npos
  have hn2 : Multiplicative.toAdd (wn : (Kb ≃ₐ[K''] Kb) × Multiplicative ℕ).2 = H := by
    rw [hdeg]; exact weil_list_snd W nneg
  have hWp : IsWeilDeg Fq γp (H : ℤ) := by have := wp.2; rwa [← hp1, ← hp2]
  have hWn : IsWeilDeg Fq γn (H : ℤ) := by have := wn.2; rwa [← hn1, ← hn2]
  have hγ0 : IsWeilDeg Fq (γp * γn⁻¹) 0 := isWeilDeg_mul_inv hWp hWn
  -- `ρ(γ) ρ(γ_-) = ρ(γ_+)`
  have hρ := rho_mul p w hq ψ K K'' hKK hκ Z hZ (γp * γn⁻¹) γn 0 (H : ℤ) hγ0
  rw [inv_mul_cancel_right, zero_add] at hρ
  set ρh := rhoHom p w hq ψ K K'' hKK hκ hend Z hZ with hρh
  have hρp : ((ρh wp : frakD p w ψ) : Lk (Kb := Kb) p w) = rho p w Z γp (H : ℤ) := by
    rw [hρh, rhoHom_coe, hp1, hp2]
  have hρn : ((ρh wn : frakD p w ψ) : Lk (Kb := Kb) p w) = rho p w Z γn (H : ℤ) := by
    rw [hρh, rhoHom_coe, hn1, hn2]
  -- norms of Frobenius elements
  set 𝔷 := endHomZ p w ψ hs hq with h𝔷
  set c : Fin T → endDiffSubring ψ hs := fun t => ⟨(P t).coeff 0, (hP t).2.2.1 0⟩ with hc
  set NR : weilSub Fq K'' →* Subring.center (frakD p w ψ) :=
    (Algebra.norm (Subring.center (frakD p w ψ))).comp ρh with hNR
  obtain ⟨-, hZN2⟩ := hZN p w hq ψ K hs hmψ hKf hκ hend
  obtain ⟨-, hZN3⟩ := hZN2 Z hZ K'' hKK hK'' D hD
  have hNt : ∀ t, NR (W t) = ((-1) ^ D * 𝔷 (c t)) ^ D := by
    intro t
    obtain ⟨hX, hκO, hrO, hbO⟩ := hgood t
    obtain ⟨hPm, hPd, hPc, hPirr, hPred⟩ := hP t
    exact hZN3 (O t) hX hκO hrO hbO (h t) (hF t).1 (F t) (hF t).2 (P t) hPm hPd hPc hPirr hPred
      (ρh (W t)) (𝔷 (c t)) rfl rfl
  have hNlist : ∀ e : Fin T → ℕ, NR (((List.finRange T).map fun t => W t ^ e t).prod) =
      ∏ t, (((-1) ^ D * 𝔷 (c t)) ^ D) ^ e t := by
    intro e
    rw [map_list_prod, List.map_map, Fin.prod_univ_def]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, map_pow, hNt]
  have hsq : ∀ e : Fin T → ℕ, (∏ t, ((-1 : Subring.center (frakD p w ψ)) ^ D) ^ (D * e t)) *
      (∏ t, ((-1 : Subring.center (frakD p w ψ)) ^ D) ^ (D * e t)) = 1 := by
    intro e
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro t _
    rw [← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow]
  have hsplit : ∀ e : Fin T → ℕ, ∏ t, (((-1) ^ D * 𝔷 (c t)) ^ D) ^ e t =
      (∏ t, ((-1 : Subring.center (frakD p w ψ)) ^ D) ^ (D * e t)) *
        𝔷 (∏ t, c t ^ e t) ^ D := by
    intro e
    rw [map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t _
    rw [map_pow]; ring
  set sp := ∏ t, ((-1 : Subring.center (frakD p w ψ)) ^ D) ^ (D * npos t) with hsp
  set sn := ∏ t, ((-1 : Subring.center (frakD p w ψ)) ^ D) ^ (D * nneg t) with hsn
  set Cp := ∏ t, c t ^ npos t with hCp
  set Cn := ∏ t, c t ^ nneg t with hCn
  set U : endDiffSubring ψ hs := ⟨u, hu⟩ with hU
  have hrel' : Cp * polyD ψ hs d ^ M = U * polyD ψ hs A ^ M * Cn := by
    have hinj : Function.Injective (endDiffSubring ψ hs).subtype := Subtype.val_injective
    apply hinj
    rw [hCp, hCn, map_mul, map_mul, map_mul, map_pow, map_pow, map_prod, map_prod]
    simp only [map_pow]
    exact hrel
  have hZrel : 𝔷 Cp ^ D * 𝔷 (polyD ψ hs d) ^ (M * D) =
      𝔷 U ^ D * 𝔷 (polyD ψ hs A) ^ (M * D) * 𝔷 Cn ^ D := by
    have := congrArg (fun x => 𝔷 x ^ D) hrel'
    simp only [map_mul, map_pow] at this
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at this
    exact this
  have hNy : ∀ y : frakD p w ψ, (y : Lk (Kb := Kb) p w) = rho p w Z (γp * γn⁻¹) 0 →
      Algebra.norm (Subring.center (frakD p w ψ)) y * (sn * 𝔷 Cn ^ D) = sp * 𝔷 Cp ^ D := by
    intro y hy
    have hyy : ρh wp = y * ρh wn := Subtype.ext (by rw [Subring.coe_mul, hρp, hρn, hy]; exact hρ)
    have := congrArg (Algebra.norm (Subring.center (frakD p w ψ))) hyy
    rw [map_mul] at this
    have e1 : Algebra.norm (Subring.center (frakD p w ψ)) (ρh wp) = NR wp := rfl
    have e2 : Algebra.norm (Subring.center (frakD p w ψ)) (ρh wn) = NR wn := rfl
    rw [e1, e2, hwp, hwn, hNlist, hNlist, hsplit, hsplit] at this
    exact this.symm
  -- the unit `ε`
  obtain ⟨k, hk, huk⟩ := unit_root_of_unity p w hq ψ hs hu0 hu hu'
  have hUk : U ^ k = 1 := Subtype.ext (by simp [hU, huk])
  set ε0 : Subring.center (frakD p w ψ) := sn * sp * 𝔷 U ^ D with hε0
  have hε0k : ε0 ^ (2 * k) = 1 := by
    calc ε0 ^ (2 * k) = (sn * sn) ^ k * (sp * sp) ^ k * (𝔷 (U ^ k)) ^ (2 * D) := by
          rw [hε0, map_pow]; ring
      _ = 1 := by rw [hsq, hsq, hUk, map_one]; simp
  have hsn : IsUnit sn := ⟨⟨sn, sn, hsq nneg, hsq nneg⟩, rfl⟩
  have hCn0 : 𝔷 Cn ≠ 0 := by
    intro h0
    have hinj : Function.Injective 𝔷 := by
      intro a b hab
      apply endHom_injective p w ψ hs hq
      rw [← endHomZ_coe, ← endHomZ_coe, hab]
    have : Cn = 0 := hinj (by rw [h0, map_zero])
    rw [hCn, Finset.prod_eq_zero_iff] at this
    obtain ⟨t, -, ht⟩ := this
    exact hP0 t (congrArg Subtype.val (pow_eq_zero_iff'.1 ht).1)
  obtain ⟨z', hz'⟩ := ZD_inv p w ψ hCn0
  have hunit : IsUnit (sn * 𝔷 Cn ^ D) := hsn.mul ((show IsUnit (𝔷 Cn) from ⟨⟨_, z', hz', by rw [mul_comm]; exact hz'⟩, rfl⟩).pow D)
  set ι : Subring.center (frakD p w ψ) →+* Lk (Kb := Kb) p w :=
    (frakD p w ψ).subtype.comp (Subring.center (frakD p w ψ)).subtype with hι
  refine ⟨hγ0, ι ε0, (ε0 : frakD p w ψ).2, fun y hy => (mem_ZD_iff p w ψ _).1 ε0.2 y hy,
    ⟨2 * k, by omega, by rw [← map_pow, hε0k, map_one]⟩, ?_⟩
  intro y hy
  have heq : Algebra.norm (Subring.center (frakD p w ψ)) y * 𝔷 (polyD ψ hs d) ^ (M * D) =
      ε0 * 𝔷 (polyD ψ hs A) ^ (M * D) := by
    apply hunit.mul_left_inj.1
    have h1 := hNy y hy
    have h3 := hsq nneg
    linear_combination 𝔷 (polyD ψ hs d) ^ (M * D) * h1 + sp * hZrel -
      sp * 𝔷 U ^ D * 𝔷 (polyD ψ hs A) ^ (M * D) * 𝔷 Cn ^ D * h3
  have := congrArg ι heq
  simp only [map_mul, map_pow] at this
  have hd : ι (𝔷 (polyD ψ hs d)) = psiSkew p w ψ d := endHom_polyD p w ψ hs hq d
  have hA : ι (𝔷 (polyD ψ hs A)) = psiSkew p w ψ A := endHom_polyD p w ψ hs hq A
  rw [hd, hA] at this
  exact this

/-- **A simultaneous principal divisor** (`lem:intertwiner`, second paragraph): `frob_places`
(arithmetic input) and `norm_rel_of_frob` (assembly, with `H_ZywinaNorm`), `N_l = M_l D_l`. -/
theorem simultaneous_divisor (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (i j : Fin G.n) :
    ∃ (n d : Polynomial Fq) (Ni Nj : ℕ), SimDivisor p w G Zc K'' i j n d Ni Nj := by
  obtain ⟨n, d, Mi, Mj, hn, hd, hdeg, hnp, hdp, hMi, hMj, hMe, hA⟩ :=
    frob_places p w hq G hG hmax K hK K'' hKK hK'' i j
  have hsl : ∀ l : Fin G.n, (G.cd.ψ (G.cd.cls l)).s = 1 := fun l => by
    rw [← hG.2 l]; exact G.s_eq l
  obtain ⟨Di, hDi⟩ := finrank_endField_dvd_r G hG i
  obtain ⟨Dj, hDj⟩ := finrank_endField_dvd_r G hG j
  have hDi' : Di * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i))) =
      (G.cd.ψ (G.cd.cls i)).r := by rw [hDi, mul_comm]
  have hDj' : Dj * Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j))) =
      (G.cd.ψ (G.cd.cls j)).r := by rw [hDj, mul_comm]
  have hDi0 : 0 < Di := by
    rcases Nat.eq_zero_or_pos Di with h0 | h0
    · have := (G.cd.ψ (G.cd.cls i)).r_pos; rw [hDi, h0, mul_zero] at this; omega
    · exact h0
  have hDj0 : 0 < Dj := by
    rcases Nat.eq_zero_or_pos Dj with h0 | h0
    · have := (G.cd.ψ (G.cd.cls j)).r_pos; rw [hDj, h0, mul_zero] at this; omega
    · exact h0
  refine ⟨n, d, Mi * Di, Mj * Dj, hn, hd, hdeg, hnp, hdp, Nat.mul_pos hMi hDi0,
    Nat.mul_pos hMj hDj0, ?_, ?_⟩
  · rw [hDi, hDj]
    set ei := Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls i)))
    set ej := Module.finrank (RatFunc Fq) (endField (G.cd.ψ (G.cd.cls j)))
    calc Mi * Di * ei ^ 2 * (ej * Dj) = (Mi * ei) * (Di * ei * ej * Dj) := by ring
      _ = (Mj * ej) * (Di * ei * ej * Dj) := by rw [hMe]
      _ = Mj * Dj * ej ^ 2 * (ei * Di) := by ring
  · intro A hAmem
    obtain ⟨T, O, h, F, npos, nneg, hF, hsum, hl⟩ := hA A hAmem
    obtain ⟨hgi, Pi, ui, hPi, hPi0, hui0, hui, hui', hreli⟩ := hl i Mi Di (Or.inl ⟨rfl, rfl⟩) hDi'
    obtain ⟨hgj, Pj, uj, hPj, hPj0, huj0, huj, huj', hrelj⟩ := hl j Mj Dj (Or.inr ⟨rfl, rfl⟩) hDj'
    have hi := norm_rel_of_frob p w hZ.2 hq _ (hsl i) (hmax _) K hK.1 (hK.2.1 _) (hK.2.2 _)
      (Zc _) (hZc _) K'' hKK hK'' Di hDi' Mi O h F npos nneg hF hgi Pi hPi hPi0 ui hui0 hui hui'
      d A hreli hsum
    have hj := norm_rel_of_frob p w hZ.2 hq _ (hsl j) (hmax _) K hK.1 (hK.2.1 _) (hK.2.2 _)
      (Zc _) (hZc _) K'' hKK hK'' Dj hDj' Mj O h F npos nneg hF hgj Pj hPj hPj0 uj huj0 huj huj'
      d A hrelj hsum
    refine ⟨_, hi.1, ?_⟩
    rintro l N (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hi.2
    · exact hj.2

end SimDivisor

/-- **Centres, norms and the comparison** (the rest of the manuscript proof): if `c(y) = R y R'`
maps `𝔇_μ` onto `𝔇_λ`, then `r_λ = r_μ` and `c(Φ_μ) = Φ_λ`. -/
theorem conj_phi (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (R R' : LF p F) (hRR' : R * R' = 1) (hR'R : R' * R = 1)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R)
    (hD : ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls j)), ∃ y' ∈ frakD p w (G.cd.ψ (G.cd.cls i)),
      R * embedL p w F y * R' = embedL p w F y')
    (hD' : ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls i)), ∃ y' ∈ frakD p w (G.cd.ψ (G.cd.cls j)),
      R' * embedL p w F y * R = embedL p w F y') :
    (G.cd.ψ (G.cd.cls i)).r = (G.cd.ψ (G.cd.cls j)).r ∧
      R * embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) * R' =
        embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X) := by
  have hw := w_pos_of_card p w hq
  have hsi : (G.cd.ψ (G.cd.cls i)).s = 1 := by rw [← hG.2 i]; exact G.s_eq i
  have hsj : (G.cd.ψ (G.cd.cls j)).s = 1 := by rw [← hG.2 j]; exact G.s_eq j
  have hΦi : psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X ∈ frakD p w (G.cd.ψ (G.cd.cls i)) := by
    rw [psiSkew_X]; exact phi_mem_frakD p w hq _
  have hΦj : psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X ∈ frakD p w (G.cd.ψ (G.cd.cls j)) := by
    rw [psiSkew_X]; exact phi_mem_frakD p w hq _
  set Φi := psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X with hΦidef
  set Φj := psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X with hΦjdef
  obtain ⟨φ', hφ'mem, hφ'⟩ := hD Φj hΦj
  have hφ'c : ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls i)), φ' * y = y * φ' :=
    conj_central p w F hw _ _ R R' hRR' hR'R hD' (fun y hy => phi_comm_frakD p w hsj hy) hφ'
  have hcφ : Commute φ' Φi := hφ'c Φi hΦi
  -- the comparison
  obtain ⟨n, d, Ni, Nj, hsd⟩ :=
    simultaneous_divisor p w hZ hq G hG hmax K hK Zc hZc K'' hKK hK'' i j
  obtain ⟨bi, bj, hb⟩ := comparison p w hZ hq G hG hmax K hK Zc hZc K'' hKK hK'' F i j R R' hRR'
    hR'R hcomm hD hD' (norm_conj p w F hw _ _ R R' hRR' hR'R hD hD')
    (finrank_conj p w F hw _ _ R R' hRR' hR'R hD hD') n d Ni Nj hsd
  simp only [embedL_eq p w F hw] at hb hφ' ⊢
  have hpow : φ' ^ p ^ bj = Φi ^ p ^ bi := by
    apply embRing_injective p w F hw
    rw [map_pow, ← hφ', ← conj_pow R R' _ hRR' hR'R, ← map_pow, hb]
  have hmain : φ' = Φi := by
    rcases lt_trichotomy bi bj with hlt | heq | hgt
    · exfalso
      obtain ⟨c0, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 : (φ' ^ p ^ (c0 + 1)) ^ p ^ bi = Φi ^ p ^ bi := by
        rw [← pow_mul, ← pow_add, show c0 + 1 + bi = bi + c0 + 1 by omega, hpow]
      have h2 := eq_of_pow_char_pow p w (hcφ.pow_left _) bi h1
      apply no_twist p w hZ hq G hG hmax K hK i
      refine ⟨φ' ^ p ^ c0, Subring.pow_mem _ hφ'mem _, fun y hy => (Commute.pow_left (hφ'c y hy : Commute φ' y) _).eq, ?_⟩
      rw [← pow_mul, ← pow_succ, h2]
    · subst heq; exact eq_of_pow_char_pow p w hcφ bi hpow
    · exfalso
      obtain ⟨c0, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have h1 : φ' ^ p ^ bj = (Φi ^ p ^ (c0 + 1)) ^ p ^ bj := by
        rw [← pow_mul, ← pow_add, show c0 + 1 + bj = bj + c0 + 1 by omega, hpow]
      have h2 := eq_of_pow_char_pow p w (hcφ.pow_right _) bj h1
      obtain ⟨x', hx'mem, hx'⟩ := hD' Φi hΦi
      simp only [embedL_eq p w F hw] at hx'
      have hx'c : ∀ y ∈ frakD p w (G.cd.ψ (G.cd.cls j)), x' * y = y * x' :=
        conj_central p w F hw _ _ R' R hR'R hRR' hD (fun y hy => phi_comm_frakD p w hsi hy)
          (by simp only [embedL_eq p w F hw]; exact hx')
      have h3 : Φj = x' ^ p ^ (c0 + 1) := by
        apply embRing_injective p w F hw
        have : embRing p w F hw Φj = R' * (R * embRing p w F hw Φj * R') * R := by
          simp only [← mul_assoc, hR'R, one_mul]; rw [mul_assoc, hR'R, mul_one]
        rw [this, hφ', h2, map_pow, map_pow, conj_pow R' R _ hR'R hRR', hx']
      apply no_twist p w hZ hq G hG hmax K hK j
      refine ⟨x' ^ p ^ c0, Subring.pow_mem _ hx'mem _, fun y hy => (Commute.pow_left (hx'c y hy : Commute x' y) _).eq, ?_⟩
      rw [← pow_mul, ← pow_succ, ← h3]
  rw [hmain] at hφ'
  refine ⟨?_, hφ'⟩
  -- degrees: `R Φ_μ = Φ_λ R`
  have hR0 : R ≠ 0 := by rintro rfl; rw [zero_mul] at hRR'; exact skew_one_ne_zero hRR'.symm
  obtain ⟨a, ha, hat⟩ := SkewLaurent.exists_top' hR0
  have hRΦ : R * embRing p w F hw Φj = embRing p w F hw Φi * R := by
    rw [← hφ']; simp only [mul_assoc, hR'R, mul_one]
  obtain ⟨tj, tj'⟩ := emb_phi_top p w F hw (G.cd.ψ (G.cd.cls j))
  obtain ⟨ti, ti'⟩ := emb_phi_top p w F hw (G.cd.ψ (G.cd.cls i))
  obtain ⟨e1, e1'⟩ := top_mul_exact ha hat tj tj'
  obtain ⟨e2, e2'⟩ := top_mul_exact ti ti' ha hat
  rw [hRΦ] at e1 e1'
  have := top_unique e1 e1' e2 e2'
  have hw' : (w : ℤ) ≠ 0 := by exact_mod_cast hw.ne'
  have : ((G.cd.ψ (G.cd.cls j)).r : ℤ) = (G.cd.ψ (G.cd.cls i)).r :=
    mul_left_cancel₀ hw' (by linarith)
  exact_mod_cast this.symm

/-- **`lem:intertwiner`**, the frozen `Sec9Draft.intertwiner`. -/
theorem intertwiner_proof (hZ : H_Zywina Fq Kb) (hq : Fintype.card Fq = p ^ w)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'') (hK'' : FiniteDimensional (RatFunc Fq) K'')
    (F : Type u) [Field F] [Algebra Kb F] [CharP F p] [PerfectRing F p]
    (i j : Fin G.n) (R : LF p F) (hR : R ≠ 0)
    (hcomm : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R) :
    (G.cd.ψ (G.cd.cls i)).r = (G.cd.ψ (G.cd.cls j)).r ∧
      R * embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls j)) Polynomial.X) =
        embedL p w F (psiSkew p w (G.cd.ψ (G.cd.cls i)) Polynomial.X) * R := by
  obtain ⟨R', hRR', hR'R⟩ := skew_inv hR
  have hcomm' : ∀ σ : Kb ≃ₐ[K''] Kb, IsWeilDeg Fq σ 0 →
      R' * embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) =
        embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0) * R' := by
    intro σ hσ
    have h := hcomm σ hσ
    calc R' * embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0)
        = R' * (embedL p w F (rho p w (Zc (G.cd.cls i)) σ 0) * R) * R' := by
          rw [mul_assoc R' _ R', mul_assoc _ R R', hRR', mul_one]
      _ = R' * (R * embedL p w F (rho p w (Zc (G.cd.cls j)) σ 0)) * R' := by rw [h]
      _ = _ := by rw [← mul_assoc, hR'R, one_mul]
  have hD := conj_frakD p w hZ hq G hG hmax K hK Zc hZc K'' hKK hK'' F i j R R' hRR' hR'R hcomm
  have hD' := conj_frakD p w hZ hq G hG hmax K hK Zc hZc K'' hKK hK'' F j i R' R hR'R hRR' hcomm'
  obtain ⟨hr, hphi⟩ := conj_phi p w hZ hq G hG hmax K hK Zc hZc K'' hKK hK'' F i j R R' hRR' hR'R
    hcomm hD hD'
  refine ⟨hr, ?_⟩
  rw [← hphi, mul_assoc _ R', hR'R, mul_one]

end

end ZilberPinkLowDim.Sec9Intertwiner
