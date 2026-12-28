module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import DrinfeldZilberPinkLowDim.Infra.FrobValuation
public import DrinfeldZilberPinkLowDim.Infra.DivisorUnit
public import Mathlib.FieldTheory.PurelyInseparable.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.style.haveILetI false

/-!
# Places above the primes dividing `A d` and the divisor identity

General input for `place_divisor` (`ZilberPinkLowDim.Proofs.Sec9Intertwiner`, section
`SimDivisor`).

Let `L` be a finite separable extension of `k = 𝔽_q(T)` inside a field `Ω` of characteristic `p`,
`K'' ⊇ L` with `K''/L` purely inseparable, and `C` the integral closure of `A = 𝔽_q[T]` in `L` (a
Dedekind domain, finite over `A`). For nonzero `A₀, d ∈ A` of the same degree, the places are the
prime factors `Q` of `(A₀ d) C`, realised by valuation rings `O_Q` of `Ω` dominating `C_Q`
(`exists_valSubring`), with `n⁺_Q = v_Q(A₀)`, `n⁻_Q = v_Q(d)`. The residue field of `O_Q ∩ K''`
is `C/Q` (`card_residue_eq`: `C_Q` is a valuation ring and `K''/L` is purely inseparable over a
perfect residue field). For every order `B` which is the integral closure of `A` in a subfield
`E ⊆ L`, the relative norm `N_{C/B}` (separable fraction fields) sends `Q` to `(Q ∩ B)^{f(Q/Q∩B)}`
and `x C` to `(x)^{[L:E]}`; applied to `∏ Q^{n⁺} · dC = A₀C · ∏ Q^{n⁻}` it gives the divisor
identity in `B`; for `B = A` and degrees it gives the product formula `∑ n⁺ h = ∑ n⁻ h`.
No fundamental identity `∑ e f = n` is needed.

Author: `opus-zpl-f9j` (2026-12-26).
-/

namespace ZilberPinkLowDim.Infra.PlaceDivisor

open scoped nonZeroDivisors

noncomputable section

/-! ## 1. Valuation rings centred at a maximal ideal -/

theorem mem_nonunits_add {Ω : Type*} [Field Ω] (O : ValuationSubring Ω) {x y : Ω}
    (hx : x ∈ O.nonunits) (hy : y ∈ O.nonunits) : x + y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  exact lt_of_le_of_lt (O.valuation.map_add x y) (max_lt hx hy)

theorem mem_nonunits_mul {Ω : Type*} [Field Ω] (O : ValuationSubring Ω) {x y : Ω}
    (hx : x ∈ O) (hy : y ∈ O.nonunits) : x * y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  have := (O.valuation_le_one_iff x).2 hx
  calc O.valuation x * O.valuation y ≤ 1 * O.valuation y := by gcongr
    _ < 1 := by rw [one_mul]; exact hy

/-- A valuation ring of `Ω` containing `ι(R)` whose maximal ideal meets `R` in `Q`. -/
theorem exists_valSubring {Ω R : Type*} [Field Ω] [CommRing R] (ι : R →+* Ω)
    (hι : Function.Injective ι) (Q : Ideal R) [hQ : Q.IsMaximal] :
    ∃ O : ValuationSubring Ω, (∀ r, ι r ∈ O) ∧ ∀ r, r ∈ Q ↔ ι r ∈ O.nonunits := by
  classical
  set I : Ideal ι.range := Q.map ι.rangeRestrict
  have hsurj : Function.Surjective ι.rangeRestrict := ι.rangeRestrict_surjective
  have hker : RingHom.ker ι.rangeRestrict ≤ Q := by
    intro r hr
    have h0 : ι r = 0 := by
      have := congrArg Subtype.val (RingHom.mem_ker.1 hr)
      simpa using this
    rw [show r = 0 from hι (by rw [h0, map_zero])]
    exact Q.zero_mem
  have hI : I ≠ ⊤ := by
    intro htop
    change Ideal.map _ Q = ⊤ at htop
    have := Ideal.comap_map_of_surjective' ι.rangeRestrict hsurj Q
    rw [htop, Ideal.comap_top, sup_eq_left.2 hker] at this
    exact hQ.ne_top this.symm
  obtain ⟨O, hSO, himg⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ r, ι r ∈ O := fun r => hSO (ι.mem_range_self r)
  refine ⟨O, hmem, fun r => ⟨fun hr => himg ⟨ι.rangeRestrict r, Ideal.mem_map_of_mem _ hr, rfl⟩,
    fun hr => ?_⟩⟩
  by_contra hrQ
  obtain ⟨y, z, hz, hyz⟩ := hQ.exists_inv hrQ
  have h1 : ι (y * r + z) = 1 := by rw [hyz, map_one]
  have hz' : ι z ∈ O.nonunits := himg ⟨ι.rangeRestrict z, Ideal.mem_map_of_mem _ hz, rfl⟩
  have := mem_nonunits_add O (mem_nonunits_mul O (hmem y) hr) hz'
  rw [← map_mul, ← map_add, h1] at this
  rw [ValuationSubring.mem_nonunits_iff, map_one] at this
  exact lt_irrefl _ this

/-! ## 2. The residue field of `O ∩ F` -/

/-- Let `ι : R → F`, `f : F → Ω`, `O` a valuation ring of `Ω` containing `f(ι(R))` with centre
`Q` on `R` (`R/Q` finite). If every `x ∈ F` with `f x ∈ O` has a power `x^{p^n}` of the form
`ι a / ι s` with `s ∉ Q`, then the residue field of `O ∩ F` is `R/Q`. -/
theorem card_residue_eq {F R Ω : Type*} [Field F] [CommRing R] [Field Ω]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (f : F →+* Ω) (ι : R →+* F) (O : ValuationSubring Ω) (Q : Ideal R) [Q.IsMaximal]
    [Finite (R ⧸ Q)]
    (hO : ∀ r, f (ι r) ∈ O) (hQ : ∀ r, r ∈ Q ↔ f (ι r) ∈ O.nonunits)
    (hden : ∀ x : F, f x ∈ O → ∃ (n : ℕ) (a s : R), s ∉ Q ∧ ι s * x ^ (p ^ n) = ι a) :
    Nat.card (IsLocalRing.ResidueField (O.comap f)) = Nat.card (R ⧸ Q) := by
  classical
  set W := O.comap f
  have hW : ∀ r, ι r ∈ W := fun r => ValuationSubring.mem_comap.2 (hO r)
  let ψ : R →+* W := ι.codRestrict W hW
  let φ : R →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp ψ
  have hker : ∀ r, φ r = 0 ↔ r ∈ Q := by
    intro r
    rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    change ι r ∈ W.nonunits ↔ _
    rw [FrobValuation.mem_comap_nonunits_iff, hQ]
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  let φ' : R ⧸ Q →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift Q φ (fun r hr => (hker r).2 hr)
  have hφ' : ∀ r, φ' (Ideal.Quotient.mk Q r) = φ r := fun r => rfl
  have hinj : Function.Injective φ' := φ'.injective
  -- characteristic `p`
  have hpκ : ((p : ℕ) : IsLocalRing.ResidueField W) = 0 := by
    rw [← map_natCast (IsLocalRing.residue W)]
    have : ((p : ℕ) : W) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  haveI : CharP (IsLocalRing.ResidueField W) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpκ
  haveI : CharP (R ⧸ Q) p := by
    refine (CharP.charP_iff_prime_eq_zero hp.out).2 (hinj ?_)
    rw [map_natCast, map_zero, hpκ]
  haveI : Fintype (R ⧸ Q) := Fintype.ofFinite _
  have hsurj : Function.Surjective φ' := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨n, a, s, hs, hsa⟩ := hden (z : F) (ValuationSubring.mem_comap.1 z.2)
    have hW' : ψ s * z ^ (p ^ n) = ψ a := Subtype.ext (by simpa [ψ] using hsa)
    have hres := congrArg (IsLocalRing.residue W) hW'
    rw [map_mul, map_pow] at hres
    have hs0 : φ s ≠ 0 := fun h => hs ((hker s).1 h)
    set c : R ⧸ Q := Ideal.Quotient.mk Q a / Ideal.Quotient.mk Q s
    have hc : φ' c = IsLocalRing.residue W z ^ (p ^ n) := by
      rw [map_div₀, hφ', hφ']
      change φ a / φ s = _
      rw [div_eq_iff hs0]
      change _ = IsLocalRing.residue W z ^ p ^ n * (IsLocalRing.residue W) (ψ s)
      rw [mul_comm]
      exact hres.symm
    set w := (iterateFrobeniusEquiv (R ⧸ Q) p n).symm c
    have hw : w ^ (p ^ n) = c := by
      have := (iterateFrobeniusEquiv (R ⧸ Q) p n).apply_symm_apply c
      rwa [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    refine ⟨w, (iterateFrobenius (IsLocalRing.ResidueField W) p n).injective ?_⟩
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, hw, hc]
  exact (Nat.card_congr (Equiv.ofBijective φ' ⟨hinj, hsurj⟩)).symm

/-! ## 3. Relative norms, separability, `#(A/π)` -/

attribute [local instance] FractionRing.liftAlgebra

open Module in
theorem relNorm_card {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]
    [IsTorsionFree R S] [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (Q : Ideal S) [Q.IsMaximal] :
    Ideal.relNorm R Q = Q.under R ^ Q.inertiaDeg R ∧
      Nat.card (S ⧸ Q) = Nat.card (R ⧸ Q.under R) ^ Q.inertiaDeg R := by
  refine ⟨Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under R), ?_⟩
  have := Ideal.cardQuot_pow_inertiaDeg (Q.under R) Q (R := R)
  rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply] at this
  exact this.symm

open Module in
theorem isSeparable_fractionRing (R S K L : Type*) [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] [Field K] [Field L] [Algebra R S] [Algebra R K] [Algebra S L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [IsScalarTower R S L] [IsFractionRing R K]
    [IsFractionRing S L] [IsTorsionFree R S] [Algebra.IsSeparable K L] :
    Algebra.IsSeparable (FractionRing R) (FractionRing S) := by
  have H : RingHom.comp (algebraMap (FractionRing R) (FractionRing S))
      ↑(FractionRing.algEquiv R K).symm.toRingEquiv =
        RingHom.comp ↑(FractionRing.algEquiv S L).symm.toRingEquiv (algebraMap K L) := by
    apply IsLocalization.ringHom_ext R⁰
    ext
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv, Function.comp_apply, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply R S L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact Algebra.IsSeparable.of_equiv_equiv _ _ H

theorem card_quot_poly {Fq : Type*} [Field Fq] [Fintype Fq] (π : Polynomial Fq) (hπ : π ≠ 0) :
    Nat.card (Polynomial Fq ⧸ Ideal.span {π}) = Fintype.card Fq ^ π.natDegree := by
  haveI : Module.Finite Fq (Polynomial Fq ⧸ Ideal.span {π}) :=
    (AdjoinRoot.powerBasis hπ).finite
  rw [Module.natCard_eq_pow_finrank (K := Fq), finrank_quotient_span_eq_natDegree,
    Nat.card_eq_fintype_card]

theorem natDegree_eq_of_span_eq {Fq : Type*} [Field Fq] {x y : Polynomial Fq} (hx : x ≠ 0)
    (h : Ideal.span {x} = Ideal.span {y}) : x.natDegree = y.natDegree := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 h
  rw [← hu, Polynomial.natDegree_mul hx (Units.ne_zero u), Polynomial.natDegree_coe_units,
    add_zero]

/-! ## 4. The places and the divisor identity -/

/-- `A = 𝔽_q[T] → Ω`, `a ↦ a(θ)`. -/
abbrev polyMap (Fq Ω : Type*) [Field Fq] [Field Ω] [Algebra (RatFunc Fq) Ω] :
    Polynomial Fq →+* Ω :=
  (algebraMap (RatFunc Fq) Ω).comp (algebraMap (Polynomial Fq) (RatFunc Fq))

open Module UniqueFactorizationMonoid in
/-- **Places above the primes dividing `A₀ d` and the divisor identity.** -/
theorem place_divisor_general {Fq : Type*} [Field Fq] [Fintype Fq] {Ω : Type*} [Field Ω]
    [Algebra (RatFunc Fq) Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (L K'' : IntermediateField (RatFunc Fq) Ω) [FiniteDimensional (RatFunc Fq) L]
    [Algebra.IsSeparable (RatFunc Fq) L] (hLK : L ≤ K'')
    (hpi : ∀ x ∈ K'', ∃ n : ℕ, x ^ (p ^ n) ∈ L)
    (A₀ d : Polynomial Fq) (hA : A₀ ≠ 0) (hd : d ≠ 0) (hdeg : A₀.natDegree = d.natDegree) :
    ∃ (T : ℕ) (O : Fin T → ValuationSubring Ω) (h : Fin T → ℕ) (npos nneg : Fin T → ℕ),
      (∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Ω))) =
        Fintype.card Fq ^ h t) ∧
      ∑ t, npos t * h t = ∑ t, nneg t * h t ∧
      (∀ t, ∀ x ∈ L, (polyMap Fq Ω).IsIntegralElem x → x ∈ O t) ∧
      (∀ t (a : Polynomial Fq), IsCoprime a (A₀ * d) → polyMap Fq Ω a ∉ (O t).nonunits) ∧
      ∀ (B : Subring Ω) (E : IntermediateField (RatFunc Fq) Ω), E ≤ L →
        (∀ b ∈ B, b ∈ E) → (∀ b ∈ B, (polyMap Fq Ω).IsIntegralElem b) →
        (∀ x ∈ E, (polyMap Fq Ω).IsIntegralElem x → x ∈ B) →
        ∀ (hBA : ∀ a, polyMap Fq Ω a ∈ B) (M : ℕ),
        M * Module.finrank (RatFunc Fq) E = Module.finrank (RatFunc Fq) L →
        ∀ (𝔭 : Fin T → Ideal B) (f : Fin T → ℕ), (∀ t b, b ∈ 𝔭 t ↔ (b : Ω) ∈ (O t).nonunits) →
          (∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Ω))) =
            Nat.card (B ⧸ 𝔭 t) ^ f t) →
          (∏ t, (𝔭 t ^ f t) ^ npos t) * Ideal.span {(⟨polyMap Fq Ω d, hBA d⟩ : B)} ^ M =
            Ideal.span {(⟨polyMap Fq Ω A₀, hBA A₀⟩ : B)} ^ M * ∏ t, (𝔭 t ^ f t) ^ nneg t := by
  classical
  -- the ring `C`, integral closure of `A` in `L`
  letI : Algebra (Polynomial Fq) Ω := (polyMap Fq Ω).toAlgebra
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (Polynomial Fq) L :=
    ((algebraMap (RatFunc Fq) L).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial Fq) L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set C : Subring Ω := (integralClosure (Polynomial Fq) Ω).toSubring ⊓ L.toSubring with hC
  have hCmem : ∀ x, x ∈ C ↔ IsIntegral (Polynomial Fq) x ∧ x ∈ L := fun x => Subring.mem_inf
  have hφL : ∀ a, polyMap Fq Ω a ∈ L := fun a => L.algebraMap_mem _
  have hφC : ∀ a, polyMap Fq Ω a ∈ C := fun a =>
    (hCmem _).2 ⟨isIntegral_algebraMap (R := Polynomial Fq) (A := Ω) (x := a), hφL a⟩
  have hCL : ∀ c : C, (c : Ω) ∈ L := fun c => ((hCmem c).1 c.2).2
  letI : Algebra C L := (C.subtype.codRestrict L hCL).toAlgebra
  letI : Algebra (Polynomial Fq) C := ((polyMap Fq Ω).codRestrict C hφC).toAlgebra
  haveI : IsScalarTower (Polynomial Fq) C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hintL : ∀ x : L, IsIntegral (Polynomial Fq) x ↔ IsIntegral (Polynomial Fq) (x : Ω) :=
    fun x => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial Fq) L Ω)
      (algebraMap L Ω).injective).symm
  haveI : IsIntegralClosure C (Polynomial Fq) L :=
    { algebraMap_injective := fun a b hab => Subtype.ext (congrArg (fun z : L => (z : Ω)) hab)
      isIntegral_iff := fun {x} => by
        constructor
        · intro hx
          exact ⟨⟨x, (hCmem _).2 ⟨(hintL x).1 hx, x.2⟩⟩, rfl⟩
        · rintro ⟨c, rfl⟩
          exact (hintL _).2 ((hCmem c).1 c.2).1 }
  haveI : IsDedekindDomain C :=
    IsIntegralClosure.isDedekindDomain (Polynomial Fq) (RatFunc Fq) L C
  haveI : Module.Finite (Polynomial Fq) C :=
    IsIntegralClosure.finite (Polynomial Fq) (RatFunc Fq) L C
  haveI : IsFractionRing C L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial Fq) (RatFunc Fq) L C
  have hφinj : Function.Injective (polyMap Fq Ω) :=
    (algebraMap (RatFunc Fq) Ω).injective.comp (IsFractionRing.injective _ _)
  have hinjAC : Function.Injective (algebraMap (Polynomial Fq) C) := fun a b hab =>
    hφinj (congrArg Subtype.val hab)
  haveI : IsTorsionFree (Polynomial Fq) C := isTorsionFree_iff_algebraMap_injective.2 hinjAC
  haveI := isSeparable_fractionRing (Polynomial Fq) C (RatFunc Fq) L
  -- the ideals `A₀ C`, `d C` and their prime factors
  set IA : Ideal C := Ideal.span {algebraMap (Polynomial Fq) C A₀} with hIA_def
  set Id : Ideal C := Ideal.span {algebraMap (Polynomial Fq) C d} with hId_def
  have hIA0 : IA ≠ ⊥ := by
    rw [hIA_def, Ne, Ideal.span_singleton_eq_bot]; exact (map_ne_zero_iff _ hinjAC).2 hA
  have hId0 : Id ≠ ⊥ := by
    rw [hId_def, Ne, Ideal.span_singleton_eq_bot]; exact (map_ne_zero_iff _ hinjAC).2 hd
  set F : Finset (Ideal C) := (normalizedFactors IA + normalizedFactors Id).toFinset with hF
  have hFprop : ∀ Q ∈ F, Q.IsMaximal ∧ Q ≠ ⊥ ∧ algebraMap (Polynomial Fq) C (A₀ * d) ∈ Q := by
    intro Q hQ
    rw [hF, Multiset.mem_toFinset, Multiset.mem_add] at hQ
    have hprime : Prime Q := by
      rcases hQ with hQ | hQ <;> exact prime_of_normalized_factor Q hQ
    have hne : Q ≠ ⊥ := hprime.ne_zero
    refine ⟨(Ideal.isPrime_of_prime hprime).isMaximal hne, hne, ?_⟩
    rw [map_mul]
    rcases hQ with hQ | hQ
    · exact Ideal.mul_mem_right _ _
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hQ) (Ideal.subset_span rfl))
    · exact Ideal.mul_mem_left _ _
        (Ideal.le_of_dvd (dvd_of_mem_normalizedFactors hQ) (Ideal.subset_span rfl))
  have hfac : ∀ J : Ideal C, J ≠ ⊥ →
      normalizedFactors J ≤ normalizedFactors IA + normalizedFactors Id →
      J = ∏ Q ∈ F, Q ^ (normalizedFactors J).count Q := by
    intro J hJ hle
    have h1 := associated_iff_eq.1 (prod_normalizedFactors hJ)
    rw [Finset.prod_multiset_count] at h1
    conv_lhs => rw [← h1]
    refine Finset.prod_subset (Multiset.toFinset_subset.2 (Multiset.subset_of_le hle)) ?_
    intro Q _ hQ
    rw [Multiset.count_eq_zero.2 (fun h => hQ (Multiset.mem_toFinset.2 h)), pow_zero]
  have hIAF := hfac IA hIA0 (Multiset.le_add_right _ _)
  have hIdF := hfac Id hId0 (Multiset.le_add_left _ _)
  -- indexing by `Fin T`
  set T := F.card
  let e : F ≃ Fin T := F.equivFin
  let Q : Fin T → Ideal C := fun t => (e.symm t).1
  have hQF : ∀ t, Q t ∈ F := fun t => (e.symm t).2
  haveI hQmax : ∀ t, (Q t).IsMaximal := fun t => (hFprop _ (hQF t)).1
  have hprodF : ∀ g : Ideal C → Ideal C, ∏ t, g (Q t) = ∏ Q' ∈ F, g Q' := fun g => by
    rw [← Finset.prod_coe_sort F g]; exact Equiv.prod_comp e.symm (fun Q' : F => g Q')
  have hsumF : ∀ g : Ideal C → ℕ, ∑ t, g (Q t) = ∑ Q' ∈ F, g Q' := fun g => by
    rw [← Finset.sum_coe_sort F g]; exact Equiv.sum_comp e.symm (fun Q' : F => g Q')
  -- the valuation rings
  choose O hOC hQO using fun t => exists_valSubring C.subtype Subtype.val_injective (Q t)
  -- `#(C/Q) = q^h`
  let π : Ideal C → Polynomial Fq := fun Q' =>
    Submodule.IsPrincipal.generator (Q'.under (Polynomial Fq))
  have hπspan : ∀ Q' : Ideal C, Ideal.span {π Q'} = Q'.under (Polynomial Fq) := fun Q' =>
    Ideal.span_singleton_generator _
  have hπ0 : ∀ Q' ∈ F, π Q' ≠ 0 := by
    intro Q' hQ' h0
    have hmem : A₀ * d ∈ Q'.under (Polynomial Fq) := (hFprop Q' hQ').2.2
    have hne : Q'.under (Polynomial Fq) ≠ ⊥ := fun hb =>
      mul_ne_zero hA hd ((Ideal.mem_bot).1 (hb ▸ hmem))
    rw [← hπspan] at hne
    exact hne (Ideal.span_singleton_eq_bot.2 h0)
  let hh : Ideal C → ℕ := fun Q' => Q'.inertiaDeg (Polynomial Fq) * (π Q').natDegree
  have hcardC : ∀ Q' ∈ F, Nat.card (C ⧸ Q') = Fintype.card Fq ^ hh Q' := by
    intro Q' hQ'
    haveI := (hFprop Q' hQ').1
    rw [(relNorm_card (R := Polynomial Fq) Q').2, ← hπspan, card_quot_poly _ (hπ0 Q' hQ'),
      ← pow_mul, mul_comm]
  -- residue fields
  haveI : CharP K'' p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 (Subtype.ext (by simp))
  have hres : ∀ t, Nat.card (IsLocalRing.ResidueField ((O t).comap (algebraMap K'' Ω))) =
      Nat.card (C ⧸ Q t) := by
    intro t
    haveI : Finite (C ⧸ Q t) := Nat.finite_of_card_ne_zero (by
      rw [hcardC _ (hQF t)]; exact pow_ne_zero _ Fintype.card_ne_zero)
    refine card_residue_eq p (algebraMap K'' Ω) (C.subtype.codRestrict K'' fun c => hLK (hCL c))
      (O t) (Q t) (hOC t) (hQO t) ?_
    intro x hx
    obtain ⟨n, hn⟩ := hpi (x : Ω) x.2
    let y : L := ⟨(x : Ω) ^ p ^ n, hn⟩
    let v : IsDedekindDomain.HeightOneSpectrum C := ⟨Q t, inferInstance, (hFprop _ (hQF t)).2.1⟩
    obtain ⟨a, ⟨s, hs⟩, hsa⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := L) y
    have hyO : (x : Ω) ^ p ^ n ∈ O t := pow_mem hx _
    rcases hsa with h1 | h1
    · have h1' : (x : Ω) ^ p ^ n * (s : Ω) = (a : Ω) := congrArg Subtype.val h1
      refine ⟨n, a, s, hs, Subtype.ext ?_⟩
      show (s : Ω) * (x : Ω) ^ p ^ n = (a : Ω)
      rw [mul_comm]; exact h1'
    · have h1' : (x : Ω) ^ p ^ n * (a : Ω) = (s : Ω) := congrArg Subtype.val h1
      by_cases haQ : a ∈ Q t
      · exfalso
        apply hs
        show s ∈ Q t
        rw [hQO t]
        show (s : Ω) ∈ (O t).nonunits
        rw [← h1']
        exact mem_nonunits_mul _ hyO ((hQO t a).1 haQ)
      · refine ⟨n, s, a, haQ, Subtype.ext ?_⟩
        show (a : Ω) * (x : Ω) ^ p ^ n = (s : Ω)
        rw [mul_comm]; exact h1'
  -- the product formula
  have hnormA : ∀ (a : Polynomial Fq), a ≠ 0 → ∀ J : Ideal C,
      J = Ideal.span {algebraMap (Polynomial Fq) C a} →
      J = ∏ Q' ∈ F, Q' ^ (normalizedFactors J).count Q' →
      finrank (Polynomial Fq) C * a.natDegree =
        ∑ Q' ∈ F, (normalizedFactors J).count Q' * hh Q' := by
    intro a ha J hJ hJF
    have h1 : Ideal.relNorm (Polynomial Fq) J = Ideal.span {a} ^ finrank (Polynomial Fq) C := by
      rw [hJ, ← Set.image_singleton, ← Ideal.map_span, Ideal.relNorm_algebraMap]
    have h2 : Ideal.relNorm (Polynomial Fq) J = Ideal.span {(∏ Q' ∈ F,
        π Q' ^ (Q'.inertiaDeg (Polynomial Fq) * (normalizedFactors J).count Q'))} := by
      conv_lhs => rw [hJF]
      rw [map_prod, ← ZilberPinkLowDim.Infra.DivisorUnit.span_prod_pow]
      refine Finset.prod_congr rfl fun Q' hQ' => ?_
      haveI := (hFprop Q' hQ').1
      rw [map_pow, (relNorm_card (R := Polynomial Fq) Q').1, ← hπspan, ← pow_mul]
    rw [h2, Ideal.span_singleton_pow] at h1
    have h3 := natDegree_eq_of_span_eq
      (Finset.prod_ne_zero_iff.2 fun Q' hQ' => pow_ne_zero _ (hπ0 Q' hQ')) h1
    rw [Polynomial.natDegree_prod _ _ (fun Q' hQ' => pow_ne_zero _ (hπ0 Q' hQ')),
      Polynomial.natDegree_pow] at h3
    simp only [Polynomial.natDegree_pow] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun Q' _ => ?_
    simp only [hh]
    ring
  refine ⟨T, O, fun t => hh (Q t), fun t => (normalizedFactors IA).count (Q t),
    fun t => (normalizedFactors Id).count (Q t), fun t => (hres t).trans (hcardC _ (hQF t)),
    ?_, ?_, ?_, ?_⟩
  · have e1 := hsumF (fun Q' => (normalizedFactors IA).count Q' * hh Q')
    have e2 := hsumF (fun Q' => (normalizedFactors Id).count Q' * hh Q')
    rw [e1, e2, ← hnormA A₀ hA IA rfl hIAF, ← hnormA d hd Id rfl hIdF, hdeg]
  · intro t x hx hint
    exact hOC t ⟨x, (hCmem x).2 ⟨hint, hx⟩⟩
  · rintro t a ⟨u, v, huv⟩ ha
    have hAd : polyMap Fq Ω (A₀ * d) ∈ (O t).nonunits := (hQO t _).1 (hFprop _ (hQF t)).2.2
    have := mem_nonunits_add (O t) (mem_nonunits_mul (O t) (hOC t ⟨_, hφC u⟩) ha)
      (mem_nonunits_mul (O t) (hOC t ⟨_, hφC v⟩) hAd)
    change polyMap Fq Ω u * polyMap Fq Ω a + polyMap Fq Ω v * polyMap Fq Ω (A₀ * d) ∈ _ at this
    rw [← map_mul, ← map_mul, ← map_add, huv, map_one, ValuationSubring.mem_nonunits_iff,
      map_one] at this
    exact lt_irrefl _ this
  · intro B E hEL hBE hBint hBmax hBA M hM 𝔭 f h𝔭 hf
    have hBC : ∀ b : B, (b : Ω) ∈ C := fun b => (hCmem _).2 ⟨hBint b b.2, hEL (hBE b b.2)⟩
    letI : Algebra B C := (B.subtype.codRestrict C hBC).toAlgebra
    letI : Algebra (Polynomial Fq) B := ((polyMap Fq Ω).codRestrict B hBA).toAlgebra
    haveI : IsScalarTower (Polynomial Fq) B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra B E := (B.subtype.codRestrict E fun b => hBE b b.2).toAlgebra
    letI : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
    letI : Algebra B L := ((algebraMap E L).comp (algebraMap B E)).toAlgebra
    haveI : IsScalarTower B E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower B C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra (Polynomial Fq) E :=
      ((algebraMap (RatFunc Fq) E).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra
    haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) E :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower (Polynomial Fq) B E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower (RatFunc Fq) E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : IsScalarTower (Polynomial Fq) E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : FiniteDimensional (RatFunc Fq) E :=
      Module.Finite.of_injective (IntermediateField.inclusion hEL).toLinearMap
        (IntermediateField.inclusion hEL).injective
    haveI : Algebra.IsSeparable (RatFunc Fq) E :=
      Algebra.IsSeparable.of_algHom _ _ (IntermediateField.inclusion hEL)
    haveI : Algebra.IsSeparable E L := Algebra.isSeparable_tower_top_of_isSeparable (RatFunc Fq) E L
    have hintE : ∀ x : E, IsIntegral (Polynomial Fq) x ↔ IsIntegral (Polynomial Fq) (x : Ω) :=
      fun x => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial Fq) E Ω)
        (algebraMap E Ω).injective).symm
    haveI : IsIntegralClosure B (Polynomial Fq) E :=
      { algebraMap_injective := fun a b hab => Subtype.ext (congrArg (fun z : E => (z : Ω)) hab)
        isIntegral_iff := fun {x} => by
          constructor
          · intro hx
            exact ⟨⟨x, hBmax x x.2 ((hintE x).1 hx)⟩, rfl⟩
          · rintro ⟨b, rfl⟩
            exact (hintE _).2 (hBint b b.2) }
    haveI : IsDedekindDomain B :=
      IsIntegralClosure.isDedekindDomain (Polynomial Fq) (RatFunc Fq) E B
    haveI : IsFractionRing B E :=
      IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial Fq) (RatFunc Fq) E B
    haveI : Module.Finite B C := Module.Finite.of_restrictScalars_finite (Polynomial Fq) B C
    haveI : IsTorsionFree B C := isTorsionFree_iff_algebraMap_injective.2 fun a b hab => by
      have := congrArg Subtype.val hab
      exact Subtype.ext this
    haveI := isSeparable_fractionRing B C E L
    have hMeq : M = finrank B C := by
      rw [← IsFractionRing.finrank_eq B E C L]
      have h1 := Module.finrank_mul_finrank (RatFunc Fq) E L
      have hpos : 0 < finrank (RatFunc Fq) E := Module.finrank_pos
      rw [← hM, mul_comm M] at h1
      exact (Nat.eq_of_mul_eq_mul_left hpos h1).symm
    have h𝔭Q : ∀ t, 𝔭 t = (Q t).under B := fun t => Ideal.ext fun b => by
      rw [h𝔭, Ideal.under_def, Ideal.mem_comap, hQO t]; rfl
    have hfQ : ∀ t, f t = (Q t).inertiaDeg B := by
      intro t
      obtain ⟨-, hc⟩ := relNorm_card (R := B) (Q t)
      have e1 := (hf t).symm.trans ((hres t).trans hc)
      rw [h𝔭Q t] at e1
      have hne : Nat.card (C ⧸ Q t) ≠ 0 := by
        rw [hcardC _ (hQF t)]; exact pow_ne_zero _ Fintype.card_ne_zero
      haveI hfin : Finite (B ⧸ (Q t).under B) := by
        apply Nat.finite_of_card_ne_zero
        intro h0
        rw [hc, h0, zero_pow (Ideal.inertiaDeg_pos (Q t) B).ne'] at hne
        exact hne rfl
      haveI : Nontrivial (B ⧸ (Q t).under B) :=
        Ideal.Quotient.nontrivial_iff.2 (Ideal.IsMaximal.ne_top inferInstance)
      exact Nat.pow_right_injective Finite.one_lt_card e1
    have hnorm : ∀ t, 𝔭 t ^ f t = Ideal.relNorm B (Q t) := fun t => by
      rw [h𝔭Q t, hfQ t, (relNorm_card (R := B) (Q t)).1]
    have hspan : ∀ a : Polynomial Fq, Ideal.span {(⟨polyMap Fq Ω a, hBA a⟩ : B)} ^ M =
        Ideal.relNorm B (Ideal.span {algebraMap (Polynomial Fq) C a}) := by
      intro a
      rw [hMeq, ← Ideal.relNorm_algebraMap C, Ideal.map_span, Set.image_singleton]
      rfl
    have hprodQ : ∀ J : Ideal C, J = ∏ Q' ∈ F, Q' ^ (normalizedFactors J).count Q' →
        ∏ t, (𝔭 t ^ f t) ^ (normalizedFactors J).count (Q t) = Ideal.relNorm B J := by
      intro J hJ
      simp_rw [hnorm, ← map_pow]
      rw [← map_prod]
      have := hprodF (fun Q' => Q' ^ (normalizedFactors J).count Q')
      rw [this, ← hJ]
    rw [hprodQ IA hIAF, hprodQ Id hIdF, hspan d, hspan A₀]

/-! ## 5. The separable part of `K''` -/

/-- The separable closure `L` of `k` in a finite extension `K''`: `K''/L` is purely inseparable
and `L` contains every separable subextension of `K''`. -/
theorem exists_sep_part {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) [hp : Fact p.Prime]
    [CharP Ω p] (K'' : IntermediateField k Ω) [FiniteDimensional k K''] :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ Algebra.IsSeparable k L ∧ L ≤ K'' ∧
      (∀ x ∈ K'', ∃ n : ℕ, x ^ (p ^ n) ∈ L) ∧
      ∀ E : IntermediateField k Ω, E ≤ K'' → Algebra.IsSeparable k E → E ≤ L := by
  classical
  set L : IntermediateField k Ω := K'' ⊓ separableClosure k Ω
  have hLK : L ≤ K'' := inf_le_left
  refine ⟨L, Module.Finite.of_injective (IntermediateField.inclusion hLK).toLinearMap
      (IntermediateField.inclusion hLK).injective,
    Algebra.IsSeparable.of_algHom _ _
      (IntermediateField.inclusion (inf_le_right : L ≤ separableClosure k Ω)), hLK, ?_, ?_⟩
  · intro x hx
    set S := separableClosure k K''
    haveI : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).2
      (Subtype.ext (Subtype.ext (by simp)))
    haveI : ExpChar S p := ExpChar.prime hp.out
    obtain ⟨n, y, hy⟩ := (isPurelyInseparable_iff_pow_mem S (E := K'') p).1 inferInstance
      (⟨x, hx⟩ : K'')
    refine ⟨n, IntermediateField.mem_inf.2 ⟨pow_mem hx _, ?_⟩⟩
    have hsep : IsSeparable k ((y : K'') : Ω) := IsSeparable.map K''.val K''.val.injective y.2
    have : ((y : K'') : Ω) = x ^ p ^ n := congrArg Subtype.val hy
    rw [← this]
    exact hsep
  · intro E hE hsep x hx
    refine IntermediateField.mem_inf.2 ⟨hE hx, ?_⟩
    have h0 : IsSeparable k (⟨x, hx⟩ : E) := hsep.isSeparable' _
    have h1 : IsSeparable k (E.val (⟨x, hx⟩ : E)) := IsSeparable.map E.val E.val.injective h0
    exact h1

theorem exists_mul_finrank {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (E L : IntermediateField k Ω) (h : E ≤ L) [FiniteDimensional k L] :
    ∃ M, 0 < M ∧ M * Module.finrank k E = Module.finrank k L := by
  letI : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite E L := Module.Finite.of_restrictScalars_finite k E L
  exact ⟨Module.finrank E L, Module.finrank_pos, by
    rw [mul_comm]; exact Module.finrank_mul_finrank k E L⟩

end

end ZilberPinkLowDim.Infra.PlaceDivisor
