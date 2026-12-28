module

public import DrinfeldZilberPinkLowDim.Infra.FrobCharPoly
public import DrinfeldZilberPinkLowDim.Infra.ReducedChi
public import DrinfeldZilberPinkLowDim.Infra.EndDiffAlg

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The characteristic polynomial of the reduced Frobenius: assembly

Moved verbatim from `Infra/FrobCharPoly.lean` (section `Assembly`): `frob_reduction`,
`frob_deg_dvd`, `lift_of_dvd`, `frob_minpoly`, `frob_charpoly_core`. This file imports
`Infra/ReducedChi.lean` (the reduction `χ`) and `Infra/EndDiffAlg.lean` (`B` is the integral
closure of `A` in `E`), which both sit above `Infra/FrobCharPoly.lean`. Names (namespace
`ZilberPinkLowDim.Infra.FrobCharPoly`) and statements are unchanged.

Authors: `opus-zpl-f9f`, `opus-zpl-f9i` (2026-12-26); moved by `opus-zpl-f9l` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Infra.FrobCharPoly

open DenisAxSchanuel WeakZilberPink Polynomial ZilberPinkLowDim.Infra.EndoDegree

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Assembly

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **The reduction as a Drinfeld `B`-module of rank `D` over `κ`** (wired by `opus-zpl-f9l` from
`ReducedChi.chi`, `chi_C`, `chi_rank`, `chi_eval_frob`, `Sec9Intertwiner.endDiff_isDedekind'` and
`endDiff_isFractionRing`; remaining sorried input: `ReducedChi.endo_tauDeg_card`; the input of
`frob_deg_dvd`, and the setting of `lem:frobnorm`, `Proofs/Sec9FrobNorm.lean`). Let
`κ = κ(O ∩ K'')` (`q^h` elements, `hcard`) and `χ : B → κ((τ^{-1}))`, `χ_b = ∑_j res(e_j) τ^j` for
the endomorphism `e` with differential `b` (its coefficients lie in `K'' ∩ O`). Then:
`B` is a Dedekind domain (`IsMaxOrder`: the integral closure of `A` in `E`); `χ` is a ring
homomorphism into `κ{τ}` (reduction commutes with composition of additive polynomials) with
`χ_c = c` for `c ∈ 𝔽_q`; `deg_τ χ_b = deg_τ ψ_b = D log_q #(B/b)` (the leading coefficient of `ψ_b`
is an `O`-unit because `b b' ∈ A ∖ 0` for some `b'` and `κ_r` is a unit; `ψ|_B` is a Drinfeld
`B`-module of rank `D`, Goss 4.7, Hayes); `m(τ^h) = 0` in `κ{τ}` (`Φ(m) = 0`, `hev`, and `κ{τ}`
acts faithfully on the infinite field `κ(O)`); and `m` is irreducible over `Frac B ≅ E`. -/
theorem frob_reduction (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (O : ValuationSubring Kb)
    (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O) (hκO : ∀ j, ψ.κ j ∈ O)
    (hr : (ψ.κ ψ.r)⁻¹ ∈ O) (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r)
    (m : Polynomial (endDiffSubring ψ hs)) (hm : m.Monic)
    (hirr : Irreducible (m.map (toEndField ψ hs)))
    (hev : evalFrob hs hint K'' (fun e he j => hKK (hend e he j)) h hcard m = 0)
    (p : ℕ) [Fact p.Prime] (w : ℕ) (hqw : Fintype.card Fq = p ^ w) :
    ∃ (κ : Type v) (_ : Field κ) (_ : Fintype κ) (_ : CharP κ p) (_ : Algebra Fq κ)
      (_ : Algebra Fq (endDiffSubring ψ hs))
      (χ : endDiffSubring ψ hs →+* SkewLaurent (qFrob (Kb := κ) p w)),
      IsDedekindDomain (endDiffSubring ψ hs) ∧
      (∀ b, (χ b).IsPoly) ∧
      (∀ c : Fq, χ (algebraMap Fq (endDiffSubring ψ hs) c) =
        SkewLaurent.C _ (algebraMap Fq κ c)) ∧
      (∀ b : endDiffSubring ψ hs, b ≠ 0 → ∃ dg : ℕ, (χ b).coeff dg ≠ 0 ∧
        (∀ k : ℤ, (dg : ℤ) < k → (χ b).coeff k = 0) ∧
        Fintype.card Fq ^ dg = Nat.card (endDiffSubring ψ hs ⧸ Ideal.span {b}) ^ D) ∧
      Fintype.card κ = Fintype.card Fq ^ h ∧
      Polynomial.eval₂ χ (SkewLaurent.single (h : ℤ) 1) m = 0 ∧
      Irreducible (m.map (algebraMap (endDiffSubring ψ hs) (FractionRing (endDiffSubring ψ hs)))) := by
  have hend'' : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'' := fun e he j => hKK (hend e he j)
  have hfin : Finite (IsLocalRing.ResidueField (ReducedChi.Opp O K'')) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ Fintype.card_ne_zero)
  letI : Fintype (IsLocalRing.ResidueField (ReducedChi.Opp O K'')) := Fintype.ofFinite _
  have : CharP Fq p := charP_of_card_eq_prime_pow hqw
  have hpw : ringChar Fq = p := ringChar.eq Fq p
  have hc0 : CharP (IsLocalRing.ResidueField (ReducedChi.Opp O K'')) p :=
    hpw ▸ charP_residue Fq (ReducedChi.Opp O K'')
  have hcO : CharP (IsLocalRing.ResidueField O) p := hpw ▸ charP_residue Fq O
  letI : Algebra Fq (IsLocalRing.ResidueField (ReducedChi.Opp O K'')) :=
    (ReducedChi.algFq O K'').toAlgebra
  letI : Algebra Fq (endDiffSubring ψ hs) := ((polyD ψ hs).comp Polynomial.C).toAlgebra
  have hfd : FiniteDimensional (RatFunc Fq) (endField ψ) := by
    refine Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [h0, mul_zero] at hD
    exact ψ.r_pos.ne hD
  set χ := ReducedChi.chi O K'' ψ hs p w hqw hint hend''
  refine ⟨IsLocalRing.ResidueField (ReducedChi.Opp O K''), inferInstance, inferInstance, hc0,
    inferInstance, inferInstance, χ, ?_, fun b => ReducedChi.chiFun_isPoly O K'' ψ hs p w b,
    fun c => ReducedChi.chi_C O K'' ψ hs p w hqw hint hend'' c,
    fun b hb => ReducedChi.chi_rank O K'' ψ hs p w hqw hκO hr hint hend'' hmψ D hD b hb,
    by rw [Fintype.card_eq_nat_card]; exact hcard,
    ReducedChi.chi_eval_frob O K'' ψ hs p w hqw hint hend'' h m hev, ?_⟩
  · exact Sec9Intertwiner.endDiff_isDedekind' ψ hs hmψ
  · letI := Sec9Intertwiner.algBE ψ hs
    letI := Sec9Intertwiner.algAB ψ hs
    letI := Sec9Intertwiner.algAE ψ
    letI := Sec9Intertwiner.endDiff_tower_AKE ψ
    letI := Sec9Intertwiner.endDiff_tower_ABE ψ hs
    haveI := Sec9Intertwiner.endDiff_isFractionRing ψ hs hmψ
    let e : FractionRing (endDiffSubring ψ hs) ≃ₐ[endDiffSubring ψ hs] endField ψ :=
      IsLocalization.algEquiv (nonZeroDivisors (endDiffSubring ψ hs)) _ _
    have hmap : (m.map (algebraMap (endDiffSubring ψ hs)
        (FractionRing (endDiffSubring ψ hs)))).map e.toRingEquiv.toRingHom =
        m.map (toEndField ψ hs) := by
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun x => e.commutes x
    rw [← hmap] at hirr
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv).toMulEquiv).1 hirr

/-- **`[E(π) : E]` divides `D`** (Drinfeld, Gekeler, *Frobenius distributions of Drinfeld
modules over finite fields* (1991) §2-3: the reduction of `ψ` is a Drinfeld `B`-module of rank `D`
over the field of `q^h` elements, and the degree of its Frobenius field over the field of fractions
`E` of `B` divides the rank). Proof: `frob_reduction` and `Infra/FrobModule.natDegree_dvd_rank`
(`h · deg m ∣ dim_E (E ⊗_B κ{τ}) = h D`, by the linear algebra of `Infra/FrobDegDvd.lean`). -/
theorem frob_deg_dvd (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (O : ValuationSubring Kb)
    (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O) (hκO : ∀ j, ψ.κ j ∈ O)
    (hr : (ψ.κ ψ.r)⁻¹ ∈ O) (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r)
    (m : Polynomial (endDiffSubring ψ hs)) (hm : m.Monic)
    (hirr : Irreducible (m.map (toEndField ψ hs)))
    (hev : evalFrob hs hint K'' (fun e he j => hKK (hend e he j)) h hcard m = 0) :
    m.natDegree ∣ D := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨w, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  obtain ⟨κ, _, _, _, _, _, χ, hded, hpoly, hlin, hrank, hκcard, hmπ, hirr'⟩ :=
    frob_reduction ψ hs hmψ K hKf hκ hend K'' hKK hK'' O hX hκO hr hint h hcard D hD m hm hirr hev
      (ringChar Fq) w hq
  have hD0 : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0, zero_mul] at hD; exact absurd hD ψ.r_pos.ne
    · exact h0
  exact ZilberPinkLowDim.Infra.FrobModule.natDegree_dvd_rank (p := ringChar Fq) (w := w)
    (Fintype.card Fq) rfl hq χ hpoly hlin D hD0 hrank h hκcard m hm hmπ hirr'

/-- A monic divisor over `E` of a monic polynomial over `A` lifts to a monic polynomial over
`R = B` (its coefficients are integral over `A`, and `B` is the maximal order). -/
theorem lift_of_dvd (hmψ : IsMaxOrder ψ) (f : Polynomial (Polynomial Fq)) (hf : f.Monic)
    (q : Polynomial (endField ψ)) (hq : q.Monic)
    (hdvd : q ∣ (f.map (polyD ψ hs)).map (toEndField ψ hs)) :
    ∃ qB : Polynomial (endDiffSubring ψ hs), qB.Monic ∧ qB.map (toEndField ψ hs) = q := by
  let _ : Algebra (Polynomial Fq) (endField ψ) :=
    ((toEndField ψ hs).comp (polyD ψ hs)).toAlgebra
  have hmap : (f.map (polyD ψ hs)).map (toEndField ψ hs) =
      f.map (algebraMap (Polynomial Fq) (endField ψ)) := by
    rw [Polynomial.map_map]; rfl
  rw [hmap] at hdvd
  have hlift : q ∈ lifts (toEndField ψ hs) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    have hI := isIntegral_coeff_of_dvd f q hf hq hdvd n
    obtain ⟨g, hg, hg0⟩ := hI
    have hmem : ((q.coeff n : endField ψ) : Kb) ∈ endDiffs ψ := by
      apply hmψ _ (q.coeff n).2
      refine ⟨g, hg, ?_⟩
      have := congrArg (fun t : endField ψ => (t : Kb)) hg0
      simp only [ZeroMemClass.coe_zero] at this
      rw [← this]
      exact (Polynomial.hom_eval₂ g (algebraMap (Polynomial Fq) (endField ψ))
        (endField ψ).val.toRingHom (q.coeff n)).symm
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨qB, hqB, -, hmon⟩ := lifts_and_natDegree_eq_and_monic hlift hq
  exact ⟨qB, hmon, hqB⟩

/-- **The reduced Frobenius has a minimal polynomial over `E` with coefficients in `R` and degree
dividing `D`**: the monic polynomial of `frob_integral`, factored over `E`, has monic factors with
coefficients in `B` (`lift_of_dvd`); one of minimal degree killing `τ^h` is irreducible over `E`
because `Φ(R[X])` is a domain (`evalFrob_mul_ne_zero`); its degree divides `D` (`frob_deg_dvd`). -/
theorem frob_minpoly (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (O : ValuationSubring Kb)
    (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O) (hκO : ∀ j, ψ.κ j ∈ O)
    (hr : (ψ.κ ψ.r)⁻¹ ∈ O) (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) :
    ∃ m : Polynomial (endDiffSubring ψ hs), m.Monic ∧ Irreducible (m.map (toEndField ψ hs)) ∧
      m.natDegree ∣ D ∧
      evalFrob hs hint K'' (fun e he j => hKK (hend e he j)) h hcard m = 0 := by
  classical
  have hend'' : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'' := fun e he j => hKK (hend e he j)
  set Φ := evalFrob hs hint K'' hend'' h hcard with hΦ
  obtain ⟨f, hf, hf0⟩ := frob_integral ψ hs O hX hκO hr hint K'' hend'' h hcard
  set fE := (f.map (polyD ψ hs)).map (toEndField ψ hs)
  have hex : ∃ n, ∃ g : Polynomial (endDiffSubring ψ hs), g.Monic ∧ g.natDegree = n ∧ Φ g = 0 ∧
      g.map (toEndField ψ hs) ∣ fE :=
    ⟨_, _, hf.map _, rfl, hf0, dvd_rfl⟩
  obtain ⟨g, hg, hgn, hg0, hgd⟩ := Nat.find_spec hex
  have hΦ1 : Φ 1 ≠ 0 := by
    rw [map_one]
    intro h1
    have := congrArg (fun t : AddMonoid.End (IsLocalRing.ResidueField O) => t 1) h1
    exact one_ne_zero this
  have hirr : Irreducible (g.map (toEndField ψ hs)) := by
    rw [(hg.map _).irreducible_iff_natDegree]
    refine ⟨fun h1 => ?_, fun a b ha hb hab => ?_⟩
    · have : g = 1 := by
        apply Polynomial.map_injective _ (toEndField_injective ψ hs)
        rw [h1, Polynomial.map_one]
      exact hΦ1 (this ▸ hg0)
    · obtain ⟨aB, haB, rfl⟩ := lift_of_dvd ψ hs hmψ f hf a ha
        (dvd_trans (Dvd.intro b hab) hgd)
      obtain ⟨bB, hbB, rfl⟩ := lift_of_dvd ψ hs hmψ f hf b hb
        (dvd_trans (Dvd.intro_left _ hab) hgd)
      have hab' : aB * bB = g := by
        apply Polynomial.map_injective _ (toEndField_injective ψ hs)
        rw [Polynomial.map_mul, hab]
      rw [natDegree_map_eq_of_injective (toEndField_injective ψ hs),
        natDegree_map_eq_of_injective (toEndField_injective ψ hs)]
      have hdeg : aB.natDegree + bB.natDegree = Nat.find hex := by
        rw [← hgn, ← hab', haB.natDegree_mul hbB]
      by_cases ha0 : Φ aB = 0
      · right
        have := Nat.find_min' hex ⟨aB, haB, rfl, ha0, dvd_trans (by
          rw [← hab', Polynomial.map_mul]; exact dvd_mul_right _ _) hgd⟩
        omega
      · by_cases hb0 : Φ bB = 0
        · left
          have := Nat.find_min' hex ⟨bB, hbB, rfl, hb0, dvd_trans (by
            rw [← hab', Polynomial.map_mul]; exact dvd_mul_left _ _) hgd⟩
          omega
        · exact absurd (hab' ▸ hg0) (evalFrob_mul_ne_zero ψ hs O hint K'' hend'' h hcard aB bB ha0 hb0)
  exact ⟨g, hg, hirr, frob_deg_dvd ψ hs hmψ K hKf hκ hend K'' hKK hK'' O hX hκO hr hint h hcard D
    hD g hg hirr hg0, hg0⟩

include hs in
/-- `frob_charpoly` (`Proofs/Sec9Intertwiner.lean`) with `IsGoodRedAt` and `IsFrobCharPoly`
unfolded. -/
theorem frob_charpoly_core (hmψ : IsMaxOrder ψ)
    (K : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K)
    (hκ : ∀ j, ψ.κ j ∈ K) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hKK : K ≤ K'')
    (hK'' : FiniteDimensional (RatFunc Fq) K'') (O : ValuationSubring Kb)
    (hgood : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O ∧ (∀ j, ψ.κ j ∈ O) ∧ (ψ.κ ψ.r)⁻¹ ∈ O ∧
      ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) (h : ℕ)
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h)
    (D : ℕ) (hD : D * Module.finrank (RatFunc Fq) (endField ψ) = ψ.r) :
    ∃ P : Polynomial Kb, (P.Monic ∧ P.natDegree = D ∧ (∀ i, P.coeff i ∈ endDiffs ψ) ∧
      (∃ (m : Polynomial (endField ψ)) (k : ℕ), Irreducible m ∧ m.Monic ∧
        P = (m.map (endField ψ).val.toRingHom) ^ k) ∧
      ∀ y : IsLocalRing.ResidueField O, ∑ i ∈ Finset.range (D + 1),
        evalAdd (Fintype.card Fq) (fun j => resO O (endOf ψ (P.coeff i) j))
          (y ^ (Fintype.card Fq ^ (h * i))) = 0) ∧ P.coeff 0 ≠ 0 := by
  obtain ⟨hX, hκO, hr, hint⟩ := hgood
  obtain ⟨m, hm, hirr, hdvd, hev⟩ :=
    frob_minpoly ψ hs hmψ K hKf hκ hend K'' hKK hK'' O hX hκO hr hint h hcard D hD
  set Φ := evalFrob hs hint K'' (fun e he j => hKK (hend e he j)) h hcard
  have hD0 : D ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hD
    exact ψ.r_pos.ne hD
  have hdeg : m.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.Monic.natDegree_eq_zero hm] at h0
    rw [h0, Polynomial.map_one] at hirr
    exact hirr.not_isUnit isUnit_one
  set k := D / m.natDegree with hk
  have hkD : k * m.natDegree = D := Nat.div_mul_cancel hdvd
  set P := (m ^ k).map (endDiffSubring ψ hs).subtype with hP
  have hPc : ∀ i, P.coeff i = ((m ^ k).coeff i : Kb) := fun i => by
    rw [hP, coeff_map]; rfl
  have hPdeg : P.natDegree = D := by
    rw [hP, (hm.pow k).natDegree_map, hm.natDegree_pow, hkD]
  refine ⟨P, ⟨(hm.pow k).map _, hPdeg, fun i => by rw [hPc]; exact ((m ^ k).coeff i).2,
    ⟨m.map (toEndField ψ hs), k, hirr, hm.map _, ?_⟩, fun y => ?_⟩, ?_⟩
  · rw [Polynomial.map_map, val_comp_toEndField, hP, Polynomial.map_pow]
  · have := evalFrob_apply hs hint K'' (fun e he j => hKK (hend e he j)) h hcard (m ^ k)
      (D := D) (by rw [hm.natDegree_pow, hkD]) y
    simp only [hPc]
    rw [← this, map_pow, hev, zero_pow (by
      intro hk0; rw [hk0, zero_mul] at hkD; exact hD0 hkD.symm)]
    rfl
  · rw [hPc, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    intro h0
    have h0' : m.coeff 0 = 0 := by
      have : ((m.coeff 0 ^ k : endDiffSubring ψ hs) : Kb) = ((0 : endDiffSubring ψ hs) : Kb) := by
        rw [h0]; rfl
      exact (pow_eq_zero_iff (fun hk0 => by rw [hk0, zero_mul] at hkD; exact hD0 hkD.symm)).1
        (Subtype.ext this)
    obtain ⟨g, hg⟩ := X_dvd_iff.2 h0'
    have hirr' := hirr
    rw [hg, Polynomial.map_mul, Polynomial.map_X] at hirr'
    rcases hirr'.isUnit_or_isUnit rfl with hu | hu
    · exact not_isUnit_X hu
    · have hg0 : g.natDegree = 0 := by
        rw [← natDegree_map_eq_of_injective (toEndField_injective ψ hs)]
        exact natDegree_eq_zero_of_isUnit hu
      rw [natDegree_eq_zero] at hg0
      obtain ⟨c, rfl⟩ := hg0
      have hc1 : c = 1 := by
        have := hm.leadingCoeff
        rw [hg, leadingCoeff_mul, leadingCoeff_X, leadingCoeff_C, one_mul] at this
        exact this
      rw [hc1, map_one, mul_one] at hg
      rw [hg] at hev
      have h1 := congrArg (fun f : AddMonoid.End (IsLocalRing.ResidueField O) => f 1) hev
      simp only [Φ, evalFrob, eval₂RingHom'_apply, eval₂_X] at h1
      rw [frobEnd_apply, one_pow] at h1
      exact one_ne_zero h1
end Assembly

end

end ZilberPinkLowDim.Infra.FrobCharPoly
