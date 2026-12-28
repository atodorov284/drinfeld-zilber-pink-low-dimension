module

public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import TauCeti.RingTheory.Spectrum.Prime.GenericFreeness
public import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Algebra.Polynomial.XPow.Span
public import TauCeti.Algebra.Ring.Subgroup
public import TauCeti.LinearAlgebra.DirectSum.Filtration
public import TauCeti.LinearAlgebra.FreeModule.Filtration
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.Order.Catenary
public import TauCeti.Order.CompleteLattice.Basic
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Flat.Pi
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.Ideal.Pure
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.Regular.Pair
public import TauCeti.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

namespace ZilberPinkLowDim.Infra.GenericFibre

open MvPolynomial

/-- Along a chain of primes `p_0 < ... < p_d`, `dim R/p_d + d ≤ dim R/p_0`. -/
theorem ringKrullDim_quotient_last_add_length_le {R : Type*} [CommRing R]
    (l : LTSeries (PrimeSpectrum R)) :
    ringKrullDim (R ⧸ l.last.asIdeal) + l.length ≤ ringKrullDim (R ⧸ l.head.asIdeal) := by
  induction l using RelSeries.inductionOn with
  | singleton q =>
    rw [RelSeries.last_singleton, RelSeries.head_singleton]
    simp
  | cons l q lt ih =>
    have hl : (l.cons q lt).last = l.last := RelSeries.last_cons l q lt
    have hh : (l.cons q lt).head = q := RelSeries.head_cons l q lt
    have hlen : (l.cons q lt).length = l.length + 1 := RelSeries.cons_length l q lt
    rw [hl, hh, hlen]
    have h1 := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (R := R)
      (p := q.asIdeal) (q := l.head.asIdeal) lt
    calc ringKrullDim (R ⧸ l.last.asIdeal) + ((l.length + 1 : ℕ) : WithBot ℕ∞)
        = (ringKrullDim (R ⧸ l.last.asIdeal) + l.length) + 1 := by
          push_cast; rw [add_assoc]
      _ ≤ ringKrullDim (R ⧸ l.head.asIdeal) + 1 := by gcongr
      _ ≤ ringKrullDim (R ⧸ q.asIdeal) := h1

theorem strictMono_comap_of_surjective {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (hg : Function.Surjective g) : StrictMono (PrimeSpectrum.comap g) := by
  intro x y h
  refine lt_of_le_of_ne (fun a ha => (Ideal.comap_mono (f := g) h.le) ha) fun he => h.ne ?_
  exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective g hg
    (congrArg PrimeSpectrum.asIdeal he))

theorem strictMono_comap_localization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro x y h
  refine lt_of_le_of_ne (fun a ha => (Ideal.comap_mono (f := algebraMap R S) h.le) ha)
    fun he => h.ne ?_
  exact PrimeSpectrum.localization_comap_injective S M he

variable {k : Type*} [Field k] {m n : ℕ}

/-- **Generic flatness and going down.** For a `k`-algebra map `φ : k[y] → k[x]` and a prime
`I_Y` of `k[x]` with `I_1 = φ^{-1}(I_Y)`, there is `a ∉ I_1` such that for every prime
`P ⊇ I_Y` over a maximal ideal `q ∌ a` and every prime `I_1 ⊆ p ⊆ q`, some prime
`I_Y ⊆ P_0 ⊆ P` with `p ⊆ φ^{-1}(P_0)` has `dim k[x]/P + dim k[y]/p ≤ dim k[x]/P_0`. Proof: generic
freeness of `k[x]/I_Y` over the domain `k[y]/I_1` (Tau Ceti), flatness of the localization at
`P`, going down along a chain from `p` to `q` of length `dim k[y]/p = ht(q/p)`. -/
theorem exists_generic_chain (φ : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k)
    (IY : Ideal (MvPolynomial (Fin n) k)) [IY.IsPrime] :
    ∃ a : MvPolynomial (Fin m) k, a ∉ IY.comap φ ∧
      ∀ (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime], IY ≤ P → (P.comap φ).IsMaximal →
        a ∉ P.comap φ →
        ∀ (p : Ideal (MvPolynomial (Fin m) k)) [p.IsPrime], IY.comap φ ≤ p → p ≤ P.comap φ →
          ∃ P₀ : Ideal (MvPolynomial (Fin n) k), P₀.IsPrime ∧ IY ≤ P₀ ∧ P₀ ≤ P ∧
            p ≤ P₀.comap φ ∧
            ringKrullDim (MvPolynomial (Fin n) k ⧸ P) + ringKrullDim (MvPolynomial (Fin m) k ⧸ p)
              ≤ ringKrullDim (MvPolynomial (Fin n) k ⧸ P₀) := by
  classical
  set I₁ : Ideal (MvPolynomial (Fin m) k) := IY.comap φ with hI₁
  have : I₁.IsPrime := Ideal.comap_isPrime _ _
  let R := MvPolynomial (Fin m) k ⧸ I₁
  let S := MvPolynomial (Fin n) k ⧸ IY
  let ψ : R →+* S := Ideal.quotientMap IY φ.toRingHom le_rfl
  let : Algebra R S := ψ.toAlgebra
  have hψ : ψ.comp (Ideal.Quotient.mk I₁) = (Ideal.Quotient.mk IY).comp φ.toRingHom :=
    Ideal.quotientMap_comp_mk le_rfl
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = ψ (Ideal.Quotient.mk I₁ (algebraMap k _ x))
    rw [← RingHom.comp_apply, hψ, RingHom.comp_apply]
    exact (congrArg (Ideal.Quotient.mk IY) (φ.commutes x)).symm
  have : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k R S
  have : IsDomain R := Ideal.Quotient.isDomain I₁
  have hbot : (⊥ : Ideal R) ∈ minimalPrimes R := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  have hfree := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := R) (B := S) S hbot
  obtain ⟨_, ⟨abar, rfl⟩, habar, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.1 hfree
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  refine ⟨a, fun ha => habar ?_, ?_⟩
  · change Ideal.Quotient.mk I₁ a ∈ (⊥ : Ideal R)
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  intro P _ hYP hmax haP p _ hp1 hpq
  set q := P.comap φ with hq
  -- the prime `Q` of `S` given by `P`
  set Q : Ideal S := P.map (Ideal.Quotient.mk IY) with hQ
  have hker : RingHom.ker (Ideal.Quotient.mk IY) ≤ P := by rwa [Ideal.mk_ker]
  have hQp : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQc : Q.comap (Ideal.Quotient.mk IY) = P := by
    rw [hQ, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.2 hker]
  -- `Q` lies over `q`
  have hQu : (Q.under R).comap (Ideal.Quotient.mk I₁) = q := by
    rw [Ideal.under_def, Ideal.comap_comap]
    change Q.comap (ψ.comp (Ideal.Quotient.mk I₁)) = q
    rw [hψ, ← Ideal.comap_comap, hQc]
    rfl
  -- flatness at `Q`
  have hfl : PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQp⟩ ∈ Module.freeLocus R S := by
    refine hsub ?_
    show _ ∈ ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk I₁ a)) : Set (PrimeSpectrum R))
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro h
    apply haP
    rw [← hQu]
    exact h
  have : Module.Flat R (Localization.AtPrime Q) :=
    PrimeSpectrum.flat_localization_of_comap_mem_freeLocus ⟨Q, hQp⟩ hfl
  -- the chain from `p` to `q`
  let RA := MvPolynomial (Fin m) k ⧸ p
  let g : R →+* RA := Ideal.Quotient.factor hp1
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective hp1
  set mA : Ideal RA := q.map (Ideal.Quotient.mk p) with hmA
  have hmAc : mA.comap (Ideal.Quotient.mk p) = q := by
    rw [hmA, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hpq]
  have hmAmax : mA.IsMaximal := by
    rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective hmax with
      h | h
    · exfalso
      have : mA.comap (Ideal.Quotient.mk p) = ⊤ := by rw [hmA, h, Ideal.comap_top]
      rw [hmAc] at this
      exact hmax.ne_top this
    · exact h
  have : IsDomain RA := Ideal.Quotient.isDomain p
  have hht := TauCeti.height_eq_ringKrullDim_of_isMaximal k mA
  obtain ⟨d, hd⟩ : ∃ d : ℕ, mA.height = d :=
    ENat.ne_top_iff_exists.1 (Ideal.height_ne_top_of_isPrime) |>.imp fun _ h => h.symm
  obtain ⟨lA, hlA, hlAlen⟩ := Order.exists_series_of_le_height (⟨mA, hmAmax.isPrime⟩ :
    PrimeSpectrum RA) (n := d) (by
      have := PrimeSpectrum.height_eq_orderHeight (⟨mA, hmAmax.isPrime⟩ : PrimeSpectrum RA)
      rw [hd] at this
      exact this.le)
  let l := lA.map (PrimeSpectrum.comap g) (strictMono_comap_of_surjective g hg)
  have hllast : l.last.asIdeal = Q.under R := by
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I₁) Ideal.Quotient.mk_surjective
    rw [hQu]
    change ((lA.last.asIdeal.comap g).comap (Ideal.Quotient.mk I₁)) = q
    rw [hlA, Ideal.comap_comap, Ideal.Quotient.factor_comp_mk]
    exact hmAc
  let SQ := Localization.AtPrime Q
  have : (IsLocalRing.maximalIdeal SQ).LiesOver l.last.asIdeal := by
    constructor
    rw [hllast, ← Ideal.under_under (A := R) (B := S) (IsLocalRing.maximalIdeal SQ),
      Localization.AtPrime.under_maximalIdeal]
  obtain ⟨L, hLlen, hLlast, hLspec⟩ :=
    Ideal.exists_ltSeries_of_hasGoingDown (S := SQ) l (IsLocalRing.maximalIdeal SQ)
  -- push `L` to `k[x]`
  let F : PrimeSpectrum SQ → PrimeSpectrum (MvPolynomial (Fin n) k) :=
    fun x => PrimeSpectrum.comap (Ideal.Quotient.mk IY) (PrimeSpectrum.comap (algebraMap S SQ) x)
  have hF : StrictMono F :=
    (strictMono_comap_of_surjective _ Ideal.Quotient.mk_surjective).comp
      (strictMono_comap_localization (S := SQ) Q.primeCompl)
  let L' := L.map F hF
  have hL'last : L'.last.asIdeal = P := by
    change ((L.last.asIdeal.comap (algebraMap S SQ)).comap (Ideal.Quotient.mk IY)) = P
    rw [hLlast]
    change (((IsLocalRing.maximalIdeal SQ).under S).comap (Ideal.Quotient.mk IY)) = P
    rw [Localization.AtPrime.under_maximalIdeal, hQc]
  have hhead : PrimeSpectrum.comap (algebraMap R SQ) L.head = l.head := by
    have h0 := List.getElem_of_eq hLspec (show 0 < (List.map _ L.toList).length by simp)
    rw [List.getElem_map, RelSeries.toList_getElem_zero_eq_head,
      RelSeries.toList_getElem_zero_eq_head] at h0
    exact h0
  refine ⟨L'.head.asIdeal, L'.head.isPrime, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change Ideal.Quotient.mk IY x ∈ L.head.asIdeal.comap (algebraMap S SQ)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _
  · rw [← hL'last]; exact L'.head_le_last
  · intro x hx
    have h1 : g (Ideal.Quotient.mk I₁ x) ∈ lA.head.asIdeal := by
      rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact zero_mem _
    have h2 : Ideal.Quotient.mk I₁ x ∈ l.head.asIdeal := h1
    rw [← hhead] at h2
    have h3 : algebraMap R SQ (Ideal.Quotient.mk I₁ x) ∈ L.head.asIdeal := h2
    rw [IsScalarTower.algebraMap_apply R S SQ] at h3
    have h4 : algebraMap R S (Ideal.Quotient.mk I₁ x) = Ideal.Quotient.mk IY (φ x) := by
      change ψ _ = _
      rw [← RingHom.comp_apply, hψ]
      rfl
    rw [h4] at h3
    exact h3
  · have h := ringKrullDim_quotient_last_add_length_le L'
    rw [hL'last] at h
    have hlen : L'.length = d := by simp [L', hLlen, l, hlAlen]
    have hdim : ringKrullDim (MvPolynomial (Fin m) k ⧸ p) = (d : WithBot ℕ∞) := by
      rw [← hht, hd]; rfl
    rw [hdim, ← hlen]
    exact h

/-- **Generic flatness and going down, height form.** For a `k`-algebra map `φ : k[y] → k[x]`
(finitely many variables) and a prime `I_Y` of `k[x]` with `I_1 = φ^{-1}(I_Y)`, there is `a ∉ I_1`
such that every prime `P ⊇ I_Y` with `a ∉ φ^{-1}(P)` satisfies
`dim k[x]/P + dim k[y]/I_1 ≤ dim k[x]/I_Y + dim k[y]/φ^{-1}(P)`: going down for the flat
`k[x]_P` over `k[y]/I_1` gives `ht φ^{-1}(P) ≤ ht P` (modulo `I_1`, `I_Y`), and the dimension
formula `ht p + dim A/p = dim A` holds in both finitely generated domains (Tau Ceti). -/
theorem exists_generic_height {σ τ : Type*} [Finite σ] [Finite τ]
    (φ : MvPolynomial τ k →ₐ[k] MvPolynomial σ k)
    (IY : Ideal (MvPolynomial σ k)) [IY.IsPrime] :
    ∃ a : MvPolynomial τ k, a ∉ IY.comap φ ∧
      ∀ (P : Ideal (MvPolynomial σ k)) [P.IsPrime], IY ≤ P → a ∉ P.comap φ →
        ringKrullDim (MvPolynomial σ k ⧸ P) + ringKrullDim (MvPolynomial τ k ⧸ IY.comap φ) ≤
          ringKrullDim (MvPolynomial σ k ⧸ IY) + ringKrullDim (MvPolynomial τ k ⧸ P.comap φ) := by
  classical
  set I₁ : Ideal (MvPolynomial τ k) := IY.comap φ with hI₁
  have : I₁.IsPrime := Ideal.comap_isPrime _ _
  let R := MvPolynomial τ k ⧸ I₁
  let S := MvPolynomial σ k ⧸ IY
  let ψ : R →+* S := Ideal.quotientMap IY φ.toRingHom le_rfl
  let : Algebra R S := ψ.toAlgebra
  have hψ : ψ.comp (Ideal.Quotient.mk I₁) = (Ideal.Quotient.mk IY).comp φ.toRingHom :=
    Ideal.quotientMap_comp_mk le_rfl
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = ψ (Ideal.Quotient.mk I₁ (algebraMap k _ x))
    rw [← RingHom.comp_apply, hψ, RingHom.comp_apply]
    exact (congrArg (Ideal.Quotient.mk IY) (φ.commutes x)).symm
  have : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k R S
  have : IsDomain R := Ideal.Quotient.isDomain I₁
  have hbot : (⊥ : Ideal R) ∈ minimalPrimes R := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]; rfl
  have hfree := Module.freeLocus_mem_nhds_of_mem_minimalPrimes (A := R) (B := S) S hbot
  obtain ⟨_, ⟨abar, rfl⟩, habar, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.1 hfree
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective abar
  refine ⟨a, fun ha => habar ?_, ?_⟩
  · change Ideal.Quotient.mk I₁ a ∈ (⊥ : Ideal R)
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  intro P _ hYP haP
  set q := P.comap φ with hq
  set Q : Ideal S := P.map (Ideal.Quotient.mk IY) with hQ
  have hker : RingHom.ker (Ideal.Quotient.mk IY) ≤ P := by rwa [Ideal.mk_ker]
  have hQp : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQc : Q.comap (Ideal.Quotient.mk IY) = P := by
    rw [hQ, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.2 hker]
  have hQu : (Q.under R).comap (Ideal.Quotient.mk I₁) = q := by
    rw [Ideal.under_def, Ideal.comap_comap]
    change Q.comap (ψ.comp (Ideal.Quotient.mk I₁)) = q
    rw [hψ, ← Ideal.comap_comap, hQc]
    rfl
  have hI₁q : I₁ ≤ q := by
    rw [← hQu]
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _
  have hQu' : Q.under R = q.map (Ideal.Quotient.mk I₁) := by
    rw [← hQu, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hfl : PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQp⟩ ∈ Module.freeLocus R S := by
    refine hsub ?_
    show _ ∈ ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk I₁ a)) : Set (PrimeSpectrum R))
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro h
    apply haP
    rw [← hQu]
    exact h
  have : Module.Flat R (Localization.AtPrime Q) :=
    PrimeSpectrum.flat_localization_of_comap_mem_freeLocus ⟨Q, hQp⟩ hfl
  let SQ := Localization.AtPrime Q
  -- `ht (Q ∩ R) ≤ ht Q` by going down
  have hht : (Q.under R).height ≤ Q.height := by
    have hqp : (Q.under R).IsPrime := Ideal.IsPrime.under R Q
    rw [PrimeSpectrum.height_eq_orderHeight (⟨Q.under R, hqp⟩ : PrimeSpectrum R),
      PrimeSpectrum.height_eq_orderHeight (⟨Q, hQp⟩ : PrimeSpectrum S), Order.height_le_iff']
    intro l hlast
    have : (IsLocalRing.maximalIdeal SQ).LiesOver l.last.asIdeal := by
      constructor
      rw [hlast, ← Ideal.under_under (A := R) (B := S) (IsLocalRing.maximalIdeal SQ),
        Localization.AtPrime.under_maximalIdeal]
    obtain ⟨L, hLlen, hLlast, -⟩ :=
      Ideal.exists_ltSeries_of_hasGoingDown (S := SQ) l (IsLocalRing.maximalIdeal SQ)
    let L' := L.map (PrimeSpectrum.comap (algebraMap S SQ))
      (strictMono_comap_localization (S := SQ) Q.primeCompl)
    have hL'last : L'.last = ⟨Q, hQp⟩ := by
      ext1
      change (L.last.asIdeal.comap (algebraMap S SQ)) = Q
      rw [hLlast]
      exact Localization.AtPrime.under_maximalIdeal
    rw [← hLlen]
    exact Order.length_le_height (p := L') hL'last.le
  -- dimension formulas
  have : (q.map (Ideal.Quotient.mk I₁)).IsPrime := hQu' ▸ Ideal.IsPrime.under R Q
  have hR := Ideal.height_add_ringKrullDim_quotient_of_finiteType k
    (q.map (Ideal.Quotient.mk I₁))
  have hS := Ideal.height_add_ringKrullDim_quotient_of_finiteType k Q
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hI₁q)] at hR
  rw [hQ, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hYP)] at hS
  rw [hQu'] at hht
  change _ + ringKrullDim R ≤ ringKrullDim S + _
  rw [← hR, ← hS]
  have hht' : ((q.map (Ideal.Quotient.mk I₁)).height : WithBot ℕ∞) ≤ (Q.height : WithBot ℕ∞) := by
    exact_mod_cast hht
  calc ringKrullDim (MvPolynomial σ k ⧸ P) +
        (((q.map (Ideal.Quotient.mk I₁)).height : WithBot ℕ∞) + ringKrullDim (MvPolynomial τ k ⧸ q))
      ≤ ringKrullDim (MvPolynomial σ k ⧸ P) +
        ((Q.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial τ k ⧸ q)) := by gcongr
    _ = ((Q.height : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ k ⧸ P)) +
        ringKrullDim (MvPolynomial τ k ⧸ q) := by
      rw [← add_assoc, add_comm (ringKrullDim (MvPolynomial σ k ⧸ P))]

end ZilberPinkLowDim.Infra.GenericFibre
