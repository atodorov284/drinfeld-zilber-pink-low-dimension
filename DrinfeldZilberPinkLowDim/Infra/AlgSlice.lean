module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.RingTheory.KrullDimension.Quotient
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
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Slicing an affine variety at a point by prime avoidance

For `lem:branch` (Section 7): the manuscript's generic linear subspace `N'` through `u_σ` is
replaced by polynomials `L_1, …, L_c` through `y` chosen by prime avoidance. With
`locDim m I` the local dimension at the maximal ideal `m` of `V(I)` (the supremum of the lengths
of chains of primes containing `I` and ending at `m`):

* `locDim_step`: an element of `m` outside every minimal prime of `I` below `m` lowers `locDim`
  by at least one;
* `exists_slice`: polynomials `L_i ∈ m` cutting `V(P)` (dimension `≤ b` at `m`) in dimension
  `≤ b - c` at `m` and `V(P + F)` (dimension `≤ b - 1` at `m`) to the point `m`;
* `alg_slice_proof`: the form used by `Sec7Proofs.alg_slice`.
-/

namespace ZilberPinkLowDim.AlgSlice

noncomputable section

section General

variable {A : Type*} [CommRing A]

/-- The local dimension at `m` of `V(I)`: the supremum of the lengths of chains of primes
containing `I` and ending at `m`. -/
def locDim (m I : Ideal A) : ℕ∞ :=
  ⨆ (l : LTSeries (PrimeSpectrum A)) (_ : I ≤ l.head.asIdeal) (_ : l.last.asIdeal = m),
    (l.length : ℕ∞)

theorem le_locDim {m I : Ideal A} (l : LTSeries (PrimeSpectrum A)) (h1 : I ≤ l.head.asIdeal)
    (h2 : l.last.asIdeal = m) : (l.length : ℕ∞) ≤ locDim m I :=
  le_iSup_of_le l (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl))

theorem locDim_le_iff {m I : Ideal A} {n : ℕ∞} :
    locDim m I ≤ n ↔ ∀ l : LTSeries (PrimeSpectrum A), I ≤ l.head.asIdeal →
      l.last.asIdeal = m → (l.length : ℕ∞) ≤ n := by
  simp only [locDim, iSup_le_iff]

theorem locDim_anti {m I J : Ideal A} (h : I ≤ J) : locDim m J ≤ locDim m I :=
  locDim_le_iff.mpr fun l h1 h2 => le_locDim l (h.trans h1) h2

/-- If `locDim m I = 0` (and `I ≤ m`), then `m` is a minimal prime of `I`. -/
theorem mem_minimalPrimes_of_locDim_eq_zero {m I : Ideal A} [m.IsPrime] (hIm : I ≤ m)
    (h0 : locDim m I = 0) : m ∈ I.minimalPrimes := by
  refine ⟨⟨inferInstance, hIm⟩, fun Q hQ hQm => ?_⟩
  by_contra hmQ
  have hlt : (⟨Q, hQ.1⟩ : PrimeSpectrum A) < ⟨m, inferInstance⟩ :=
    lt_of_le_of_ne (show (⟨Q, hQ.1⟩ : PrimeSpectrum A) ≤ ⟨m, inferInstance⟩ from hQm)
      fun h => hmQ (le_of_eq (congrArg PrimeSpectrum.asIdeal h).symm)
  let l : LTSeries (PrimeSpectrum A) :=
    (RelSeries.singleton _ (⟨m, inferInstance⟩ : PrimeSpectrum A)).cons ⟨Q, hQ.1⟩ hlt
  have hlast : l.last.asIdeal = m := by
    have h := RelSeries.last_cons (r := {(a, b) : PrimeSpectrum A × PrimeSpectrum A | a < b})
      (RelSeries.singleton _ (⟨m, inferInstance⟩ : PrimeSpectrum A))
      ⟨Q, hQ.1⟩ hlt
    rw [RelSeries.last_singleton] at h
    exact congrArg PrimeSpectrum.asIdeal h
  have := le_locDim (m := m) (I := I) l hQ.2 hlast
  have hl : l.length = 1 := rfl
  rw [h0, hl] at this
  exact absurd this (by norm_num)

/-- **Prime avoidance step.** An element `x ∈ m` outside every minimal prime of `I` below `m`
lowers the local dimension by at least one. -/
theorem locDim_step {m I : Ideal A} {x : A} (hx : ∀ p ∈ I.minimalPrimes, p ≤ m → x ∉ p) (n : ℕ)
    (hI : locDim m I ≤ n + 1) : locDim m (I ⊔ Ideal.span {x}) ≤ n := by
  rw [locDim_le_iff]
  intro l h1 h2
  obtain ⟨p, hp, hpl⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) (le_sup_left.trans h1)
  have hpp : p.IsPrime := hp.1.1
  have hxl : x ∈ l.head.asIdeal := h1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  have hhl : l.head ≤ l.last := l.head_le_last
  have hpm : p ≤ m := h2 ▸ hpl.trans hhl
  have hlt : (⟨p, hpp⟩ : PrimeSpectrum A) < l.head :=
    lt_of_le_of_ne hpl fun h => hx p hp hpm (by rw [← h] at hxl; exact hxl)
  let l' := l.cons ⟨p, hpp⟩ hlt
  have := le_locDim (m := m) (I := I) l' (by simpa [l'] using hp.1.2) (by simpa [l'] using h2)
  have h3 : ((l.length + 1 : ℕ) : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) := by
    have := this.trans hI
    simpa [l'] using this
  have h4 : l.length ≤ n := by
    have := ENat.natCast_le_natCast.mp h3
    omega
  exact_mod_cast h4

/-- The local dimension is at most the dimension. -/
theorem length_le_ringKrullDim_of_le {I : Ideal A} (l : LTSeries (PrimeSpectrum A))
    (h : I ≤ l.head.asIdeal) : (l.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ I) := by
  rw [ringKrullDim_quotient]
  let L' : LTSeries (PrimeSpectrum.zeroLocus (R := A) I) :=
    ⟨l.length, fun i => ⟨l i, fun x hx => (l.monotone (Fin.zero_le i) : l.head ≤ l i) (h hx)⟩,
      fun i => l.step i⟩
  exact Order.LTSeries.length_le_krullDim L'

theorem locDim_le_of_ringKrullDim {m I : Ideal A} {b : ℕ} (h : ringKrullDim (A ⧸ I) = b) :
    locDim m I ≤ b := by
  rw [locDim_le_iff]
  intro l h1 _
  have := (length_le_ringKrullDim_of_le l h1).trans h.le
  exact_mod_cast this

/-- In a finitely generated algebra over a field, for a prime `Q` below a maximal ideal `m`, the
dimension of `A/Q` is at most the local dimension of `V(Q)` at `m` (equidimensionality). -/
theorem ringKrullDim_le_locDim {k : Type*} [Field k] [Algebra k A] [Algebra.FiniteType k A]
    {m Q : Ideal A} [m.IsMaximal] [Q.IsPrime] (hQm : Q ≤ m) :
    ringKrullDim (A ⧸ Q) ≤ (locDim m Q : WithBot ℕ∞) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hcm : (m.map (Ideal.Quotient.mk Q)).comap (Ideal.Quotient.mk Q) = m := by
    exact Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective m |>.trans
      (sup_eq_left.mpr (by rw [Ideal.mk_ker]; exact hQm))
  haveI : (m.map (Ideal.Quotient.mk Q)).IsMaximal := (Ideal.map_eq_top_or_isMaximal_of_surjective _
    Ideal.Quotient.mk_surjective ‹m.IsMaximal›).resolve_left fun h => by
      rw [h, Ideal.comap_top] at hcm
      exact (‹m.IsMaximal›).ne_top hcm.symm
  have hht := TauCeti.height_eq_ringKrullDim_of_isMaximal k (m.map (Ideal.Quotient.mk Q))
  obtain ⟨l, hl, hlen⟩ := Ideal.exists_ltSeries_length_eq_height (m.map (Ideal.Quotient.mk Q))
  have hmono : StrictMono (PrimeSpectrum.comap (Ideal.Quotient.mk Q)) := by
    intro x y h
    refine lt_of_le_of_ne (fun a ha => (Ideal.comap_mono h.le) ha) fun he => h.ne ?_
    exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
      (congrArg PrimeSpectrum.asIdeal he))
  let l' := l.map _ hmono
  have h1 : Q ≤ l'.head.asIdeal := by
    intro x hx
    show Ideal.Quotient.mk Q x ∈ l.head.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have h2 : l'.last.asIdeal = m := by
    show (l.last.asIdeal).comap (Ideal.Quotient.mk Q) = m
    rw [hl]
    exact hcm
  have := le_locDim l' h1 h2
  rw [← hht, ← hlen]
  exact_mod_cast this

end General

section Slice

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- Prime avoidance for the minimal primes of two ideals. -/
theorem exists_avoid {m I J : Ideal A} [m.IsMaximal] (hI : m ∉ I.minimalPrimes)
    (hJ : m ∉ J.minimalPrimes) :
    ∃ x ∈ m, (∀ p ∈ I.minimalPrimes, p ≤ m → x ∉ p) ∧ (∀ p ∈ J.minimalPrimes, p ≤ m → x ∉ p) := by
  classical
  have hfin := (I.finite_minimalPrimes_of_isNoetherianRing).union
    (J.finite_minimalPrimes_of_isNoetherianRing)
  set s := (hfin.toFinset.filter fun p => p ≤ m) with hs
  by_contra hcon
  push Not at hcon
  have hsub : ((m : Set A)) ⊆ ⋃ p ∈ (↑s : Set (Ideal A)), (p : Set A) := by
    intro x hx
    simp only [Set.mem_iUnion]
    by_cases h1 : ∀ p ∈ I.minimalPrimes, p ≤ m → x ∉ p
    · obtain ⟨p, hp, hpm, hxp⟩ := hcon x hx h1
      exact ⟨p, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Or.inr hp), hpm⟩, hxp⟩
    · push Not at h1
      obtain ⟨p, hp, hpm, hxp⟩ := h1
      exact ⟨p, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (Or.inl hp), hpm⟩, hxp⟩
  obtain ⟨p, hps, hmp⟩ := (Ideal.subset_union_prime (s := s) (f := id) ⊥ ⊥ (fun p hp _ _ => by
    simp only [hs, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_union] at hp
    rcases hp.1 with h | h
    · exact h.1.1
    · exact h.1.1)).mp hsub
  simp only [hs, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_union] at hps
  have hpm : p = m := le_antisymm hps.2 hmp
  rcases hps.1 with h | h
  · exact hI (hpm ▸ h)
  · exact hJ (hpm ▸ h)

theorem span_range_snoc {c : ℕ} (L : Fin c → A) (x : A) :
    Ideal.span (Set.range (Fin.snoc L x : Fin (c + 1) → A)) =
      Ideal.span (Set.range L) ⊔ Ideal.span {x} := by
  rw [← Ideal.span_union]
  congr 1
  ext a
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · right; simp
    · left; exact ⟨j, by simp⟩
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨j.castSucc, by simp⟩
    · exact ⟨Fin.last c, by simp⟩

/-- **The slice.** -/
theorem exists_slice (m P F : Ideal A) [m.IsMaximal] (hPm : P ≤ m) (hFm : F ≤ m) (b : ℕ)
    (hP : locDim m P ≤ b) (hPF : locDim m (P ⊔ F) + 1 ≤ b) :
    ∃ (c : ℕ) (L : Fin c → A), c + 1 ≤ b ∧ (∀ i, L i ∈ m) ∧
      locDim m (P ⊔ Ideal.span (Set.range L)) ≤ ((b - c : ℕ) : ℕ∞) ∧
      locDim m (P ⊔ Ideal.span (Set.range L) ⊔ F) = 0 := by
  classical
  -- induction on a bound `n` for the local dimension of the fibre
  suffices key : ∀ n : ℕ, ∀ (c : ℕ) (L : Fin c → A), (∀ i, L i ∈ m) →
      locDim m (P ⊔ Ideal.span (Set.range L)) ≤ ((b - c : ℕ) : ℕ∞) →
      locDim m (P ⊔ Ideal.span (Set.range L) ⊔ F) ≤ n → c + n + 1 ≤ b →
      ∃ (c : ℕ) (L : Fin c → A), c + 1 ≤ b ∧ (∀ i, L i ∈ m) ∧
        locDim m (P ⊔ Ideal.span (Set.range L)) ≤ ((b - c : ℕ) : ℕ∞) ∧
        locDim m (P ⊔ Ideal.span (Set.range L) ⊔ F) = 0 by
    have hb1 : 1 ≤ b := by
      have : (1 : ℕ∞) ≤ b := le_trans (by simp) hPF
      exact_mod_cast this
    refine key (b - 1) 0 Fin.elim0 (fun i => i.elim0) ?_ ?_ (by omega)
    · simpa using hP
    · have h1 : locDim m (P ⊔ F) ≤ ((b - 1 : ℕ) : ℕ∞) := by
        have : locDim m (P ⊔ F) + 1 ≤ ((b - 1 : ℕ) : ℕ∞) + 1 := by
          rw [show ((b - 1 : ℕ) : ℕ∞) + 1 = b by exact_mod_cast Nat.sub_add_cancel hb1]
          exact hPF
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
      simpa using h1
  intro n
  induction n with
  | zero =>
    intro c L hLm h1 h2 h3
    exact ⟨c, L, by omega, hLm, h1, le_antisymm (by exact_mod_cast h2) zero_le⟩
  | succ n ih =>
    intro c L hLm h1 h2 h3
    by_cases h0 : locDim m (P ⊔ Ideal.span (Set.range L) ⊔ F) = 0
    · exact ⟨c, L, by omega, hLm, h1, h0⟩
    set I1 := P ⊔ Ideal.span (Set.range L) with hI1
    set I2 := I1 ⊔ F with hI2
    have hI1m : I1 ≤ m := sup_le hPm (by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hLm i)
    have hI2m : I2 ≤ m := sup_le hI1m hFm
    have hm2 : m ∉ I2.minimalPrimes := fun hm => h0 (by
      refine le_antisymm (locDim_le_iff.mpr fun l hl1 hl2 => ?_) zero_le
      have hhead : l.head.asIdeal = m := le_antisymm (hl2 ▸ l.head_le_last)
        (hm.2 ⟨l.head.2, hl1⟩ (hl2 ▸ l.head_le_last))
      have : l.head = l.last := PrimeSpectrum.ext (hhead.trans hl2.symm)
      have hlen : l.length = 0 := by
        by_contra hne
        exact (ne_of_lt (l.strictMono (Fin.pos_iff_ne_zero.mpr
          (by simpa [Fin.ext_iff] using hne : Fin.last l.length ≠ 0)))) this
      simp [hlen])
    have hm1 : m ∉ I1.minimalPrimes := fun hm => hm2
      ⟨⟨inferInstance, hI2m⟩, fun Q hQ hQm => hm.2 ⟨hQ.1, le_sup_left.trans hQ.2⟩ hQm⟩
    obtain ⟨x, hxm, hx1, hx2⟩ := exists_avoid hm1 hm2
    have hbc : 2 ≤ b - c := by omega
    have h1' := locDim_step hx1 (b - c - 1) (by
      rw [show ((b - c - 1 : ℕ) : ℕ∞) + 1 = ((b - c : ℕ) : ℕ∞) by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ b - c)]
      exact h1)
    have h2' := locDim_step hx2 n (by exact_mod_cast h2)
    refine ih (c + 1) (Fin.snoc L x) (fun i => ?_) ?_ ?_ (by omega)
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hxm
      · simpa using hLm j
    · rw [span_range_snoc, ← sup_assoc, show b - (c + 1) = b - c - 1 by omega]
      exact h1'
    · rw [span_range_snoc, ← sup_assoc, sup_right_comm]
      exact h2'

end Slice

/-- **`alg_slice`** (the form used in `Sec7Proofs.alg_slice`). -/
theorem alg_slice_proof {k : Type*} [Field k] {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (P : Ideal (MvPolynomial ι k)) [P.IsPrime] (y : ι → k) (b : ℕ) (hb : 1 ≤ b)
    (hPdim : ringKrullDim (MvPolynomial ι k ⧸ P) = b)
    (hPy : ∀ Q ∈ P, MvPolynomial.eval y Q = 0)
    (F : ρ → MvPolynomial ι k) (hFy : ∀ r, MvPolynomial.eval y (F r) = 0) (hF : ∃ r, F r ∉ P) :
    ∃ (c : ℕ) (L : Fin c → MvPolynomial ι k), c + 1 ≤ b ∧ (∀ i, MvPolynomial.eval y (L i) = 0) ∧
      (∀ Q : Ideal (MvPolynomial ι k), Q.IsPrime → P ≤ Q → (∀ i, L i ∈ Q) →
        (∀ g ∈ Q, MvPolynomial.eval y g = 0) →
          ringKrullDim (MvPolynomial ι k ⧸ Q) ≤ (((b - c : ℕ) : ℕ∞) : WithBot ℕ∞)) ∧
      ∃ (h : MvPolynomial ι k) (N : ℕ), MvPolynomial.eval y h ≠ 0 ∧
        ∀ i : ι, h * (MvPolynomial.X i - MvPolynomial.C (y i)) ^ N ∈
          P ⊔ Ideal.span (Set.range L) ⊔ Ideal.span (Set.range F) := by
  classical
  set m : Ideal (MvPolynomial ι k) := RingHom.ker (MvPolynomial.eval y) with hm
  haveI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a =>
    ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩
  have hmem : ∀ g : MvPolynomial ι k, g ∈ m ↔ MvPolynomial.eval y g = 0 := fun g => RingHom.mem_ker
  have hPm : P ≤ m := fun g hg => (hmem g).mpr (hPy g hg)
  set Fi := Ideal.span (Set.range F) with hFi
  have hFm : Fi ≤ m := by
    rw [Ideal.span_le]; rintro _ ⟨r, rfl⟩; exact (hmem _).mpr (hFy r)
  have hP : locDim m P ≤ b := locDim_le_of_ringKrullDim hPdim
  obtain ⟨r, hr⟩ := hF
  have hPF : locDim m (P ⊔ Fi) + 1 ≤ b := by
    have hx : ∀ p ∈ P.minimalPrimes, p ≤ m → F r ∉ p := by
      intro p hp _
      rw [Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hp
      rw [hp]; exact hr
    have h1 := locDim_step hx (b - 1) (by
      rw [show ((b - 1 : ℕ) : ℕ∞) + 1 = b by exact_mod_cast Nat.sub_add_cancel hb]
      exact hP)
    have h2 : locDim m (P ⊔ Fi) ≤ ((b - 1 : ℕ) : ℕ∞) :=
      (locDim_anti (sup_le_sup_left (Ideal.span_le.mpr (by
        rintro _ rfl; exact Ideal.subset_span ⟨r, rfl⟩)) P)).trans h1
    calc locDim m (P ⊔ Fi) + 1 ≤ ((b - 1 : ℕ) : ℕ∞) + 1 := by gcongr
      _ = b := by exact_mod_cast Nat.sub_add_cancel hb
  obtain ⟨c, L, hcb, hLm, hdim, h0⟩ := exists_slice m P Fi hPm hFm b hP hPF
  refine ⟨c, L, hcb, fun i => (hmem _).mp (hLm i), ?_, ?_⟩
  · intro Q hQ hPQ hLQ hQm
    haveI := hQ
    have hQm' : Q ≤ m := fun g hg => (hmem g).mpr (hQm g hg)
    refine (ringKrullDim_le_locDim (k := k) hQm').trans ?_
    have : locDim m Q ≤ locDim m (P ⊔ Ideal.span (Set.range L)) :=
      locDim_anti (sup_le hPQ (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hLQ i)))
    exact_mod_cast this.trans hdim
  · -- `m` is a minimal prime of `I₂`; an `s ∉ m` in all other minimal primes has `s·m ⊆ √I₂`
    set I2 := P ⊔ Ideal.span (Set.range L) ⊔ Fi with hI2
    have hI2m : I2 ≤ m := sup_le (sup_le hPm (Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact hLm i))) hFm
    have hmin := mem_minimalPrimes_of_locDim_eq_zero hI2m h0
    have hfin := I2.finite_minimalPrimes_of_isNoetherianRing
    have hnot : ∀ p ∈ I2.minimalPrimes, p ≠ m → ∃ s ∈ p, s ∉ m := by
      intro p hp hpm
      by_contra hc
      push Not at hc
      exact hpm (le_antisymm hc (hmin.2 hp.1 hc))
    choose! sp hsp using hnot
    set T := hfin.toFinset.filter fun p => p ≠ m with hT
    set s := ∏ p ∈ T, sp p with hs
    have hsm : s ∉ m := by
      rw [hs]
      intro hcon
      obtain ⟨p, hpT, hp⟩ := Ideal.IsPrime.prod_mem_iff.mp hcon
      simp only [hT, Finset.mem_filter, Set.Finite.mem_toFinset] at hpT
      exact (hsp p hpT.1 hpT.2).2 hp
    have hsrad : ∀ g ∈ m, s * g ∈ I2.radical := by
      intro g hg
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro p hp
      by_cases hpm : p = m
      · rw [hpm]; exact Ideal.mul_mem_left _ _ hg
      · refine Ideal.mul_mem_right _ _ ?_
        have hpT : p ∈ T := by simp [hT, hp, hpm]
        rw [hs, ← Finset.mul_prod_erase T sp hpT]
        exact Ideal.mul_mem_right _ _ (hsp p hp hpm).1
    have hXm : ∀ i, MvPolynomial.X i - MvPolynomial.C (y i) ∈ m := fun i =>
      (hmem _).mpr (by simp)
    choose n hn using fun i => (hsrad _ (hXm i))
    refine ⟨s ^ (Finset.univ.sup n), Finset.univ.sup n, ?_, fun i => ?_⟩
    · rw [map_pow]
      exact pow_ne_zero _ (fun h => hsm ((hmem s).mpr h))
    · rw [← mul_pow]
      exact Ideal.pow_mem_of_pow_mem _ (hn i) (Finset.le_sup (f := n) (Finset.mem_univ i))

end

end ZilberPinkLowDim.AlgSlice
