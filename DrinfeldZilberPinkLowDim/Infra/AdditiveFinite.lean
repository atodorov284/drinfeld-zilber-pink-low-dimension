module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.VarDim
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.AtypicalBasic
public import TauCeti.RingTheory.KrullDimension.Integral
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.Data.Nat.Choose.Lucas
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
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

/-!
# Additive polynomial maps of the same dimension are finite (task ZL-7 infrastructure)

Goal document `goals/zilber-pink-low-dim/STATEMENTS.md` §4, task ZL-7 (`opus-zpl-w1d`). The
manuscript (`sec:prelim`) uses "miracle flatness" and "going down" for finite homomorphisms
`f : G → G_1` between products of the same dimension. This file proves the input actually needed,
by an elementary route that avoids flatness:

* `additive_eq_pPoly`: an additive polynomial over an infinite field of characteristic `p` is a
  `p`-polynomial `∑_j ∑_e a_{j,e} X_j^{p^e}` (one-variable case: Taylor expansion and Lucas; the
  two lemmas `additive_poly_coeff_pow`, `additive_is_pPoly` are copied from
  `DenisAxSchanuel.Drinfeld.PhaseCZariski` to avoid importing that file).
* `isIntegral_aeval_of_additive`: if `P : C^σ → C^τ` is additive and surjective and
  `|σ| ≤ |τ|`, then `C[Y_τ] → C[X_σ]`, `g ↦ g ∘ P`, is integral. Proof by counting: the
  `|τ| (D + 1)` polynomials `P_i^{p^e}` (`e ≤ D`) are linearly independent (surjectivity) and lie in
  the span of the `X_j^{p^e}`, `e < N₀ + D + 1`; for `D = |σ| N₀` their span meets the span of the
  powers of a single `X_j`, which yields a monic-up-to-a-unit equation for `X_j` over `C[P]`.
* `varDim_image_of_isIntegral`: an integral pullback preserves dimensions
  (`TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul`).
* `isZarClosed_image_of_isIntegral`: an integral pullback maps closed sets to closed sets (lying
  over and the Nullstellensatz).
-/

namespace ZilberPinkLowDim

namespace Infra

open MvPolynomial WeakZilberPink

noncomputable section

section Additive

variable {C : Type*} [Field C]

/-- One-variable additive polynomials over an infinite field of characteristic `p` have only
`p`-power exponents. Copied from `DenisAxSchanuel.Drinfeld.PhaseCZariski.additive_poly_coeff_pow`
(opus-zp). -/
theorem additive_poly_coeff_pow [Infinite C] (p : ℕ) [Fact p.Prime]
    [CharP C p] (f : Polynomial C) (hadd : ∀ x y, f.eval (x + y) = f.eval x + f.eval y) (n : ℕ)
    (hn : f.coeff n ≠ 0) : n = p ^ multiplicity p n := by
  have h0 : f.coeff 0 = 0 := by
    have := hadd 0 0
    rw [add_zero, left_eq_add] at this
    rw [Polynomial.coeff_zero_eq_eval_zero, this]
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn h0)
  refine Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hn0 fun i hi => ?_
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  have ht : ∀ y, Polynomial.taylor y f = f + Polynomial.C (f.eval y) := fun y =>
    Polynomial.funext fun x => by
      rw [Polynomial.taylor_eval, Polynomial.eval_add, Polynomial.eval_C, hadd]
  have hh : Polynomial.hasseDeriv i f = Polynomial.C (f.coeff i) := by
    refine Polynomial.funext fun y => ?_
    rw [← Polynomial.taylor_coeff, ht, Polynomial.coeff_add, Polynomial.coeff_C,
      if_neg (by omega), add_zero, Polynomial.eval_C]
  have hc := congrArg (fun g : Polynomial C => g.coeff (n - i)) hh
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C, if_neg (show n - i ≠ 0 by omega)]
    at hc
  rw [show n - i + i = n by omega] at hc
  have : ((n.choose i : ℕ) : C) = 0 := (mul_eq_zero.1 hc).resolve_right hn
  rw [CharP.cast_eq_zero_iff C p] at this
  exact Nat.modEq_zero_iff_dvd.2 this

/-- Additive polynomials are `p`-polynomials (as functions). Copied from
`DenisAxSchanuel.Drinfeld.PhaseCZariski.additive_is_pPoly` (opus-zp). -/
theorem additive_is_pPoly [Infinite C] {κ : Type*} [Fintype κ] (p : ℕ)
    [Fact p.Prime] [CharP C p] (P : MvPolynomial κ C)
    (hadd : ∀ y z : κ → C, MvPolynomial.eval (y + z) P = MvPolynomial.eval y P +
      MvPolynomial.eval z P) :
    ∃ (E : ℕ) (a : κ → Fin (E + 1) → C), ∀ u : κ → C,
      MvPolynomial.eval u P = ∑ i, ∑ e : Fin (E + 1), a i e * u i ^ (p ^ e.1) := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  let f : κ → Polynomial C := fun i =>
    MvPolynomial.aeval (fun j => if j = i then Polynomial.X else 0) P
  have hf : ∀ i t, (f i).eval t = MvPolynomial.eval (Pi.single i t) P := by
    intro i t
    rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
    show (Polynomial.aeval t).comp (MvPolynomial.aeval _) P = _
    rw [MvPolynomial.comp_aeval]
    show (MvPolynomial.aeval _) P = (MvPolynomial.aeval _) P
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hfadd : ∀ i x y, (f i).eval (x + y) = (f i).eval x + (f i).eval y := by
    intro i x y
    rw [hf, hf, hf, Pi.single_add, hadd]
  let A : (κ → C) →+ C := AddMonoidHom.mk' (fun y => MvPolynomial.eval y P) hadd
  set E := ∑ i, (f i).natDegree
  refine ⟨E, fun i e => (f i).coeff (p ^ e.1), fun u => ?_⟩
  have hu : MvPolynomial.eval u P = ∑ i, (f i).eval (u i) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    show A _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hf i (u i)).symm
  rw [hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinj : Function.Injective fun e : Fin (E + 1) => p ^ e.1 :=
    fun a b h => Fin.ext (Nat.pow_right_injective hp1 h)
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
    ← Finset.sum_image (f := fun n => (f i).coeff n * u i ^ n) (fun a _ b _ h => hinj h)]
  refine Finset.sum_subset (fun n hn => ?_) (fun n _ hn => ?_)
  · rw [Polynomial.mem_support_iff] at hn
    have hpow := additive_poly_coeff_pow p (f i) (hfadd i) n hn
    refine Finset.mem_image.2 ⟨⟨multiplicity p n, ?_⟩, Finset.mem_univ _, hpow.symm⟩
    have h1 : multiplicity p n < p ^ multiplicity p n := Nat.lt_pow_self hp1
    have h2 : n ≤ (f i).natDegree := Polynomial.le_natDegree_of_ne_zero hn
    have h3 : (f i).natDegree ≤ E :=
      Finset.single_le_sum (f := fun i => (f i).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  · rw [Polynomial.notMem_support_iff] at hn
    rw [hn, zero_mul]

variable (C) in
/-- The span of the additive monomials `X_j^{p^e}`, `e < N`. -/
def addSpan (p : ℕ) (σ : Type*) (N : ℕ) : Submodule C (MvPolynomial σ C) :=
  Submodule.span C (Set.range fun je : σ × Fin N => (X je.1 : MvPolynomial σ C) ^ (p ^ je.2.1))

/-- An additive polynomial lies in some `addSpan`. -/
theorem exists_mem_addSpan [Infinite C] (p : ℕ) [Fact p.Prime] [CharP C p] {σ : Type*}
    [Fintype σ] (P : MvPolynomial σ C)
    (hadd : ∀ x y : σ → C, eval (x + y) P = eval x P + eval y P) :
    ∃ N, P ∈ addSpan C p σ N := by
  obtain ⟨E, a, h⟩ := additive_is_pPoly p P hadd
  have hP : P = ∑ i, ∑ e : Fin (E + 1), MvPolynomial.C (a i e) * X i ^ (p ^ e.1) :=
    MvPolynomial.funext fun u => by simp [h]
  refine ⟨E + 1, ?_⟩
  rw [hP]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun e _ => ?_
  rw [MvPolynomial.C_mul']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, e), rfl⟩)

theorem addSpan_mono (p : ℕ) {σ : Type*} {N N' : ℕ} (h : N ≤ N') :
    addSpan C p σ N ≤ addSpan C p σ N' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨j, e⟩, rfl⟩
  exact ⟨⟨j, Fin.castLE h e⟩, rfl⟩

/-- Frobenius powers: `f ∈ addSpan N` implies `f^{p^e} ∈ addSpan (N + e)`. -/
theorem pow_mem_addSpan (p : ℕ) [Fact p.Prime] [CharP C p] {σ : Type*} {N : ℕ}
    {f : MvPolynomial σ C} (hf : f ∈ addSpan C p σ N) (e : ℕ) :
    f ^ (p ^ e) ∈ addSpan C p σ (N + e) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, e'⟩, rfl⟩ := hx
    have h : ((X j : MvPolynomial σ C) ^ p ^ e'.1) ^ p ^ e = X j ^ p ^ (e'.1 + e) := by
      rw [← pow_mul, ← pow_add]
    rw [h]
    exact Submodule.subset_span ⟨(j, ⟨e'.1 + e, by omega⟩), rfl⟩
  | zero =>
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [add_pow_char_pow]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_pow]
    exact Submodule.smul_mem _ _ hx

/-- Distinct additive monomials are linearly independent. -/
theorem linearIndependent_addMono {p : ℕ} (hp1 : 1 < p) {σ ι : Type*} (f : ι → σ × ℕ)
    (hf : Function.Injective f) :
    LinearIndependent C (fun i => (X (f i).1 : MvPolynomial σ C) ^ (p ^ (f i).2)) := by
  have hinj : Function.Injective (fun i => Finsupp.single (f i).1 (p ^ (f i).2)) := by
    intro a b h
    apply hf
    have hne : p ^ (f a).2 ≠ 0 := pow_ne_zero _ (by omega)
    rcases (Finsupp.single_eq_single_iff _ _ _ _).1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Prod.ext h1 (Nat.pow_right_injective hp1 h2)
    · exact absurd h1 hne
  have := (MvPolynomial.basisMonomials σ C).linearIndependent.comp _ hinj
  convert this using 1
  funext i
  simp [MvPolynomial.X_pow_eq_monomial]

/-- **Integrality of additive surjections.** If `P : C^σ → C^τ` is given by additive polynomials,
is surjective, and `|σ| ≤ |τ|`, then the pullback `C[Y_τ] → C[X_σ]` is integral. -/
theorem isIntegral_aeval_of_additive [Infinite C] (p : ℕ) [Fact p.Prime] [CharP C p]
    {σ τ : Type*} [Fintype σ] [Fintype τ] (hcard : Fintype.card σ ≤ Fintype.card τ)
    (P : τ → MvPolynomial σ C)
    (hadd : ∀ i (x y : σ → C), eval (x + y) (P i) = eval x (P i) + eval y (P i))
    (hsurj : Function.Surjective (polyMap P)) :
    (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom.IsIntegral := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hex : ∀ i, ∃ N, P i ∈ addSpan C p σ N := fun i => exists_mem_addSpan p (P i) (hadd i)
  choose Ni hNi using hex
  set N₀ := ∑ i, Ni i with hN₀
  have hP : ∀ i, P i ∈ addSpan C p σ N₀ := fun i =>
    addSpan_mono p (Finset.single_le_sum (f := Ni) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (hNi i)
  set n := Fintype.card σ with hn
  set m := Fintype.card τ with hm
  set D := n * N₀ with hD
  set N := N₀ + (D + 1) with hN
  let F : τ × Fin (D + 1) → MvPolynomial σ C := fun ie => P ie.1 ^ (p ^ ie.2.1)
  have hFmem : ∀ ie, F ie ∈ addSpan C p σ N := fun ie =>
    addSpan_mono p (by have := ie.2.2; omega) (pow_mem_addSpan p (hP ie.1) ie.2.1)
  have hmonoτ := linearIndependent_addMono (C := C) hp1 (σ := τ)
    (fun ie : τ × Fin (D + 1) => (ie.1, ie.2.1))
    (fun a b h => Prod.ext (Prod.ext_iff.1 h).1 (Fin.ext (Prod.ext_iff.1 h).2))
  have hFind : LinearIndependent C F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hg : ∀ y : τ → C, ∑ ie, c ie * y ie.1 ^ (p ^ ie.2.1) = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      have := congrArg (eval x) hc
      simpa [F, polyMap, map_sum, eval_pow] using this
    have hg0 : (∑ ie, c ie • (X ie.1 : MvPolynomial τ C) ^ (p ^ ie.2.1)) = 0 :=
      MvPolynomial.funext fun y => by simpa using hg y
    exact Fintype.linearIndependent_iff.1 hmonoτ c hg0
  -- the integrality of each variable
  have hXint : ∀ j : σ, (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom.IsIntegralElem
      (X j) := by
    intro j
    set U := Submodule.span C (Set.range F)
    set W := Submodule.span C (Set.range fun e : Fin N => (X j : MvPolynomial σ C) ^ (p ^ e.1))
    set M := addSpan C p σ N
    have hWind := linearIndependent_addMono (C := C) hp1 (σ := σ)
      (fun e : Fin N => (j, e.1)) (fun a b h => Fin.ext (Prod.ext_iff.1 h).2)
    have hUM : U ≤ M := Submodule.span_le.2 (Set.range_subset_iff.2 hFmem)
    have hWM : W ≤ M := Submodule.span_le.2
      (Set.range_subset_iff.2 fun e => Submodule.subset_span ⟨(j, e), rfl⟩)
    haveI : FiniteDimensional C M := FiniteDimensional.span_of_finite C (Set.finite_range _)
    haveI : FiniteDimensional C U := FiniteDimensional.span_of_finite C (Set.finite_range _)
    haveI : FiniteDimensional C W := FiniteDimensional.span_of_finite C (Set.finite_range _)
    have hU : Module.finrank C U = m * (D + 1) := by
      rw [finrank_span_eq_card hFind]; simp [hm]
    have hW : Module.finrank C W = N := by
      rw [finrank_span_eq_card hWind]; simp
    have hM : Module.finrank C M ≤ n * N := by
      have := finrank_range_le_card (R := C)
        (fun je : σ × Fin N => (X je.1 : MvPolynomial σ C) ^ (p ^ je.2.1))
      simp only [Set.finrank, Fintype.card_prod, Fintype.card_fin] at this
      exact this
    have hne : U ⊓ W ≠ ⊥ := by
      intro h0
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
      have h2 : Module.finrank C ↥(U ⊔ W) ≤ Module.finrank C M :=
        Submodule.finrank_mono (sup_le hUM hWM)
      rw [hU, hW, h0, finrank_bot] at h1
      have h3 : n * (D + 1) ≤ m * (D + 1) := Nat.mul_le_mul_right _ hcard
      have h4 : m * (D + 1) + N ≤ n * N := by omega
      have h5 : n * N = n * N₀ + n * (D + 1) := by rw [hN]; ring
      omega
    obtain ⟨h, hhmem, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 (Submodule.mem_inf.1 hhmem).2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 (Submodule.mem_inf.1 hhmem).1
    set φ := (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom with hφ
    set g : MvPolynomial τ C := ∑ ie, c ie • (X ie.1 : MvPolynomial τ C) ^ (p ^ ie.2.1)
    have hg : φ g = h := by
      rw [← hc]
      simp [g, φ, F, map_sum]
    set s := Finset.univ.filter fun e : Fin N => d e ≠ 0
    have hs : s.Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hs
      apply hh0
      rw [← hd]
      exact Finset.sum_eq_zero fun e _ => by
        rw [show d e = 0 by simpa using hs (Finset.mem_univ e), zero_smul]
    set e₀ := s.max' hs
    have he₀ : d e₀ ≠ 0 := (Finset.mem_filter.1 (s.max'_mem hs)).2
    set r : Polynomial (MvPolynomial τ C) := ∑ e ∈ s.erase e₀,
      Polynomial.C (MvPolynomial.C (d e)) * Polynomial.X ^ (p ^ e.1) - Polynomial.C g
    set q : Polynomial (MvPolynomial τ C) :=
      r + Polynomial.C (MvPolynomial.C (d e₀)) * Polynomial.X ^ (p ^ e₀.1)
    have hC0 : (MvPolynomial.C (d e₀) : MvPolynomial τ C) ≠ 0 := by
      rwa [Ne, MvPolynomial.C_eq_zero]
    have hdeg : r.degree < (Polynomial.C (MvPolynomial.C (d e₀)) *
        Polynomial.X ^ (p ^ e₀.1) : Polynomial (MvPolynomial τ C)).degree := by
      rw [Polynomial.degree_C_mul_X_pow _ hC0]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro e he
        refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
        have hlt : e < e₀ := lt_of_le_of_ne (s.le_max' _ (Finset.mem_of_mem_erase he))
          (Finset.ne_of_mem_erase he)
        exact_mod_cast Nat.pow_lt_pow_right hp1 hlt
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast pow_pos (by omega) _)
    have hlc : q.leadingCoeff = MvPolynomial.C (d e₀) := by
      rw [Polynomial.leadingCoeff_add_of_degree_lt hdeg, Polynomial.leadingCoeff_C_mul_X_pow]
    have hq : q.eval₂ φ (X j) = 0 := by
      have hsum : ∑ e ∈ s, d e • (X j : MvPolynomial σ C) ^ (p ^ e.1) = h := by
        rw [← hd]
        refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
        rw [show d e = 0 by simpa [s] using he, zero_smul]
      rw [← Finset.add_sum_erase _ _ (s.max'_mem hs)] at hsum
      simp only [q, r, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hg]
      rw [← hsum]
      simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul]
      have he : s.max' hs = e₀ := rfl
      rw [he]
      ring
    have hint := RingHom.isIntegralElem_leadingCoeff_mul φ q (X j) hq
    rw [hlc] at hint
    letI : Algebra (MvPolynomial τ C) (MvPolynomial σ C) := φ.toAlgebra
    have hφC : ∀ a : C, φ (MvPolynomial.C a) = MvPolynomial.C a := fun a => by simp [φ]
    have h1 : IsIntegral (MvPolynomial τ C) (MvPolynomial.C (d e₀)⁻¹ : MvPolynomial σ C) := by
      rw [← hφC]; exact isIntegral_algebraMap
    have h2 : IsIntegral (MvPolynomial τ C)
        (MvPolynomial.C (d e₀) * X j : MvPolynomial σ C) := by
      rw [← hφC]; exact hint
    have := h1.mul h2
    rwa [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ he₀, MvPolynomial.C_1, one_mul]
      at this
  letI : Algebra (MvPolynomial τ C) (MvPolynomial σ C) :=
    (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom.toAlgebra
  intro x
  show IsIntegral (MvPolynomial τ C) x
  induction x using MvPolynomial.induction_on with
  | C a =>
    have : (MvPolynomial.C a : MvPolynomial σ C) =
        algebraMap (MvPolynomial τ C) (MvPolynomial σ C) (MvPolynomial.C a) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [this]; exact isIntegral_algebraMap
  | add a b ha hb => exact ha.add hb
  | mul_X a j ha => exact ha.mul (hXint j)

end Additive

section Integral

variable {C : Type*} [Field C] {σ τ : Type*}

/-- An integral pullback preserves dimensions of images. -/
theorem varDim_image_of_isIntegral (P : τ → MvPolynomial σ C)
    (hP : (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom.IsIntegral)
    (X : Set (σ → C)) : varDim (polyMap P '' X) = varDim X := by
  unfold varDim
  rw [vanishingIdeal_image_polyMap]
  set φ := (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom
  set I := vanishingIdeal C X
  change ringKrullDim (MvPolynomial τ C ⧸ I.comap φ) = _
  letI : Algebra (MvPolynomial τ C ⧸ I.comap φ) (MvPolynomial σ C ⧸ I) :=
    (Ideal.quotientMap I φ le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial τ C ⧸ I.comap φ) (MvPolynomial σ C ⧸ I) :=
    ⟨hP.quotient⟩
  haveI : FaithfulSMul (MvPolynomial τ C ⧸ I.comap φ) (MvPolynomial σ C ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Ideal.quotientMap_injective
  exact (TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul).symm

/-- An integral pullback maps closed sets onto closed sets. -/
theorem isZarClosed_image_of_isIntegral [IsAlgClosed C] [Finite σ] [Finite τ]
    (P : τ → MvPolynomial σ C)
    (hP : (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom.IsIntegral)
    {X : Set (σ → C)} (hX : IsZarClosed X) : IsZarClosed (polyMap P '' X) := by
  classical
  set φ := (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom with hφ
  set I := vanishingIdeal C X
  refine ⟨I.comap φ, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_zeroLocus_iff]
    intro g hg
    have := (mem_vanishingIdeal_iff.1 (Ideal.mem_comap.1 hg)) x hx
    rw [← show aeval x (aeval P g) = aeval (polyMap P x) g from aeval_bind₁ x P g]
    exact this
  · intro y hy
    rw [mem_zeroLocus_iff] at hy
    set χ : MvPolynomial τ C →+* MvPolynomial σ C ⧸ I := (Ideal.Quotient.mk I).comp φ
    have hχ : χ.IsIntegral :=
      RingHom.IsIntegral.trans _ _ hP (RingHom.isIntegral_of_surjective _
        Ideal.Quotient.mk_surjective)
    letI : Algebra (MvPolynomial τ C) (MvPolynomial σ C ⧸ I) := χ.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial τ C) (MvPolynomial σ C ⧸ I) := ⟨hχ⟩
    set m := vanishingIdeal C ({y} : Set (τ → C))
    haveI hm : m.IsMaximal := inferInstance
    have hker : RingHom.ker (algebraMap (MvPolynomial τ C) (MvPolynomial σ C ⧸ I)) ≤ m := by
      intro g hg
      rw [RingHom.mem_ker] at hg
      have hg' : φ g ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hg
      rw [mem_vanishingIdeal_singleton_iff]
      exact hy g hg'
    obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker
    set Q' := Q.comap (Ideal.Quotient.mk I)
    haveI : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (I := Q')).1 inferInstance
    have hIQ : I ≤ Q' := fun g hg => by
      show Ideal.Quotient.mk I g ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hg]
      exact Q.zero_mem
    have hxX : x ∈ X := by
      obtain ⟨J, rfl⟩ := hX
      rw [mem_zeroLocus_iff]
      intro g hg
      have : g ∈ Q' := hIQ (le_vanishingIdeal_zeroLocus J hg)
      rw [hx, mem_vanishingIdeal_singleton_iff] at this
      exact this
    refine ⟨x, hxX, funext fun i => ?_⟩
    have hmem : (MvPolynomial.X i - MvPolynomial.C (y i) : MvPolynomial τ C) ∈ m := by
      rw [mem_vanishingIdeal_singleton_iff]; simp
    rw [← hQ] at hmem
    have : φ (MvPolynomial.X i - MvPolynomial.C (y i)) ∈ Q' := hmem
    rw [hx, mem_vanishingIdeal_singleton_iff] at this
    simp only [φ, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, aeval_X, aeval_C,
      algebraMap_eq, map_sub, eval_C] at this
    simpa [polyMap, sub_eq_zero] using this

end Integral

end

end Infra

end ZilberPinkLowDim
