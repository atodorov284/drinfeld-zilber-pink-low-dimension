module

public import DrinfeldZilberPinkLowDim.Infra.GenDegBezout
public import DrinfeldZilberPinkLowDim.Unified.Varieties.Degree
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Relrank
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Subadditivity of field degrees in one coordinate (task ZL-19, `opus-zpl-s5m`)

`finrank_adjoin_add_le`: for fields `F ⊆ Ω` and `u, v ∈ Ω` with `s = u + v` transcendental over `F`
and `Ω / F(s)` finite,
`[Ω : F(u + v)] ≤ [Ω : F(u)] + [Ω : F(v)]` (`finrank`, `0` if infinite).

This is the elementary form of the divisor inequality `P_{f+g} ≤ P_f + P_g` on a curve: the degree
of a function is its number of poles. Proof without valuations:

1. `M = F(u, v)` has transcendence degree one over `F`. A prime `Q ∈ F[X][Y]` with `Q(v, u) = 0`
   (inner variable `X ↦ v`, outer variable `Y ↦ u`) exists (prime factor of a nonzero relation).
2. *Gauss.* If `v` is transcendental over `F`, `Q` is irreducible over `F(X) ≅ F(v)`, so
   `deg_Y Q ≤ [M : F(v)]` (`natDegree_le_finrank_of_prime`). Symmetrically (`Bivariate.swap`)
   `deg_X Q ≤ [M : F(u)]` if `u` is transcendental. If `u` (or `v`) is algebraic over `F`, `Q` is
   chosen as a prime factor of its minimal polynomial, which has degree `0` in the other variable.
3. `v` is a root of `T(Z) = Q(Z, s - Z) ∈ F(s)[Z]`, which is nonzero (the substitution is an
   automorphism of `F[X][Y]` and `s` is transcendental) and has degree `≤ deg_X Q + deg_Y Q`. So
   `[M : F(s)] ≤ [M : F(u)] + [M : F(v)]`; multiply by `[Ω : M]`.

`genDeg_update_add_le` is the application to `genDeg`: replacing one of `dim X` functions by a sum
`f_1 + f_2` gives at most the sum of the two degrees.
-/

universe u v

namespace ZilberPinkLowDim

namespace GenDegMultilin

open Polynomial IntermediateField Module Polynomial.Bivariate

noncomputable section

section Bivariate

variable {F : Type u} [Field F]

theorem coeff_coeff_swap (Q : F[X][Y]) (i j : ℕ) :
    ((Bivariate.swap Q).coeff j).coeff i = (Q.coeff i).coeff j := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial n).map_add]
      simp only [map_add, coeff_add, hp, hq]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      by_cases h1 : m = j <;> by_cases h2 : n = i <;> simp [h1, h2]

theorem natDegree_coeff_le_swap (Q : F[X][Y]) (i : ℕ) :
    (Q.coeff i).natDegree ≤ (Bivariate.swap Q).natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt (p := Bivariate.swap Q) hj]
  simp

end Bivariate

section Eval

variable {F : Type u} [Field F] {Ω : Type v} [Field Ω] [Algebra F Ω]

/-- `Q(a, b)`: the inner variable goes to `a`, the outer variable to `b`. -/
abbrev ev (a b : Ω) : F[X][Y] →ₐ[F] Ω := aevalAeval a b

theorem ev_eq_eval₂ (a b : Ω) (Q : F[X][Y]) : ev a b Q = Q.eval₂ (aeval a).toRingHom b := by
  have : (ev a b : F[X][Y] →ₐ[F] Ω) = aevalTower (aeval a) b := by
    ext <;> simp
  rw [this]
  rfl

variable (F) in
/-- The substitution `(X, Y) ↦ (Y, X - Y)` of `F[X][Y]`: `Θ(Q)(s, z) = Q(z, s - z)`. -/
abbrev Θ : F[X][Y] →ₐ[F] F[X][Y] := aevalAeval (Y : F[X][Y]) (C X - Y)

variable (F) in
/-- The inverse substitution `(X, Y) ↦ (X + Y, X)`. -/
abbrev Θ' : F[X][Y] →ₐ[F] F[X][Y] := aevalAeval (C X + Y : F[X][Y]) (C X)

theorem Θ_Θ' (P : F[X][Y]) : Θ F (Θ' F P) = P := by
  have : (Θ F).comp (Θ' F) = AlgHom.id F F[X][Y] := by ext <;> simp
  exact congrArg (fun φ : F[X][Y] →ₐ[F] F[X][Y] => φ P) this

theorem Θ'_Θ (P : F[X][Y]) : Θ' F (Θ F P) = P := by
  have : (Θ' F).comp (Θ F) = AlgHom.id F F[X][Y] := by ext <;> simp
  exact congrArg (fun φ : F[X][Y] →ₐ[F] F[X][Y] => φ P) this

theorem ev_Θ (a b : Ω) (P : F[X][Y]) : ev a b (Θ F P) = ev b (a - b) P := by
  have : (ev a b).comp (Θ F) = ev b (a - b) := by ext <;> simp
  exact congrArg (fun φ : F[X][Y] →ₐ[F] Ω => φ P) this

theorem ev_Θ' (a b : Ω) (P : F[X][Y]) : ev a b (Θ' F P) = ev (a + b) a P := by
  have : (ev a b).comp (Θ' F) = ev (a + b) a := by ext <;> simp
  exact congrArg (fun φ : F[X][Y] →ₐ[F] Ω => φ P) this

theorem natDegree_Θ_le (Q : F[X][Y]) :
    (Θ F Q).natDegree ≤ Q.natDegree + (Bivariate.swap Q).natDegree := by
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_pow]
  refine (natDegree_mul_le).trans ?_
  have h1 : (Θ F (C (Q.coeff i))).natDegree ≤ (Bivariate.swap Q).natDegree := by
    rw [aevalAeval_C, aeval_X_left_eq_map]
    exact (natDegree_map_le).trans (natDegree_coeff_le_swap Q i)
  have h2 : ((Θ F Y) ^ i).natDegree ≤ i := by
    rw [aevalAeval_Y]
    refine natDegree_pow_le.trans ?_
    have : (C X - Y : F[X][Y]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    nlinarith
  omega

theorem exists_prime_factor_root (φ : F[X][Y] →ₐ[F] Ω) (R : F[X][Y]) (hR : R ≠ 0)
    (h : φ R = 0) : ∃ Q, Prime Q ∧ Q ∣ R ∧ φ Q = 0 := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hR
  | h₂ x hx => exact absurd h (hx.map φ).ne_zero
  | h₃ a p ha hp ih =>
    rw [map_mul] at h
    rcases mul_eq_zero.mp h with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨Q, hQ, hQa, hQ0⟩ := ih ha h
      exact ⟨Q, hQ, hQa.mul_left _, hQ0⟩

/-- **Gauss.** If `v` is transcendental over `F` and `Q` is a prime of `F[X][Y]` with
`Q(v, u) = 0`, then `deg_Y Q ≤ [F(v)(u) : F(v)]`. -/
theorem natDegree_le_finrank_of_prime {u v : Ω} (hv : Transcendental F v) {Q : F[X][Y]}
    (hQ : Prime Q) (h0 : ev v u Q = 0) : Q.natDegree ≤ finrank F⟮v⟯ (F⟮v⟯⟮u⟯) := by
  rcases Nat.eq_zero_or_pos Q.natDegree with h | h
  · rw [h]; exact Nat.zero_le _
  have hirr := hQ.irreducible
  have hprim := hirr.isPrimitive h.ne'
  have h1 := (hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mp hirr
  set e := RatFunc.algEquivOfTranscendental v hv with he
  set Q' : (F⟮v⟯)[X] := (Q.map (algebraMap F[X] (RatFunc F))).map (e : RatFunc F →+* F⟮v⟯)
    with hQ'
  have h2 : Irreducible Q' := by
    rw [hQ']
    have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv (e : RatFunc F ≃+* F⟮v⟯)).toMulEquiv
      (x := Q.map (algebraMap F[X] (RatFunc F)))).mpr h1
    exact this
  have hcomp : (algebraMap F⟮v⟯ Ω).comp ((e : RatFunc F →+* F⟮v⟯).comp
      (algebraMap F[X] (RatFunc F))) = (aeval v).toRingHom := by
    refine RingHom.ext fun g => ?_
    change algebraMap F⟮v⟯ Ω (e (algebraMap F[X] (RatFunc F) g)) = aeval v g
    rw [he, RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algebraMap_apply,
      AdjoinSimple.algebraMap_gen]
  have h3 : aeval u Q' = 0 := by
    rw [hQ', aeval_def, eval₂_map, eval₂_map, RingHom.comp_assoc, hcomp, ← ev_eq_eval₂]
    exact h0
  have hint : IsIntegral F⟮v⟯ u := (show IsAlgebraic F⟮v⟯ u from ⟨Q', h2.ne_zero, h3⟩).isIntegral
  rw [IntermediateField.adjoin.finrank hint]
  obtain ⟨c, hc⟩ := minpoly.dvd F⟮v⟯ u h3
  have hcu : IsUnit c := (h2.isUnit_or_isUnit hc).resolve_left (minpoly.not_isUnit _ _)
  have hQdeg : Q'.natDegree = Q.natDegree := by
    rw [hQ', natDegree_map_eq_of_injective (RingHom.injective _),
      natDegree_map_eq_of_injective (IsFractionRing.injective F[X] (RatFunc F))]
  have hc0 : c ≠ 0 := hcu.ne_zero
  rw [← hQdeg, hc, natDegree_mul (minpoly.ne_zero hint) hc0, natDegree_eq_zero_of_isUnit hcu,
    add_zero]

theorem relfinrank_adjoin_pair (a b : Ω) :
    relfinrank F⟮a⟯ (adjoin F {a, b}) = finrank F⟮a⟯ (F⟮a⟯⟮b⟯) := by
  have h : F⟮a⟯ ≤ adjoin F {a, b} := adjoin.mono F _ _ (by simp)
  rw [relfinrank_eq_finrank_of_le h]
  have : extendScalars h = F⟮a⟯⟮b⟯ := by
    apply restrictScalars_injective F
    rw [extendScalars_restrictScalars, adjoin_simple_adjoin_simple]
  rw [this]

/-- `[F(s)(v) : F(s)] ≤ deg_Y P` for a nonzero `P` with `P(s, v) = 0`, `s` transcendental. -/
theorem finrank_le_of_relation {s w : Ω} (hs : Transcendental F s) (hint : IsIntegral F⟮s⟯ w)
    {P : F[X][Y]} (hP : P ≠ 0) (h0 : ev s w P = 0) : finrank F⟮s⟯ (F⟮s⟯⟮w⟯) ≤ P.natDegree := by
  rw [IntermediateField.adjoin.finrank hint]
  set f : F[X] →+* F⟮s⟯ := (aeval (AdjoinSimple.gen F s)).toRingHom with hfdef
  have hgen : Transcendental F (AdjoinSimple.gen F s) := by
    rw [← transcendental_algebraMap_iff (FaithfulSMul.algebraMap_injective F⟮s⟯ Ω),
      AdjoinSimple.algebraMap_gen]
    exact hs
  have hf : Function.Injective f := (transcendental_iff_injective.mp hgen)
  have hT0 : P.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hP
  have hcomp : (algebraMap F⟮s⟯ Ω).comp f = (aeval s).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [hfdef]
    · simp [hfdef]
  have hT : aeval w (P.map f) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← ev_eq_eval₂]
    exact h0
  exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hT0 hT)).trans
    natDegree_map_le

end Eval

section Main

variable {F : Type u} [Field F] {Ω : Type v} [Field Ω] [Algebra F Ω]

theorem ev_map_C (a b : Ω) (f : F[X]) : ev a b (f.map C) = aeval b f := by
  rw [← Bivariate.swap_C, aevalAeval_swap, aevalAeval_C]

/-- A prime relation `Q(v, u) = 0` with `deg_Y Q ≤ [F(v)(u) : F(v)]` and
`deg_X Q ≤ [F(u)(v) : F(u)]`. -/
theorem exists_prime_relation (u v : Ω) (hs : Transcendental F (u + v))
    (halg : IsAlgebraic F⟮u + v⟯ v) :
    ∃ Q : F[X][Y], Prime Q ∧ ev v u Q = 0 ∧ Q.natDegree ≤ finrank F⟮v⟯ (F⟮v⟯⟮u⟯) ∧
      (Bivariate.swap Q).natDegree ≤ finrank F⟮u⟯ (F⟮u⟯⟮v⟯) := by
  have hswap : ∀ Q : F[X][Y], Prime Q → Prime (Bivariate.swap Q) := fun Q hQ =>
    (MulEquiv.prime_iff (Bivariate.swap (R := F)).toMulEquiv).mpr hQ
  have hevs : ∀ Q : F[X][Y], ev u v (Bivariate.swap Q) = ev v u Q := fun Q =>
    aevalAeval_swap u v Q
  by_cases hu : Transcendental F u <;> by_cases hv : Transcendental F v
  · -- both transcendental: a relation from `v` algebraic over `F(s)`
    rw [IntermediateField.isAlgebraic_adjoin_iff, Algebra.adjoin_singleton_eq_range_aeval] at halg
    obtain ⟨p, hp0, hpv⟩ := halg
    set f : F[X] →+* (aeval (u + v)).range := (aeval (R := F) (u + v)).rangeRestrict.toRingHom
    have hfs : Function.Surjective f := AlgHom.rangeRestrict_surjective _
    have hlift : p ∈ lifts f := (lifts_iff_coeff_lifts p).mpr fun n => hfs _
    obtain ⟨P, hP⟩ := (mem_lifts p).mp hlift
    have hP0 : P ≠ 0 := by rintro rfl; exact hp0 (by rw [← hP, Polynomial.map_zero])
    have hPev : ev (u + v) v P = 0 := by
      rw [ev_eq_eval₂]
      have : ((algebraMap (aeval (R := F) (u + v)).range Ω).comp f) = (aeval (u + v)).toRingHom :=
        RingHom.ext fun g => rfl
      rw [← this, ← eval₂_map, hP, ← aeval_def]
      exact hpv
    have hR0 : Θ' F P ≠ 0 := fun h => hP0 (by rw [← Θ_Θ' P, h, map_zero])
    have hRev : ev v u (Θ' F P) = 0 := by rw [ev_Θ', add_comm]; exact hPev
    obtain ⟨Q, hQ, -, hQ0⟩ := exists_prime_factor_root (ev v u) _ hR0 hRev
    exact ⟨Q, hQ, hQ0, natDegree_le_finrank_of_prime hv hQ hQ0,
      natDegree_le_finrank_of_prime hu (hswap Q hQ) (by rw [hevs]; exact hQ0)⟩
  · -- `v` algebraic: a prime factor of its minimal polynomial
    have hvi : IsIntegral F v := (not_not.mp hv).isIntegral
    have hR0 : (C (minpoly F v) : F[X][Y]) ≠ 0 := C_ne_zero.mpr (minpoly.ne_zero hvi)
    obtain ⟨Q, hQ, hQR, hQ0⟩ := exists_prime_factor_root (ev v u) _ hR0
      (by rw [aevalAeval_C]; exact minpoly.aeval F v)
    have hdeg : Q.natDegree = 0 := by
      have := natDegree_le_of_dvd hQR hR0
      rw [natDegree_C] at this
      omega
    exact ⟨Q, hQ, hQ0, by rw [hdeg]; exact Nat.zero_le _,
      natDegree_le_finrank_of_prime hu (hswap Q hQ) (by rw [hevs]; exact hQ0)⟩
  · -- `u` algebraic
    have hui : IsIntegral F u := (not_not.mp hu).isIntegral
    have hR0 : ((minpoly F u).map C : F[X][Y]) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (C_injective)).mpr (minpoly.ne_zero hui)
    obtain ⟨Q, hQ, hQR, hQ0⟩ := exists_prime_factor_root (ev v u) _ hR0
      (by rw [ev_map_C]; exact minpoly.aeval F u)
    have hdeg : (Bivariate.swap Q).natDegree = 0 := by
      have h1 : Bivariate.swap Q ∣ Bivariate.swap ((minpoly F u).map C) := by
        obtain ⟨c, hc⟩ := hQR
        exact ⟨Bivariate.swap c, by rw [hc, map_mul]⟩
      have h2 : Bivariate.swap ((minpoly F u).map C) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (Bivariate.swap (R := F)).injective]; exact hR0
      have := natDegree_le_of_dvd h1 h2
      rw [Bivariate.swap_map_C, natDegree_C] at this
      omega
    exact ⟨Q, hQ, hQ0, natDegree_le_finrank_of_prime hv hQ hQ0, by rw [hdeg]; exact Nat.zero_le _⟩
  · exfalso
    have hui : IsIntegral F u := (not_not.mp hu).isIntegral
    have hvi : IsIntegral F v := (not_not.mp hv).isIntegral
    exact hs (hui.add hvi).isAlgebraic

/-- **Subadditivity of degrees**: `[Ω : F(u + v)] ≤ [Ω : F(u)] + [Ω : F(v)]` when `u + v` is
transcendental over `F` and `Ω / F(u + v)` is finite. -/
theorem finrank_adjoin_add_le (u v : Ω) (hs : Transcendental F (u + v))
    [FiniteDimensional F⟮u + v⟯ Ω] :
    finrank F⟮u + v⟯ Ω ≤ finrank F⟮u⟯ Ω + finrank F⟮v⟯ Ω := by
  set M := adjoin F {u, v} with hMdef
  have hus : u + v ∈ M := add_mem (subset_adjoin F _ (by simp)) (subset_adjoin F _ (by simp))
  have hM' : M = adjoin F {u + v, v} := by
    have hv1 : v ∈ adjoin F {u + v, v} := subset_adjoin F _ (by simp)
    have hs1 : u + v ∈ adjoin F {u + v, v} := subset_adjoin F _ (by simp)
    have hu1 : u ∈ adjoin F {u + v, v} := by
      have := sub_mem hs1 hv1
      rwa [add_sub_cancel_right] at this
    refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hu1, hv1⟩
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hus, subset_adjoin F _ (by simp)⟩
  have hMv : M = adjoin F {v, u} := by rw [hMdef, Set.pair_comm]
  have h1 : F⟮u + v⟯ ≤ M := adjoin_simple_le_iff.mpr hus
  have hu : F⟮u⟯ ≤ M := adjoin.mono F _ _ (by simp)
  have hv : F⟮v⟯ ≤ M := adjoin.mono F _ _ (by simp)
  rw [← relfinrank_mul_finrank_top h1, ← relfinrank_mul_finrank_top hu,
    ← relfinrank_mul_finrank_top hv, ← add_mul]
  refine Nat.mul_le_mul_right _ ?_
  have e1 : relfinrank F⟮u + v⟯ M = finrank F⟮u + v⟯ (F⟮u + v⟯⟮v⟯) := by
    rw [hM']; exact relfinrank_adjoin_pair _ _
  have e2 : relfinrank F⟮u⟯ M = finrank F⟮u⟯ (F⟮u⟯⟮v⟯) := relfinrank_adjoin_pair _ _
  have e3 : relfinrank F⟮v⟯ M = finrank F⟮v⟯ (F⟮v⟯⟮u⟯) := by
    rw [hMv]; exact relfinrank_adjoin_pair _ _
  rw [e1, e2, e3]
  have hint : IsIntegral F⟮u + v⟯ v := IsIntegral.of_finite _ _
  obtain ⟨Q, hQ, hQ0, hd1, hd2⟩ := exists_prime_relation u v hs hint.isAlgebraic
  have hP0 : Θ F Q ≠ 0 := fun h => hQ.ne_zero (by rw [← Θ'_Θ Q, h, map_zero])
  have hPev : ev (u + v) v (Θ F Q) = 0 := by rw [ev_Θ, add_sub_cancel_right]; exact hQ0
  calc finrank F⟮u + v⟯ (F⟮u + v⟯⟮v⟯) ≤ (Θ F Q).natDegree :=
        finrank_le_of_relation hs hint hP0 hPev
    _ ≤ Q.natDegree + (Bivariate.swap Q).natDegree := natDegree_Θ_le Q
    _ ≤ _ := by omega

end Main

section GenDeg

open ZilberPinkLowDim.Sec5

variable {Kb : Type v} [Field Kb]

theorem toFun_add {N : ℕ} (X : Set (Fin N → Kb)) (f₁ f₂ : MvPolynomial (Fin N) Kb) :
    toFun X (f₁ + f₂) = toFun X f₁ + toFun X f₂ := by
  unfold toFun
  rw [(Ideal.Quotient.mk (MvPolynomial.vanishingIdeal Kb X)).map_add,
    (algebraMap (coordRing X) (funField X)).map_add]

theorem adjoin_range_update {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {ι : Type*} [DecidableEq ι]
    (g : ι → MvPolynomial (Fin N) Kb) (j : ι) (f : MvPolynomial (Fin N) Kb) :
    adjoin Kb (Set.range fun i => toFun X (Function.update g j f i)) =
      ((adjoin Kb (Set.range fun i : {i // i ≠ j} => toFun X (g i)))⟮toFun X f⟯).restrictScalars
        Kb := by
  rw [adjoin_adjoin_left]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Subtype.exists]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = j
    · subst hi; right; simp
    · left; exact ⟨i, hi, by simp [Function.update_of_ne hi]⟩
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by simp [Function.update_of_ne hi]⟩
    · exact ⟨j, by simp⟩

/-- **Subadditivity of `genDeg` in one coordinate**: replacing the `j`-th of `dim X` functions by a
sum `f₁ + f₂` gives at most the sum of the degrees with `f₁` and with `f₂` (the elementary form of
`P_{f₁+f₂} ≤ P_{f₁} + P_{f₂}` intersected with the other `d - 1` divisors). -/
theorem genDeg_update_add_le {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X)
    (g : ι → MvPolynomial (Fin N) Kb) (j : ι) (f₁ f₂ : MvPolynomial (Fin N) Kb) :
    genDeg X (Function.update g j (f₁ + f₂)) ≤
      genDeg X (Function.update g j f₁) + genDeg X (Function.update g j f₂) := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  unfold genDeg
  simp only [dif_pos hX.2]
  rcases Nat.eq_zero_or_pos (finrank (GenDegBezout.Lg X (Function.update g j (f₁ + f₂)))
    (funField X)) with h0 | hpos
  · exact h0 ▸ Nat.zero_le _
  have hfin : FiniteDimensional (GenDegBezout.Lg X (Function.update g j (f₁ + f₂)))
    (funField X) := Module.finite_of_finrank_pos hpos
  have hind := GenDegBezout.algIndep_of_finite X hι (Function.update g j (f₁ + f₂))
  have htr := hind.transcendental_adjoin (s := {j}ᶜ) (i := j) (by simp)
  rw [← IntermediateField.transcendental_adjoin_iff] at htr
  have himg : (fun i => toFun X (Function.update g j (f₁ + f₂) i)) '' {j}ᶜ =
      Set.range fun i : {i // i ≠ j} => toFun X (g i) := by
    ext y
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range,
      Subtype.exists]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [Function.update_of_ne hi]⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [Function.update_of_ne hi]⟩
  rw [himg, Function.update_self, toFun_add] at htr
  set Fi := adjoin Kb (Set.range fun i : {i // i ≠ j} => toFun X (g i))
  have e : ∀ f, finrank (GenDegBezout.Lg X (Function.update g j f)) (funField X) =
      finrank (Fi⟮toFun X f⟯) (funField X) := by
    intro f
    show finrank (adjoin Kb (Set.range fun i => toFun X (Function.update g j f i))) (funField X) = _
    rw [adjoin_range_update]
    rfl
  have hfin' : FiniteDimensional (Fi⟮toFun X f₁ + toFun X f₂⟯) (funField X) := by
    refine FiniteDimensional.of_finrank_pos ?_
    rw [← toFun_add, ← e]; exact hpos
  change finrank (GenDegBezout.Lg X (Function.update g j (f₁ + f₂))) (funField X) ≤
    finrank (GenDegBezout.Lg X (Function.update g j f₁)) (funField X) +
      finrank (GenDegBezout.Lg X (Function.update g j f₂)) (funField X)
  rw [e, e, e, toFun_add]
  exact finrank_adjoin_add_le (F := Fi) _ _ htr

end GenDeg

section Telescope

open ZilberPinkLowDim.Sec5

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb]

theorem degIrr_ne_top {N : ℕ} {X : Set (Fin N → Kb)} (hX : WeakZilberPink.IsIrred X) :
    DenisAxSchanuel.Var.degIrr X ≠ ⊤ := by
  have hX' : DenisAxSchanuel.Var.IsIrredOver Kb Kb X := by
    refine ⟨hX.1, ?_, hX.2⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h := hX.2
    rw [hne, MvPolynomial.vanishingIdeal_empty] at h
    exact h.ne_top rfl
  exact (DenisAxSchanuel.Var.one_le_degIrr hX').2

/-- The Bezout bound `genDeg ≤ deg X̄ ∏ deg g_i` in `ℝ`. -/
theorem genDeg_le_real {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = vdim X) (g : ι → MvPolynomial (Fin N) Kb) :
    (genDeg X g : ℝ) ≤
      ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) * ∏ i, ((g i).totalDegree : ℝ) := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  have h := GenDegBezout.genDeg_le_degIrr_mul' X hX hι g
  rw [← ENat.natCast_toNat (degIrr_ne_top hX)] at h
  have h' : genDeg X g ≤ (DenisAxSchanuel.Var.degIrr X).toNat * ∏ i, (g i).totalDegree := by
    exact_mod_cast h
  exact_mod_cast h'

/-- **Multilinear bound** (`prop:continuity`, proof): if `deg f_j ≤ A_j` and `deg g_j ≤ B_j`, then
`Δ(f + g) ≤ Δ(f) + deg X̄ (∏_j (A_j + B_j) - ∏_j A_j)`. One coordinate at a time by
`genDeg_update_add_le`, the new term bounded by Bezout. -/
theorem genDeg_add_le_real {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X)
    (f g : ι → MvPolynomial (Fin N) Kb) (A B : ι → ℝ)
    (hA : ∀ j, ((f j).totalDegree : ℝ) ≤ A j) (hB : ∀ j, ((g j).totalDegree : ℝ) ≤ B j) :
    (genDeg X (f + g) : ℝ) ≤ genDeg X f +
      ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) * (∏ j, (A j + B j) - ∏ j, A j) := by
  set D : ℝ := ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hA0 : ∀ j, 0 ≤ A j := fun j => (Nat.cast_nonneg _).trans (hA j)
  have hB0 : ∀ j, 0 ≤ B j := fun j => (Nat.cast_nonneg _).trans (hB j)
  let H : Finset ι → ι → MvPolynomial (Fin N) Kb := fun T j => if j ∈ T then f j + g j else f j
  let c : Finset ι → ι → ℝ := fun T j => if j ∈ T then A j + B j else A j
  have hc0 : ∀ T j, 0 ≤ c T j := fun T j => by
    simp only [c]; split_ifs
    · exact add_nonneg (hA0 j) (hB0 j)
    · exact hA0 j
  have hHc : ∀ T j, ((H T j).totalDegree : ℝ) ≤ c T j := fun T j => by
    simp only [H, c]; split_ifs
    · refine le_trans (Nat.cast_le.mpr (MvPolynomial.totalDegree_add _ _)) ?_
      rw [Nat.cast_max]
      exact max_le ((hA j).trans (le_add_of_nonneg_right (hB0 j)))
        ((hB j).trans (le_add_of_nonneg_left (hA0 j)))
    · exact hA j
  have key : ∀ T : Finset ι, (genDeg X (H T) : ℝ) ≤ genDeg X f + D * (∏ j, c T j - ∏ j, A j) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h1 : H ∅ = f := by funext j; simp [H]
      have h2 : c ∅ = A := by funext j; simp [c]
      rw [h1, h2, sub_self, mul_zero, add_zero]
    | insert k T hk ih =>
      have hHk : H T k = f k := by simp [H, hk]
      have hins : H (insert k T) = Function.update (H T) k (f k + g k) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [H]
        · simp [H, Function.update_of_ne hj, hj]
      have hsub := genDeg_update_add_le X hX hι (H T) k (f k) (g k)
      rw [← hins, ← hHk, Function.update_eq_self] at hsub
      have hbez := genDeg_le_real X hX hι (Function.update (H T) k (g k))
      have hprod : ∏ i, (((Function.update (H T) k (g k)) i).totalDegree : ℝ) ≤
          ∏ i, Function.update (c T) k (B k) i := by
        refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
        by_cases hi : i = k
        · subst hi; simp [hB]
        · simp only [Function.update_of_ne hi]; exact hHc T i
      have hcT : c T = Function.update (c T) k (A k) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [c, hk]
        · simp [Function.update_of_ne hj]
      have hcins : c (insert k T) = Function.update (c T) k (A k + B k) := by
        funext j
        by_cases hj : j = k
        · subst hj; simp [c]
        · simp [c, Function.update_of_ne hj, hj]
      have hsplit : ∏ j, c (insert k T) j = ∏ j, c T j + ∏ j, Function.update (c T) k (B k) j := by
        have e1 : ∏ j, c T j = A k * ∏ x ∈ Finset.univ \ {k}, c T x := by
          conv_lhs => rw [hcT]
          rw [Finset.prod_update_of_mem (Finset.mem_univ k)]
        rw [hcins, e1, Finset.prod_update_of_mem (Finset.mem_univ k),
          Finset.prod_update_of_mem (Finset.mem_univ k)]
        ring
      have hcast : (genDeg X (H (insert k T)) : ℝ) ≤ genDeg X (H T) +
          genDeg X (Function.update (H T) k (g k)) := by exact_mod_cast hsub
      rw [hsplit]
      nlinarith [mul_le_mul_of_nonneg_left hprod hD0]
  have hfin : H Finset.univ = f + g := by funext j; simp [H]
  have hcfin : c Finset.univ = fun j => A j + B j := by funext j; simp [c]
  have := key Finset.univ
  rw [hfin, hcfin] at this
  exact this

end Telescope

section Expansion

open ZilberPinkLowDim.Sec5

variable {Kb : Type v} [Field Kb]

/-- A zero coordinate makes `genDeg` vanish (`f|_X` is not dominant). -/
theorem genDeg_update_zero {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X)
    (g : ι → MvPolynomial (Fin N) Kb) (k : ι) : genDeg X (Function.update g k 0) = 0 := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  by_contra hne
  have hpos : 0 < finrank (GenDegBezout.Lg X (Function.update g k 0)) (funField X) := by
    have h := Nat.pos_of_ne_zero hne
    unfold genDeg at h
    rwa [dif_pos hX.2] at h
  have : FiniteDimensional (GenDegBezout.Lg X (Function.update g k 0)) (funField X) :=
    FiniteDimensional.of_finrank_pos hpos
  have hind := GenDegBezout.algIndep_of_finite X hι (Function.update g k 0)
  have h0 := hind.ne_zero k
  simp only [Function.update_self] at h0
  exact h0 (by simp [toFun])

/-- Two equal coordinates make `genDeg` vanish. -/
theorem genDeg_eq_zero_of_toFun_eq {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (g : ι → MvPolynomial (Fin N) Kb) {k k' : ι} (hk : k ≠ k')
    (h : ∀ [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime], toFun X (g k) = toFun X (g k')) :
    genDeg X g = 0 := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  by_contra hne
  have hpos : 0 < finrank (GenDegBezout.Lg X g) (funField X) := by
    have h := Nat.pos_of_ne_zero hne
    unfold genDeg at h
    rwa [dif_pos hX.2] at h
  have : FiniteDimensional (GenDegBezout.Lg X g) (funField X) :=
    FiniteDimensional.of_finrank_pos hpos
  have hind := GenDegBezout.algIndep_of_finite X hι g
  exact hk (hind.injective h)

/-- One coordinate, finite sums: `Δ(…, ∑_{a ∈ s} x_a, …) ≤ ∑_{a ∈ s} Δ(…, x_a, …)`. -/
theorem genDeg_update_sum_le {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X)
    (g : ι → MvPolynomial (Fin N) Kb) (k : ι) {R : Type*} (s : Finset R)
    (x : R → MvPolynomial (Fin N) Kb) :
    genDeg X (Function.update g k (∑ a ∈ s, x a)) ≤
      ∑ a ∈ s, genDeg X (Function.update g k (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, genDeg_update_zero X hX hι]; exact Nat.zero_le _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (genDeg_update_add_le X hX hι g k _ _).trans (Nat.add_le_add_left ih _)

/-- Multilinear expansion on `Fin n`, for any function `F` that is subadditive in each coordinate
and vanishes when a coordinate is `0`. -/
theorem expand_fin {M : Type*} [AddCommMonoid M] :
    ∀ (n : ℕ) (R : Fin n → Type*) [∀ j, Fintype (R j)] (F : (Fin n → M) → ℕ),
      (∀ g k x y, F (Function.update g k (x + y)) ≤
        F (Function.update g k x) + F (Function.update g k y)) →
      (∀ g k, F (Function.update g k 0) = 0) →
      ∀ h : ∀ j, R j → M, F (fun j => ∑ a, h j a) ≤ ∑ τ : (∀ j, R j), F (fun j => h j (τ j))
  | 0, R, _, F, _, _, h => by
    rw [Fintype.sum_unique]
    exact le_of_eq (congrArg F (funext fun j => j.elim0))
  | n + 1, R, _, F, hadd, hzero, h => by
    classical
    have hsum : ∀ (p : Fin n → M) (s : Finset (R 0)) (x : R 0 → M),
        F (Fin.cons (∑ a ∈ s, x a) p) ≤ ∑ a ∈ s, F (Fin.cons (x a) p) := by
      intro p s x
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        have := hzero (Fin.cons 0 p) 0
        rw [Fin.update_cons_zero] at this
        rw [this]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have := hadd (Fin.cons 0 p) 0 (x a) (∑ b ∈ s, x b)
        rw [Fin.update_cons_zero, Fin.update_cons_zero, Fin.update_cons_zero] at this
        exact this.trans (Nat.add_le_add_left ih _)
    have h1 : (fun j => ∑ a, h j a) =
        Fin.cons (∑ a, h 0 a) (fun j : Fin n => ∑ a, h j.succ a) := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
    rw [h1]
    refine (hsum _ Finset.univ _).trans ?_
    have h2 : ∀ a : R 0, F (Fin.cons (h 0 a) (fun j : Fin n => ∑ b, h j.succ b)) ≤
        ∑ τ : (∀ j : Fin n, R j.succ), F (Fin.cons (h 0 a) (fun j : Fin n => h j.succ (τ j))) := by
      intro a
      refine expand_fin n (fun j => R j.succ) (fun p => F (Fin.cons (h 0 a) p))
        (fun g k x y => ?_) (fun g k => ?_) (fun j b => h j.succ b)
      · simp only [Fin.cons_update]; exact hadd _ _ _ _
      · simp only [Fin.cons_update]; exact hzero _ _
    refine (Finset.sum_le_sum fun a _ => h2 a).trans (le_of_eq ?_)
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv R) _ _ fun ⟨a, τ⟩ => ?_
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Fin.consEquiv]

theorem genDeg_reindex {N : ℕ} (X : Set (Fin N → Kb)) {ι κ : Type*} (e : κ ≃ ι)
    (g : ι → MvPolynomial (Fin N) Kb) :
    genDeg X (fun k => g (e k)) = genDeg X g := by
  unfold genDeg
  have h : (Set.range fun k => toFun X (g (e k))) = Set.range fun i => toFun X (g i) :=
    e.surjective.range_comp (fun i => toFun X (g i))
  split_ifs with hp
  · rw [h]
  · rfl

/-- **Multilinear expansion of `genDeg`**:
`Δ(∑_a h_{1a}, …, ∑_a h_{da}) ≤ ∑_{σ} Δ(h_{1σ(1)}, …, h_{dσ(d)})`. -/
theorem genDeg_sum_le {N : ℕ} (X : Set (Fin N → Kb)) (hX : WeakZilberPink.IsIrred X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι = vdim X) {R : ι → Type*}
    [∀ j, Fintype (R j)] (h : ∀ j, R j → MvPolynomial (Fin N) Kb) :
    genDeg X (fun j => ∑ a, h j a) ≤ ∑ σ : (∀ j, R j), genDeg X (fun j => h j (σ j)) := by
  classical
  set e := Fintype.equivFin ι
  have hF := expand_fin (Fintype.card ι) (fun i => R (e.symm i)) (fun g => genDeg X g)
    (fun g k x y => genDeg_update_add_le X hX (by rw [Fintype.card_fin, hι]) g k x y)
    (fun g k => genDeg_update_zero X hX (by rw [Fintype.card_fin, hι]) g k)
    (fun i a => h (e.symm i) a)
  have l1 : genDeg X (fun j => ∑ a, h j a) = genDeg X (fun i => ∑ a, h (e.symm i) a) :=
    (genDeg_reindex X e.symm (fun j => ∑ a, h j a)).symm
  rw [l1]
  refine hF.trans (le_of_eq ?_)
  refine Fintype.sum_equiv (Equiv.piCongrLeft R e.symm)
    (fun τ => genDeg X (fun i => h (e.symm i) (τ i))) (fun σ => genDeg X (fun j => h j (σ j)))
    fun τ => ?_
  rw [← genDeg_reindex X e.symm (fun j => h j (Equiv.piCongrLeft R e.symm τ j))]
  congr 1
  funext i
  rw [Equiv.piCongrLeft_apply_apply]

end Expansion

end

end GenDegMultilin

end ZilberPinkLowDim
