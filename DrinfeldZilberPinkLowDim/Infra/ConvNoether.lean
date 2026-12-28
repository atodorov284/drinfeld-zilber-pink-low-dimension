module

public import DrinfeldZilberPinkLowDim.Infra.RigidIFT
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Iterate
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units
public import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.ForwardDiff
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Analysis.Asymptotics.Lemmas
public import TauCeti.Analysis.Normed.Group.OpenMapping
public import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.Analysis.Normed.Monoid.MulUnit
public import TauCeti.Analysis.Normed.Ring.Basic
public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.Data.Finsupp.Order
public import TauCeti.Data.Finsupp.Sum
public import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Convolution
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Map
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Norm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Sum
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Sum
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import TauCeti.RingTheory.PowerSeries.CoeffProd
public import TauCeti.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.PowerSeries.GaussNorm.Estimates
public import TauCeti.RingTheory.PowerSeries.MulDistinguished
public import TauCeti.RingTheory.PowerSeries.Restricted
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Order.OrderClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Convergent power series rings are Noetherian

`K{X_1, …, X_m}` (`convPS K σ`, series restricted at some positive radius) over a complete
ultrametric normed field `K` is a Noetherian ring (`convPS_isNoetherianRing_of_finite`).

The proof is the classical induction on the number of variables via Weierstrass theory (BGR
§5.2.6, and Tau Ceti's `TauCeti.Dagger.washnitzerAlgebra.isNoetherianRing` for overconvergent
series):

1. **Triangular change of variables** (`triConv`): `X_i ↦ X_i + Y^{W_i}`, `Y ↦ Y` is a ring
   automorphism of `K{X, Y}` (formal substitution preserves convergence, `subst_mem_convPS_fin'`).
   For a nonzero `f`, suitable weights make `f(X + Y^W, Y)` *regular in `Y`*: `f(0, Y)` has a
   first nonzero coefficient in some degree `s` (`exists_weights_regular`, a lexicographic-minimum
   argument).
2. **Weierstrass division for germs** (`exists_division`): if `g(0, Y)` has order `s`, then for
   suitable radii `ρ ≤ r` the series `g`, viewed as a series in `Y` over the Tate algebra
   `K⟨X/ρ⟩`, is distinguished of degree `s` at radius `r` with a unit coefficient in degree `s`
   (`exists_radii_isDistinguished`); Tau Ceti's division over the Banach ring `K⟨X/ρ⟩`
   (`TauCeti.PowerSeries.IsMulDistinguished.exists_mul_add_eq`) then writes every `f` as
   `q g + r` with `r` of degree `< s` in `Y`.
3. Hence `K{X, Y}/(g)` is a finite `K{X}`-module, and Noetherianity passes from `K{X}` to
   `K{X, Y}`.
-/

universe u

namespace ZilberPinkLowDim.Rigid

open _root_.MvPowerSeries TauCeti.MvPowerSeries

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The variable `X i` as an element of `convPS`. -/
def cX {σ : Type*} (i : σ) : convPS K σ := ⟨X i, X_mem_convPS i⟩

theorem coe_cX {σ : Type*} (i : σ) : ((cX (K := K) i : convPS K σ) : MvPowerSeries σ K) = X i :=
  rfl

/-! ## 1. Substitution and renaming -/

section Subst

variable [CompleteSpace K]

/-- Formal substitution of convergent series without constant term into a convergent series in
finitely many variables preserves convergence. -/
theorem subst_mem_convPS_fin' {σ τ : Type*} [Finite σ] (f : convPS K σ) (a : σ → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) :
    subst (fun i => (a i : MvPowerSeries τ K)) (f : MvPowerSeries σ K) ∈ convPS K τ := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have hf' : rename e.toEmbedding (f : MvPowerSeries σ K) ∈ convPS K (Fin k) := by
    obtain ⟨r, hr, h⟩ := f.2
    exact ⟨r, hr, isRestricted_rename e.toEmbedding h⟩
  have h := subst_mem_convPS ⟨_, hf'⟩ (fun i => a (e.symm i)) (fun i => ha _)
  have hb : HasSubst (fun i : Fin k => (a (e.symm i) : MvPowerSeries τ K)) :=
    hasSubst_of_constantCoeff_zero fun i => ha _
  convert h using 1
  simp only
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hb]
  congr 1
  funext i
  simp [subst_X hb]

/-- Substitution `f ↦ f(a)` of convergent series without constant term, as a ring homomorphism. -/
def substConv' {σ τ : Type*} [Finite σ] (a : σ → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) : convPS K σ →+* convPS K τ :=
  ((substAlgHom (R := K) (hasSubst_of_constantCoeff_zero ha)).toRingHom.comp
      (convPS K σ).subtype).codRestrict (convPS K τ)
    (fun f => by
      simpa [coe_substAlgHom] using subst_mem_convPS_fin' f a ha)

theorem coe_substConv' {σ τ : Type*} [Finite σ] (a : σ → convPS K τ)
    (ha : ∀ i, constantCoeff (a i : MvPowerSeries τ K) = 0) (f : convPS K σ) :
    (substConv' a ha f : MvPowerSeries τ K) =
      subst (fun i => (a i : MvPowerSeries τ K)) (f : MvPowerSeries σ K) := by
  simp [substConv', coe_substAlgHom]

end Subst

/-! ## 2. The triangular automorphism -/

section Triangular

variable [CompleteSpace K] {σ : Type*} [Finite σ]

/-- The triangular substitution `X_i ↦ X_i + ε Y^{W_i}`, `Y ↦ Y` (`ε = ±1`), as formal series. -/
def triPoly (W : σ → ℕ) (ε : K) : Option σ → MvPowerSeries (Option σ) K
  | none => X none
  | some i => X (some i) + C ε * X none ^ W i

theorem triPoly_mem (W : σ → ℕ) (ε : K) (j : Option σ) : triPoly W ε j ∈ convPS K (Option σ) := by
  cases j with
  | none => exact X_mem_convPS none
  | some i =>
    exact (convPS K (Option σ)).add_mem (X_mem_convPS _) ((convPS K (Option σ)).mul_mem
      (by simpa using coe_mem_convPS (K := K) (MvPolynomial.C ε : MvPolynomial (Option σ) K))
      ((convPS K (Option σ)).pow_mem (X_mem_convPS _) _))

/-- The triangular substitution as convergent series. -/
def triVars (W : σ → ℕ) (ε : K) (j : Option σ) : convPS K (Option σ) := ⟨triPoly W ε j, triPoly_mem W ε j⟩

theorem coe_triVars_none (W : σ → ℕ) (ε : K) :
    ((triVars W ε none : convPS K (Option σ)) : MvPowerSeries (Option σ) K) = X none := rfl

theorem coe_triVars_some (W : σ → ℕ) (ε : K) (i : σ) :
    ((triVars W ε (some i) : convPS K (Option σ)) : MvPowerSeries (Option σ) K) =
      X (some i) + C ε * X none ^ W i := rfl

theorem constantCoeff_triVars (W : σ → ℕ) (hW : ∀ i, W i ≠ 0) (ε : K) (j : Option σ) :
    constantCoeff ((triVars W ε j : convPS K (Option σ)) : MvPowerSeries (Option σ) K) = 0 := by
  cases j with
  | none => simp [coe_triVars_none]
  | some i => simp [coe_triVars_some, zero_pow (hW i)]

theorem subst_triVars_triVars (W : σ → ℕ) (hW : ∀ i, W i ≠ 0) (ε : K) (j : Option σ) :
    subst (fun k => ((triVars W (-ε) k : convPS K (Option σ)) : MvPowerSeries (Option σ) K))
      ((triVars W ε j : convPS K (Option σ)) : MvPowerSeries (Option σ) K) = X j := by
  have hs : HasSubst (fun k => ((triVars W (-ε) k : convPS K (Option σ)) :
      MvPowerSeries (Option σ) K)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_triVars W hW (-ε))
  cases j with
  | none => rw [coe_triVars_none, subst_X hs, coe_triVars_none]
  | some i =>
    rw [coe_triVars_some, subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, subst_X hs,
      subst_C, coe_triVars_some, coe_triVars_none, map_neg]
    ring

/-- The triangular automorphism `f ↦ f(X + Y^W, Y)` of `K{X, Y}`. -/
def triConv (W : σ → ℕ) (hW : ∀ i, W i ≠ 0) : convPS K (Option σ) ≃+* convPS K (Option σ) :=
  RingEquiv.ofRingHom (substConv' (triVars W 1) (constantCoeff_triVars W hW 1))
    (substConv' (triVars W (-1)) (constantCoeff_triVars W hW (-1)))
    (by
      ext f : 1
      apply Subtype.ext
      simp only [RingHom.comp_apply, RingHom.id_apply, coe_substConv']
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_triVars W hW _))
        (hasSubst_of_constantCoeff_zero (constantCoeff_triVars W hW _))]
      have := subst_triVars_triVars (K := K) W hW (-1)
      simp only [neg_neg] at this
      simp only [this]
      exact subst_X_self _)
    (by
      ext f : 1
      apply Subtype.ext
      simp only [RingHom.comp_apply, RingHom.id_apply, coe_substConv']
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_triVars W hW _))
        (hasSubst_of_constantCoeff_zero (constantCoeff_triVars W hW _))]
      simp only [subst_triVars_triVars (K := K) W hW 1]
      exact subst_X_self _)

theorem coe_triConv (W : σ → ℕ) (hW : ∀ i, W i ≠ 0) (f : convPS K (Option σ)) :
    (triConv W hW f : MvPowerSeries (Option σ) K) =
      subst (fun k => ((triVars W 1 k : convPS K (Option σ)) : MvPowerSeries (Option σ) K))
        (f : MvPowerSeries (Option σ) K) :=
  coe_substConv' (triVars W 1) (constantCoeff_triVars W hW 1) f

end Triangular

/-! ## 3. Regularity after a triangular change of variables -/

section Regular

variable [CompleteSpace K]

/-- A series in `Option σ` is *regular of order `s` in `Y = X none`*: `f(0, Y)` has its first
nonzero coefficient in degree `s`. -/
def IsRegularY {σ : Type*} (f : MvPowerSeries (Option σ) K) (s : ℕ) : Prop :=
  (∀ k < s, coeff (Finsupp.single none k) f = 0) ∧ coeff (Finsupp.single none s) f ≠ 0

/-- The weights `1` on `Y = none` and `W i` on `X_i = some i`. -/
def wtOpt {n : ℕ} (W : Fin n → ℕ) : Option (Fin n) → ℕ
  | none => 1
  | some i => W i

/-- The weighted degree `d_Y + ∑ W_i d_i` of a monomial. -/
def wdeg {n : ℕ} (W : Fin n → ℕ) (d : Option (Fin n) →₀ ℕ) : ℕ := ∑ j, wtOpt W j * d j

theorem wdeg_eq {n : ℕ} (W : Fin n → ℕ) (d : Option (Fin n) →₀ ℕ) :
    wdeg W d = d none + ∑ i, W i * d (some i) := by
  simp [wdeg, Fintype.sum_option, wtOpt]

/-- The pure-`Y` coefficients of `f(X + Y^W, Y)`. -/
theorem coeff_single_none_subst_triVars {n : ℕ} (W : Fin n → ℕ) (hW : ∀ i, W i ≠ 0)
    (f : MvPowerSeries (Option (Fin n)) K) (k : ℕ) :
    coeff (Finsupp.single none k) (subst (fun j => ((triVars (K := K) W 1 j :
      convPS K (Option (Fin n))) : MvPowerSeries (Option (Fin n)) K)) f) =
      ∑ᶠ d, coeff d f • (if k = wdeg W d then (1 : K) else 0) := by
  classical
  have hs : HasSubst (fun j => ((triVars (K := K) W 1 j : convPS K (Option (Fin n))) :
      MvPowerSeries (Option (Fin n)) K)) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_triVars (K := K) W hW 1)
  rw [coeff_subst hs]
  congr 1
  funext d
  congr 1
  let ι : Unit ↪ Option (Fin n) := ⟨fun _ => none, fun _ _ _ => rfl⟩
  have hk : ∀ P : MvPowerSeries (Option (Fin n)) K,
      coeff (Finsupp.single none k) P = coeff (Finsupp.single () k) (killCompl ι P) := by
    intro P
    rw [coeff_killCompl, Finsupp.embDomain_single]
    rfl
  have hφ : ∀ j, killCompl (R := K) ι ((triVars (K := K) W 1 j : convPS K (Option (Fin n))) :
      MvPowerSeries (Option (Fin n)) K) = X () ^ wtOpt W j := by
    intro j
    cases j with
    | none =>
      rw [coe_triVars_none]
      exact (killCompl_X (e := ι) ()).trans (pow_one _).symm
    | some i =>
      have hi : (some i : Option (Fin n)) ∉ Set.range ι := by
        rintro ⟨u, hu⟩; exact Option.some_ne_none i hu.symm
      rw [coe_triVars_some, map_add, map_mul, map_pow, killCompl_X_eq_zero hi, killCompl_C,
        map_one, one_mul, zero_add]
      exact congrArg (· ^ W i) (killCompl_X (e := ι) ())
  rw [hk, map_finsuppProd]
  simp only [map_pow, hφ, ← pow_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finset.prod_pow_eq_pow_sum, coeff_X_pow]
  have hw : ∑ j, wtOpt W j * d j = wdeg W d := rfl
  rw [hw]
  by_cases h : k = wdeg W d
  · rw [if_pos (by rw [h]), if_pos h]
  · rw [if_neg (fun h' => h (Finsupp.single_injective () h')), if_neg h]

/-- Splitting a sum over `Fin n` at `j`. -/
theorem sum_split_at {n : ℕ} (g : Fin n → ℕ) (j : Fin n) :
    ∑ i, g i = ∑ i ∈ Finset.univ.filter (· < j), g i + g j +
      ∑ i ∈ Finset.univ.filter (j < ·), g i := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter]
  have : ∀ i, g i = (if i < j then g i else 0) + (if i = j then g i else 0) +
      (if j < i then g i else 0) := by
    intro i
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  conv_lhs => rw [Finset.sum_congr rfl fun i _ => this i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- **Lexicographic dominance gives weighted dominance** for the weights `A^(n-i)`. -/
theorem wsum_lt_of_lex {n A : ℕ} (a b : Fin n → ℕ) (a0 b0 : ℕ) (j : Fin n)
    (hlt : ∀ i < j, a i = b i) (hj : a j < b j) (hA : ∑ i, a i + a0 < A) :
    a0 + ∑ i : Fin n, A ^ (n - (i : ℕ)) * a i < b0 + ∑ i : Fin n, A ^ (n - (i : ℕ)) * b i := by
  classical
  have hApos : 0 < A := lt_of_le_of_lt (Nat.zero_le _) hA
  rw [sum_split_at (fun i => A ^ (n - (i : ℕ)) * a i) j,
    sum_split_at (fun i => A ^ (n - (i : ℕ)) * b i) j]
  have hL : ∑ i ∈ Finset.univ.filter (· < j), A ^ (n - (i : ℕ)) * a i =
      ∑ i ∈ Finset.univ.filter (· < j), A ^ (n - (i : ℕ)) * b i :=
    Finset.sum_congr rfl fun i hi => by rw [hlt i (Finset.mem_filter.mp hi).2]
  set T := ∑ i ∈ Finset.univ.filter (j < ·), A ^ (n - (i : ℕ)) * a i with hT
  set P := A ^ (n - (j : ℕ)) with hP
  have hjn : (j : ℕ) < n := j.2
  -- the tail is smaller than one unit of `X_j`
  have htail : T + a0 < P := by
    have h1 : A * T ≤ P * ∑ i ∈ Finset.univ.filter (j < ·), a i := by
      rw [hT, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : j < i := (Finset.mem_filter.mp hi).2
      have hin : (i : ℕ) < n := i.2
      have hle : n - (i : ℕ) + 1 ≤ n - (j : ℕ) := by
        have : (j : ℕ) < i := hij
        omega
      calc A * (A ^ (n - (i : ℕ)) * a i) = A ^ (n - (i : ℕ) + 1) * a i := by ring
        _ ≤ P * a i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hApos hle)
    have h2 : A * a0 ≤ P * a0 := by
      apply Nat.mul_le_mul_right
      calc A = A ^ 1 := (pow_one A).symm
        _ ≤ P := Nat.pow_le_pow_right hApos (by omega)
    have h3 : ∑ i ∈ Finset.univ.filter (j < ·), a i + a0 < A := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := a)
        (Finset.filter_subset (j < ·) Finset.univ) (fun _ _ _ => Nat.zero_le _)
      omega
    have h4 : A * (T + a0) < A * P := by
      calc A * (T + a0) = A * T + A * a0 := by ring
        _ ≤ P * ∑ i ∈ Finset.univ.filter (j < ·), a i + P * a0 := Nat.add_le_add h1 h2
        _ = P * (∑ i ∈ Finset.univ.filter (j < ·), a i + a0) := by ring
        _ < P * A := Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos hApos)
        _ = A * P := by ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hbj : P * a j + P ≤ P * b j := by
    calc P * a j + P = P * (a j + 1) := by ring
      _ ≤ P * b j := Nat.mul_le_mul_left _ hj
  rw [hL]
  omega

/-- **Regularity after a triangular change of variables.** -/
theorem exists_weights_regular (n : ℕ) (f : MvPowerSeries (Option (Fin n)) K)
    (hf : f ≠ 0) : ∃ (W : Fin n → ℕ) (hW : ∀ i, W i ≠ 0) (s : ℕ),
      IsRegularY (subst (fun k => ((triVars (K := K) W 1 k : convPS K (Option (Fin n))) :
        MvPowerSeries (Option (Fin n)) K)) f) s := by
  classical
  obtain ⟨d₀, hd₀⟩ : ∃ d, coeff d f ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (MvPowerSeries.ext h)
  let key : (Option (Fin n) →₀ ℕ) → Lex (Fin n →₀ ℕ) ×ₗ ℕ := fun d => toLex (toLex d.some, d none)
  have hkey : Function.Injective key := by
    intro d d' h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext j
    cases j with
    | none => exact h2
    | some i =>
      have := congrArg (fun x : Fin n →₀ ℕ => x i) h1
      simpa [Finsupp.some_apply] using this
  obtain ⟨m₀, hm₀, hmin⟩ := (InvImage.wf key (wellFounded_lt (α := Lex (Fin n →₀ ℕ) ×ₗ ℕ))).has_min
    {d | coeff d f ≠ 0} ⟨d₀, hd₀⟩
  have hlt : ∀ d, coeff d f ≠ 0 → d ≠ m₀ → key m₀ < key d := by
    intro d hd hne
    have h1 := hmin d hd
    rcases lt_trichotomy (key m₀) (key d) with h | h | h
    · exact h
    · exact absurd (hkey h).symm hne
    · exact absurd h h1
  set A := ∑ i, m₀ (some i) + m₀ none + 1 with hAdef
  let W : Fin n → ℕ := fun i => A ^ (n - (i : ℕ))
  have hW : ∀ i, W i ≠ 0 := fun i => pow_ne_zero _ (by omega)
  have hdom : ∀ d, coeff d f ≠ 0 → d ≠ m₀ → wdeg W m₀ < wdeg W d := by
    intro d hd hne
    have h := hlt d hd hne
    simp only [key, Prod.Lex.toLex_lt_toLex] at h
    rw [wdeg_eq, wdeg_eq]
    simp only [W]
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨j, hj1, hj2⟩ := Finsupp.Lex.lt_iff.mp h
      simp only [ofLex_toLex, Finsupp.some_apply] at hj1 hj2
      simp only [mul_comm (A ^ _)]
      have := wsum_lt_of_lex (A := A) (fun i => m₀ (some i)) (fun i => d (some i)) (m₀ none)
        (d none) j hj1 hj2 (by omega)
      simpa [mul_comm] using this
    · have h1'' : m₀.some = d.some := h1
      have h1' : ∀ i, m₀ (some i) = d (some i) := fun i => by
        have := congrArg (fun x : Fin n →₀ ℕ => x i) h1''
        simpa [Finsupp.some_apply] using this
      simp only [h1']
      omega
  refine ⟨W, hW, wdeg W m₀, ?_, ?_⟩
  · intro k hk
    rw [coeff_single_none_subst_triVars W hW]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hd : coeff d f = 0
    · rw [hd, zero_smul]
    · rw [if_neg, smul_zero]
      intro hkd
      by_cases hdm : d = m₀
      · subst hdm; omega
      · have := hdom d hd hdm; omega
  · rw [coeff_single_none_subst_triVars W hW, finsum_eq_single _ m₀]
    · rw [if_pos rfl, smul_eq_mul, mul_one]
      exact hm₀
    · intro d hdm
      by_cases hd : coeff d f = 0
      · rw [hd, zero_smul]
      · rw [if_neg, smul_zero]
        have := hdom d hd hdm
        omega

end Regular

/-! ## 4. Weierstrass division for convergent germs -/

section Division

/-- Shrinking the radius by `δ ≤ 1` does not increase monomial weights. -/
theorem prod_mul_pow_le {σ : Type*} {r δ : ℝ} (hr : 0 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : σ →₀ ℕ) : t.prod (fun _ n => (r * δ) ^ n) ≤ t.prod (fun _ n => r ^ n) := by
  simp only [Finsupp.prod, mul_pow]
  rw [Finset.prod_mul_distrib]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => pow_nonneg hr _)
    (Finset.prod_le_one₀ (fun _ _ => pow_nonneg hδ0 _) fun _ _ => pow_le_one₀ hδ0 hδ1)

/-- Shrinking the radius by `δ ≤ 1` multiplies the weight of a non-constant monomial by at
most `δ`. -/
theorem prod_mul_pow_le_mul {σ : Type*} {r δ : ℝ} (hr : 0 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (t : σ →₀ ℕ) (ht : t ≠ 0) :
    t.prod (fun _ n => (r * δ) ^ n) ≤ t.prod (fun _ n => r ^ n) * δ := by
  classical
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => pow_nonneg hr _)
  rw [Finset.prod_pow_eq_pow_sum]
  have hpos : 1 ≤ ∑ i ∈ t.support, t i := by
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra h
      push Not at h
      exact ht (Finsupp.ext h)
    have := Finset.single_le_sum (f := fun i => t i) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi)
    omega
  calc δ ^ (∑ i ∈ t.support, t i) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0 hδ1 hpos
    _ = δ := pow_one δ

theorem optionElim_zero_left {σ : Type*} (s : ℕ) :
    (0 : σ →₀ ℕ).optionElim s = Finsupp.single none s := by
  ext a; cases a <;> simp [Finsupp.single_apply]

variable [CompleteSpace K] {σ : Type*} [Finite σ]

set_option maxHeartbeats 1600000 in
/-- **Weierstrass division for convergent germs.** If `g` is regular of order `s` in `Y`, every
convergent `f` is congruent modulo `g` to a convergent series of degree `< s` in `Y`. -/
theorem exists_division (g : convPS K (Option σ)) (s : ℕ)
    (hg : IsRegularY (g : MvPowerSeries (Option σ) K) s) (f : convPS K (Option σ)) :
    ∃ q : convPS K (Option σ), ∀ m, s ≤ m →
      PowerSeries.coeff m (optionEquivLeft σ K ((f - q * g : convPS K (Option σ)) :
        MvPowerSeries (Option σ) K)) = 0 := by
  classical
  obtain ⟨r₀, hr₀, hr₀g⟩ := exists_common_radius ![g, f]
  have hgr : IsRestricted (fun _ => r₀) (g : MvPowerSeries (Option σ) K) := hr₀g 0
  have hfr : IsRestricted (fun _ => r₀) (f : MvPowerSeries (Option σ) K) := hr₀g 1
  obtain ⟨B₀, hB₀⟩ := hgr.bddAbove_range_of_cofinite
  set B := max B₀ 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBt : ∀ (t : σ →₀ ℕ) (n : ℕ), ‖coeff (t.optionElim n) (g : MvPowerSeries (Option σ) K)‖ *
      t.prod (fun _ k => r₀ ^ k) * r₀ ^ n ≤ B := by
    intro t n
    have h1 := hB₀ ⟨t.optionElim n, rfl⟩
    have h2 := Finsupp.prod_pow_optionElim (fun _ : Option σ => r₀) n t
    simp only at h1 h2
    rw [h2] at h1
    calc _ = ‖coeff (t.optionElim n) (g : MvPowerSeries (Option σ) K)‖ *
          (r₀ ^ n * t.prod (fun _ k => r₀ ^ k)) := by ring
      _ ≤ B := h1.trans (le_max_left _ _)
  set α := ‖coeff (Finsupp.single none s) (g : MvPowerSeries (Option σ) K)‖ with hαdef
  have hα : 0 < α := norm_pos_iff.mpr hg.2
  set δ₁ := min 1 (α * r₀ ^ s / (2 * B)) with hδ₁def
  have hδ₁0 : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₁1 : δ₁ ≤ 1 := min_le_left _ _
  have hBδ₁ : B * δ₁ ≤ α * r₀ ^ s / 2 := by
    have := min_le_right 1 (α * r₀ ^ s / (2 * B))
    calc B * δ₁ ≤ B * (α * r₀ ^ s / (2 * B)) := mul_le_mul_of_nonneg_left this hB.le
      _ = α * r₀ ^ s / 2 := by field_simp
  set δ₂ := min δ₁ (α * r₀ ^ s * δ₁ ^ s / (2 * B)) with hδ₂def
  have hδ₂0 : 0 < δ₂ := lt_min hδ₁0 (by positivity)
  have hδ₂1 : δ₂ ≤ δ₁ := min_le_left _ _
  have hBδ₂ : B * δ₂ ≤ α * r₀ ^ s * δ₁ ^ s / 2 := by
    have := min_le_right δ₁ (α * r₀ ^ s * δ₁ ^ s / (2 * B))
    calc B * δ₂ ≤ B * (α * r₀ ^ s * δ₁ ^ s / (2 * B)) := mul_le_mul_of_nonneg_left this hB.le
      _ = α * r₀ ^ s * δ₁ ^ s / 2 := by field_simp
  set r := r₀ * δ₁ with hrdef
  set ρ := r₀ * δ₂ with hρdef
  have hr : 0 < r := mul_pos hr₀ hδ₁0
  have hρ : 0 < ρ := mul_pos hr₀ hδ₂0
  have hρr : ρ ≤ r := mul_le_mul_of_nonneg_left hδ₂1 hr₀.le
  have hrr₀ : r ≤ r₀ := mul_le_of_le_one_right hr₀.le hδ₁1
  have hrs : r ^ s = r₀ ^ s * δ₁ ^ s := mul_pow _ _ _
  haveI : Fact (0 < ρ) := ⟨hρ⟩
  haveI : ∀ i : σ, Fact (0 < (fun _ : σ => ρ) i) := fun _ => ⟨hρ⟩
  -- the off-diagonal estimate
  have hoff : ∀ n, n ≠ s → ∀ t : σ →₀ ℕ,
      ‖coeff (t.optionElim n) (g : MvPowerSeries (Option σ) K)‖ * t.prod (fun _ k => ρ ^ k) *
        r ^ n ≤ α * r ^ s / 2 := by
    intro n hn t
    have hP := prod_mul_pow_le (σ := σ) hr₀.le hδ₂0.le (hδ₂1.trans hδ₁1) t
    have hrn : r ^ n = r₀ ^ n * δ₁ ^ n := mul_pow _ _ _
    have hδn : δ₁ ^ n ≤ 1 := pow_le_one₀ hδ₁0.le hδ₁1
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · by_cases ht : t = 0
      · subst ht
        rw [optionElim_zero_left, hg.1 n hlt]
        simp only [norm_zero, zero_mul]
        positivity
      · set c := ‖coeff (t.optionElim n) (g : MvPowerSeries (Option σ) K)‖
        have hc0 : 0 ≤ c := norm_nonneg _
        have hP' := prod_mul_pow_le_mul (σ := σ) hr₀.le hδ₂0.le (hδ₂1.trans hδ₁1) t ht
        calc c * t.prod (fun _ k => ρ ^ k) * r ^ n
            ≤ c * (t.prod (fun _ k => r₀ ^ k) * δ₂) * (r₀ ^ n * 1) := by
              rw [hrn]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hP' hc0)
                (mul_le_mul_of_nonneg_left hδn (pow_nonneg hr₀.le n)) (by positivity)
                (mul_nonneg hc0 (mul_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hr₀.le _)
                  hδ₂0.le))
          _ = (c * t.prod (fun _ k => r₀ ^ k) * r₀ ^ n) * δ₂ := by ring
          _ ≤ B * δ₂ := mul_le_mul_of_nonneg_right (hBt t n) hδ₂0.le
          _ ≤ α * r₀ ^ s * δ₁ ^ s / 2 := hBδ₂
          _ = α * r ^ s / 2 := by rw [hrs]; ring
    · set c := ‖coeff (t.optionElim n) (g : MvPowerSeries (Option σ) K)‖
      have hc0 : 0 ≤ c := norm_nonneg _
      calc c * t.prod (fun _ k => ρ ^ k) * r ^ n
            ≤ c * t.prod (fun _ k => r₀ ^ k) * (r₀ ^ n * δ₁ ^ n) := by
              rw [hrn]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hc0) (by positivity)
          _ = (c * t.prod (fun _ k => r₀ ^ k) * r₀ ^ n) * δ₁ ^ n := by ring
          _ ≤ B * δ₁ ^ n := mul_le_mul_of_nonneg_right (hBt t n) (by positivity)
          _ ≤ B * δ₁ ^ (s + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ₁0.le hδ₁1 hgt) hB.le
          _ = (B * δ₁) * δ₁ ^ s := by ring
          _ ≤ (α * r₀ ^ s / 2) * δ₁ ^ s := mul_le_mul_of_nonneg_right hBδ₁ (by positivity)
          _ = α * r ^ s / 2 := by rw [hrs]; ring
  -- the diagonal estimate (non-constant monomials of the distinguished coefficient)
  have hdiag : ∀ t : σ →₀ ℕ, t ≠ 0 →
      ‖coeff (t.optionElim s) (g : MvPowerSeries (Option σ) K)‖ * t.prod (fun _ k => ρ ^ k) ≤
        α / 2 := by
    intro t ht
    have hP' := prod_mul_pow_le_mul (σ := σ) hr₀.le hδ₂0.le (hδ₂1.trans hδ₁1) t ht
    set c := ‖coeff (t.optionElim s) (g : MvPowerSeries (Option σ) K)‖
    have hrs0 : 0 < r ^ s := pow_pos hr s
    rw [← mul_le_mul_iff_of_pos_right hrs0]
    calc c * t.prod (fun _ k => ρ ^ k) * r ^ s
        ≤ c * (t.prod (fun _ k => r₀ ^ k) * δ₂) * (r₀ ^ s * 1) := by
          rw [hrs]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP' (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (pow_le_one₀ hδ₁0.le hδ₁1) (pow_nonneg hr₀.le s))
            (by positivity)
            (mul_nonneg (norm_nonneg _) (mul_nonneg
              (Finset.prod_nonneg fun _ _ => pow_nonneg hr₀.le _) hδ₂0.le))
      _ = (c * t.prod (fun _ k => r₀ ^ k) * r₀ ^ s) * δ₂ := by ring
      _ ≤ B * δ₂ := mul_le_mul_of_nonneg_right (hBt t s) hδ₂0.le
      _ ≤ α * r₀ ^ s * δ₁ ^ s / 2 := hBδ₂
      _ = α / 2 * r ^ s := by rw [hrs]; ring
  -- the iterated series
  let cc : Option σ → ℝ := splitRadius r ρ
  haveI : ∀ i, Fact (0 < cc i) := fun i => ⟨splitRadius_pos hρ hρr i⟩
  have hcc : ∀ i, cc i ≤ r₀ := fun i => (splitRadius_le hρr i).trans hrr₀
  let gF : IsRestricted.subring (R := K) cc :=
    ⟨g, isRestricted_of_le hgr (fun i => (Fact.out : 0 < cc i).le) hcc⟩
  let fF : IsRestricted.subring (R := K) cc :=
    ⟨f, isRestricted_of_le hfr (fun i => (Fact.out : 0 < cc i).le) hcc⟩
  let Inner := IsRestricted.subring (R := K) (fun i : σ => cc (some i))
  let G : PowerSeries Inner := (restrictedOptionEquiv gF : PowerSeries Inner)
  let F : PowerSeries Inner := (restrictedOptionEquiv fF : PowerSeries Inner)
  have hGr : PowerSeries.IsRestricted r G := (restrictedOptionEquiv gF).2
  have hFr : PowerSeries.IsRestricted r F := (restrictedOptionEquiv fF).2
  have hcG : ∀ n (t : σ →₀ ℕ), coeff t ((PowerSeries.coeff n G : Inner) : MvPowerSeries σ K) =
      coeff (t.optionElim n) (g : MvPowerSeries (Option σ) K) := by
    intro n t
    rw [show G = (restrictedOptionEquiv gF : PowerSeries Inner) from rfl,
      coeff_restrictedOptionEquiv, coeff_coeff_optionEquivLeft]
  -- norms of the coefficients of `G`
  have hGoff : ∀ n, n ≠ s → ‖PowerSeries.coeff n G‖ * r ^ n ≤ α * r ^ s / 2 := by
    intro n hn
    have hrn : 0 < r ^ n := pow_pos hr n
    rw [← le_div_iff₀ hrn, MvPowerSeries.norm_le_iff]
    intro t
    rw [le_div_iff₀ hrn, hcG]
    exact hoff n hn t
  have hGs : ‖PowerSeries.coeff s G‖ = α := by
    apply le_antisymm
    · rw [MvPowerSeries.norm_le_iff]
      intro t
      rw [hcG]
      by_cases ht : t = 0
      · subst ht
        simp [optionElim_zero_left, hαdef]
      · exact (hdiag t ht).trans (by linarith)
    · have := MvPowerSeries.norm_coeff_mul_prod_le (PowerSeries.coeff s G) 0
      rw [hcG, optionElim_zero_left] at this
      simpa using this
  have hGu : IsUnit (PowerSeries.coeff s G) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt]
    have h0 : constantCoeff ((PowerSeries.coeff s G : Inner) : MvPowerSeries σ K) =
        coeff (Finsupp.single none s) (g : MvPowerSeries (Option σ) K) := by
      rw [← coeff_zero_eq_constantCoeff_apply, hcG, optionElim_zero_left]
    refine ⟨h0 ▸ hg.2, fun t ht => ?_⟩
    rw [h0, hcG, ← hαdef]
    exact (hdiag t ht).trans_lt (by linarith)
  have hgn : G.gaussNorm norm r = α * r ^ s := by
    apply le_antisymm
    · rw [PowerSeries.gaussNorm_eq]
      refine ciSup_le fun n => ?_
      by_cases hn : n = s
      · subst hn; rw [hGs]
      · exact (hGoff n hn).trans (by have := pow_pos hr s; nlinarith)
    · have := PowerSeries.le_gaussNorm norm r G
        (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hGr) s
      rwa [hGs] at this
  have hGd : TauCeti.PowerSeries.IsDistinguished r s G :=
    { norm_coeff_mul_pow_eq := by rw [hGs, hgn]
      norm_coeff_mul_pow_lt := fun m hm => by
        rw [hgn]
        exact (hGoff m hm.ne').trans_lt (by have := pow_pos hr s; nlinarith) }
  obtain ⟨Q, Rr, hQ, hRr, hQR⟩ :=
    (TauCeti.PowerSeries.isMulDistinguished_iff_isUnit.mpr ⟨hGd, hGu⟩).exists_mul_add_eq hr hGr
      hFr
  let QF : IsRestricted.subring (R := K) cc :=
    (restrictedOptionEquiv (c := cc)).symm ⟨Q, hQ⟩
  have hQconv : (QF : MvPowerSeries (Option σ) K) ∈ convPS K (Option σ) :=
    ⟨ρ, hρ, isRestricted_of_le QF.2 (fun _ => hρ.le) (le_splitRadius hρr)⟩
  refine ⟨⟨_, hQconv⟩, fun m hm => ?_⟩
  have hmap := congrArg (PowerSeries.map (Inner).subtype) hQR
  rw [map_add, map_mul] at hmap
  have hGm : PowerSeries.map (Inner).subtype G = optionEquivLeft σ K (g : MvPowerSeries _ K) :=
    map_subtype_restrictedOptionEquiv gF
  have hFm : PowerSeries.map (Inner).subtype F = optionEquivLeft σ K (f : MvPowerSeries _ K) :=
    map_subtype_restrictedOptionEquiv fF
  have hQm : optionEquivLeft σ K (QF : MvPowerSeries (Option σ) K) =
      PowerSeries.map (Inner).subtype Q := by
    rw [coe_restrictedOptionEquiv_symm, AlgEquiv.apply_symm_apply]
  rw [hGm, hFm] at hmap
  have hsub : optionEquivLeft σ K ((f - ⟨_, hQconv⟩ * g : convPS K (Option σ)) :
      MvPowerSeries (Option σ) K) = PowerSeries.map (Inner).subtype Rr := by
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, map_sub, map_mul, hQm]
    rw [← hmap]
    ring
  rw [hsub, PowerSeries.coeff_map, hRr m hm, map_zero]

end Division

/-! ## 5. Noetherianity -/

section Noether

variable {σ : Type*}

/-- The `n`-th slice (coefficient of `Y^n`) of a convergent series in `Option σ`. -/
def slice (n : ℕ) (h : convPS K (Option σ)) : convPS K σ :=
  ⟨PowerSeries.coeff n (optionEquivLeft σ K (h : MvPowerSeries (Option σ) K)), by
    obtain ⟨r, hr, hh⟩ := h.2
    exact ⟨r, hr, isRestricted_coeff_optionEquivLeft (c := fun _ => r) hr hh n⟩⟩

theorem optionEquivLeft_rename_some (a : MvPowerSeries σ K) :
    optionEquivLeft σ K (rename (Function.Embedding.some (α := σ)) a) = PowerSeries.C a := by
  classical
  ext n x
  rw [coeff_coeff_optionEquivLeft, PowerSeries.coeff_C]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : x.optionElim 0 = Finsupp.embDomain (Function.Embedding.some (α := σ)) x := by
      ext a; cases a <;> simp [Finsupp.embDomain_apply]
    rw [this, coeff_embDomain_rename, if_pos rfl]
  · rw [if_neg hn.ne', map_zero, coeff_rename_eq_zero]
    rintro ⟨y, hy⟩
    have := congrArg (fun z : Option σ →₀ ℕ => z none) hy
    simp [Finsupp.mapDomain_notin_range, Finsupp.optionElim_apply_none] at this
    omega

/-- A convergent series of degree `< s` in `Y` is a combination of `1, Y, …, Y^{s-1}` with
coefficients from `K{X}`. -/
theorem eq_sum_slice (s : ℕ) (h : convPS K (Option σ))
    (hs : ∀ m, s ≤ m → PowerSeries.coeff m (optionEquivLeft σ K
      (h : MvPowerSeries (Option σ) K)) = 0) :
    h = ∑ k ∈ Finset.range s, renameConv (Function.Embedding.some (α := σ)) (slice k h) *
      cX none ^ k := by
  apply Subtype.ext
  apply (optionEquivLeft σ K).injective
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    map_sum, map_mul, map_pow]
  simp only [renameConv, RingHom.codRestrict_apply, RingHom.comp_apply, Subring.coe_subtype,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, optionEquivLeft_rename_some, coe_cX,
    optionEquivLeft_X_none, slice]
  ext m : 1
  simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hm : m < s
  · simp [hm]
  · simp [hm, hs m (not_lt.mp hm)]

/-- An ideal containing a finitely generated ideal `J` with `R ⧸ J` finite over a Noetherian
`A` is finitely generated (after Tau Ceti's `Ideal.fg_of_le_of_finite_quotient`). -/
theorem fg_of_le_of_finite_quotient' {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    [IsNoetherianRing A] {I J : Ideal R} (hJ : J.FG) (hJI : J ≤ I) [Module.Finite A (R ⧸ J)] :
    I.FG := by
  have : IsNoetherian R (R ⧸ J) :=
    isNoetherian_of_tower A (isNoetherian_of_isNoetherianRing_of_finite A (R ⧸ J))
  refine Submodule.fg_of_fg_map_of_fg_inf_ker J.mkQ (IsNoetherian.noetherian _) ?_
  rwa [Submodule.ker_mkQ, inf_eq_right.mpr hJI]

variable [CompleteSpace K]

/-- If `g` is regular in `Y`, then `K{X, Y}/(g)` is a finite `K{X}`-module and every ideal of
`K{X, Y}` containing `g` is finitely generated (given `K{X}` Noetherian). -/
theorem fg_of_regular_mem [Finite σ] [IsNoetherianRing (convPS K σ)]
    {I : Ideal (convPS K (Option σ))} {g : convPS K (Option σ)} (hgI : g ∈ I) {s : ℕ}
    (hg : IsRegularY (g : MvPowerSeries (Option σ) K) s) : I.FG := by
  let A := convPS K σ
  let B := convPS K (Option σ)
  letI : Algebra A B := (renameConv (K := K) (Function.Embedding.some (α := σ))).toAlgebra
  let J : Ideal B := Ideal.span {g}
  let φ : (Fin s → A) →ₗ[A] B ⧸ J :=
    { toFun := fun a => Ideal.Quotient.mk J (∑ k : Fin s, algebraMap A B (a k) * cX none ^ (k : ℕ))
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Algebra.smul_def,
          mul_assoc]
        rw [← Finset.mul_sum, map_mul]
        rfl }
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, hq⟩ := exists_division g s hg f
    refine ⟨fun k => slice k (f - q * g), ?_⟩
    show Ideal.Quotient.mk J _ = Ideal.Quotient.mk J f
    rw [Ideal.Quotient.eq]
    have h := eq_sum_slice s (f - q * g) hq
    rw [Finset.sum_range (fun k => renameConv (K := K) (Function.Embedding.some (α := σ))
      (slice k (f - q * g)) * cX none ^ k)] at h
    have : (∑ k : Fin s, algebraMap A B (slice k (f - q * g)) * cX none ^ (k : ℕ)) - f =
        -(q * g) := by
      rw [show (∑ k : Fin s, algebraMap A B (slice k (f - q * g)) * cX none ^ (k : ℕ)) =
        f - q * g from h.symm]
      ring
    rw [this]
    exact J.neg_mem_iff.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  haveI : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective φ hφ
  exact fg_of_le_of_finite_quotient' (A := A) (Submodule.fg_span_singleton g)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgI))

/-- If `K{X_1, …, X_n}` is Noetherian, so is `K{X_1, …, X_n, Y}`. -/
theorem isNoetherianRing_option_fin (n : ℕ) [IsNoetherianRing (convPS K (Fin n))] :
    IsNoetherianRing (convPS K (Option (Fin n))) := by
  refine (isNoetherianRing_iff_ideal_fg _).mpr fun I => ?_
  by_cases hI : I = ⊥
  · exact hI ▸ Submodule.fg_bot
  obtain ⟨f, hfI, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hf' : (f : MvPowerSeries (Option (Fin n)) K) ≠ 0 := fun h => hf (Subtype.ext h)
  obtain ⟨W, hW, s, hs⟩ := exists_weights_regular n _ hf'
  set e : convPS K (Option (Fin n)) ≃+* convPS K (Option (Fin n)) := triConv (K := K) W hW
    with he
  have hreg : IsRegularY ((e f : convPS K (Option (Fin n))) :
      MvPowerSeries (Option (Fin n)) K) s := by
    rw [he, coe_triConv]; exact hs
  have hm := Ideal.mem_map_of_mem e.toRingHom hfI
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hm
  have h := fg_of_regular_mem hm hreg
  have h2 := h.map e.symm.toRingHom
  simp only [RingEquiv.toRingHom_eq_coe, Ideal.map_of_equiv] at h2
  exact h2

/-- With no variables, `convPS K σ` is a field, hence Noetherian. -/
theorem isNoetherianRing_convPS_of_isEmpty [IsEmpty σ] : IsNoetherianRing (convPS K σ) := by
  let φ : K →+* convPS K σ := (C (σ := σ) (R := K)).codRestrict _ (fun a => by
    simpa using coe_mem_convPS (K := K) (MvPolynomial.C a : MvPolynomial σ K))
  refine isNoetherianRing_of_surjective K _ φ fun f => ⟨constantCoeff (f : MvPowerSeries σ K), ?_⟩
  apply Subtype.ext
  ext t
  have ht : t = 0 := Subsingleton.elim _ _
  subst ht
  simp [φ, coeff_zero_eq_constantCoeff_apply]

/-- **`K{X_1, …, X_m}` is Noetherian.** -/
theorem convPS_isNoetherianRing_of_finite [Finite σ] : IsNoetherianRing (convPS K σ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  suffices h : ∀ n, IsNoetherianRing (convPS K (Fin n)) by
    haveI := h n
    exact isNoetherianRing_of_ringEquiv _ (convRename (K := K) e.symm)
  intro n
  induction n with
  | zero => exact isNoetherianRing_convPS_of_isEmpty
  | succ n ih =>
    haveI := ih
    haveI := isNoetherianRing_option_fin (K := K) n
    exact isNoetherianRing_of_ringEquiv _ (convRename (K := K) (finSuccEquiv n).symm)

end Noether

end

end ZilberPinkLowDim.Rigid
