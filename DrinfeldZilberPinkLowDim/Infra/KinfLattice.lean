module

public import DrinfeldZilberPinkLowDim.Infra.KinfLocal
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.RingTheory.PowerBasis

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# The period lattice spans a `k_∞`-space of full dimension; one place above `∞` in `E_φ`

Infrastructure for Section 5 of *The Zilber-Pink Conjecture for Drinfeld Modules in Low
Dimension* (task ZL-19), used for the ultrametric inequality of `absE`.

1. `kerExp_basis_kinf_indep`: an `A`-basis `ω_1, …, ω_r` of the period lattice `Λ_φ ⊆ C_∞` of a
   Drinfeld module over `C_∞` is linearly independent over `k_∞`. Proof: if `∑ c_i ω_i = 0` with
   `c ≠ 0`, write `T^n c = a_n + b_n` with `a_n ∈ A^r`, `|b_n| ≤ 1` (`kinf_exists_poly_near`).
   The unit ball of `k_∞^r` is totally bounded (`kinf_properSpace`), so two `b_n, b_m` are
   `δ`-close; then `∑ (a_n - a_m)_i ω_i = -∑ (b_n - b_m)_i ω_i ∈ Λ_φ` is small, hence `0`
   (discreteness), so `a_n = a_m` and `(T^n - T^m) c = b_n - b_m` is small, which is absurd
   for large `n, m`.
2. `minpoly_map_irreducible_of_stab`: if `x ∈ C_∞` maps the `k`-span `V` of `Λ_φ` into itself,
   then the minimal polynomial of `x` over `k` stays irreducible over `k_∞`. Proof: for
   `λ = ω_1`, write `x^i λ = ∑_j a_{ij} ω_j` with `a_{ij} ∈ k`; a `k_∞`-relation
   `∑_{i < d} c_i x^i = 0` gives `∑_i c_i a_{ij} = 0` by (1), and the rows `a_i` are linearly
   independent over `k`, hence over `k_∞`.
-/

namespace ZilberPinkLowDim.KinfLattice

open DenisAxSchanuel Metric Filter ZilberPinkLowDim.KinfLocal

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

instance : IsScalarTower (RatFunc Fq) (KInfN Fq) (Cinf Fq) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem norm_algebraMap_kinf_cinf (x : KInfN Fq) : ‖algebraMap (KInfN Fq) (Cinf Fq) x‖ = ‖x‖ :=
  norm_toCompletedAlgCl (L := KInfN Fq) x

/-- **An `A`-basis of the period lattice is `k_∞`-linearly independent.** -/
theorem kerExp_basis_kinf_indep (φ : DrinfeldData Fq (Cinf Fq)) (hs : φ.s = 1) :
    ∃ ω : Fin φ.r → Cinf Fq,
      (∀ c : Fin φ.r → Polynomial Fq,
        ∑ i, algebraMap (RatFunc Fq) (Cinf Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) (c i)) *
          ω i = 0 → c = 0) ∧
      φ.kerExp = {u | ∃ c : Fin φ.r → Polynomial Fq,
        u = ∑ i, algebraMap (RatFunc Fq) (Cinf Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) (c i)) *
          ω i} ∧
      ∀ c : Fin φ.r → KInfN Fq, ∑ i, algebraMap (KInfN Fq) (Cinf Fq) (c i) * ω i = 0 → c = 0 := by
  classical
  haveI := CinfField.toKinfAlg (Fq := Fq) (K := Cinf Fq)
  haveI : IsAlgClosed (Cinf Fq) := CinfField.algClosed (Fq := Fq)
  obtain ⟨ω, hind, hΛ⟩ := exists_basis_kerExp φ hs
  refine ⟨ω, hind, hΛ, ?_⟩
  obtain ⟨ε, hε, hdisc⟩ := kerExp_discrete φ
  let P : Polynomial Fq → KInfN Fq := fun a =>
    algebraMap (RatFunc Fq) (KInfN Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) a)
  let f : (Fin φ.r → KInfN Fq) → Cinf Fq := fun b => ∑ i, algebraMap (KInfN Fq) (Cinf Fq) (b i) * ω i
  set M : ℝ := ∑ i, ‖ω i‖ with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hfle : ∀ b, ‖f b‖ ≤ M * ‖b‖ := by
    intro b
    refine (norm_sum_le _ _).trans ?_
    rw [hMdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_algebraMap_kinf_cinf, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b i) (norm_nonneg _)
  have hfsub : ∀ b b', f (b - b') = f b - f b' := by
    intro b b'
    simp only [f, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  intro c hc
  by_contra hne
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
  have hq := one_lt_q (Fq := Fq)
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (1 / ‖c‖) hq
  have hn0' : 1 < (Fintype.card Fq : ℝ) ^ n0 * ‖c‖ := by
    rwa [div_lt_iff₀ hcpos] at hn0
  set δ : ℝ := min 1 (ε / (M + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hMδ : M * δ < ε := by
    calc M * δ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM0
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith
  have hcpt : IsCompact (closedBall (0 : Fin φ.r → KInfN Fq) 1) := isCompact_closedBall _ _
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hcpt.totallyBounded (δ / 2)
    (half_pos hδpos)
  set tF := ht.toFinset
  set N := tF.card
  set θ := theta Fq (KInfN Fq)
  have hθ : ‖θ‖ = (Fintype.card Fq : ℝ) := kinf_norm_theta Fq
  let tt : Fin (N + 1) → KInfN Fq := fun j => θ ^ (n0 + (j : ℕ))
  have hdec : ∀ j : Fin (N + 1), ∀ i : Fin φ.r, ∃ a : Polynomial Fq, ‖tt j * c i - P a‖ ≤ 1 :=
    fun j i => kinf_exists_poly_near _
  choose a ha using hdec
  let b : Fin (N + 1) → Fin φ.r → KInfN Fq := fun j i => tt j * c i - P (a j i)
  have hbmem : ∀ j, b j ∈ closedBall (0 : Fin φ.r → KInfN Fq) 1 := by
    intro j
    rw [mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ha j i
  have hy : ∀ j, ∃ y : tF, b j ∈ ball (y : Fin φ.r → KInfN Fq) (δ / 2) := by
    intro j
    have := hcov (hbmem j)
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hyt, hy⟩ := this
    exact ⟨⟨y, ht.mem_toFinset.mpr hyt⟩, hy⟩
  choose ys hys using hy
  obtain ⟨j, j', hjj, hyjj⟩ : ∃ j j', j ≠ j' ∧ ys j = ys j' := by
    apply Fintype.exists_ne_map_eq_of_card_lt
    simp [N]
  have hclose : ‖b j - b j'‖ < δ := by
    have h1 := hys j
    have h2 := hys j'
    rw [hyjj] at h1
    rw [mem_ball] at h1 h2
    calc ‖b j - b j'‖ = dist (b j) (b j') := (dist_eq_norm _ _).symm
      _ ≤ dist (b j) (ys j') + dist (b j') (ys j') := dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  -- `f (t c) = 0`
  have hftc : ∀ s : KInfN Fq, f (fun i => s * c i) = 0 := by
    intro s
    have e : f (fun i => s * c i) = algebraMap (KInfN Fq) (Cinf Fq) s * ∑ i, algebraMap (KInfN Fq) (Cinf Fq) (c i) * ω i := by
      simp only [f, map_mul, mul_assoc, Finset.mul_sum]
    rw [e, hc, mul_zero]
  -- the lattice element `∑ (a_j - a_j')_i ω_i`
  have hlam : f (fun i => P (a j i - a j' i)) = -(f (b j - b j')) := by
    have e : b j - b j' = (fun i => tt j * c i) - (fun i => tt j' * c i) -
        (fun i => P (a j i - a j' i)) := by
      funext i
      simp only [b, P, Pi.sub_apply, map_sub]
      ring
    rw [e, hfsub, hfsub, hftc, hftc]
    ring
  have hfP : ∀ e : Fin φ.r → Polynomial Fq, f (fun i => P (e i)) =
      ∑ i, algebraMap (RatFunc Fq) (Cinf Fq) (algebraMap (Polynomial Fq) (RatFunc Fq) (e i)) *
        ω i := fun e => rfl
  have hlamΛ : f (fun i => P (a j i - a j' i)) ∈ φ.kerExp := by
    rw [hΛ]
    exact ⟨fun i => a j i - a j' i, hfP _⟩
  have hsmall : ‖f (fun i => P (a j i - a j' i))‖ < ε := by
    rw [hlam, norm_neg]
    calc ‖f (b j - b j')‖ ≤ M * ‖b j - b j'‖ := hfle _
      _ ≤ M * δ := mul_le_mul_of_nonneg_left hclose.le hM0
      _ < ε := hMδ
  have hzero : f (fun i => P (a j i - a j' i)) = 0 := by
    by_contra h0
    exact absurd (hdisc _ hlamΛ h0) (not_le.mpr hsmall)
  have haeq : (fun i => a j i - a j' i) = 0 := hind _ ((hfP _).symm.trans hzero)
  have hbeq : b j - b j' = (tt j - tt j') • c := by
    funext i
    have := congrFun haeq i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    simp only [b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
    ring
  have htt : (Fintype.card Fq : ℝ) ^ n0 ≤ ‖tt j - tt j'‖ := by
    have hpow : ∀ m : Fin (N + 1), ‖tt m‖ = (Fintype.card Fq : ℝ) ^ (n0 + (m : ℕ)) := by
      intro m; simp only [tt, norm_pow, hθ]
    have hne' : ‖tt j‖ ≠ ‖-tt j'‖ := by
      rw [norm_neg, hpow, hpow]
      intro h
      apply hjj
      exact Fin.ext (by have := (pow_right_strictMono₀ hq).injective h; omega)
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne']
    refine le_trans ?_ (le_max_left _ _)
    rw [hpow]
    exact pow_le_pow_right₀ hq.le (Nat.le_add_right _ _)
  have : 1 < ‖b j - b j'‖ := by
    rw [hbeq, norm_smul]
    calc (1 : ℝ) < (Fintype.card Fq : ℝ) ^ n0 * ‖c‖ := hn0'
      _ ≤ ‖tt j - tt j'‖ * ‖c‖ := mul_le_mul_of_nonneg_right htt (norm_nonneg _)
  linarith [min_le_left (1 : ℝ) (ε / (M + 1))]

/-- **One place above `∞`.** If `x ∈ C_∞` is integral over `k` and maps the `k`-span of the period
lattice of a Drinfeld module into itself, then the minimal polynomial of `x` over `k` stays
irreducible over `k_∞`. -/
theorem minpoly_map_irreducible_of_stab (φ : DrinfeldData Fq (Cinf Fq)) (hs : φ.s = 1)
    (x : Cinf Fq) (hx : IsIntegral (RatFunc Fq) x)
    (hstab : ∀ v ∈ kSpanLattice φ, x * v ∈ kSpanLattice φ) :
    Irreducible ((minpoly (RatFunc Fq) x).map (algebraMap (RatFunc Fq) (KInfN Fq))) := by
  classical
  obtain ⟨ω, hind, hΛ, hindK⟩ := kerExp_basis_kinf_indep φ hs
  have hmem : ∀ i, ω i ∈ φ.kerExp := by
    intro i
    rw [hΛ]
    refine ⟨Pi.single i 1, ?_⟩
    simp [Pi.single_apply]
  have hV : kSpanLattice φ = Submodule.span (RatFunc Fq) (Set.range ω) := by
    apply le_antisymm
    · apply Submodule.span_le.2
      intro u hu
      rw [hΛ] at hu
      obtain ⟨c, rfl⟩ := hu
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (hmem i)
  set i0 : Fin φ.r := ⟨0, φ.r_pos⟩
  have hω0 : ω i0 ≠ 0 := by
    intro h0
    have := hind (Pi.single i0 1) (by simp [Pi.single_apply, h0])
    have := congrFun this i0
    simp at this
  have hpow : ∀ n : ℕ, x ^ n * ω i0 ∈ kSpanLattice φ := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]; exact Submodule.subset_span (hmem i0)
    | succ n ih => rw [pow_succ', mul_assoc]; exact hstab _ ih
  have hco : ∀ n : ℕ, ∃ a : Fin φ.r → RatFunc Fq, ∑ j, a j • ω j = x ^ n * ω i0 := by
    intro n
    have := hpow n
    rw [hV] at this
    exact Submodule.mem_span_range_iff_exists_fun (RatFunc Fq) |>.1 this
  choose A hA using hco
  set P := minpoly (RatFunc Fq) x with hPdef
  set d := P.natDegree with hd
  have hxK : IsIntegral (KInfN Fq) x := hx.tower_top
  have hPm : P.Monic := minpoly.monic hx
  -- the rows `A i`, `i < d`, are `k`-linearly independent
  let L : (Fin φ.r → RatFunc Fq) →ₗ[RatFunc Fq] Cinf Fq :=
    { toFun := fun a => ∑ j, a j • ω j
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }
  let mω : Cinf Fq →ₗ[RatFunc Fq] Cinf Fq := LinearMap.mulRight (RatFunc Fq) (ω i0)
  have hmω : Function.Injective mω := by
    intro u v h
    simpa [mω, hω0] using h
  have hrows : LinearIndependent (RatFunc Fq) (fun i : Fin d => A i) := by
    apply LinearIndependent.of_comp L
    have e : (L ∘ fun i : Fin d => A i) = mω ∘ fun i : Fin d => x ^ (i : ℕ) := by
      funext i
      simp only [Function.comp_apply, L, LinearMap.coe_mk, AddHom.coe_mk, hA, mω,
        LinearMap.mulRight_apply]
    rw [e]
    exact (linearIndependent_pow x).map' mω (LinearMap.ker_eq_bot.2 hmω)
  have hrowsK : LinearIndependent (KInfN Fq)
      (fun i : Fin d => algebraMap (RatFunc Fq) (KInfN Fq) ∘ A i) :=
    linearIndependent_algebraMap_comp_iff.2 hrows
  -- the powers `x^i`, `i < d`, are `k_∞`-linearly independent
  have hpowK : ∀ c : Fin d → KInfN Fq, ∑ i, c i • x ^ (i : ℕ) = 0 → c = 0 := by
    intro c hc
    have h1 : ∑ j, algebraMap (KInfN Fq) (Cinf Fq)
        (∑ i, c i * algebraMap (RatFunc Fq) (KInfN Fq) (A i j)) * ω j = 0 := by
      have e : ∑ j, algebraMap (KInfN Fq) (Cinf Fq)
          (∑ i, c i * algebraMap (RatFunc Fq) (KInfN Fq) (A i j)) * ω j =
          (∑ i, c i • x ^ (i : ℕ)) * ω i0 := by
        have e2 : ∀ i : Fin d, c i • x ^ (i : ℕ) * ω i0 = ∑ j, c i • (A i j • ω j) := by
          intro i
          rw [smul_mul_assoc, ← hA, Finset.smul_sum]
        rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply (RatFunc Fq) (KInfN Fq) (Cinf Fq)]
        ring
      rw [e, hc, zero_mul]
    have h2 := hindK _ h1
    have h3 : ∑ i, c i • (algebraMap (RatFunc Fq) (KInfN Fq) ∘ A i) = 0 := by
      funext j
      have := congrFun h2 j
      simpa [Finset.sum_apply, mul_comm] using this
    exact funext (Fintype.linearIndependent_iff.1 hrowsK c h3)
  set Q := minpoly (KInfN Fq) x
  have hQdvd : Q ∣ P.map (algebraMap (RatFunc Fq) (KInfN Fq)) :=
    minpoly.dvd _ x (by rw [Polynomial.aeval_map_algebraMap, minpoly.aeval])
  have hdeg : d ≤ Q.natDegree := by
    by_contra hlt
    push Not at hlt
    have h0 := minpoly.aeval (KInfN Fq) x
    rw [Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range] at h0
    have hc := hpowK (fun i => Q.coeff i) h0
    have hQ0 : Q = 0 := by
      refine Polynomial.ext fun n => ?_
      by_cases hn : n < d
      · simpa using congrFun hc ⟨n, hn⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; rfl
    exact minpoly.ne_zero hxK hQ0
  have heq : P.map (algebraMap (RatFunc Fq) (KInfN Fq)) = Q :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxK) (hPm.map _) hQdvd
      (by rw [hPm.natDegree_map]; exact hdeg)
  rw [heq]
  exact minpoly.irreducible hxK

end

end ZilberPinkLowDim.KinfLattice
