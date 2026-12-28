module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Proofs.Sec7FinitePres
public import DrinfeldZilberPinkLowDim.Proofs.SmallLog
public import DrinfeldZilberPinkLowDim.Proofs.Galois
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.WeakZilberPink.FormalASProof

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# Section 7: logarithms in a chart (`lem:parameters`(b), (c))

Infrastructure for `parameters_log` (`Proofs/Sec7Parameters.lean`).

* `rowEq_mul_mem_periodLattice`: for a logarithm `z` of `x' ∈ t' + (ker f_N)^0` with `Φ_a t' = 0`,
  `δ a ([I | M'] z)_r ∈ Λ_λ`: `e_λ(ι(N_i) z) = f_{N_i}(x') = f_{N_i}(t')` is killed by `a`, and
  `δ C_i ∈ B_λ` preserves `Λ_λ`.
* `omega_injective`: `k_∞`-independence of the periods (`periodBasis_kinf_independent`).
* `exists_norm_le_omega`: `|u_j| ≤ c |∑_j ω_j u_j|` for `u ∈ k^r` (compactness of the unit sphere
  of `k_∞^r`, `isCompact_kinf_ball`, and `|k^×| = q^ℤ`).
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

section Exp

variable {Ki' : Type u} [NormedField Ki'] [Algebra (RatFunc Fq) Ki'] [CinfField Fq Ki']

/-- `e_φ` is additive. -/
theorem expVal_add' (φ : DrinfeldData Fq Ki') (x y : Ki') :
    φ.expVal (x + y) = φ.expVal x + φ.expVal y := by
  letI : KinfAlg Fq Ki' := CinfField.toKinfAlg (Fq := Fq) (K := Ki')
  haveI := charP_ringChar_of_ratFunc (Fq := Fq) (K := Ki')
  obtain ⟨k, -, hk⟩ := FiniteField.card Fq (ringChar Fq)
  have hQ : ∃ m, φ.Q0 = ringChar Fq ^ m := ⟨(k : ℕ) * φ.s, by rw [DrinfeldData.Q0, hk, ← pow_mul]⟩
  unfold DrinfeldData.expVal
  exact DrinfeldData.addConst_add (Fq := Fq) hQ (summable_expCoeff φ x) (summable_expCoeff φ y)

theorem expVal_sum' (φ : DrinfeldData Fq Ki') {ι : Type*} (s : Finset ι) (f : ι → Ki') :
    φ.expVal (∑ i ∈ s, f i) = ∑ i ∈ s, φ.expVal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expVal_zero_eq φ
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, expVal_add', ih]

theorem expVal_sum_eq_zero (φ : DrinfeldData Fq Ki') {ι : Type*} (s : Finset ι) (f : ι → Ki')
    (h : ∀ i ∈ s, φ.expVal (f i) = 0) : φ.expVal (∑ i ∈ s, f i) = 0 := by
  rw [expVal_sum']; exact Finset.sum_eq_zero h

end Exp

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] [CinfField Fq Ki] in
/-- `ι(∑ b_i x^{q^i}) = ∑ ι(b_i) ι(x)^{q^i}`. -/
theorem evalAdd_algebraMap (b : ℕ → Kb) (x : Kb) :
    evalAdd (Fintype.card Fq) b (algebraMap Kb Ki x) =
      algebraMap Kb Ki (evalAdd (Fintype.card Fq) b x) := by
  unfold evalAdd
  rw [show algebraMap Kb Ki (∑ᶠ i, algebraMap Kb Kb (b i) * x ^ (Fintype.card Fq ^ i)) =
      (algebraMap Kb Ki : Kb →+* Ki).toAddMonoidHom
        (∑ᶠ i, algebraMap Kb Kb (b i) * x ^ (Fintype.card Fq ^ i)) from rfl,
    AddMonoidHom.map_finsum_of_injective _ (algebraMap Kb Ki).injective]
  congr 1
  funext i
  simp

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] in
/-- **Endomorphisms and the exponential**: `e(ι(b_0) u) = ∑ ι(b_i) e(u)^{q^i}`. -/
theorem expVal_endo {ψ : DrinfeldData Fq Kb} {b : ℕ → Kb} (hb : IsMorphG ψ ψ b) (u : Ki) :
    (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal (algebraMap Kb Ki (b 0) * u) =
      evalAdd (Fintype.card Fq) b
        ((ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal u) := by
  letI : KinfAlg Fq Ki := CinfField.toKinfAlg (Fq := Fq) (K := Ki)
  have hb' := isMorphG_mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) hb
  have h := IsMorphism.eval_expVal ((isMorphG_iff _ _ _).1 hb') u
  have h' : (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal
      (algebraMap Kb Ki (b 0) * u) = ∑' i, (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) (b i) *
        (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)).expVal u ^
          (Fintype.card Fq ^ i) := h.symm
  rw [h']
  obtain ⟨N, hN⟩ := hb.2.2.1
  unfold evalAdd
  rw [tsum_eq_finsum]
  · rfl
  · refine (Set.finite_Iic N).subset fun i hi => ?_
    by_contra hlt
    simp only [Set.mem_Iic, not_le] at hlt
    apply hi
    change (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) (b i) * _ = 0
    rw [hN i hlt, map_zero, zero_mul]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] in
theorem algebraMap_mem_endDiffs_map {ψ : DrinfeldData Fq Kb} {d : Kb} (hd : d ∈ endDiffs ψ) :
    algebraMap Kb Ki d ∈
      endDiffs (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki)) := by
  obtain ⟨b, hb, rfl⟩ := hd
  exact ⟨_, isMorphG_mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) hb, rfl⟩

/-- **Periods in a chart.** -/
theorem rowEq_mul_mem_periodLattice (hG : IsNormalized G) {k : Fin G.cd.ℓ → ℕ}
    (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a δ : Polynomial Fq) (ch : Chart G)
    (Mp : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) (r : ch.RIdx) (C : Fin (k r.1) → Kb)
    (hC : ∀ i, algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i ∈
      endDiffs (G.cd.ψ r.1))
    (x' t' : Fin G.n → Kb) (z : Fin G.n → Ki)
    (hrow : ch.rowEq Mp z r =
      ∑ i, algebraMap Kb Ki (C i) * ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1)
    (hN : IsTorsRelBasis G Kb x' k N) (ht : G.Phi Kb a t' = 0)
    (hx : x' ∈ transl t' (idComp (kerRows G Kb N))) (hz : G.expPt Ki z = embPt x') :
    polyToKi (δ * a) * ch.rowEq Mp z r ∈ periodLattice (Ki := Ki) (G.cd.ψ r.1) := by
  letI : KinfAlg Fq Ki := CinfField.toKinfAlg (Fq := Fq) (K := Ki)
  set φ := (G.cd.ψ r.1).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb Ki) with hφ
  have hs : (G.cd.ψ r.1).s = 1 := G.cd.ψ_s r.1
  rw [periodLattice, Set.mem_setOf_eq, expPsi_eq_expVal, ← hφ]
  obtain ⟨hrows, -, -, -⟩ := hN r.1
  -- `e(z_j) = x'_j`
  have hez : ∀ j : G.Idx r.1, φ.expVal (z j.1) = algebraMap Kb Ki (x' j.1) := by
    intro j
    have h := congrFun hz j.1
    have hφj : G.φ j.1 = G.cd.ψ r.1 := (hG.2 j.1).trans (congrArg _ j.2)
    have := expPt_eq_expVal G (Ki := Ki) j.1 (z j.1)
    rw [hφj] at this
    rw [← this]; exact h
  -- `f_{N_i}(x')` is killed by `ψ_a`
  obtain ⟨t₀, ht₀, hxt⟩ := hx
  have hker : ∀ i, evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ r.1) a) (rowMap G (N r.1 i) x') = 0 := by
    intro i
    have hw : rowMap G (N r.1 i) t₀ = 0 := by
      obtain ⟨Y, ⟨-, -, hYsub⟩, hY⟩ := ht₀
      exact hYsub hY r.1 i
    rw [← hxt, rowMap_add G (hrows i), hw, add_zero,
      ← rowMap_Phi G hG r.1 (N r.1 i) (hrows i) a t', ht]
    have h0 := rowMap_add G (hrows i) (0 : Fin G.n → Kb) 0
    rw [add_zero] at h0
    linear_combination (-1 : Kb) * h0
  -- `e(a · ι(N_i) z) = 0`
  have hrow0 : ∀ i, φ.expVal (polyToKi a *
      ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1) = 0 := by
    intro i
    have hpa : polyToKi a = algebraMap Kb Ki (phiAG (G.cd.ψ r.1) a 0) := by
      rw [show phiAG (G.cd.ψ r.1) a 0 = polyToK (Fq := Fq) (Kb := Kb) a by exact Invariant.phiAG_zero (G.cd.ψ r.1) a]
      exact IsScalarTower.algebraMap_apply (RatFunc Fq) Kb Ki _
    rw [hpa, expVal_endo (SubmoduleLinear.isMorphG_phiAG (G.cd.ψ r.1) hs a), expVal_sum']
    have : ∑ j : G.Idx r.1, φ.expVal (algebraMap Kb Ki (N r.1 i j 0) * z j.1) =
        algebraMap Kb Ki (rowMap G (N r.1 i) x') := by
      unfold rowMap
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [expVal_endo (hrows i j), hez j, evalAdd_algebraMap]
    rw [this, evalAdd_algebraMap, hker i, map_zero]
  -- assemble
  rw [hrow, Finset.mul_sum]
  refine expVal_sum_eq_zero φ _ _ fun i _ => ?_
  have hmem : algebraMap Kb Ki (algebraMap (RatFunc Fq) Kb
      (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i) ∈ endDiffs φ :=
    algebraMap_mem_endDiffs_map (hC i)
  have := endDiffs_mul_kerExp hmem (show _ ∈ φ.kerExp from hrow0 i)
  have heq : polyToKi (δ * a) * (algebraMap Kb Ki (C i) *
      ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1) =
      algebraMap Kb Ki (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i) *
        (polyToKi a * ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1) := by
    have h1 : algebraMap Kb Ki (algebraMap (RatFunc Fq) Kb
        (algebraMap (Polynomial Fq) (RatFunc Fq) δ)) = polyToKi δ :=
      (IsScalarTower.algebraMap_apply (RatFunc Fq) Kb Ki _).symm
    rw [map_mul (algebraMap Kb Ki), h1, map_mul polyToKi]
    ring
  rw [heq]; exact this

/-- `k`-rational elements lie in `k_∞`. -/
theorem algebraMap_mem_kinf (f : RatFunc Fq) : algebraMap (RatFunc Fq) Ki f ∈ kinf Fq Ki :=
  Subfield.le_topologicalClosure _ ⟨f, rfl⟩

/-- **`k_∞`-independence of the periods**, for `k`-rational coefficients. -/
theorem omega_injective (P : PeriodData G Ki) (lam : Fin G.cd.ℓ)
    (u u' : Fin (G.cd.ψ lam).r → RatFunc Fq)
    (h : ∑ j, P.ω lam j * algebraMap (RatFunc Fq) Ki (u j) =
      ∑ j, P.ω lam j * algebraMap (RatFunc Fq) Ki (u' j)) : u = u' := by
  have h0 := periodBasis_kinf_independent (G.cd.ψ lam) (P.ω lam) (P.hω lam)
    (fun j => algebraMap (RatFunc Fq) Ki (u j - u' j)) (fun j => algebraMap_mem_kinf _) (by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      simpa only [mul_comm] using h)
  funext j
  have := congrFun h0 j
  simpa [sub_eq_zero] using this

/-- **Norm equivalence on one period lattice**: the minimum of `|∑ ω_j v_j|` on the unit sphere of
`k_∞^r` is positive. -/
theorem exists_norm_le_omega_one (P : PeriodData G Ki) (lam : Fin G.cd.ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : Fin (G.cd.ψ lam).r → RatFunc Fq) (j : Fin _),
      ‖algebraMap (RatFunc Fq) Ki (u j)‖ ≤
        c * ‖∑ j, P.ω lam j * algebraMap (RatFunc Fq) Ki (u j)‖ := by
  classical
  haveI : Nonempty (Fin (G.cd.ψ lam).r) := ⟨⟨0, (G.cd.ψ lam).r_pos⟩⟩
  set ι : RatFunc Fq →+* Ki := algebraMap (RatFunc Fq) Ki
  set S : Set (Fin (G.cd.ψ lam).r → Ki) :=
    {v | (∀ j, v j ∈ kinf Fq Ki ∧ ‖v j - 0‖ ≤ 1) ∧ ∃ j, ‖v j‖ = 1}
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin (G.cd.ψ lam).r =>
      {x : Ki | x ∈ kinf Fq Ki ∧ ‖x - 0‖ ≤ 1}) :=
    isCompact_univ_pi fun _ => Sec7FinitePres.isCompact_kinf_ball Fq Ki 0 1
  have hScpt : IsCompact S := by
    refine hK.of_isClosed_subset ?_ ?_
    · have hS : S = (Set.pi Set.univ fun _ : Fin (G.cd.ψ lam).r =>
          {x : Ki | x ∈ kinf Fq Ki ∧ ‖x - 0‖ ≤ 1}) ∩ ⋃ j, {v | ‖v j‖ = 1} := by
        ext v; simp [S, Set.mem_pi]
      rw [hS]
      exact hK.isClosed.inter (isClosed_iUnion_of_finite fun j =>
        isClosed_eq (continuous_norm.comp (continuous_apply j)) continuous_const)
    · intro v hv
      simpa [Set.mem_pi] using hv.1
  have hcont : Continuous fun v : Fin (G.cd.ψ lam).r → Ki => ‖∑ j, P.ω lam j * v j‖ :=
    continuous_norm.comp (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j))
  by_cases hne : S.Nonempty
  swap
  · refine ⟨1, one_pos, fun u j => ?_⟩
    obtain ⟨j₁, hj₁⟩ := Finite.exists_max (fun j => ‖ι (u j)‖)
    by_cases hμ : u j₁ = 0
    · have := hj₁ j
      rw [hμ, map_zero, norm_zero] at this
      have := norm_nonneg (∑ j, P.ω lam j * ι (u j))
      linarith
    · exfalso
      refine hne ⟨fun j => ι (u j / u j₁), fun j => ⟨algebraMap_mem_kinf _, ?_⟩, j₁, ?_⟩
      · rw [sub_zero]; dsimp only; rw [map_div₀, norm_div]
        exact div_le_one_of_le₀ (hj₁ j) (norm_nonneg _)
      · dsimp only; rw [div_self hμ, map_one, norm_one]
  obtain ⟨v₀, hv₀S, hmin⟩ := hScpt.exists_isMinOn hne hcont.continuousOn
  set m := ‖∑ j, P.ω lam j * v₀ j‖
  have hm : 0 < m := by
    rcases eq_or_lt_of_le (norm_nonneg (∑ j, P.ω lam j * v₀ j)) with h | h
    swap
    · exact h
    exfalso
    have h0 : ∑ j, P.ω lam j * v₀ j = 0 := norm_eq_zero.mp h.symm
    have := periodBasis_kinf_independent (G.cd.ψ lam) (P.ω lam) (P.hω lam) v₀
      (fun j => (hv₀S.1 j).1) (by simpa only [mul_comm] using h0)
    obtain ⟨j, hj⟩ := hv₀S.2
    rw [this] at hj
    simp at hj
  refine ⟨m⁻¹, inv_pos.mpr hm, fun u j => ?_⟩
  obtain ⟨j₁, hj₁⟩ := Finite.exists_max (fun j => ‖ι (u j)‖)
  by_cases hμ : u j₁ = 0
  · have := hj₁ j
    rw [hμ, map_zero, norm_zero] at this
    have := mul_nonneg (inv_pos.mpr hm).le (norm_nonneg (∑ j, P.ω lam j * ι (u j)))
    linarith
  have hμ0 : ι (u j₁) ≠ 0 := (map_ne_zero_iff _ ι.injective).mpr hμ
  have hμpos : 0 < ‖ι (u j₁)‖ := norm_pos_iff.mpr hμ0
  have hvS : (fun j => ι (u j / u j₁)) ∈ S := by
    refine ⟨fun j => ⟨algebraMap_mem_kinf _, ?_⟩, j₁, ?_⟩
    · rw [sub_zero]; dsimp only; rw [map_div₀, norm_div]
      exact div_le_one_of_le₀ (hj₁ j) (norm_nonneg _)
    · dsimp only; rw [div_self hμ, map_one, norm_one]
  have hmv : m ≤ ‖∑ j, P.ω lam j * ι (u j / u j₁)‖ := hmin hvS
  have hsum : ∑ j, P.ω lam j * ι (u j / u j₁) =
      (ι (u j₁))⁻¹ * ∑ j, P.ω lam j * ι (u j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_div₀]; ring
  rw [hsum, norm_mul, norm_inv] at hmv
  have h1 : m * ‖ι (u j₁)‖ ≤ ‖∑ j, P.ω lam j * ι (u j)‖ := by
    have := mul_le_mul_of_nonneg_right hmv hμpos.le
    rwa [mul_comm (‖ι (u j₁)‖⁻¹), mul_assoc, inv_mul_cancel₀ hμpos.ne', mul_one] at this
  calc ‖ι (u j)‖ ≤ ‖ι (u j₁)‖ := hj₁ j
    _ = m⁻¹ * (m * ‖ι (u j₁)‖) := by field_simp
    _ ≤ m⁻¹ * ‖∑ j, P.ω lam j * ι (u j)‖ :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hm).le

/-- **Norm equivalence on the period lattice.** -/
theorem exists_norm_le_omega (P : PeriodData G Ki) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : Fin G.cd.ℓ) (u : Fin (G.cd.ψ lam).r → RatFunc Fq) (j : Fin _),
      ‖algebraMap (RatFunc Fq) Ki (u j)‖ ≤
        c * ‖∑ j, P.ω lam j * algebraMap (RatFunc Fq) Ki (u j)‖ := by
  choose c hc hcu using fun lam => exists_norm_le_omega_one G P lam
  refine ⟨1 + ∑ lam, c lam, by
    have := Finset.sum_nonneg fun lam (_ : lam ∈ Finset.univ) => (hc lam).le
    linarith, fun lam u j => (hcu lam u j).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := Finset.single_le_sum (f := c) (fun l _ => (hc l).le) (Finset.mem_univ lam)
  linarith

/-- `[I | M'] z` is bounded by `R` for `|M'| ≤ 1`, `|z| ≤ R`. -/
theorem norm_rowEq_le (ch : Chart G) (Mp : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (hM : ∀ lam i c', ‖Mp lam i c'‖ ≤ 1) (z : Fin G.n → Ki) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ R) (r : ch.RIdx) : ‖ch.rowEq Mp z r‖ ≤ R := by
  unfold Chart.rowEq
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hz _) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun c' _ => ?_
  rw [norm_mul]
  calc ‖Mp r.1 r.2 c'‖ * ‖z c'.1.1‖ ≤ 1 * R :=
        mul_le_mul (hM _ _ _) (hz _) (norm_nonneg _) zero_le_one
    _ = R := one_mul R

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] in
/-- The height of `f = p / d`: `q^{max(deg num f, deg den f)} ≤ max(q^{deg p}, q^{deg d})`. -/
theorem pow_max_num_denom_le (d p : Polynomial Fq) (hd : d ≠ 0) (f : RatFunc Fq)
    (hf : algebraMap (Polynomial Fq) (RatFunc Fq) d * f = algebraMap (Polynomial Fq) (RatFunc Fq) p) :
    (Fintype.card Fq : ℝ) ^ max f.num.natDegree f.denom.natDegree ≤
      max ((Fintype.card Fq : ℝ) ^ p.natDegree) ((Fintype.card Fq : ℝ) ^ d.natDegree) := by
  have hq1 : (1 : ℝ) ≤ Fintype.card Fq := (ZilberPink.Infra.FFHeight.one_lt_card Fq).le
  have hd' : algebraMap (Polynomial Fq) (RatFunc Fq) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd
  have hfe : f = algebraMap (Polynomial Fq) (RatFunc Fq) p / algebraMap (Polynomial Fq) (RatFunc Fq) d := by
    rw [← hf, mul_div_cancel_left₀ _ hd']
  by_cases hp : p = 0
  · subst hp
    rw [map_zero, zero_div] at hfe
    subst hfe
    simp only [RatFunc.num_zero, RatFunc.denom_zero, Polynomial.natDegree_zero,
      Polynomial.natDegree_one, max_self, pow_zero]
    exact le_max_of_le_left (by simp)
  have hnum : f.num.natDegree ≤ p.natDegree := by
    rw [hfe]; exact Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd p hd) hp
  have hden : f.denom.natDegree ≤ d.natDegree := by
    rw [hfe]; exact Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd p d) hd
  rcases le_total f.num.natDegree f.denom.natDegree with h | h
  · rw [max_eq_right h]; exact le_max_of_le_right (pow_le_pow_right₀ hq1 hden)
  · rw [max_eq_left h]; exact le_max_of_le_left (pow_le_pow_right₀ hq1 hnum)

end

end ZilberPinkLowDim.Rigid
