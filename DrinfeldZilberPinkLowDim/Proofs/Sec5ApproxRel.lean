module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5Dirichlet
public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear
public import Mathlib.RingTheory.Norm.Transitivity
public import DrinfeldZilberPinkLowDim.Infra.EndoHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Section 5: `lem:approxrel`

Task ZL-19, label `lem:approxrel` of `ZilberPinkLowDim.Sec5Draft`.

## Finiteness of `𝓕_N`

A nonzero element `x ∈ B_λ` has `|x| ≥ 1`: its norm `N_{E/k}(x)` is integral over `A`, hence a
nonzero polynomial, and `|x| = q^{deg N(x) / [E:k]}`. Hence `B_λ` is `1`-separated in
`E_{λ,∞}`, which is proper (`einf_properSpace`), so `B_λ` meets every ball in a finite set. The
entries of a member of `𝓕_N` are in `B_λ` with `|ψ_{ij}| ≤ |Q_λ|`, and there are finitely many
splits.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5PolarProof

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## 1. Integral elements -/

section Integral

/-- The `A`-algebra structure of an intermediate field `E` of `k̄ / k`. -/
abbrev polyAlg (E : IntermediateField (RatFunc Fq) Kb) : Algebra (Polynomial Fq) E :=
  ((algebraMap (RatFunc Fq) E).comp (algebraMap (Polynomial Fq) (RatFunc Fq))).toAlgebra

theorem polyAlg_comp (E : IntermediateField (RatFunc Fq) Kb) :
    letI := polyAlg E
    E.val.toRingHom.comp (algebraMap (Polynomial Fq) E) = polyToK (Fq := Fq) (Kb := Kb) :=
  RingHom.ext fun _ => rfl

theorem isIntegral_iff_elem (E : IntermediateField (RatFunc Fq) Kb) (x : E) :
    (letI := polyAlg E; IsIntegral (Polynomial Fq) x) ↔
      (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem (x : Kb) := by
  letI := polyAlg E
  constructor
  · rintro ⟨p, hpm, hp⟩
    refine ⟨p, hpm, ?_⟩
    have := Polynomial.hom_eval₂ p (algebraMap (Polynomial Fq) E) E.val.toRingHom x
    rw [hp, map_zero, polyAlg_comp] at this
    exact this.symm
  · rintro ⟨p, hpm, hp⟩
    refine ⟨p, hpm, ?_⟩
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p (algebraMap (Polynomial Fq) E) E.val.toRingHom x
    rw [polyAlg_comp] at this
    exact this.trans hp

/-- `B_λ` is closed under subtraction. -/
theorem intE_sub (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) {x y : G.E lam}
    (hx : x ∈ intE G lam) (hy : y ∈ intE G lam) : x - y ∈ intE G lam := by
  letI := polyAlg (G.E lam)
  have hx' := (isIntegral_iff_elem _ x).mpr hx
  have hy' := (isIntegral_iff_elem _ y).mpr hy
  exact (isIntegral_iff_elem _ (x - y)).mp (hx'.sub hy')

/-- **A nonzero integral element has `|x| ≥ 1`.** -/
theorem one_le_absE_of_intE (E : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) E] {x : E}
    (hx : (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem (x : Kb)) (h0 : x ≠ 0) :
    1 ≤ absE E (x : Kb) := by
  letI := polyAlg E
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hn := Algebra.isIntegral_norm (RatFunc Fq) ((isIntegral_iff_elem E x).mpr hx)
  obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (K := RatFunc Fq)).mp hn
  have hx0 : (x : Kb) ≠ 0 := fun h => h0 (Subtype.val_injective h)
  have hmem : (x : Kb) ∈ E ∧ (x : Kb) ≠ 0 := ⟨x.2, hx0⟩
  unfold absE
  rw [dif_pos hmem]
  have hN : Algebra.norm (RatFunc Fq) (⟨(x : Kb), hmem.1⟩ : E) =
      algebraMap (Polynomial Fq) (RatFunc Fq) p := hp.symm
  rw [hN, RatFunc.intDegree_polynomial]
  apply Real.one_le_rpow (Nat.one_le_cast.mpr Fintype.card_pos)
  positivity

end Integral

/-! ## 2. Finiteness -/

section Finite

variable [IsAlgClosed Kb] (G : ProdModule Fq Kb)

theorem coeE_sub {lam : Fin G.cd.ℓ} (e c : G.E lam) : coeE G e - coeE G c = coeE G (e - c) :=
  (AbsoluteValue.Completion.coe_sub (WithAbs.toAbs _ e) (WithAbs.toAbs _ c)).symm

/-- **Elements of `B_λ` of bounded absolute value form a finite set.** -/
theorem finite_intE_ball (lam : Fin G.cd.ℓ) (R : ℝ) :
    {x : G.E lam | x ∈ intE G lam ∧ absE (G.E lam) (x : Kb) ≤ R}.Finite := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  haveI := einf_properSpace G lam
  set S := {x : G.E lam | x ∈ intE G lam ∧ absE (G.E lam) (x : Kb) ≤ R}
  have hcpt : IsCompact (Metric.closedBall (0 : Einf G lam) R) := isCompact_closedBall _ _
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hcpt.totallyBounded (1 / 2)
    (by norm_num)
  have hc : ∀ x : S, ∃ y ∈ t, coeE G x.1 ∈ Metric.ball y (1 / 2) := by
    intro x
    have hm : coeE G x.1 ∈ Metric.closedBall (0 : Einf G lam) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_coeE]; exact x.2.2
    simpa using hcov hm
  choose c hct hcb using hc
  have hinj : Function.Injective (fun x : S => (⟨c x, hct x⟩ : t)) := by
    intro x y hxy
    simp only [Subtype.mk.injEq] at hxy
    by_contra hne
    have hne' : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun h => hne (Subtype.ext h)
    have h1 := one_le_absE_of_intE (G.E lam) (intE_sub G lam x.2.1 y.2.1) hne'
    have h2 : ‖coeE G x.1 - coeE G y.1‖ < 1 := by
      have hx := hcb x
      have hy := hcb y
      rw [hxy] at hx
      rw [Metric.mem_ball] at hx hy
      calc ‖coeE G x.1 - coeE G y.1‖ = dist (coeE G x.1) (coeE G y.1) := (dist_eq_norm _ _).symm
        _ ≤ dist (coeE G x.1) (c y) + dist (coeE G y.1) (c y) := dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add hx hy
        _ = 1 := by norm_num
    rw [coeE_sub, norm_coeE] at h2
    linarith
  haveI : Finite t := ht.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

/-- `Q_λ = T^{N L / r_λ}` as an element of `E_λ` (the draft's `Sec5Draft.QE`). -/
abbrev QEp (lam : Fin G.cd.ℓ) (Nn L : ℕ) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam)
    (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r)))

/-- The set `𝓕_N` of `lem:approxrel` (the draft's `Sec5Draft.familyF`, same body). -/
def familyFP (Nn L : ℕ) :
    Set (Σ S : Fin G.cd.ℓ → ℕ, ∀ lam, Fin (S lam) → G.Idx lam → G.E lam) :=
  {P | (∃ s, IsSplit G G.cd.cls s P.1) ∧ (∀ lam a i, P.2 lam a i ∈ intE G lam) ∧
    ∀ lam, IsRegMat G (fun a i => coeE G (P.2 lam a i) / coeE G (QEp G lam Nn L))}

theorem QEp_ne_zero (lam : Fin G.cd.ℓ) (Nn L : ℕ) : QEp G lam Nn L ≠ 0 := by
  intro h
  have h' := (map_eq_zero_iff _ (algebraMap (RatFunc Fq) (G.E lam)).injective).mp h
  rw [map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))] at h'
  exact pow_ne_zero _ Polynomial.X_ne_zero h'

theorem absE_QEp_pos (lam : Fin G.cd.ℓ) (Nn L : ℕ) :
    0 < absE (G.E lam) (QEp G lam Nn L : Kb) := by
  rcases (absE_nonneg (G.E lam) (QEp G lam Nn L : Kb)).lt_or_eq with h | h
  · exact h
  · exact absurd ((absE_eq_zero_iff (G.E lam) _).mp h.symm) (QEp_ne_zero G lam Nn L)

/-- **`𝓕_N` is finite.** -/
theorem familyFP_finite (Nn L : ℕ) : (familyFP G Nn L).Finite := by
  classical
  set F : ∀ lam, Set (G.E lam) := fun lam =>
    {x | x ∈ intE G lam ∧ absE (G.E lam) (x : Kb) ≤ absE (G.E lam) (QEp G lam Nn L : Kb)}
  have hF : ∀ lam, (F lam).Finite := fun lam => finite_intE_ball G lam _
  set T : Set (Fin G.cd.ℓ → ℕ) := Set.Iic fun lam => Fintype.card (BIdx G G.cd.cls lam)
  have hT : T.Finite := Set.finite_Iic _
  have hpi : ∀ S : Fin G.cd.ℓ → ℕ, (Set.pi Set.univ fun lam : Fin G.cd.ℓ =>
      Set.pi Set.univ fun _ : Fin (S lam) => Set.pi Set.univ fun _ : G.Idx lam => F lam).Finite :=
    fun S => Set.Finite.pi fun lam => Set.Finite.pi fun _ => Set.Finite.pi fun _ => hF lam
  refine (hT.biUnion fun S _ => (hpi S).image (Sigma.mk S)).subset ?_
  rintro ⟨S, ψ⟩ ⟨⟨s, hs⟩, hint, hreg⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨S, fun lam => hs.2 lam, ψ, ?_, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro lam a i
  refine ⟨hint lam a i, ?_⟩
  have h1 := (hreg lam).1 a i
  rw [norm_div, norm_coeE, norm_coeE] at h1
  exact (div_le_one (absE_QEp_pos G lam Nn L)).mp h1

end Finite

/-! ## 3. Ultrametric estimates on `E_λ` -/

section Ultra

variable (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)

theorem absEAbv_add_le (x y : G.E lam) :
    absEAbv G lam (x + y) ≤ max (absEAbv G lam x) (absEAbv G lam y) :=
  absE_add_le G lam x y

theorem absEAbv_sum_le {ι : Type*} (s : Finset ι) (f : ι → G.E lam) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i ∈ s, absEAbv G lam (f i) ≤ ε) : absEAbv G lam (∑ i ∈ s, f i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (absEAbv_add_le G lam _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem absEAbv_prod_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → G.E lam) {ε : ℝ}
    (hε : 0 ≤ ε) (h1 : ∀ i ∈ s, absEAbv G lam (f i) ≤ 1)
    (h : ∀ i ∈ s, absEAbv G lam (f i - 1) ≤ ε) : absEAbv G lam (∏ i ∈ s, f i - 1) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hε]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have e : f i * ∏ j ∈ s, f j - 1 = f i * (∏ j ∈ s, f j - 1) + (f i - 1) := by ring
    rw [e]
    refine (absEAbv_add_le G lam _ _).trans (max_le ?_ (h i (Finset.mem_insert_self i s)))
    rw [map_mul]
    have hih := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
      (fun j hj => h j (Finset.mem_insert_of_mem hj))
    calc absEAbv G lam (f i) * absEAbv G lam (∏ j ∈ s, f j - 1)
        ≤ 1 * ε := mul_le_mul (h1 i (Finset.mem_insert_self i s)) hih
          ((absEAbv G lam).nonneg _) zero_le_one
      _ = ε := one_mul ε

theorem absEAbv_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → G.E lam)
    (h1 : ∀ i ∈ s, absEAbv G lam (f i) ≤ 1) : absEAbv G lam (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun i _ => (absEAbv G lam).nonneg _) h1

/-- `|det(D) - 1| ≤ ε` if `|D - 1| ≤ ε ≤ 1` entrywise. -/
theorem absEAbv_det_sub_one_le {k : ℕ} (D : Matrix (Fin k) (Fin k) (G.E lam)) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hD : ∀ a b, absEAbv G lam (D a b - (1 : Matrix _ _ _) a b) ≤ ε) :
    absEAbv G lam (D.det - 1) ≤ ε := by
  classical
  have hD1 : ∀ a b, absEAbv G lam (D a b) ≤ 1 := by
    intro a b
    have e : D a b = (D a b - (1 : Matrix _ _ _) a b) + (1 : Matrix (Fin k) (Fin k) _) a b := by
      ring
    rw [e]
    refine (absEAbv_add_le G lam _ _).trans (max_le ((hD a b).trans hε1) ?_)
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  rw [Matrix.det_apply]
  have e : ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, D (σ i) i - 1 =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i, D (σ i) i -
        if σ = 1 then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (1 : Equiv.Perm (Fin k))]
    simp
  rw [e]
  refine absEAbv_sum_le G lam _ _ hε fun σ _ => ?_
  by_cases hσ : σ = 1
  · subst hσ
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply, if_true]
    refine absEAbv_prod_sub_one_le G lam _ _ hε (fun i _ => hD1 i i) fun i _ => ?_
    have := hD i i
    rwa [Matrix.one_apply_eq] at this
  · rw [if_neg hσ, sub_zero]
    have hsm : ∀ x : G.E lam, absEAbv G lam (Equiv.Perm.sign σ • x) = absEAbv G lam x := by
      intro x
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsm]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push_neg at h
      exact hσ (Equiv.ext h)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
    have h1 : absEAbv G lam (D (σ i) i) ≤ ε := by
      simpa [Matrix.one_apply_ne hi] using hD (σ i) i
    calc absEAbv G lam (D (σ i) i) * absEAbv G lam (∏ j ∈ Finset.univ.erase i, D (σ j) j)
        ≤ ε * 1 := mul_le_mul h1 (absEAbv_prod_le_one G lam _ _ fun j _ => hD1 _ _)
          ((absEAbv G lam).nonneg _) hε
      _ = ε := mul_one ε

/-- `|x| = 1` if `|x - 1| < 1`. -/
theorem absEAbv_eq_one_of_sub_one_lt {x : G.E lam} (h : absEAbv G lam (x - 1) < 1) :
    absEAbv G lam x = 1 := by
  apply le_antisymm
  · have e : x = (x - 1) + 1 := by ring
    rw [e]
    exact (absEAbv_add_le G lam _ _).trans (max_le h.le (by simp))
  · have e : (1 : G.E lam) = x + -(x - 1) := by ring
    have h2 := absEAbv_add_le G lam x (-(x - 1))
    rw [← e, map_one, AbsoluteValue.map_neg] at h2
    rcases le_max_iff.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.mpr h)

end Ultra

/-! ## 4. Existence of approximate relations -/

section Exist

/-- A split below a given family: if `s ≤ ∑ f`, there is `g ≤ f` with `∑ g = s`. -/
theorem exists_le_sum_eq {ℓ : ℕ} (f : Fin ℓ → ℕ) {s : ℕ} (hs : s ≤ ∑ l, f l) :
    ∃ g : Fin ℓ → ℕ, (∀ l, g l ≤ f l) ∧ ∑ l, g l = s := by
  classical
  induction s with
  | zero => exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ s ih =>
    obtain ⟨g, hgf, hgs⟩ := ih (Nat.le_of_succ_le hs)
    have : ∃ l, g l < f l := by
      by_contra h
      push_neg at h
      have : ∑ l, f l ≤ ∑ l, g l := Finset.sum_le_sum fun l _ => h l
      omega
    obtain ⟨l, hl⟩ := this
    refine ⟨Function.update g l (g l + 1), fun l' => ?_, ?_⟩
    · by_cases h : l' = l
      · subst h; simp; omega
      · simp [h, hgf l']
    · rw [Finset.sum_update_of_mem (Finset.mem_univ l)]
      have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ l) g
      omega

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-- `k ≤ s_λ(y)` independent rows over `E_λ` in `R_{y,λ} ⊗ E_λ`. -/
theorem exists_relRows (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) {k : ℕ}
    (hk : k ≤ sDeg G Kb lam y) :
    ∃ ψ0 : Fin k → G.Idx lam → G.E lam, LinearIndependent (G.E lam) ψ0 ∧
      ∀ a, (fun i => (ψ0 a i : Kb)) ∈ Submodule.span (G.E lam) (torsRel G Kb lam y) := by
  classical
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  let ι0 : (G.Idx lam → G.E lam) →ₗ[G.E lam] (G.Idx lam → Kb) :=
    { toFun := fun v i => (v i : Kb)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun r v => by ext i; simp [Algebra.smul_def] }
  have hle : Submodule.span (G.E lam) (torsRel G Kb lam y) ≤ LinearMap.range ι0 := by
    rw [Submodule.span_le]
    rintro c ⟨b, hb, rfl, -⟩
    exact ⟨fun j => ⟨b j 0, IntermediateField.subset_adjoin _ _ ⟨b j, hb j, rfl⟩⟩, rfl⟩
  choose w hw using fun a => hle (f a).2
  refine ⟨w, ?_, fun a => ?_⟩
  · apply LinearIndependent.of_comp ι0
    have : ι0 ∘ w = Submodule.subtype _ ∘ f := funext fun a => hw a
    rw [this]
    exact hf.map' _ (Submodule.ker_subtype _)
  · have := (f a).2
    rw [← hw a] at this
    exact this

/-- **Cramer normalization.** Independent rows `ψ_0` have a row-equivalent matrix `M = α ψ_0` with
entries of absolute value at most `1` and an identity minor (`α` the inverse of a maximal minor of
largest absolute value). -/
theorem exists_normalized_rows {lam : Fin G.cd.ℓ} {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ0 : Fin k → ι → G.E lam) (h : LinearIndependent (G.E lam) ψ0) :
    ∃ M : Fin k → ι → G.E lam, (∀ a, M a ∈ Submodule.span (G.E lam) (Set.range ψ0)) ∧
      (∀ a i, absE (G.E lam) (M a i : Kb) ≤ 1) ∧
      ∃ e : Fin k ↪ ι, ∀ a b, M a (e b) = if a = b then 1 else 0 := by
  classical
  set A0 : Matrix (Fin k) ι (G.E lam) := Matrix.of ψ0 with hA0
  -- the columns of `ψ_0` span `E^k`
  have hspan : Submodule.span (G.E lam) (Set.range A0.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    have hr : Set.range A0.row = Set.range ψ0 := rfl
    rw [hr, finrank_span_eq_card h]
    simp
  obtain ⟨bs, hbsub, hbspan, hbli⟩ := exists_linearIndependent (G.E lam) (Set.range A0.col)
  rw [hspan] at hbspan
  haveI : Fintype bs := ((Set.finite_range _).subset hbsub).fintype
  have hcard : Fintype.card bs = k := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan]))
    simpa using this.symm
  have hpre : ∀ x : bs, ∃ i, A0.col i = x := fun x => hbsub x.2
  choose pre hpre using hpre
  have hpre_inj : Function.Injective pre := by
    intro x x' hxx'
    apply Subtype.ext
    rw [← hpre x, ← hpre x', hxx']
  let eq := Fintype.equivFinOfCardEq hcard
  let e0 : Fin k ↪ ι := ⟨fun j => pre (eq.symm j), hpre_inj.comp eq.symm.injective⟩
  let minor : (Fin k ↪ ι) → Matrix (Fin k) (Fin k) (G.E lam) := fun e => Matrix.of fun r c => ψ0 r (e c)
  have hminor0 : (minor e0).det ≠ 0 := by
    have hli : LinearIndependent (G.E lam) (minor e0).col := by
      have : (minor e0).col = fun j => ((eq.symm j : bs) : Fin k → G.E lam) := by
        funext j
        rw [← hpre (eq.symm j)]
        rfl
      rw [this]
      exact hbli.comp _ eq.symm.injective
    exact ((Matrix.linearIndependent_col_iff_isUnit.mp hli).map Matrix.detMonoidHom).ne_zero
  haveI : Nonempty (Fin k ↪ ι) := ⟨e0⟩
  obtain ⟨e, he⟩ := Finite.exists_max fun e : Fin k ↪ ι => absEAbv G lam (minor e).det
  set A := minor e with hA
  have hAdet : A.det ≠ 0 := by
    intro h0
    have := he e0
    rw [h0, map_zero] at this
    exact hminor0 ((absEAbv G lam).eq_zero.mp (le_antisymm this ((absEAbv G lam).nonneg _)))
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hAdet
  set Mm : Matrix (Fin k) ι (G.E lam) := A⁻¹ * A0 with hMm
  refine ⟨fun a i => Mm a i, fun a => ?_, fun a i => ?_, e, fun a b => ?_⟩
  · have : (fun i => Mm a i) = ∑ c, A⁻¹ a c • ψ0 c := by
      ext i; simp [hMm, Matrix.mul_apply, A0]
    show (fun i => Mm a i) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  · -- Cramer's rule
    change absEAbv G lam (Mm a i) ≤ 1
    have e1 : Mm a i = (A.det)⁻¹ * (A.updateCol a fun r => ψ0 r i).det := by
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hMm, Matrix.mul_apply,
        Matrix.inv_def, Ring.inverse_eq_inv']
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, A0]
    rw [e1, map_mul, map_inv₀]
    have hpos : 0 < absEAbv G lam A.det := (absEAbv G lam).pos hAdet
    rw [inv_mul_le_iff₀ hpos, mul_one]
    by_cases hinj : Function.Injective (Function.update (⇑e) a i)
    · have : A.updateCol a (fun r => ψ0 r i) = minor ⟨_, hinj⟩ := by
        ext r c
        by_cases hc : c = a
        · subst hc; simp [minor]
        · simp [Matrix.updateCol_apply, hc, minor, A, Function.update_of_ne hc]
      rw [this]
      exact he _
    · obtain ⟨c1, c2, h12, hne⟩ : ∃ c1 c2, Function.update (⇑e) a i c1 =
          Function.update (⇑e) a i c2 ∧ c1 ≠ c2 := by
        by_contra hcon
        push_neg at hcon
        exact hinj fun c1 c2 h => hcon c1 c2 h
      have h0 : (A.updateCol a fun r => ψ0 r i).det = 0 := by
        apply Matrix.det_zero_of_column_eq hne
        intro r
        have key : ∀ c, (A.updateCol a fun r => ψ0 r i) r c = ψ0 r (Function.update (⇑e) a i c) := by
          intro c
          by_cases hc : c = a
          · subst hc; simp
          · simp [Matrix.updateCol_apply, hc, A, minor, Function.update_of_ne hc]
        rw [key, key, h12]
      rw [h0, map_zero]
      exact (absEAbv G lam).nonneg _
  · have : Mm a (e b) = (A⁻¹ * A) a b := by
      simp [hMm, Matrix.mul_apply, A0, A, minor]
    show Mm a (e b) = _
    rw [this, Matrix.nonsing_inv_mul _ hAunit, Matrix.one_apply]

/-- **Regularity of the approximation**: if `|Q M - c| ≤ ρ < |Q|`, then `c / Q ∈ Reg`. -/
theorem isRegMat_of_approx {lam : Fin G.cd.ℓ} {k : ℕ} {ι : Type} [Fintype ι]
    (M : Fin k → ι → G.E lam) (hM : ∀ a i, absE (G.E lam) (M a i : Kb) ≤ 1) (e : Fin k ↪ ι)
    (he : ∀ a b, M a (e b) = if a = b then 1 else 0) (Q : G.E lam) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hQ : ρ < absE (G.E lam) (Q : Kb)) (c : Fin k → ι → G.E lam)
    (hc : ∀ a i, absE (G.E lam) ((Q * M a i - c a i : G.E lam) : Kb) ≤ ρ) :
    IsRegMat G (fun a i => coeE G (c a i) / coeE G Q) := by
  classical
  have hQ0 : 0 < absEAbv G lam Q := lt_of_le_of_lt hρ hQ
  have hQne : Q ≠ 0 := fun h => by rw [h, map_zero] at hQ0; exact lt_irrefl _ hQ0
  have hnorm : ∀ x : G.E lam, ‖coeE G x / coeE G Q‖ = absEAbv G lam (x / Q) := by
    intro x; rw [norm_div, norm_coeE, norm_coeE, map_div₀]; rfl
  have hdiff : ∀ a i, absEAbv G lam (c a i / Q - M a i) ≤ ρ / absEAbv G lam Q := by
    intro a i
    have e1 : c a i / Q - M a i = -(Q * M a i - c a i) / Q := by field_simp; ring
    rw [e1, map_div₀, AbsoluteValue.map_neg]
    exact div_le_div_of_nonneg_right (hc a i) hQ0.le
  have hε1 : ρ / absEAbv G lam Q < 1 := (div_lt_one hQ0).mpr hQ
  refine ⟨fun a i => ?_, e, ?_⟩
  · rw [hnorm]
    have e1 : c a i / Q = (c a i / Q - M a i) + M a i := by ring
    rw [e1]
    exact (absEAbv_add_le G lam _ _).trans (max_le ((hdiff a i).trans hε1.le) (hM a i))
  · set D : Matrix (Fin k) (Fin k) (G.E lam) := Matrix.of fun a b => c a (e b) / Q with hD
    have hmat : (Matrix.of fun a b => coeE G (c a (e b)) / coeE G Q) =
        (coeEHom G lam).mapMatrix D := by
      ext a b
      show _ = coeEHom G lam (c a (e b) / Q)
      rw [map_div₀]; rfl
    rw [hmat, ← RingHom.map_det]
    change ‖coeE G D.det‖ = 1
    rw [norm_coeE]
    change absEAbv G lam D.det = 1
    apply absEAbv_eq_one_of_sub_one_lt
    refine lt_of_le_of_lt (absEAbv_det_sub_one_le G lam D (div_nonneg hρ hQ0.le) hε1.le
      fun a b => ?_) hε1
    have h1 : (1 : Matrix (Fin k) (Fin k) (G.E lam)) a b = M a (e b) := by
      rw [he, Matrix.one_apply]
    rw [h1]
    exact hdiff a (e b)

/-- `f_c(y) = ∑_j ψ_{c_j}(y_j)` for a row with entries in `R_λ`. -/
theorem rowEvalB_eq_sum (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb)
    (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls c y = ∑ j, evalAdd (Fintype.card Fq) (endoOf G lam (c j)) (y j.1) := by
  unfold rowEvalB rowPolyB
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_finsum _ (endoOf_support_finite G lam (hc j) j.1)]
  unfold evalAdd
  refine finsum_congr fun e => ?_
  simp

/-- **Height under an endomorphism** (open): `ĥ(b(z)) ≤ |∂b|^r ĥ(z)`. This is the functional
equation `ĥ(b(z)) = q^{deg_τ b} ĥ(z)` (uniqueness of the canonical height, `b` commutes with
`ψ_T`) together with `q^{deg_τ b} = |∂b|^r` (`deg_τ` is a valuation on `End ψ ⊆ E` extending `r`
times the degree of `A`, and `∞` has a unique place above it in `E`). -/
theorem canHeight_evalAdd_endo_le (lam : Fin G.cd.ℓ) {b : ℕ → Kb}
    (hb : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b) (z : Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (evalAdd (Fintype.card Fq) b z) ≤
      absE (G.E lam) (b 0) ^ (G.cd.ψ lam).r *
        ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) z := by
  classical
  by_cases h0 : b 0 = 0
  · have hb0 : b = 0 := funext fun n => morph_eq_zero_of_diff _ hb h0 n
    have hz : evalAdd (Fintype.card Fq) b z = 0 := by simp [hb0, evalAdd]
    rw [hz, ZilberPink.Infra.FFHeight.canHeight_zero]
    exact mul_nonneg (pow_nonneg (absE_nonneg _ _) _)
      (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
  obtain ⟨N, hN⟩ := hb.2.2.1
  set e := Nat.findGreatest (fun i => b i ≠ 0) N with he_def
  have he : b e ≠ 0 := Nat.findGreatest_spec (P := fun i => b i ≠ 0) (Nat.zero_le N) h0
  have htop : ∀ i, e < i → b i = 0 := by
    intro i hi
    by_cases hiN : i ≤ N
    · by_contra hne
      exact Nat.findGreatest_is_greatest (P := fun i => b i ≠ 0) hi hiN hne
    · exact hN i (by omega)
  rw [Infra.EndoHeight.canHeight_evalAdd_endo _ hb htop he]
  exact mul_le_mul_of_nonneg_right (Infra.EndoHeight.card_pow_le_absE_pow _ hb htop he)
    (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)

/-- `ψ_{a x} = ψ_a ∘ ψ_x` for `a ∈ A`, `x ∈ R_λ`. -/
theorem endoOf_polySmul (lam : Fin G.cd.ℓ) (a : Polynomial Fq) {x : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    polyToK a * x ∈ endDiffs (G.cd.ψ lam) ∧
      endoOf G lam (polyToK a * x) =
        addCompG (Fintype.card Fq) (phiAG (G.cd.ψ lam) a) (endoOf G lam x) := by
  have hs := endoOf_spec G lam hx
  have hP := WeakZilberPink.SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) (G.cd.ψ_s lam) a
  have hcomp := isMorphG_comp_any hs.1 hP
  have h0 : addCompG (Fintype.card Fq) (phiAG (G.cd.ψ lam) a) (endoOf G lam x) 0 =
      polyToK a * x := by
    simp only [addCompG, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Nat.sub_self, hs.2]
    rw [show phiAG (G.cd.ψ lam) a 0 = polyToK a from
      WeakZilberPink.Invariant.phiAG_zero (G.cd.ψ lam) a]
  have hmem : polyToK a * x ∈ endDiffs (G.cd.ψ lam) := ⟨_, hcomp, h0⟩
  exact ⟨hmem, endo_eq_of_diff' (endoOf_spec G lam hmem).1 hcomp
    (by rw [(endoOf_spec G lam hmem).2, h0])⟩

/-- `f_{a c} = ψ_a ∘ f_c` for `a ∈ A`. -/
theorem rowEvalB_polySmul (lam : Fin G.cd.ℓ) (a : Polynomial Fq) (c : G.Idx lam → Kb)
    (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (fun i => polyToK a * c i) y =
      ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) a (rowEvalB G G.cd.cls c y) := by
  have hac : ∀ i, polyToK a * c i ∈ endDiffs (G.cd.ψ lam) :=
    fun i => (endoOf_polySmul G lam a (hc i)).1
  rw [rowEvalB_eq_sum G lam _ hac, rowEvalB_eq_sum G lam _ hc]
  have hP := WeakZilberPink.SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) (G.cd.ψ_s lam) a
  let F : Kb →+ Kb :=
    { toFun := ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) a
      map_zero' := ZilberPink.Infra.FFHeight.phiEval_zero (G.cd.ψ lam) a
      map_add' := ZilberPink.Infra.FFHeight.phiEval_add (G.cd.ψ lam) a }
  change _ = F _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(endoOf_polySmul G lam a (hc j)).2]
  obtain ⟨A, hA⟩ := hP.2.2.1
  obtain ⟨B, hB⟩ := (endoOf_spec G lam (hc j)).1.2.2.1
  exact evalAdd_addCompG_K hA hB _

/-- `ψ_{d x} = ψ_d ∘ ψ_x` for `d, x ∈ R_λ`. -/
theorem endoOf_mul (lam : Fin G.cd.ℓ) {d x : Kb} (hd : d ∈ endDiffs (G.cd.ψ lam))
    (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    d * x ∈ endDiffs (G.cd.ψ lam) ∧
      endoOf G lam (d * x) = addCompG (Fintype.card Fq) (endoOf G lam d) (endoOf G lam x) := by
  have hs := endoOf_spec G lam hx
  have hds := endoOf_spec G lam hd
  have hcomp := isMorphG_comp_any hs.1 hds.1
  have h0 : addCompG (Fintype.card Fq) (endoOf G lam d) (endoOf G lam x) 0 = d * x := by
    simp only [addCompG, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Nat.sub_self, hs.2, hds.2]
  have hmem : d * x ∈ endDiffs (G.cd.ψ lam) := ⟨_, hcomp, h0⟩
  exact ⟨hmem, endo_eq_of_diff' (endoOf_spec G lam hmem).1 hcomp
    (by rw [(endoOf_spec G lam hmem).2, h0])⟩

/-- `f_{d c} = ψ_d ∘ f_c` for `d ∈ R_λ`. -/
theorem rowEvalB_endSmul (lam : Fin G.cd.ℓ) {d : Kb} (hd : d ∈ endDiffs (G.cd.ψ lam))
    (c : G.Idx lam → Kb) (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (fun i => d * c i) y =
      evalAdd (Fintype.card Fq) (endoOf G lam d) (rowEvalB G G.cd.cls c y) := by
  have hdc : ∀ i, d * c i ∈ endDiffs (G.cd.ψ lam) := fun i => (endoOf_mul G lam hd (hc i)).1
  rw [rowEvalB_eq_sum G lam _ hdc, rowEvalB_eq_sum G lam _ hc]
  have hds := (endoOf_spec G lam hd).1
  let F : Kb →+ Kb :=
    { toFun := evalAdd (Fintype.card Fq) (endoOf G lam d)
      map_zero' := Infra.EndoDegree.evalAdd_endo_zero _ hds
      map_add' := Infra.EndoDegree.evalAdd_endo_add _ hds }
  change _ = F _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(endoOf_mul G lam hd (hc j)).2]
  obtain ⟨A, hA⟩ := hds.2.2.1
  obtain ⟨B, hB⟩ := (endoOf_spec G lam (hc j)).1.2.2.1
  exact evalAdd_addCompG_K hA hB _

/-- `f_{ι(b)}(y) = f_b(y)` for a row `b`. -/
theorem rowEvalB_rowDiff (lam : Fin G.cd.ℓ) (b : G.Idx lam → ℕ → Kb) (hb : IsRow G lam b)
    (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (rowDiff G b) y = rowMap G b y := by
  have hmem : ∀ i, rowDiff G b i ∈ endDiffs (G.cd.ψ lam) := fun i => ⟨b i, hb i, rfl⟩
  rw [rowEvalB_eq_sum G lam _ hmem]
  unfold rowMap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [endo_eq_of_diff' (endoOf_spec G lam (hmem j)).1 (hb j)
    (by rw [(endoOf_spec G lam (hmem j)).2]; rfl)]

/-- An integral row of `R_{y,λ} ⊗ E_λ` gives a torsion point (open: clear the `E_λ`-coefficients
by some `b ∈ A`, then `f_{b w}(y) = ψ_b(f_w(y))` is a `B_λ`-combination of torsion points). -/
theorem torsion_of_mem_span (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb)
    (w : G.Idx lam → Kb) (hw : ∀ i, w i ∈ endDiffs (G.cd.ψ lam))
    (hspan : w ∈ Submodule.span (G.E lam) (torsRel G Kb lam y)) :
    ∃ b : Polynomial Fq, b ≠ 0 ∧
      ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) b (rowEvalB G G.cd.cls w y) = 0 := by
  classical
  set ψ := G.cd.ψ lam with hψ
  have hmul := fun (a b : Polynomial Fq) (z : Kb) =>
    ZilberPink.Infra.evalAdd_phiAG_mul (φ := ψ) (Ω := Kb) a b z
  have hzero := fun (a : Polynomial Fq) =>
    ZilberPink.Infra.evalAdd_phiAG_zero (φ := ψ) (Ω := Kb) a
  -- the property, closed under the span
  let P : (G.Idx lam → Kb) → Prop := fun v => ∃ a : Polynomial Fq, a ≠ 0 ∧
    (∀ i, polyToK a * v i ∈ endDiffs ψ) ∧ ∃ c : Polynomial Fq, c ≠ 0 ∧
      ZilberPink.Infra.FFHeight.phiEval ψ c (rowEvalB G G.cd.cls (fun i => polyToK a * v i) y) = 0
  have key : P w := by
    refine Submodule.span_induction (p := fun v _ => P v) ?_ ?_ ?_ ?_ hspan
    · rintro v ⟨b, hbrow, rfl, c, hc0, hc⟩
      refine ⟨1, one_ne_zero, fun i => ?_, c, hc0, ?_⟩
      · rw [map_one, one_mul]; exact ⟨b i, hbrow i, rfl⟩
      · have e : (fun i => polyToK (1 : Polynomial Fq) * rowDiff G b i) = rowDiff G b := by
          funext i; rw [map_one, one_mul]
        rw [e, rowEvalB_rowDiff G lam b hbrow y]
        exact hc
    · have e : (fun i => polyToK (1 : Polynomial Fq) * (0 : G.Idx lam → Kb) i) =
          fun i => polyToK (0 : Polynomial Fq) * w i := by
        funext i; simp
      refine ⟨1, one_ne_zero, fun i => ?_, 1, one_ne_zero, ?_⟩
      · rw [show polyToK (1 : Polynomial Fq) * (0 : G.Idx lam → Kb) i =
          polyToK (0 : Polynomial Fq) * w i from congrFun e i]
        exact (endoOf_polySmul G lam 0 (hw i)).1
      · rw [e, rowEvalB_polySmul G lam 0 w hw y]
        show evalAdd (Fintype.card Fq) (phiAG ψ 1) (evalAdd (Fintype.card Fq) (phiAG ψ 0) _) = 0
        rw [ZilberPink.Infra.evalAdd_phiAG_zero_left, hzero]
    · rintro v v' - - ⟨a, ha, hm, c, hc0, hc⟩ ⟨a', ha', hm', c', hc0', hc'⟩
      have hu : ∀ i, polyToK a' * (polyToK a * v i) ∈ endDiffs ψ := fun i =>
        (endoOf_polySmul G lam a' (hm i)).1
      have hu' : ∀ i, polyToK a * (polyToK a' * v' i) ∈ endDiffs ψ := fun i =>
        (endoOf_polySmul G lam a (hm' i)).1
      have e : (fun i => polyToK (a * a') * (v + v') i) =
          (fun i => polyToK a' * (polyToK a * v i)) +
            fun i => polyToK a * (polyToK a' * v' i) := by
        funext i; simp only [Pi.add_apply, map_mul]; ring
      refine ⟨a * a', mul_ne_zero ha ha', fun i => ?_, c * c', mul_ne_zero hc0 hc0', ?_⟩
      · rw [congrFun e i]
        exact ⟨_, isMorphG_add (endoOf_spec G lam (hu i)).1 (endoOf_spec G lam (hu' i)).1, by
          simp [(endoOf_spec G lam (hu i)).2, (endoOf_spec G lam (hu' i)).2]⟩
      · have hsplit : rowEvalB G G.cd.cls (fun i => polyToK (a * a') * (v + v') i) y =
            ZilberPink.Infra.FFHeight.phiEval ψ a'
              (rowEvalB G G.cd.cls (fun i => polyToK a * v i) y) +
            ZilberPink.Infra.FFHeight.phiEval ψ a
              (rowEvalB G G.cd.cls (fun i => polyToK a' * v' i) y) := by
          unfold rowEvalB
          rw [e, rowPolyB_add G G.cd.cls _ _ hu hu', map_add]
          rw [← rowEvalB, ← rowEvalB, rowEvalB_polySmul G lam a' _ hm y,
            rowEvalB_polySmul G lam a _ hm' y]
          rfl
        rw [hsplit, ZilberPink.Infra.FFHeight.phiEval_add]
        show evalAdd _ (phiAG ψ (c * c')) (evalAdd _ (phiAG ψ a') _) +
          evalAdd _ (phiAG ψ (c * c')) (evalAdd _ (phiAG ψ a) _) = 0
        rw [← hmul, ← hmul, show c * c' * a' = (c' * a') * c by ring,
          show c * c' * a = (c * a) * c' by ring, hmul, hmul (c * a)]
        have h1 : evalAdd (Fintype.card Fq) (phiAG ψ c)
            (rowEvalB G G.cd.cls (fun i => polyToK a * v i) y) = 0 := hc
        have h2 : evalAdd (Fintype.card Fq) (phiAG ψ c')
            (rowEvalB G G.cd.cls (fun i => polyToK a' * v' i) y) = 0 := hc'
        rw [h1, h2, hzero, hzero, add_zero]
    · rintro e v - ⟨a, ha, hm, c, hc0, hc⟩
      haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
        endField_finiteDimensional_rel ψ (G.cd.ψ_s lam)
      letI := polyAlg (G.E lam)
      haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      obtain ⟨α, hα0, hα⟩ :=
        exists_integral_multiples (Polynomial Fq) (RatFunc Fq) ({e} : Finset (G.E lam))
      have hint := (isIntegral_iff_elem _ (algebraMap (Polynomial Fq) (G.E lam) α * e)).mp (by
        rw [← Algebra.smul_def]; exact hα e (Finset.mem_singleton_self e))
      have hd : polyToK α * (e : Kb) ∈ endDiffs ψ := hmax lam _ (algebraMap (Polynomial Fq)
        (G.E lam) α * e).2 hint
      have e1 : (fun i => polyToK (α * a) * (e • v) i) =
          fun i => (polyToK α * (e : Kb)) * (polyToK a * v i) := by
        funext i
        simp only [Pi.smul_apply, map_mul]
        rw [show e • v i = (e : Kb) * v i from rfl]
        ring
      refine ⟨α * a, mul_ne_zero hα0 ha, fun i => ?_, c, hc0, ?_⟩
      · rw [congrFun e1 i]; exact (endoOf_mul G lam hd (hm i)).1
      · rw [e1, rowEvalB_endSmul G lam hd _ hm y]
        show evalAdd _ (phiAG ψ c) _ = 0
        rw [← Infra.EndoHeight.evalAdd_endo_comm_phiAG ψ (endoOf_spec G lam hd).1]
        have h1 : evalAdd (Fintype.card Fq) (phiAG ψ c)
            (rowEvalB G G.cd.cls (fun i => polyToK a * v i) y) = 0 := hc
        rw [h1]
        exact Infra.EndoDegree.evalAdd_endo_zero _ (endoOf_spec G lam hd).1
  obtain ⟨a, ha, -, c, hc0, hc⟩ := key
  refine ⟨c * a, mul_ne_zero hc0 ha, ?_⟩
  rw [rowEvalB_polySmul G lam a w hw y] at hc
  show evalAdd _ (phiAG ψ (c * a)) _ = 0
  rw [hmul]
  exact hc

theorem canHeight_eq_zero_of_torsion (lam : Fin G.cd.ℓ) {t : Kb} {b : Polynomial Fq}
    (hb : b ≠ 0) (ht : ZilberPink.Infra.FFHeight.phiEval (G.cd.ψ lam) b t = 0) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) t = 0 := by
  have h := ZilberPink.Infra.FFHeight.canHeight_phi (G.cd.ψ lam) hb t
  rw [ht, ZilberPink.Infra.FFHeight.canHeight_zero] at h
  have hq : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ ((G.cd.ψ lam).r * b.natDegree) := by
    have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
    positivity
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · exact absurd h1 hq.ne'
  · exact h1

/-- **Height of an approximate relation**: an integral row `c` within `ρ` of a row `u` of
`R_{y,λ} ⊗ E_λ` has `ĥ(f_c(y)) ≤ ρ^{r_λ} ĥ(y)`. -/
theorem canHeight_rowEvalB_le (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (y : Fin G.n → Kb) (c u : G.Idx lam → G.E lam) (hc : ∀ i, c i ∈ intE G lam)
    (hu : (fun i => (u i : Kb)) ∈ Submodule.span (G.E lam) (torsRel G Kb lam y)) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hcu : ∀ i, absE (G.E lam) ((u i - c i : G.E lam) : Kb) ≤ ρ) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
        (rowEvalB G G.cd.cls (fun i => (c i : Kb)) y) ≤ ρ ^ (G.cd.ψ lam).r * hhat G y := by
  classical
  set ψ := G.cd.ψ lam with hψ
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel ψ (G.cd.ψ_s lam)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a, ha0, ha⟩ :=
    exists_integral_multiples (Polynomial Fq) (RatFunc Fq) (Finset.univ.image u)
  set α : G.E lam := algebraMap (Polynomial Fq) (G.E lam) a with hα
  have hαK : (α : Kb) = polyToK a := rfl
  have hmaxl := hmax lam
  have hEnd : ∀ x : G.E lam, x ∈ intE G lam → (x : Kb) ∈ endDiffs ψ := fun x hx =>
    hmaxl _ x.2 hx
  have hau : ∀ i, α * u i ∈ intE G lam := fun i =>
    (isIntegral_iff_elem _ _).mp (by
      rw [hα, ← Algebra.smul_def]
      exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hac : ∀ i, α * c i ∈ intE G lam := fun i =>
    (isIntegral_iff_elem _ _).mp (isIntegral_algebraMap.mul ((isIntegral_iff_elem _ _).mpr (hc i)))
  set d : G.Idx lam → G.E lam := fun i => α * u i - α * c i with hd
  have hdint : ∀ i, d i ∈ intE G lam := fun i => intE_sub G lam (hau i) (hac i)
  set X := rowEvalB G G.cd.cls (fun i => (c i : Kb)) y with hX
  -- `ψ_a(X) = t - f_d(y)` with `t` torsion
  have hL3 : rowEvalB G G.cd.cls (fun i => ((α * c i : G.E lam) : Kb)) y =
      ZilberPink.Infra.FFHeight.phiEval ψ a X :=
    rowEvalB_polySmul G lam a _ (fun i => hEnd _ (hc i)) y
  have hadd : rowEvalB G G.cd.cls (fun i => ((α * u i : G.E lam) : Kb)) y =
      rowEvalB G G.cd.cls (fun i => ((α * c i : G.E lam) : Kb)) y +
        rowEvalB G G.cd.cls (fun i => ((d i : G.E lam) : Kb)) y := by
    have e : (fun i => ((α * u i : G.E lam) : Kb)) =
        (fun i => ((α * c i : G.E lam) : Kb)) + fun i => ((d i : G.E lam) : Kb) := by
      ext i; simp [hd]
    unfold rowEvalB
    rw [e, rowPolyB_add G G.cd.cls _ _ (fun i => hEnd _ (hac i)) (fun i => hEnd _ (hdint i)),
      map_add]
  obtain ⟨b, hb0, hbt⟩ := torsion_of_mem_span G hmax lam y
    (fun i => ((α * u i : G.E lam) : Kb)) (fun i => hEnd _ (hau i)) (by
      have : (fun i => ((α * u i : G.E lam) : Kb)) = α • fun i => (u i : Kb) := by
        ext i; simp [Algebra.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ hu)
  have ht0 := canHeight_eq_zero_of_torsion G lam hb0 hbt
  set t := rowEvalB G G.cd.cls (fun i => ((α * u i : G.E lam) : Kb)) y with ht
  set Y := rowEvalB G G.cd.cls (fun i => ((d i : G.E lam) : Kb)) y with hY
  have hphi : ZilberPink.Infra.FFHeight.phiEval ψ a X = t - Y := by
    rw [← hL3, hadd]; ring
  -- `ĥ(f_d(y)) ≤ |a|^r ρ^r ĥ(y)`
  have hqa : absE (G.E lam) (α : Kb) = (Fintype.card Fq : ℝ) ^ a.natDegree := by
    have hne : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha0
    change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
    rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, zpow_natCast]
  have hdabs : ∀ i, absE (G.E lam) (d i : Kb) ≤ (Fintype.card Fq : ℝ) ^ a.natDegree * ρ := by
    intro i
    have e : d i = α * (u i - c i) := by simp only [hd]; ring
    rw [e]
    change absEAbv G lam (α * (u i - c i)) ≤ _
    rw [map_mul]
    change absE (G.E lam) (α : Kb) * absE (G.E lam) ((u i - c i : G.E lam) : Kb) ≤ _
    rw [hqa]
    exact mul_le_mul_of_nonneg_left (hcu i) (by positivity)
  have hY : ZilberPink.Infra.FFHeight.canHeight ψ Y ≤
      ((Fintype.card Fq : ℝ) ^ a.natDegree * ρ) ^ ψ.r * hhat G y := by
    rw [hY, rowEvalB_eq_sum G lam _ (fun i => hEnd _ (hdint i))]
    refine (ZilberPink.Infra.FFHeight.canHeight_sum_le ψ _ _).trans ?_
    have hterm : ∀ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight ψ
        (evalAdd (Fintype.card Fq) (endoOf G lam ((d j : G.E lam) : Kb)) (y j.1)) ≤
        ((Fintype.card Fq : ℝ) ^ a.natDegree * ρ) ^ ψ.r *
          ZilberPink.Infra.FFHeight.canHeight (G.φ j.1) (y j.1) := by
      intro j
      have hspec := endoOf_spec G lam (hEnd _ (hdint j))
      refine (canHeight_evalAdd_endo_le G lam hspec.1 (y j.1)).trans ?_
      rw [hspec.2, hG.2 j.1, j.2]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (absE_nonneg _ _) (hdabs j) _)
        (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold hhat ZilberPink.Infra.FFHeight.canHeightProd
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => G.cd.cls j = lam)
      (p := fun j => G.cd.cls j = lam) (by simp)
      (fun j => ZilberPink.Infra.FFHeight.canHeight (G.φ j) (y j))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun j _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
  -- conclude
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) := by
    have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
    positivity
  have key : (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) *
      ZilberPink.Infra.FFHeight.canHeight ψ X ≤
      (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) * (ρ ^ ψ.r * hhat G y) := by
    rw [← ZilberPink.Infra.FFHeight.canHeight_phi ψ ha0 X, hphi]
    refine (ZilberPink.Infra.FFHeight.canHeight_sub_le ψ t Y).trans ?_
    rw [ht0, zero_add]
    refine hY.trans (le_of_eq ?_)
    rw [mul_pow, ← pow_mul, mul_comm a.natDegree ψ.r]
    ring
  exact le_of_mul_le_mul_left key hq0

theorem absE_QEp (lam : Fin G.cd.ℓ) (Nn L : ℕ) :
    absE (G.E lam) (QEp G lam Nn L : Kb) =
      (Fintype.card Fq : ℝ) ^ (Nn * L / (G.cd.ψ lam).r) := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hne : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (Nn * L / (G.cd.ψ lam).r))
      ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr
        (pow_ne_zero _ Polynomial.X_ne_zero)
  change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
  rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow,
    zpow_natCast]

/-- **`lem:approxrel`**, existence part. -/
theorem approxrel_exists (hG : IsNormalized G) (hmax : HasMaxOrders G) (ρ : Fin G.cd.ℓ → ℝ)
    (hρ : ∀ lam, 0 < ρ lam ∧ ∀ z : Einf G lam, ∃ c ∈ intE G lam, ‖z - coeE G c‖ ≤ ρ lam)
    (Nn L : ℕ)
    (hQ : ∀ lam, ρ lam < (Fintype.card Fq : ℝ) ^ (Nn * L / (G.cd.ψ lam).r))
    (s : ℕ) (y : Fin G.n → Kb) (hs : s ≤ sTot G Kb y) :
    ∃ P ∈ familyFP G Nn L, IsSplit G G.cd.cls s P.1 ∧
      ∀ lam a, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
          (rowEvalB G G.cd.cls (fun i => (P.2 lam a i : Kb)) y) ≤
        (⨆ mu, ρ mu ^ (G.cd.ψ mu).r) * hhat G y := by
  classical
  obtain ⟨S, hSle, hSsum⟩ := exists_le_sum_eq (fun lam => sDeg G Kb lam y) hs
  choose ψ0 hψ0 hψ0span using fun lam => exists_relRows G lam y (hSle lam)
  choose M hMspan hM e he using fun lam => exists_normalized_rows G (ψ0 lam) (hψ0 lam)
  have happ : ∀ lam (a : Fin (S lam)) (i : G.Idx lam), ∃ c ∈ intE G lam,
      absE (G.E lam) ((QEp G lam Nn L * M lam a i - c : G.E lam) : Kb) ≤ ρ lam := by
    intro lam a i
    obtain ⟨c, hc, hcz⟩ := (hρ lam).2 (coeE G (QEp G lam Nn L * M lam a i))
    exact ⟨c, hc, by rwa [coeE_sub, norm_coeE] at hcz⟩
  choose c hcint hcapp using happ
  have hcard : ∀ lam, S lam ≤ Fintype.card (BIdx G G.cd.cls lam) := by
    intro lam
    have := (hψ0 lam).fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsplit : IsSplit G G.cd.cls s S := ⟨hSsum, hcard⟩
  refine ⟨⟨S, c⟩, ⟨⟨s, hsplit⟩, hcint, fun lam => ?_⟩, hsplit, fun lam a => ?_⟩
  · refine isRegMat_of_approx G (M lam) (hM lam) (e lam) (he lam) (QEp G lam Nn L) (ρ lam)
      (hρ lam).1.le ?_
      (c lam) (hcapp lam)
    rw [absE_QEp]; exact hQ lam
  · -- the row `u = Q M_a` lies in `R_{y,λ} ⊗ E_λ`
    set V := Submodule.span (G.E lam) (torsRel G Kb lam y)
    let ι0 : (G.Idx lam → G.E lam) →ₗ[G.E lam] (G.Idx lam → Kb) :=
      { toFun := fun v i => (v i : Kb)
        map_add' := fun v w => by ext i; simp
        map_smul' := fun r v => by ext i; simp [Algebra.smul_def] }
    have hrange : Submodule.span (G.E lam) (Set.range (ψ0 lam)) ≤ V.comap ι0 := by
      rw [Submodule.span_le]
      rintro _ ⟨a', rfl⟩
      exact hψ0span lam a'
    have hu : (fun i => ((QEp G lam Nn L * M lam a i : G.E lam) : Kb)) ∈ V := by
      have h1 : ι0 (QEp G lam Nn L • M lam a) ∈ V :=
        V.smul_mem _ (hrange (hMspan lam a))
      convert h1 using 1
    have hb := canHeight_rowEvalB_le G hG hmax lam y (c lam a)
      (fun i => QEp G lam Nn L * M lam a i) (hcint lam a) hu (ρ lam) (hρ lam).1.le
      (hcapp lam a)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_
      (ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _))
    exact le_ciSup (f := fun mu => ρ mu ^ (G.cd.ψ mu).r) (Set.finite_range _).bddAbove lam

end Exist

/-- **`lem:approxrel`** with the hypotheses (and binder order) of the draft statement. -/
theorem approxrel_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) (ρ : Fin G.cd.ℓ → ℝ)
    (hρ : ∀ lam, 0 < ρ lam ∧ ∀ z : Einf G lam, ∃ c ∈ intE G lam, ‖z - coeE G c‖ ≤ ρ lam)
    (Nn : ℕ) (_hN : 1 ≤ Nn)
    (hQ : ∀ lam, ρ lam < (Fintype.card Fq : ℝ) ^
      (Nn * (Finset.univ.lcm fun mu => (G.cd.ψ mu).r) / (G.cd.ψ lam).r)) :
    (familyFP G Nn (Finset.univ.lcm fun mu => (G.cd.ψ mu).r)).Finite ∧
    ∀ (s : ℕ) (y : Fin G.n → Kb), s ≤ sTot G Kb y →
      ∃ P ∈ familyFP G Nn (Finset.univ.lcm fun mu => (G.cd.ψ mu).r), IsSplit G G.cd.cls s P.1 ∧
        ∀ lam a, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
            (rowEvalB G G.cd.cls (fun i => (P.2 lam a i : Kb)) y) ≤
          (⨆ mu, ρ mu ^ (G.cd.ψ mu).r) * hhat G y :=
  ⟨familyFP_finite G _ _, fun s y hs => approxrel_exists G hG hmax ρ hρ Nn _ hQ s y hs⟩

end

end ZilberPinkLowDim.Sec5
