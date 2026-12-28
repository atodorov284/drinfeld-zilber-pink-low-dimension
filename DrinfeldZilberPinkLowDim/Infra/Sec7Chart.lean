module

public import DrinfeldZilberPinkLowDim.Infra.Sec7ParamLog
public import DrinfeldZilberPinkLowDim.Infra.Sec7PeriodData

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
# Section 7: the chart of the largest minor (`lem:parameters`(a))

Infrastructure for `parameters_chart` (`Proofs/Sec7Parameters.lean`).

* `exists_block_chart` (one block `λ`): rows `A_i ∈ B_λ^{n_λ}`, `E_λ`-independent. Choose the
  `k × k` minor `A_piv` of largest `|det|` in `Ki` (it is nonzero), `B = A_piv^{-1}` and
  `W = B A`. Then `W` is `I` on the pivot columns, `|W| ≤ 1` (Cramer's rule and maximality),
  `A_piv B = 1`, the entries of `W` lie in `E_λ`, and `m₀ B` has entries in `B_λ` for the constant
  coefficient `m₀ ∈ A` of the minimal polynomial of `det A_piv` over `A`
  (`m₀ / det A_piv ∈ A[det A_piv]`), with `q^{deg m₀} ≤ |det A_piv|^{[E_λ:k]} ≤ X^{k [E_λ:k]}`.
* `exists_eps_coord_of_omega`: for the nonzero period `ω₀ = ω_1`, `x ↦ x ω₀` maps `E_λ = k ε`
  injectively into `k ω = k Λ_λ` (`ε_j ω₀ ∈ Λ_λ` since `ε_j ∈ B_λ`), so the `ε`-coordinates of `x` are
  fixed `k`-linear combinations `m = l u` of the `ω`-coordinates `u` of `x ω₀` (left inverse).
* `exists_norm_le_eps`: norm equivalence for the `k`-basis `ε`, from `m = l u` and the norm
  equivalence `exists_norm_le_omega` for the periods.
* `exists_denom_eps`: the coordinates of the elements `y ∈ B_λ` in the basis `ε` have a common
  denominator `d₀ ∈ A`: `y ω₀ ∈ Λ_λ` has `A`-coordinates `u`, and `d₀` clears the denominators
  of `l`.
-/

universe u v w

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
open scoped IntermediateField

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] [CinfField Fq Ki] in
/-- Coordinates in the basis `ε` are unique. -/
theorem eps_coord_unique (P : PeriodData G Ki) (lam : Fin G.cd.ℓ)
    (m m' : Fin (eDeg G lam) → RatFunc Fq)
    (h : ∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j =
      ∑ j, algebraMap (RatFunc Fq) Kb (m' j) * P.ε lam j) : m = m' := by
  have hli := (P.hε lam).2.1
  have h0 : ∑ j, (m j - m' j) • P.ε lam j = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h, sub_self]
  have := Fintype.linearIndependent_iff.mp hli _ h0
  funext j
  exact sub_eq_zero.mp (this j)

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] [CinfField Fq Ki] in
/-- Coordinates in the basis `ε` exist. -/
theorem eps_coord_exists (P : PeriodData G Ki) (lam : Fin G.cd.ℓ) (w : Kb) (hw : w ∈ G.E lam) :
    ∃ m : Fin (eDeg G lam) → RatFunc Fq, w = ∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j := by
  have hspan := (P.hε lam).2.2
  have hw' : w ∈ Submodule.span (RatFunc Fq) (Set.range (P.ε lam)) := by
    rw [hspan]; exact hw
  rw [Submodule.mem_span_range_iff_exists_fun] at hw'
  obtain ⟨m, hm⟩ := hw'
  exact ⟨m, by rw [← hm]; simp [Algebra.smul_def]⟩

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] in
/-- Multiplication by an element of `B_λ` preserves `Λ_λ`. -/
theorem endDiffs_mul_mem_periodLattice {lam : Fin G.cd.ℓ} {y : Kb}
    (hy : y ∈ endDiffs (G.cd.ψ lam)) {ω : Ki} (hω : ω ∈ periodLattice (Ki := Ki) (G.cd.ψ lam)) :
    algebraMap Kb Ki y * ω ∈ periodLattice (Ki := Ki) (G.cd.ψ lam) := by
  letI : KinfAlg Fq Ki := CinfField.toKinfAlg (Fq := Fq) (K := Ki)
  rw [periodLattice, Set.mem_setOf_eq, expPsi_eq_expVal] at hω ⊢
  exact endDiffs_mul_kerExp (algebraMap_mem_endDiffs_map hy) hω

/-- **Coordinates in `ε` from coordinates in `ω`.** For a nonzero period `ω₀`, multiplication by
`ω₀` maps `E_λ = k ε` injectively into `k Λ_λ = k ω`, so the `ε`-coordinates of `x` are fixed
`k`-linear combinations of the `ω`-coordinates of `x ω₀`. -/
theorem exists_eps_coord_of_omega (P : PeriodData G Ki) (lam : Fin G.cd.ℓ) :
    ∃ (ω₀ : Ki) (l : Fin (eDeg G lam) → Fin (G.cd.ψ lam).r → RatFunc Fq),
      ω₀ ∈ periodLattice (Ki := Ki) (G.cd.ψ lam) ∧ ω₀ ≠ 0 ∧
      (∀ m : Fin (eDeg G lam) → RatFunc Fq, ∃ u : Fin (G.cd.ψ lam).r → RatFunc Fq,
        algebraMap Kb Ki (∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j) * ω₀ =
          ∑ i, P.ω lam i * algebraMap (RatFunc Fq) Ki (u i)) ∧
      ∀ (m : Fin (eDeg G lam) → RatFunc Fq) (u : Fin (G.cd.ψ lam).r → RatFunc Fq),
        algebraMap Kb Ki (∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j) * ω₀ =
          ∑ i, P.ω lam i * algebraMap (RatFunc Fq) Ki (u i) →
        ∀ j, m j = ∑ i, l j i * u i := by
  classical
  set ι : RatFunc Fq →+* Ki := algebraMap (RatFunc Fq) Ki
  set i₀ : Fin (G.cd.ψ lam).r := ⟨0, (G.cd.ψ lam).r_pos⟩
  set ω₀ := P.ω lam i₀
  have hω₀ : ω₀ ∈ periodLattice (Ki := Ki) (G.cd.ψ lam) := (P.hω lam).1 i₀
  have hω₀ne : ω₀ ≠ 0 := by
    intro h
    have h1 := periodBasis_kinf_independent (G.cd.ψ lam) (P.ω lam) (P.hω lam)
      (Pi.single i₀ 1) (fun i => by
        rcases eq_or_ne i i₀ with rfl | hi
        · rw [Pi.single_eq_same]; exact (kinf Fq Ki).one_mem
        · rw [Pi.single_eq_of_ne hi]; exact (kinf Fq Ki).zero_mem) (by
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_mul])
          (fun h' => absurd (Finset.mem_univ _) h')]
        rw [Pi.single_eq_same, one_mul]; exact h)
    have := congrFun h1 i₀
    rw [Pi.single_eq_same] at this
    exact one_ne_zero this
  -- `ε_j ω₀ = ∑_i a_{ji} ω_i`
  have hex : ∀ j, ∃ a : Fin (G.cd.ψ lam).r → Polynomial Fq,
      algebraMap Kb Ki (P.ε lam j) * ω₀ = ∑ i, polyToKi (a i) * P.ω lam i := fun j =>
    ((P.hω lam).2 _ (endDiffs_mul_mem_periodLattice G ((P.hε lam).1 j) hω₀)).exists
  choose a ha using hex
  set Am : Matrix (Fin (eDeg G lam)) (Fin (G.cd.ψ lam).r) (RatFunc Fq) :=
    Matrix.of fun j i => algebraMap (Polynomial Fq) (RatFunc Fq) (a j i)
  set T := Matrix.vecMulLinear Am
  have hT : ∀ m : Fin (eDeg G lam) → RatFunc Fq,
      algebraMap Kb Ki (∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j) * ω₀ =
        ∑ i, P.ω lam i * ι (T m i) := by
    intro m
    have h1 : ∀ x : RatFunc Fq, algebraMap Kb Ki (algebraMap (RatFunc Fq) Kb x) = ι x :=
      fun x => (IsScalarTower.algebraMap_apply (RatFunc Fq) Kb Ki x).symm
    simp only [map_sum, map_mul, h1, Finset.sum_mul, mul_assoc, ha, Finset.mul_sum]
    simp only [T, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, map_sum, map_mul,
      Finset.mul_sum, Am, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ι (m j) * (ι (algebraMap (Polynomial Fq) (RatFunc Fq) (a j i)) * P.ω lam i) = _
    ring
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    have h0 := hT m
    rw [hm] at h0
    simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero] at h0
    have hx : ∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j = 0 := by
      have := mul_eq_zero.mp h0
      rcases this with h | h
      · exact (map_eq_zero_iff _ (algebraMap Kb Ki).injective).mp h
      · exact absurd h hω₀ne
    have := eps_coord_unique G P lam m 0 (by rw [hx]; simp)
    exact this
  obtain ⟨S, hS⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨ω₀, LinearMap.toMatrix' S, hω₀, hω₀ne, fun m => ⟨T m, hT m⟩, fun m u h j => ?_⟩
  have hTu : T m = u := omega_injective G P lam _ _ ((hT m).symm.trans h)
  have hm : m = S u := by
    rw [← hTu]; exact (LinearMap.congr_fun hS m).symm
  rw [hm, ← LinearMap.toMatrix'_mulVec S u]
  rfl

/-- **Norm equivalence for the basis `ε`.** -/
theorem exists_norm_le_eps (P : PeriodData G Ki) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : Fin G.cd.ℓ) (m : Fin (eDeg G lam) → RatFunc Fq) (j : Fin _),
      ‖algebraMap (RatFunc Fq) Ki (m j)‖ ≤
        c * ‖∑ j, algebraMap Kb Ki (P.ε lam j) * algebraMap (RatFunc Fq) Ki (m j)‖ := by
  classical
  obtain ⟨cω, hcω, hnω⟩ := exists_norm_le_omega G P
  have hone : ∀ lam, ∃ c : ℝ, 0 < c ∧ ∀ (m : Fin (eDeg G lam) → RatFunc Fq) (j : Fin _),
      ‖algebraMap (RatFunc Fq) Ki (m j)‖ ≤
        c * ‖∑ j, algebraMap Kb Ki (P.ε lam j) * algebraMap (RatFunc Fq) Ki (m j)‖ := by
    intro lam
    obtain ⟨ω₀, l, -, hω₀ne, hu, hl⟩ := exists_eps_coord_of_omega G P lam
    set ι : RatFunc Fq →+* Ki := algebraMap (RatFunc Fq) Ki
    set L : ℝ := ∑ j, ∑ i, ‖ι (l j i)‖
    have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hω₀p : 0 < ‖ω₀‖ := norm_pos_iff.mpr hω₀ne
    refine ⟨(L + 1) * cω * ‖ω₀‖, by positivity, fun m j => ?_⟩
    obtain ⟨u, hmu⟩ := hu m
    set Y := ‖∑ j, algebraMap Kb Ki (P.ε lam j) * ι (m j)‖
    have hY : ‖algebraMap Kb Ki (∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j)‖ = Y := by
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
    have hui : ∀ i, ‖ι (u i)‖ ≤ cω * ‖ω₀‖ * Y := by
      intro i
      have := hnω lam u i
      rw [← hmu, norm_mul, hY] at this
      linarith [this]
    have hY0 : 0 ≤ Y := norm_nonneg _
    rw [hl m u hmu j, map_sum]
    calc ‖∑ i, ι (l j i * u i)‖ ≤ ∑ i, ‖ι (l j i * u i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ι (l j i)‖ * (cω * ‖ω₀‖ * Y) := Finset.sum_le_sum fun i _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left (hui i) (norm_nonneg _)
      _ = (∑ i, ‖ι (l j i)‖) * (cω * ‖ω₀‖ * Y) := by rw [Finset.sum_mul]
      _ ≤ (L + 1) * (cω * ‖ω₀‖ * Y) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Finset.single_le_sum (f := fun j => ∑ i, ‖ι (l j i)‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          linarith
      _ = (L + 1) * cω * ‖ω₀‖ * Y := by ring
  choose c hc hcu using hone
  refine ⟨1 + ∑ lam, c lam, by
    have := Finset.sum_nonneg fun lam (_ : lam ∈ Finset.univ) => (hc lam).le
    linarith, fun lam m j => (hcu lam m j).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := Finset.single_le_sum (f := c) (fun l _ => (hc l).le) (Finset.mem_univ lam)
  linarith

/-- **Bounded denominators in the basis `ε`.** -/
theorem exists_denom_eps (P : PeriodData G Ki) :
    ∃ d₀ : Polynomial Fq, d₀ ≠ 0 ∧ ∀ (lam : Fin G.cd.ℓ) (y : Kb), y ∈ endDiffs (G.cd.ψ lam) →
      ∃ a : Fin (eDeg G lam) → Polynomial Fq,
        polyToK (Fq := Fq) (Kb := Kb) d₀ * y = ∑ j, polyToK (Fq := Fq) (Kb := Kb) (a j) * P.ε lam j := by
  classical
  choose ω₀ l hω₀ hω₀ne hu hl using fun lam => exists_eps_coord_of_omega G P lam
  set κ := algebraMap (Polynomial Fq) (RatFunc Fq)
  set d₀ : Polynomial Fq := ∏ lam, ∏ j, ∏ i, (l lam j i).denom
  have hd₀ : d₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun lam _ => Finset.prod_ne_zero_iff.mpr
    fun j _ => Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _
  have hp : ∀ lam j i, ∃ p : Polynomial Fq, κ d₀ * l lam j i = κ p := by
    intro lam j i
    have hdvd : (l lam j i).denom ∣ d₀ :=
      (Finset.dvd_prod_of_mem (fun i => (l lam j i).denom) (Finset.mem_univ i)).trans
        ((Finset.dvd_prod_of_mem (fun j => ∏ i, (l lam j i).denom) (Finset.mem_univ j)).trans
          (Finset.dvd_prod_of_mem (fun lam => ∏ j, ∏ i, (l lam j i).denom) (Finset.mem_univ lam)))
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q * (l lam j i).num, ?_⟩
    have hden : κ (l lam j i).denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero _)
    have hnd : κ (l lam j i).num = l lam j i * κ (l lam j i).denom :=
      (div_eq_iff hden).mp (RatFunc.num_div_denom (l lam j i))
    rw [hq, map_mul, map_mul, hnd]
    ring
  choose p hp using hp
  refine ⟨d₀, hd₀, fun lam y hy => ?_⟩
  obtain ⟨m, hm⟩ := eps_coord_exists G P lam y (ParamConstr.endDiffs_subset_endField _ hy)
  obtain ⟨b, hb, -⟩ := (P.hω lam).2 _ (endDiffs_mul_mem_periodLattice G hy (hω₀ lam))
  have hrel : algebraMap Kb Ki (∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j) * ω₀ lam =
      ∑ i, P.ω lam i * algebraMap (RatFunc Fq) Ki (κ (b i)) := by
    rw [← hm, hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]; rfl
  have hmj := hl lam m (fun i => κ (b i)) hrel
  refine ⟨fun j => ∑ i, p lam j i * b i, ?_⟩
  rw [hm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk : κ d₀ * m j = κ (∑ i, p lam j i * b i) := by
    rw [hmj j, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hp, map_mul]
  have : polyToK (Fq := Fq) (Kb := Kb) d₀ * algebraMap (RatFunc Fq) Kb (m j) =
      polyToK (Fq := Fq) (Kb := Kb) (∑ i, p lam j i * b i) := by
    change algebraMap (RatFunc Fq) Kb (κ d₀) * _ = algebraMap (RatFunc Fq) Kb (κ _)
    rw [← map_mul, hk]
  rw [← mul_assoc, this]

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Rows independent over a subfield `E` (with entries in `E`) have a nonzero maximal minor. -/
theorem exists_minor_ne_zero (E : IntermediateField (RatFunc Fq) Kb) {k : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Fin k → ι → Kb) (hAE : ∀ i j, A i j ∈ E) (hli : LinearIndependent E A) :
    ∃ e : Fin k ↪ ι, (Matrix.of fun i i' => A i (e i')).det ≠ 0 := by
  classical
  set AE : Matrix (Fin k) ι E := Matrix.of fun i j => ⟨A i j, hAE i j⟩
  -- the rows of `AE` are independent
  let f : (ι → E) →ₗ[E] (ι → Kb) := LinearMap.pi fun j => (Algebra.linearMap E Kb).comp (LinearMap.proj j)
  have hrow : LinearIndependent E AE.row := by
    apply LinearIndependent.of_comp f
    convert hli using 1
    funext i j
    rfl
  have hrank : AE.rank = k := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrow, Fintype.card_fin]
  -- the columns span `E^k`
  have hspan : Submodule.span E (Set.range AE.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent E (Set.range AE.col)
  rw [hspan] at hbspan
  haveI : Fintype b := (Set.finite_range AE.col |>.subset hbsub).fintype
  have hcard : Fintype.card b = k := by
    have := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  have hpre : ∀ v : b, ∃ j, AE.col j = v.1 := fun v => hbsub v.2
  choose g hg using hpre
  have hginj : Function.Injective g := fun v w h => Subtype.ext (by rw [← hg v, ← hg w, h])
  let eq : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨g ∘ eq, hginj.comp eq.injective⟩, ?_⟩
  set Msq : Matrix (Fin k) (Fin k) E := Matrix.of fun i i' => AE i (g (eq i'))
  have hcol : LinearIndependent E Msq.col := by
    have : Msq.col = fun i' => (eq i').1 := funext fun i' => by
      rw [← hg (eq i')]; rfl
    rw [this]
    exact hbli.comp eq eq.injective
  have hunit := Matrix.linearIndependent_col_iff_isUnit.mp hcol
  have hdet : Msq.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Msq |>.mp hunit).ne_zero
  have hmap : (Matrix.of fun i i' => A i ((⟨g ∘ eq, hginj.comp eq.injective⟩ : Fin k ↪ ι) i')) =
      (E.val : E →+* Kb).mapMatrix Msq := by
    ext i i'; rfl
  rw [hmap, ← RingHom.map_det]
  exact (map_ne_zero_iff _ E.val.injective).mpr hdet

/-- **The chart of one block.** -/
theorem exists_block_chart (lam : Fin G.cd.ℓ) {k : ℕ} (A : Fin k → G.Idx lam → Kb)
    (hA : ∀ i j, A i j ∈ endDiffs (G.cd.ψ lam)) (hli : LinearIndependent (G.E lam) A) :
    ∃ (piv : Fin k ↪ G.Idx lam) (W : Fin k → G.Idx lam → Kb) (B : Fin k → Fin k → Kb)
      (m₀ : Polynomial Fq),
      (∀ i j, W i j ∈ G.E lam) ∧
      (∀ i (c : G.Idx lam), c ∉ Set.range piv → ‖algebraMap Kb Ki (W i c)‖ ≤ 1) ∧
      (∀ i i', W i (piv i') = if i = i' then 1 else 0) ∧
      (∀ i j, W i j = ∑ i', B i i' * A i' j) ∧
      (∀ i i'', ∑ i', A i (piv i') * B i' i'' = if i = i'' then 1 else 0) ∧
      m₀ ≠ 0 ∧ (∀ i i', polyToK (Fq := Fq) (Kb := Kb) m₀ * B i i' ∈ endDiffs (G.cd.ψ lam)) ∧
      ∀ X : ℝ, 1 ≤ X → (∀ i j, absE (G.E lam) (A i j) ≤ X) →
        (Fintype.card Fq : ℝ) ^ m₀.natDegree ≤ X ^ (k * eDeg G lam) := by
  classical
  have hs := G.cd.ψ_s lam
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) hs
  have hAE : ∀ i j, A i j ∈ G.E lam := fun i j => ParamConstr.endDiffs_subset_endField _ (hA i j)
  let S : Subring Kb :=
    { carrier := endDiffs (G.cd.ψ lam)
      mul_mem' := endDiffs_mul
      add_mem' := endDiffs_add
      one_mem' := by simpa using ParamConstr.polyToK_mem_endDiffs _ hs 1
      zero_mem' := by simpa using ParamConstr.polyToK_mem_endDiffs _ hs 0
      neg_mem' := fun {x} hx => by
        simpa using endDiffs_mul (ParamConstr.polyToK_mem_endDiffs _ hs (-1)) hx }
  have hpS : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f ∈ S :=
    fun f => ParamConstr.polyToK_mem_endDiffs _ hs f
  have hSE : ∀ x ∈ S, x ∈ G.E lam := fun x hx => ParamConstr.endDiffs_subset_endField _ hx
  set minor : (Fin k ↪ G.Idx lam) → Kb := fun e => (Matrix.of fun i i' => A i (e i')).det
  obtain ⟨e₀, he₀⟩ := exists_minor_ne_zero (G.E lam) A hAE hli
  obtain ⟨piv, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun e => ‖algebraMap Kb Ki (minor e)‖) ⟨e₀, Finset.mem_univ _⟩
  set Am : Matrix (Fin k) (Fin k) Kb := Matrix.of fun i i' => A i (piv i')
  set D := Am.det with hDdef
  have hDpos : 0 < ‖algebraMap Kb Ki D‖ := by
    have := hmax e₀ (Finset.mem_univ _)
    have hpos : 0 < ‖algebraMap Kb Ki (minor e₀)‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap Kb Ki).injective).mpr he₀)
    exact lt_of_lt_of_le hpos this
  have hD : D ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at hDpos; exact lt_irrefl _ hDpos
  have hDu : IsUnit D := Ne.isUnit hD
  set B := Am⁻¹ with hBdef
  -- entries in `S`
  set AmS : Matrix (Fin k) (Fin k) S := Matrix.of fun i i' => ⟨A i (piv i'), hA i (piv i')⟩
  have hAmS : S.subtype.mapMatrix AmS = Am := by ext i i'; rfl
  have hadj : ∀ i i', Am.adjugate i i' ∈ S := by
    intro i i'
    rw [← hAmS, ← RingHom.map_adjugate]
    exact (AmS.adjugate i i').2
  have hDS : D ∈ S := by
    rw [hDdef, ← hAmS, ← RingHom.map_det]
    exact (AmS.det).2
  have hB : ∀ i i', B i i' = D⁻¹ * Am.adjugate i i' := by
    intro i i'
    rw [hBdef, Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  have hBAm : B * Am = 1 := Matrix.nonsing_inv_mul Am hDu
  have hAmB : Am * B = 1 := Matrix.mul_nonsing_inv Am hDu
  set W : Fin k → G.Idx lam → Kb := fun i j => ∑ i', B i i' * A i' j with hWdef
  -- `m₀`
  letI alg : Algebra (Polynomial Fq) Kb := (polyToK (Fq := Fq) (Kb := Kb)).toAlgebra
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : IsIntegral (Polynomial Fq) D := by
    obtain ⟨b, hb, hbD⟩ := hDS
    rw [← hbD]
    exact Infra.EndoDegree.endDiff_isIntegral (G.cd.ψ lam) hs hb
  set P := minpoly (Polynomial Fq) D with hPdef
  have hPk : minpoly (RatFunc Fq) D = P.map (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) hint
  have hintk : IsIntegral (RatFunc Fq) D := Algebra.IsIntegral.isIntegral D
  have hm₀k : algebraMap (Polynomial Fq) (RatFunc Fq) (P.coeff 0) =
      (minpoly (RatFunc Fq) D).coeff 0 := by rw [hPk, Polynomial.coeff_map]
  have hm₀ : P.coeff 0 ≠ 0 := fun h => minpoly.coeff_zero_ne_zero hintk hD (by
    rw [← hm₀k, h, map_zero])
  have hsplit : polyToK (Fq := Fq) (Kb := Kb) (P.coeff 0) = -(Polynomial.aeval D P.divX * D) := by
    have h := congrArg (Polynomial.aeval D) (Polynomial.divX_mul_X_add P)
    rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    change Polynomial.aeval D P.divX * D + polyToK (P.coeff 0) = 0 at h
    linear_combination h
  have hqS : Polynomial.aeval D P.divX ∈ S := by
    rw [Polynomial.aeval_eq_sum_range]
    refine S.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact S.mul_mem (hpS _) (S.pow_mem hDS _)
  refine ⟨piv, W, B, P.coeff 0, ?_, ?_, ?_, fun i j => rfl, ?_, hm₀, ?_, ?_⟩
  · -- entries in `E`
    intro i j
    refine (G.E lam).sum_mem fun i' _ => (G.E lam).mul_mem ?_ (hAE _ _)
    rw [hB]
    exact (G.E lam).mul_mem ((G.E lam).inv_mem (hSE _ hDS)) (hSE _ (hadj _ _))
  · -- Cramer
    intro i c hc
    have hinj : Function.Injective (Function.update (⇑piv) i c) := by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd ⟨b, hab.symm⟩ hc
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd ⟨a, hab⟩ hc
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact piv.injective hab
    let piv' : Fin k ↪ G.Idx lam := ⟨Function.update (⇑piv) i c, hinj⟩
    have hupd : Am.updateCol i (fun i'' => A i'' c) = Matrix.of fun i'' i' => A i'' (piv' i') := by
      ext i'' i'
      simp only [Matrix.updateCol_apply, Matrix.of_apply, piv', Function.Embedding.coeFn_mk,
        Function.update_apply, Am]
      split_ifs <;> rfl
    have hWc : W i c = D⁻¹ * minor piv' := by
      have h1 : W i c = D⁻¹ * Matrix.mulVec Am.adjugate (fun i'' => A i'' c) i := by
        simp only [hWdef, hB, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [h1, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, hupd]
    rw [hWc, map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hDpos, mul_one]
    exact hmax piv' (Finset.mem_univ _)
  · intro i i'
    have := congrFun (congrFun hBAm i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  · intro i i''
    have := congrFun (congrFun hAmB i) i''
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  · intro i i'
    rw [hB, hsplit]
    have : -(Polynomial.aeval D P.divX * D) * (D⁻¹ * Am.adjugate i i') =
        -(Polynomial.aeval D P.divX * Am.adjugate i i') := by
      field_simp
    rw [this]
    exact S.neg_mem (S.mul_mem hqS (hadj i i'))
  · -- degree bound
    intro X hX hAX
    have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
    have hDE : D ∈ G.E lam := hSE D hDS
    set DE : G.E lam := ⟨D, hDE⟩
    -- `|D| ≤ X^k`
    set AmE : Matrix (Fin k) (Fin k) (G.E lam) := Matrix.of fun i i' => ⟨A i (piv i'), hAE _ _⟩
    have hAmE : ((G.E lam).val : G.E lam →+* Kb).mapMatrix AmE = Am := by ext i i'; rfl
    have hdetE : AmE.det = DE := by
      apply Subtype.ext
      change ((G.E lam).val : G.E lam →+* Kb) AmE.det = D
      rw [RingHom.map_det, hAmE]
    have habs : absE (G.E lam) D ≤ X ^ k := by
      change Sec5.absEAbv G lam DE ≤ X ^ k
      rw [← hdetE, Matrix.det_apply]
      refine Sec5.absEAbv_sum_le G lam _ _ (by positivity) fun σ _ => ?_
      have hprod : Sec5.absEAbv G lam (∏ i, AmE (σ i) i) ≤ X ^ k := by
        rw [map_prod]
        calc ∏ i, Sec5.absEAbv G lam (AmE (σ i) i) ≤ ∏ _i : Fin k, X :=
              Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg _ _) fun i _ => hAX _ _
          _ = X ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · rwa [one_smul]
      · rwa [Units.neg_smul, one_smul, AbsoluteValue.map_neg]
    -- `q^{deg m₀} ≤ |D|^{[E:k]}`
    have hDE0 : DE ≠ 0 := fun h => hD (congrArg Subtype.val h)
    have hintE : IsIntegral (RatFunc Fq) DE := Algebra.IsIntegral.isIntegral DE
    set Pk := minpoly (RatFunc Fq) DE
    have hPkD : Pk = minpoly (RatFunc Fq) D :=
      (minpoly.algebraMap_eq (algebraMap (G.E lam) Kb).injective DE).symm
    set d := Pk.natDegree
    have : Module.Free (RatFunc Fq)⟮DE⟯ (G.E lam) := Module.Free.of_divisionRing _ _
    have : Module.Finite (RatFunc Fq)⟮DE⟯ (G.E lam) :=
      Module.Finite.of_restrictScalars_finite (RatFunc Fq) _ _
    set mm := Module.finrank (RatFunc Fq)⟮DE⟯ (G.E lam)
    have hnorm : Algebra.norm (RatFunc Fq) DE = ((-1) ^ d * Pk.coeff 0) ^ mm := by
      rw [Algebra.norm_eq_norm_adjoin (RatFunc Fq) DE]
      congr 1
      have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis hintE)
      simpa [IntermediateField.adjoin.powerBasis, IntermediateField.minpoly_gen] using this
    have hm0 : 0 < mm := Module.finrank_pos
    have hc0 : Pk.coeff 0 = algebraMap (Polynomial Fq) (RatFunc Fq) (P.coeff 0) := by
      rw [hPkD, hm₀k]
    have hdeg : RatFunc.intDegree (Algebra.norm (RatFunc Fq) DE) = mm * (P.coeff 0).natDegree := by
      rw [hnorm, hc0]
      have h1 : ∀ j : ℕ, RatFunc.intDegree ((-1 : RatFunc Fq) ^ j) = 0 := by
        intro j
        rcases neg_one_pow_eq_or (RatFunc Fq) j with h | h <;> rw [h]
        · exact RatFunc.intDegree_one
        · rw [RatFunc.intDegree_neg, RatFunc.intDegree_one]
      have hne : algebraMap (Polynomial Fq) (RatFunc Fq) (P.coeff 0) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hm₀
      have hpow : ∀ (z : RatFunc Fq), z ≠ 0 → ∀ j : ℕ,
          RatFunc.intDegree (z ^ j) = j * RatFunc.intDegree z := by
        intro z hz j
        induction j with
        | zero => simp [RatFunc.intDegree_one]
        | succ j ih =>
          rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hz) hz, ih]; push_cast; ring
      rw [hpow _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne),
        RatFunc.intDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne, h1, zero_add,
        RatFunc.intDegree_polynomial]
    have he0 : (0 : ℝ) < Module.finrank (RatFunc Fq) (G.E lam) := by
      exact_mod_cast Module.finrank_pos
    have habsE : absE (G.E lam) D ^ (eDeg G lam) =
        (Fintype.card Fq : ℝ) ^ (mm * (P.coeff 0).natDegree) := by
      have hmem : D ∈ G.E lam ∧ D ≠ 0 := ⟨hDE, hD⟩
      unfold absE
      rw [dif_pos hmem]
      have ex : (⟨D, hmem.1⟩ : G.E lam) = DE := rfl
      rw [ex, hdeg, eDeg, ← Real.rpow_natCast _ (Module.finrank (RatFunc Fq) (G.E lam)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ (mm * (P.coeff 0).natDegree)]
      congr 1
      rw [div_mul_cancel₀ _ he0.ne']
      push_cast
      ring
    calc (Fintype.card Fq : ℝ) ^ (P.coeff 0).natDegree
        ≤ (Fintype.card Fq : ℝ) ^ (mm * (P.coeff 0).natDegree) :=
          pow_le_pow_right₀ hq1.le (Nat.le_mul_of_pos_left _ hm0)
      _ = absE (G.E lam) D ^ (eDeg G lam) := habsE.symm
      _ ≤ (X ^ k) ^ (eDeg G lam) := pow_le_pow_left₀ (Sec5.absE_nonneg _ _) habs _
      _ = X ^ (k * eDeg G lam) := (pow_mul X k _).symm

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [IsUltrametricDist Ki] [CinfField Fq Ki]
  [IsScalarTower (RatFunc Fq) Kb Ki] in
/-- `[I | W] z = B (A z)` on one row, for `W = B A` with `W = I` on the pivot columns. -/
theorem rowEq_eq_of_block (ch : Chart G) (Mp : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki)
    (r : ch.RIdx) (A : Fin (ch.s r.1) → G.Idx r.1 → Kb) (W : Fin (ch.s r.1) → G.Idx r.1 → Kb)
    (B : Fin (ch.s r.1) → Fin (ch.s r.1) → Kb)
    (hMp : ∀ c, Mp r.1 r.2 c = algebraMap Kb Ki (W r.2 c.1))
    (hpiv : ∀ i', W r.2 (ch.piv r.1 i') = if r.2 = i' then 1 else 0)
    (hWB : ∀ j, W r.2 j = ∑ i', B r.2 i' * A i' j) (z : Fin G.n → Ki) :
    ch.rowEq Mp z r =
      ∑ i', algebraMap Kb Ki (B r.2 i') * ∑ j : G.Idx r.1, algebraMap Kb Ki (A i' j) * z j.1 := by
  classical
  have h1 : ∑ i', algebraMap Kb Ki (B r.2 i') * ∑ j : G.Idx r.1, algebraMap Kb Ki (A i' j) * z j.1 =
      ∑ j : G.Idx r.1, algebraMap Kb Ki (W r.2 j) * z j.1 := by
    simp only [hWB, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [h1, ← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ Set.range (ch.piv r.1))]
  unfold Chart.rowEq
  congr 1
  · calc z (ch.piv r.1 r.2).1
        = ∑ i', algebraMap Kb Ki (W r.2 (ch.piv r.1 i')) * z (ch.piv r.1 i').1 := by
          simp only [hpiv]
          rw [Finset.sum_eq_single r.2]
          · simp
          · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
          · simp
      _ = _ := by
          convert Fintype.sum_equiv (Equiv.ofInjective _ (ch.piv r.1).injective) _
            (fun j : {j // j ∈ Set.range (ch.piv r.1)} => algebraMap Kb Ki (W r.2 j.1) * z j.1.1)
            (fun _ => rfl) using 3 <;> rfl
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [hMp]


end

end ZilberPinkLowDim.Rigid
