module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: the ultrametric bound for `E_X` (`lem:hahn`(b), helper `EX_approx`)

Task ZL-19 (`opus-zpl-s5q`). Pure Hahn series algebra over `ℚᵒᵈ`:

* `Bdd x B`: every exponent of `x` is at most `B` (so `-v(x) ≤ B`), with its closure properties.
* `shift_bound`: for a polynomial `a` in variables `p` with Hahn series coefficients over `k̄` and
  total degree `≤ D`, and series `h_i` with exponents `≤ M` (`M ≥ 0`), the series `a(p + h)` has
  exponents `≤ -v(a(p)) + D M`, and `a(p) = 0` forces `a(p + h) = 0`. This is the manuscript's
  ultrametric inequality for `Q(p + Θ(h)(Y), Y)` (`lem:hahn`(b)): the coefficient of `p^γ` in
  `a(p)` is the coefficient series `a_γ`, so `-v(a(p)) = max_γ (-v(a_γ))` because the `p_i` are
  independent.
* `EXser`, `EX_eq_EXser`: `E_X(g)` computed with coefficients in `k̄[p]` instead of `κ = k̄(p)`.
* `EX_shift_le`: `|E(θ) - E(θ')| ≤ D_F M` for series `θ, θ'` over `k̄` whose difference has
  exponents `≤ M`.

No `sorry` in this file.
-/

universe v w

namespace ZilberPinkLowDim.Sec5

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim

noncomputable section

namespace HahnShift

/-! ### Exponent bounds -/

section Bdd

variable {S : Type*}

/-- Every exponent of `x` is at most `B`. -/
def Bdd [Zero S] (x : HahnSeries ℚᵒᵈ S) (B : ℝ) : Prop :=
  ∀ e ∈ x.support, ((OrderDual.ofDual e : ℚ) : ℝ) ≤ B

theorem Bdd.mono [Zero S] {x : HahnSeries ℚᵒᵈ S} {B B' : ℝ} (h : Bdd x B) (hB : B ≤ B') :
    Bdd x B' := fun e he => (h e he).trans hB

theorem bdd_zero [Zero S] (B : ℝ) : Bdd (0 : HahnSeries ℚᵒᵈ S) B := by
  intro e he
  simp at he

theorem Bdd.add [AddMonoid S] {x y : HahnSeries ℚᵒᵈ S} {B : ℝ} (hx : Bdd x B) (hy : Bdd y B) :
    Bdd (x + y) B := by
  intro e he
  rcases HahnSeries.support_add_subset x y he with h | h
  · exact hx e h
  · exact hy e h

theorem Bdd.neg [AddGroup S] {x : HahnSeries ℚᵒᵈ S} {B : ℝ} (hx : Bdd x B) : Bdd (-x) B := by
  intro e he
  rw [HahnSeries.support_neg] at he
  exact hx e he

theorem Bdd.mul [NonUnitalNonAssocSemiring S] {x y : HahnSeries ℚᵒᵈ S} {B B' : ℝ}
    (hx : Bdd x B) (hy : Bdd y B') : Bdd (x * y) (B + B') := by
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset he
  have h1 := hx a ha
  have h2 := hy b hb
  change (((OrderDual.ofDual a + OrderDual.ofDual b : ℚ)) : ℝ) ≤ B + B'
  push_cast
  linarith

theorem bdd_sum [AddCommMonoid S] {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℚᵒᵈ S)
    {B : ℝ} (h : ∀ i ∈ s, Bdd (f i) B) : Bdd (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_zero B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem bdd_C [Semiring S] (c : S) : Bdd (HahnSeries.C c : HahnSeries ℚᵒᵈ S) 0 := by
  intro e he
  rw [HahnSeries.C_apply] at he
  have := HahnSeries.support_single_subset he
  rw [Set.mem_singleton_iff] at this
  subst this
  simp

theorem bdd_one [Semiring S] : Bdd (1 : HahnSeries ℚᵒᵈ S) 0 := by
  have := bdd_C (S := S) 1
  rwa [map_one] at this

theorem Bdd.pow [Semiring S] {x : HahnSeries ℚᵒᵈ S} {B : ℝ} (hx : Bdd x B) (n : ℕ) :
    Bdd (x ^ n) (n * B) := by
  induction n with
  | zero => simpa using bdd_one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul hx
    convert this using 1
    push_cast
    ring

theorem bdd_prod [CommSemiring S] {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℚᵒᵈ S)
    (B : ι → ℝ) (h : ∀ i ∈ s, Bdd (f i) (B i)) : Bdd (∏ i ∈ s, f i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Bdd.map {S' : Type*} [Zero S] [Zero S'] {x : HahnSeries ℚᵒᵈ S} {B : ℝ} (hx : Bdd x B)
    {F : Type*} [FunLike F S S'] [ZeroHomClass F S S'] (f : F) : Bdd (x.map f) B := by
  intro e he
  apply hx e
  rw [HahnSeries.mem_support] at he ⊢
  intro h0
  apply he
  simp [h0]

theorem coeff_order_ne_zero' [Zero S] {x : HahnSeries ℚᵒᵈ S} (hx : x ≠ 0) :
    x.coeff x.order ≠ 0 := fun h => hx (HahnSeries.coeff_order_eq_zero.mp h)

/-- `-v(x)`, the largest exponent (`0` for `x = 0`). -/
def ee [Zero S] (x : HahnSeries ℚᵒᵈ S) : ℚ := OrderDual.ofDual x.order

theorem bdd_ee [Zero S] (x : HahnSeries ℚᵒᵈ S) : Bdd x (ee x) := by
  intro e he
  have := HahnSeries.order_le_of_coeff_ne_zero ((HahnSeries.mem_support _ _).mp he)
  have h2 : OrderDual.ofDual e ≤ OrderDual.ofDual x.order := OrderDual.ofDual_le_ofDual.mpr this
  exact_mod_cast h2

theorem ee_le_of_bdd [Zero S] {x : HahnSeries ℚᵒᵈ S} (hx0 : x ≠ 0) {B : ℝ} (hx : Bdd x B) :
    (ee x : ℝ) ≤ B :=
  hx _ ((HahnSeries.mem_support _ _).mpr (coeff_order_ne_zero' hx0))

end Bdd

/-! ### Coefficient maps as ring homomorphisms -/

/-- `HahnSeries.map` by a ring homomorphism, as a ring homomorphism. -/
def mapRH {S S' : Type*} [Semiring S] [Semiring S'] (f : S →+* S') :
    HahnSeries ℚᵒᵈ S →+* HahnSeries ℚᵒᵈ S' where
  toFun x := x.map f
  map_one' := HahnSeries.map_one (f : S →*₀ S')
  map_mul' _ _ := HahnSeries.map_mul (f : S →ₙ+* S')
  map_zero' := HahnSeries.map_zero (f : ZeroHom S S')
  map_add' _ _ := HahnSeries.map_add (f : S →+ S')

theorem mapRH_apply {S S' : Type*} [Semiring S] [Semiring S'] (f : S →+* S')
    (x : HahnSeries ℚᵒᵈ S) : mapRH f x = x.map f := rfl

theorem mapRH_C {S S' : Type*} [Semiring S] [Semiring S'] (f : S →+* S') (c : S) :
    mapRH f (HahnSeries.C c) = HahnSeries.C (f c) := HahnSeries.map_C c f

theorem mapRH_comp {S S' S'' : Type*} [Semiring S] [Semiring S'] [Semiring S'']
    (f : S →+* S') (f' : S' →+* S'') (x : HahnSeries ℚᵒᵈ S) :
    mapRH f' (mapRH f x) = mapRH (f'.comp f) x := by
  ext e
  rfl

theorem mapRH_eq_zero_iff {S S' : Type*} [Semiring S] [Semiring S'] (f : S →+* S')
    (hf : Function.Injective f) (x : HahnSeries ℚᵒᵈ S) : mapRH f x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext e
    have := congrArg (fun y => HahnSeries.coeff y e) h
    simp only [mapRH_apply, HahnSeries.map_coeff, HahnSeries.coeff_zero] at this
    rw [HahnSeries.coeff_zero]
    exact hf (by rw [this, map_zero])
  · rintro rfl
    exact map_zero _

theorem ee_mapRH {S S' : Type*} [Semiring S] [Semiring S'] (f : S →+* S')
    (hf : Function.Injective f) (x : HahnSeries ℚᵒᵈ S) : ee (mapRH f x) = ee x := by
  by_cases hx : x = 0
  · subst hx; simp [ee]
  · have hx' : mapRH f x ≠ 0 := (mapRH_eq_zero_iff f hf x).not.mpr hx
    unfold ee
    congr 1
    apply le_antisymm
    · apply HahnSeries.order_le_of_coeff_ne_zero
      simp only [mapRH_apply, HahnSeries.map_coeff]
      intro h
      exact coeff_order_ne_zero' hx (hf (by rw [h, map_zero]))
    · apply HahnSeries.order_le_of_coeff_ne_zero
      intro h
      apply coeff_order_ne_zero' hx'
      change f (x.coeff _) = 0
      rw [h, map_zero]

/-! ### The shift bound -/

section Shift

variable {Kb : Type v} [Field Kb] {N : ℕ}

/-- `k̄[p]`. -/
abbrev Rp (N : ℕ) (Kb : Type v) [Field Kb] : Type v := MvPolynomial (Fin N) Kb

/-- Series over `k̄` as series over `k̄[p]`. -/
def iota (N : ℕ) (Kb : Type v) [Field Kb] : HahnSeries ℚᵒᵈ Kb →+* HahnSeries ℚᵒᵈ (Rp N Kb) :=
  mapRH (algebraMap Kb (Rp N Kb))

/-- `a ↦ a(p)` for polynomials in `p` with series coefficients. -/
def jmap (N : ℕ) (Kb : Type v) [Field Kb] :
    MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb) →+* HahnSeries ℚᵒᵈ (Rp N Kb) :=
  MvPolynomial.eval₂Hom (iota N Kb) fun i => HahnSeries.C (MvPolynomial.X i)

/-- `a ↦ a(p + h)`. -/
def evmap (h : Fin N → HahnSeries ℚᵒᵈ Kb) :
    MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb) →+* HahnSeries ℚᵒᵈ (Rp N Kb) :=
  MvPolynomial.eval₂Hom (iota N Kb) fun i => HahnSeries.C (MvPolynomial.X i) + iota N Kb (h i)

/-- The coefficient of `p^γ` in `a(p)` is the series `a_γ`. -/
theorem map_coeff_jmap (a : MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb)) (γ : Fin N →₀ ℕ) :
    (jmap N Kb a).map (MvPolynomial.lcoeff Kb γ) = a.coeff γ := by
  classical
  induction a using MvPolynomial.induction_on' with
  | monomial u s =>
    have hj : jmap N Kb (MvPolynomial.monomial u s) =
        iota N Kb s * HahnSeries.C (MvPolynomial.monomial u 1) := by
      simp only [jmap, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      congr 1
      rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
      simp only [map_pow]
    ext e
    rw [hj, HahnSeries.C_apply, HahnSeries.map_coeff, HahnSeries.coeff_mul_single_zero]
    simp only [iota, mapRH_apply, HahnSeries.map_coeff, MvPolynomial.algebraMap_eq,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  | add p q hp hq =>
    ext e
    have h1 := congrArg (fun y => HahnSeries.coeff y e) hp
    have h2 := congrArg (fun y => HahnSeries.coeff y e) hq
    simp only [HahnSeries.map_coeff] at h1 h2 ⊢
    rw [map_add, HahnSeries.coeff_add, map_add, h1, h2, MvPolynomial.coeff_add]
    rfl

theorem bdd_coeff_jmap (a : MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb)) (γ : Fin N →₀ ℕ) :
    Bdd (a.coeff γ) ((ee (jmap N Kb a) : ℚ) : ℝ) := by
  rw [← map_coeff_jmap a γ]
  exact (bdd_ee _).map _

theorem evmap_eq_zero (h : Fin N → HahnSeries ℚᵒᵈ Kb)
    (a : MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb)) (ha : jmap N Kb a = 0) : evmap h a = 0 := by
  have : a = 0 := by
    refine MvPolynomial.ext _ _ fun γ => ?_
    rw [← map_coeff_jmap a γ, ha, MvPolynomial.coeff_zero]
    refine HahnSeries.ext (funext fun e => ?_)
    simp
  rw [this, map_zero]

/-- **The shift bound**: `-v(a(p + h)) ≤ -v(a(p)) + D M`. -/
theorem shift_bound (a : MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb)) (D : ℕ)
    (hD : a.totalDegree ≤ D) (h : Fin N → HahnSeries ℚᵒᵈ Kb) (M : ℝ) (hM : 0 ≤ M)
    (hh : ∀ i, Bdd (h i) M) :
    Bdd (evmap h a) (((ee (jmap N Kb a) : ℚ) : ℝ) + (D : ℝ) * M) := by
  classical
  have hev : evmap h a = ∑ d ∈ a.support, iota N Kb (a.coeff d) *
      ∏ i, (HahnSeries.C (MvPolynomial.X i) + iota N Kb (h i)) ^ d i :=
    MvPolynomial.eval₂_eq' _ _ _
  rw [hev]
  refine bdd_sum _ _ fun d hd => ?_
  have h1 : Bdd (iota N Kb (a.coeff d)) ((ee (jmap N Kb a) : ℚ) : ℝ) :=
    (bdd_coeff_jmap a d).map _
  have h2 : Bdd (∏ i, (HahnSeries.C (MvPolynomial.X i) + iota N Kb (h i)) ^ d i)
      (∑ i, (d i : ℝ) * M) := by
    refine bdd_prod _ _ _ fun i _ => Bdd.pow ?_ _
    exact ((bdd_C _).mono hM).add ((hh i).map _)
  refine (h1.mul h2).mono ?_
  have hdeg : (∑ i, (d i : ℝ)) ≤ D := by
    have := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact_mod_cast this.trans hD
  rw [← Finset.sum_mul]
  have := mul_le_mul_of_nonneg_right hdeg hM
  linarith

/-- `F(p + θ)` as a polynomial in `p` with series coefficients. -/
def aPoly (F : MvPolynomial (Fin N) Kb) (θ : Fin N → HahnSeries ℚᵒᵈ Kb) :
    MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb) :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp HahnSeries.C)
    (fun i => MvPolynomial.X i + MvPolynomial.C (θ i)) F

/-- `F(p + θ)` as a series over `k̄[p]`. -/
def SR (F : MvPolynomial (Fin N) Kb) (θ : Fin N → HahnSeries ℚᵒᵈ Kb) :
    HahnSeries ℚᵒᵈ (Rp N Kb) :=
  MvPolynomial.eval₂ (HahnSeries.C.comp (algebraMap Kb (Rp N Kb)))
    (fun i => HahnSeries.C (MvPolynomial.X i) + iota N Kb (θ i)) F

theorem jmap_aPoly (F : MvPolynomial (Fin N) Kb) (θ : Fin N → HahnSeries ℚᵒᵈ Kb) :
    jmap N Kb (aPoly F θ) = SR F θ := by
  unfold aPoly SR
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, jmap, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, iota]
    exact mapRH_C _ _
  · funext i
    simp [jmap]

theorem evmap_aPoly (F : MvPolynomial (Fin N) Kb) (θ h : Fin N → HahnSeries ℚᵒᵈ Kb) :
    evmap h (aPoly F θ) = SR F (fun i => θ i + h i) := by
  unfold aPoly SR
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, evmap, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, iota]
    exact mapRH_C _ _
  · funext i
    simp only [evmap, Function.comp_apply, MvPolynomial.coe_eval₂Hom]
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, map_add]
    ring

theorem totalDegree_aPoly (F : MvPolynomial (Fin N) Kb) (θ : Fin N → HahnSeries ℚᵒᵈ Kb) :
    (aPoly F θ).totalDegree ≤ F.totalDegree := by
  classical
  unfold aPoly
  rw [MvPolynomial.eval₂_eq']
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hX : ∀ i, (MvPolynomial.X i + MvPolynomial.C (θ i) :
      MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb)).totalDegree ≤ 1 := by
    intro i
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    simp
  calc ∑ i, ((MvPolynomial.X i + MvPolynomial.C (θ i)) ^ d i :
          MvPolynomial (Fin N) (HahnSeries ℚᵒᵈ Kb)).totalDegree
      ≤ ∑ i, d i := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.totalDegree_pow _ _).trans (by
          have := Nat.mul_le_mul_left (d i) (hX i)
          simpa using this)
    _ ≤ F.totalDegree := by
        have := MvPolynomial.le_totalDegree hd
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

/-- **The ultrametric bound** for `θ, θ'` whose difference has exponents `≤ M`. -/
theorem ee_SR_sub_le (F : MvPolynomial (Fin N) Kb) (θ θ' : Fin N → HahnSeries ℚᵒᵈ Kb)
    (M : ℝ) (hM : 0 ≤ M) (hθ : ∀ i, Bdd (θ i - θ' i) M) :
    |((ee (SR F θ) : ℚ) : ℝ) - ee (SR F θ')| ≤ F.totalDegree * M := by
  have e1 : SR F θ = evmap (fun i => θ i - θ' i) (aPoly F θ') := by
    rw [evmap_aPoly]; congr 1; funext i; ring
  have e2 : SR F θ' = evmap (fun i => θ' i - θ i) (aPoly F θ) := by
    rw [evmap_aPoly]; congr 1; funext i; ring
  have hθ' : ∀ i, Bdd (θ' i - θ i) M := fun i => by
    rw [← neg_sub]; exact (hθ i).neg
  have hD := totalDegree_aPoly F θ
  have hD' := totalDegree_aPoly F θ'
  have hDM : (0 : ℝ) ≤ F.totalDegree * M := mul_nonneg (Nat.cast_nonneg _) hM
  by_cases h0 : SR F θ = 0
  · have h0' : SR F θ' = 0 := by
      rw [e2]; exact evmap_eq_zero _ _ (by rw [jmap_aPoly, h0])
    rw [h0, h0']
    simpa [ee] using hDM
  by_cases h0' : SR F θ' = 0
  · exfalso; apply h0
    rw [e1]; exact evmap_eq_zero _ _ (by rw [jmap_aPoly, h0'])
  have b1 := shift_bound (aPoly F θ') _ hD' _ M hM hθ
  have b2 := shift_bound (aPoly F θ) _ hD _ M hM hθ'
  rw [← e1, jmap_aPoly] at b1
  rw [← e2, jmap_aPoly] at b2
  have c1 := ee_le_of_bdd h0 b1
  have c2 := ee_le_of_bdd h0' b2
  rw [abs_le]
  constructor <;> linarith

end Shift

end HahnShift

end

end ZilberPinkLowDim.Sec5
