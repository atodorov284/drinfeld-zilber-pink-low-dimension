module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.Hasse
public import DrinfeldZilberPinkLowDim.Infra.UltraHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseB
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseC
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields
public import Mathlib.RingTheory.LinearDisjoint
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Linear disjointness of `K^sep` and `C^*` and the extension `σ ⊗ 1` (`Sec9Draft.sigma_ext_exists`)

"`K^sep` and `C^*` are linearly disjoint over `κ`, and every `σ ∈ Gal(K^sep/K)` of Weil degree `0`
extends, as `σ ⊗ 1`, to an automorphism of the compositum `𝓛 = K^sep C^*` fixing `C^*`."

* `cstarFld`: `C^*` is a subfield of `𝒦` (Leibniz rule).
* `linIndep_cstar` (Hasse): if `c_1, …, c_l ∈ K^sep` are linearly independent over `κ` and
  `y_i ∈ C^*` with `∑ y_i c_i = 0`, then all `y_i = 0` (`lem:hasse`(c): finitely many rows
  `(D^{(ν)} c_i)_i` span `(K^sep)^l`, and `D^{(ν)}` of the relation is `∑ y_i D^{(ν)} c_i = 0`).
* `linDisj` (from `linIndep_over_cstar` via `Subalgebra.LinearDisjoint.of_basis_left` with
  `Module.Basis.ofVectorSpace κ A`).
* `sigma_ext_exists_proof`: `A = diag(K^sep)` and `B = C^*` are linearly disjoint `κ`-subalgebras,
  so `A ⊗_κ B ≅ A ⊔ B` (`hLD.mulMap`); `σ ⊗ 1 = mulMap ∘ (σ_A ⊗ id) ∘ mulMap⁻¹`
  (`Algebra.TensorProduct.congr`, `σ_A` is `κ`-linear since `σ` fixes `κ = 𝔽̄_q ∩ K^sep` by
  `hasse_b_proof` and Weil degree `0`) is an automorphism of `A ⊔ B`, and it extends to the fraction
  field `𝓛` of `A ⊔ B` (`IsFractionRing.of_field` with `Subfield.mem_closure_iff`, then
  `IsFractionRing.ringEquivOfRingEquiv`).

Author: `opus-zpl-s9b` (2026-12-26); `linDisj` and the assembly `opus-zpl-s9e` (2026-12-26).
All proved, standard axioms; `type_of% @Sec9Draft.sigma_ext_exists` matches.
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open DenisAxSchanuel WeakZilberPink ZilberPink Filter

noncomputable section

/-! ### Joint vanishing of Hasse derivatives up to order `ν` -/

section Vanish

variable {k₀ L : Type*} [CommRing k₀] [Field L] [Algebra k₀ L] (D : HasseStr k₀ L)

/-- `D^{(μ)} y = 0` for `0 < μ ≤ ν`. -/
def VanishTo (ν : ℕ) (y : L) : Prop := ∀ μ, 0 < μ → μ ≤ ν → D.hasse μ y = 0

theorem vanishTo_add {ν : ℕ} {x y : L} (hx : VanishTo D ν x) (hy : VanishTo D ν y) :
    VanishTo D ν (x + y) := fun μ h0 h1 => by rw [HasseStr.hasse_add, hx μ h0 h1, hy μ h0 h1, add_zero]

theorem vanishTo_neg {ν : ℕ} {x : L} (hx : VanishTo D ν x) : VanishTo D ν (-x) := fun μ h0 h1 => by
  have := HasseStr.hasse_sub D μ 0 x
  rw [zero_sub, HasseStr.hasse_zero_apply, hx μ h0 h1, sub_zero] at this
  exact this

/-- If `x` vanishes to order `ν`, `D^{(μ)}(x y) = x D^{(μ)} y` for `μ ≤ ν`. -/
theorem hasse_mul_of_vanishTo {ν : ℕ} {x : L} (hx : VanishTo D ν x) (y : L) {μ : ℕ} (hμ : μ ≤ ν) :
    D.hasse μ (x * y) = x * D.hasse μ y := by
  classical
  rw [HasseStr.hasse_mul, Finset.sum_eq_single ((0, μ) : ℕ × ℕ)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hij' : i + j = μ := by simpa using hij
    have hi : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact absurd (by simp at hij'; simp [hij']) hne
      · exact h
    rw [hx i hi (by omega), zero_mul]
  · intro h; exact absurd (by simp) h

theorem vanishTo_mul {ν : ℕ} {x y : L} (hx : VanishTo D ν x) (hy : VanishTo D ν y) :
    VanishTo D ν (x * y) := fun μ h0 h1 => by
  rw [hasse_mul_of_vanishTo D hx y h1, hy μ h0 h1, mul_zero]

theorem vanishTo_inv {ν : ℕ} {x : L} (hx : VanishTo D ν x) : VanishTo D ν x⁻¹ := fun μ h0 h1 => by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero, HasseStr.hasse_zero_apply]
  · have := hasse_mul_of_vanishTo D hx x⁻¹ h1
    rw [mul_inv_cancel₀ hx0, HasseStr.hasse_one_pos D h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hx0

theorem vanishTo_of_const {ν : ℕ} {x : L} (hx : x ∈ D.constField) : VanishTo D ν x :=
  fun μ h0 _ => (HasseStr.mem_constField_iff D x).1 hx μ h0

end Vanish

/-! ### The setting -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
variable (U : Ultrafilter ℕ) (K : IntermediateField (RatFunc Fq) Kb)

/-- Hasse derivatives of elements of `k̄` lying in `K^sep` (`0` elsewhere) (`Sec9Draft.hasseKb`). -/
def hasseKb' (D : HasseStr ℤ (separableClosure K Kb)) (ν : ℕ) (y : Kb) : Kb := by
  classical
  exact if h : y ∈ separableClosure K Kb then (D.hasse ν ⟨y, h⟩ : Kb) else 0

/-- `C^*` (`Sec9Draft.Cstar`). -/
def Cstar' (D : HasseStr ℤ (separableClosure K Kb)) : Set (UPow Kb U) :=
  {x | ∃ a : ℕ → Kb, x = Ultraproduct.mk U _ a ∧
    (∀ᶠ n in (U : Filter ℕ), a n ∈ separableClosure K Kb) ∧
    ∀ ν : ℕ, 0 < ν → ∀ᶠ n in (U : Filter ℕ), hasseKb' K D ν (a n) = 0}

/-- `𝓛 = K^sep C^*` (`Sec9Draft.frakL`). -/
def frakL' (D : HasseStr ℤ (separableClosure K Kb)) : Subfield (UPow Kb U) :=
  Subfield.closure ((diag U '' (separableClosure K Kb : Set Kb)) ∪ Cstar' U K D)

/-- `σL` is `σ ⊗ 1` (`Sec9Draft.IsSigmaExt`). -/
def IsSigmaExt' (D : HasseStr ℤ (separableClosure K Kb)) (σ : Kb ≃ₐ[K] Kb)
    (σL : frakL' U K D ≃+* frakL' U K D) : Prop :=
  (∀ y : frakL' U K D, (y : UPow Kb U) ∈ Cstar' U K D → σL y = y) ∧
    ∀ y : frakL' U K D, ∀ c ∈ separableClosure K Kb, (y : UPow Kb U) = diag U c →
      (σL y : UPow Kb U) = diag U (σ c)

variable {U K}

/-- Membership in `C^*` through vanishing to every finite order. -/
theorem mem_cstar_iff (D : HasseStr ℤ (separableClosure K Kb)) (x : UPow Kb U) :
    x ∈ Cstar' U K D ↔ ∃ a : ℕ → separableClosure K Kb,
      x = Ultraproduct.mk U _ (fun n => (a n : Kb)) ∧
      ∀ ν : ℕ, ∀ᶠ n in (U : Filter ℕ), VanishTo D ν (a n) := by
  classical
  constructor
  · rintro ⟨a, rfl, hmem, hv⟩
    let a' : ℕ → separableClosure K Kb := fun n =>
      if h : a n ∈ separableClosure K Kb then ⟨a n, h⟩ else 0
    refine ⟨a', ?_, fun ν => ?_⟩
    · rw [Ultraproduct.mk_eq_mk_iff]
      filter_upwards [hmem] with n hn
      simp [a', hn]
    · have hall : ∀ᶠ n in (U : Filter ℕ), ∀ μ ∈ Finset.Icc 1 ν, hasseKb' K D μ (a n) = 0 :=
        (Filter.eventually_all_finset _).2 fun μ hμ => hv μ (by simp at hμ; omega)
      filter_upwards [hmem, hall] with n hn hall μ h0 h1
      have := hall μ (by simp; omega)
      simp only [hasseKb', dif_pos hn] at this
      simp only [a', dif_pos hn]
      exact Subtype.ext this
  · rintro ⟨a, rfl, hv⟩
    refine ⟨fun n => (a n : Kb), rfl, Eventually.of_forall fun n => (a n).2, fun ν hν => ?_⟩
    filter_upwards [hv ν] with n hn
    simp only [hasseKb', dif_pos (a n).2]
    rw [hn ν hν le_rfl]
    rfl

/-- `C^*` is a subfield of `𝒦`. -/
def cstarFld (D : HasseStr ℤ (separableClosure K Kb)) : Subfield (UPow Kb U) where
  carrier := Cstar' U K D
  zero_mem' := (mem_cstar_iff D 0).2 ⟨fun _ => 0, (map_zero _).symm,
    fun ν => Eventually.of_forall fun _ μ _ _ => HasseStr.hasse_zero_apply D μ⟩
  one_mem' := (mem_cstar_iff D 1).2 ⟨fun _ => 1, by
      rw [← map_one (Ultraproduct.mk U (fun _ : ℕ => Kb))]; rfl,
    fun ν => Eventually.of_forall fun _ μ h0 _ => HasseStr.hasse_one_pos D h0⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, rfl, ha⟩ := (mem_cstar_iff D x).1 hx
    obtain ⟨b, rfl, hb⟩ := (mem_cstar_iff D y).1 hy
    refine (mem_cstar_iff D _).2 ⟨a + b, ?_, fun ν => ?_⟩
    · rw [← map_add]; rfl
    · filter_upwards [ha ν, hb ν] with n h1 h2 using vanishTo_add D h1 h2
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, rfl, ha⟩ := (mem_cstar_iff D x).1 hx
    obtain ⟨b, rfl, hb⟩ := (mem_cstar_iff D y).1 hy
    refine (mem_cstar_iff D _).2 ⟨a * b, ?_, fun ν => ?_⟩
    · rw [← map_mul]; rfl
    · filter_upwards [ha ν, hb ν] with n h1 h2 using vanishTo_mul D h1 h2
  neg_mem' := by
    intro x hx
    obtain ⟨a, rfl, ha⟩ := (mem_cstar_iff D x).1 hx
    refine (mem_cstar_iff D _).2 ⟨-a, ?_, fun ν => ?_⟩
    · rw [← map_neg]; rfl
    · filter_upwards [ha ν] with n h1 using vanishTo_neg D h1
  inv_mem' := by
    intro x hx
    obtain ⟨a, rfl, ha⟩ := (mem_cstar_iff D x).1 hx
    refine (mem_cstar_iff D _).2 ⟨a⁻¹, ?_, fun ν => ?_⟩
    · rw [mk_inv]; rfl
    · filter_upwards [ha ν] with n h1 using vanishTo_inv D h1

/-- The rows `(D^{(ν)} c_i)_i` of a family linearly independent over the constants span. -/
theorem span_rows_eq_top {L : Type*} [Field L] (D : HasseStr ℤ L) (hD : D.IsIterative) {l : ℕ}
    (c : Fin l → L) (hc : LinearIndependent D.constField c) :
    Submodule.span L (Set.range fun ν : ℕ => fun i => D.hasse ν (c i)) = ⊤ := by
  classical
  have hcol := hasse_c_of_iterative D c hD hc
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  apply hf0
  let e : Fin l → Fin l → L := fun i j => if i = j then 1 else 0
  have hfv : ∀ v : Fin l → L, f v = ∑ i, v i * f (e i) := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    rfl
  have hg : ∀ i, f (e i) = 0 := by
    have := (Fintype.linearIndependent_iff.1 hcol) (fun i => f (e i)) (by
      ext ν
      have hmem : (fun i => D.hasse ν (c i)) ∈ Submodule.span L
          (Set.range fun ν : ℕ => fun i => D.hasse ν (c i)) := Submodule.subset_span ⟨ν, rfl⟩
      have h0 : f (fun i => D.hasse ν (c i)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f) hmem
        rw [hf] at this
        exact (Submodule.mem_bot L).1 this
      rw [hfv] at h0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← h0]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    exact this
  exact LinearMap.ext fun v => by rw [hfv, LinearMap.zero_apply]; simp [hg]

/-- **Linear disjointness, core.** If `c_1, …, c_l ∈ K^sep` are linearly independent over `κ` and
`a_i` are sequences vanishing to every finite order with `∑ a_{i,n} c_i = 0` for `U`-most `n`, then
`a_{i,n} = 0` for `U`-most `n`. -/
theorem cstar_relation {L : Type*} [Field L] (D : HasseStr ℤ L) (hD : D.IsIterative) {l : ℕ}
    (c : Fin l → L) (hc : LinearIndependent D.constField c) (a : Fin l → ℕ → L)
    (ha : ∀ i ν, ∀ᶠ n in (U : Filter ℕ), VanishTo D ν (a i n))
    (h : ∀ᶠ n in (U : Filter ℕ), ∑ i, a i n * c i = 0) :
    ∀ i, ∀ᶠ n in (U : Filter ℕ), a i n = 0 := by
  classical
  set r : ℕ → Fin l → L := fun ν i => D.hasse ν (c i) with hr
  have htop := span_rows_eq_top D hD c hc
  -- finitely many rows suffice
  have hfin : ∀ i : Fin l, ∃ T : Finset (Fin l → L), (T : Set (Fin l → L)) ⊆ Set.range r ∧
      Pi.single i 1 ∈ Submodule.span L (T : Set (Fin l → L)) := fun i =>
    Submodule.mem_span_finite_of_mem_span (by rw [htop]; trivial)
  choose T hTr hTs using hfin
  let idx : (Fin l → L) → ℕ := fun t => if h : t ∈ Set.range r then Classical.choose h else 0
  let N : ℕ := (Finset.univ.biUnion T).sup idx
  have hTN : ∀ i, (T i : Set (Fin l → L)) ⊆ r '' Set.Iic N := by
    intro i t ht
    have hm : t ∈ Set.range r := hTr i ht
    refine ⟨idx t, ?_, ?_⟩
    · exact Finset.le_sup (f := idx) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩)
    · simp only [idx, dif_pos hm]
      exact Classical.choose_spec hm
  have hall : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ Finset.univ, VanishTo D N (a i n) :=
    (Filter.eventually_all_finset _).2 fun i _ => ha i N
  intro i0
  filter_upwards [hall, h] with n hv hsum
  let φ : (Fin l → L) →ₗ[L] L := ∑ j, a j n • LinearMap.proj j
  have hφ : ∀ v, φ v = ∑ j, a j n * v j := fun v => by simp [φ]
  have hker : Submodule.span L (r '' Set.Iic N) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hφ]
    have h0 : D.hasse ν (∑ j, a j n * c j) = 0 := by rw [hsum, HasseStr.hasse_zero_apply]
    rw [HasseStr.hasse_sum] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ =>
      (hasse_mul_of_vanishTo D (hv j (Finset.mem_univ _)) (c j) hν).symm
  have := hker (Submodule.span_mono (hTN i0) (hTs i0))
  rw [LinearMap.mem_ker, hφ] at this
  simpa [Pi.single_apply] using this

/-! ### The assembly -/

omit [Fintype Fq] [IsAlgClosed Kb] in
/-- `σ` maps `K^sep` into itself. -/
theorem sigma_mem_ksep (σ : Kb ≃ₐ[K] Kb) {y : Kb} (hy : y ∈ separableClosure K Kb) :
    σ y ∈ separableClosure K Kb := by
  rw [mem_separableClosure_iff] at hy ⊢
  unfold IsSeparable at hy ⊢
  rwa [minpoly.algEquiv_eq σ y]

omit [Fintype Fq] [IsAlgClosed Kb] in
/-- The restriction of `σ` to `K^sep`. -/
def sigmaS (σ : Kb ≃ₐ[K] Kb) : separableClosure K Kb ≃+* separableClosure K Kb where
  toFun y := ⟨σ y, sigma_mem_ksep σ y.2⟩
  invFun y := ⟨σ.symm y, sigma_mem_ksep σ.symm y.2⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply y)
  right_inv y := Subtype.ext (σ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul σ (x : Kb) (y : Kb))
  map_add' x y := Subtype.ext (map_add σ (x : Kb) (y : Kb))

variable (U) in
/-- The diagonal embedding `K^sep → 𝒦`. -/
def dK : separableClosure K Kb →+* UPow Kb U :=
  (Ultraproduct.mk U (fun _ : ℕ => Kb)).comp
    ((Pi.constRingHom ℕ Kb).comp (algebraMap (separableClosure K Kb) Kb))

theorem dK_apply (y : separableClosure K Kb) : dK (K := K) U y = diag U (y : Kb) := rfl

/-- Linear independence over the diagonal constants transfers to linear independence over `C^*`. -/
theorem linIndep_over_cstar (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    {l : ℕ} (c : Fin l → separableClosure K Kb) (hc : LinearIndependent D.constField c)
    (g : Fin l → UPow Kb U) (hg : ∀ j, g j ∈ Cstar' U K D)
    (hsum : ∑ j, g j * dK (K := K) U (c j) = 0) : ∀ j, g j = 0 := by
  classical
  have iter := isIterative_of_taylor_proof K t₀ ht₀ D hD
  choose a ha hv using fun j => (mem_cstar_iff D (g j)).1 (hg j)
  have hrel : ∀ᶠ n in (U : Filter ℕ), ∑ j, a j n * c j = 0 := by
    have : Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => ((∑ j, a j n * c j : separableClosure K Kb) : Kb)) = 0 := by
      rw [← hsum]
      rw [show (fun n => ((∑ j, a j n * c j : separableClosure K Kb) : Kb)) =
          ∑ j, ((fun n => (a j n : Kb)) * fun _ => (c j : Kb)) from by
            ext n; simp [Finset.sum_apply], map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ha j]; rfl
    rw [Ultraproduct.mk_eq_zero_iff] at this
    filter_upwards [this] with n hn
    exact Subtype.ext hn
  intro j
  rw [ha j, Ultraproduct.mk_eq_zero_iff]
  filter_upwards [cstar_relation (U := U) D iter c hc a hv hrel j] with n hn
  rw [hn]; rfl

variable (U K) in
/-- The base field `κ` (diagonal constants). -/
def kappaF (D : HasseStr ℤ (separableClosure K Kb)) : Subfield (UPow Kb U) :=
  D.constField.map (dK (K := K) U)

variable (U K) in
/-- `A = diag(K^sep)` as a `κ`-subalgebra. -/
def algA (D : HasseStr ℤ (separableClosure K Kb)) : Subalgebra (kappaF U K D) (UPow Kb U) :=
  { (dK (K := K) U).rangeS with
    algebraMap_mem' := fun r => by
      obtain ⟨y, -, hy⟩ := Subfield.mem_map.1 r.2
      exact ⟨y, hy⟩ }

variable (U K) in
/-- `B = C^*` as a `κ`-subalgebra. -/
def algB (D : HasseStr ℤ (separableClosure K Kb)) : Subalgebra (kappaF U K D) (UPow Kb U) :=
  { (cstarFld (U := U) D).toSubsemiring with
    algebraMap_mem' := fun r => by
      obtain ⟨y, hy, hyr⟩ := Subfield.mem_map.1 r.2
      show (r : UPow Kb U) ∈ Cstar' U K D
      rw [← hyr]
      exact (mem_cstar_iff D _).2 ⟨fun _ => y, rfl,
        fun ν => Eventually.of_forall fun _ => vanishTo_of_const D hy⟩ }

theorem mem_algA_iff (D : HasseStr ℤ (separableClosure K Kb)) (z : UPow Kb U) :
    z ∈ algA U K D ↔ ∃ y, dK (K := K) U y = z := Iff.rfl

theorem mem_algB_iff (D : HasseStr ℤ (separableClosure K Kb)) (z : UPow Kb U) :
    z ∈ algB U K D ↔ z ∈ Cstar' U K D := Iff.rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **`K^sep` and `C^*` are linearly disjoint over `κ`.** -/
theorem linDisj (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) :
    (algA U K D).LinearDisjoint (algB U K D) := by
  classical
  let a := Module.Basis.ofVectorSpace (kappaF U K D) (algA U K D)
  refine Subalgebra.LinearDisjoint.of_basis_left _ _ a ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  choose c hc using fun j => (mem_algA_iff (U := U) D ((a j : algA U K D) : UPow Kb U)).1 (a j).2
  let e := s.equivFin
  let c' : Fin s.card → separableClosure K Kb := fun k => c (e.symm k)
  have hA : LinearIndependent (kappaF U K D) a := a.linearIndependent
  have hli : LinearIndependent D.constField c' := by
    rw [Fintype.linearIndependent_iff]
    intro r hr k
    have hmem : ∀ k, dK (K := K) U (r k : separableClosure K Kb) ∈ kappaF U K D := fun k =>
      Subfield.mem_map.2 ⟨r k, (r k).2, rfl⟩
    let r' : (Fin s.card) → kappaF U K D := fun k => ⟨_, hmem k⟩
    have hA' := (linearIndependent_iff'.1 hA) (s.attach.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun j => if h : j ∈ s then r' (e ⟨j, h⟩) else 0)
    have hsum0 : ∑ k, (dK (K := K) U (r k : separableClosure K Kb)) * dK (K := K) U (c' k) = 0 := by
      have := congrArg (dK (K := K) U) hr
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      show _ = dK (K := K) U ((r k : separableClosure K Kb) * c' k)
      rw [RingHom.map_mul]
    have hz : ∑ j ∈ s.attach.map ⟨Subtype.val, Subtype.val_injective⟩,
        (if h : j ∈ s then r' (e ⟨j, h⟩) else 0) • a j = 0 := by
      apply Subtype.ext
      rw [Finset.sum_map, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, ← hsum0,
        ← e.sum_comp, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.Embedding.coeFn_mk, dif_pos j.2, Subtype.coe_eta, c', r',
        Equiv.symm_apply_apply]
      show (dK (K := K) U (r (e j) : separableClosure K Kb)) * (a j : UPow Kb U) = _
      rw [← hc]
    have := hA' hz (e.symm k).1 (Finset.mem_map.2 ⟨e.symm k, Finset.mem_attach _ _, rfl⟩)
    rw [dif_pos (e.symm k).2] at this
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply] at this
    have h0 : dK (K := K) U (r k : separableClosure K Kb) = 0 := congrArg Subtype.val this
    rw [map_eq_zero_iff _ (dK (K := K) U).injective] at h0
    exact Subtype.ext h0
  have hrel := linIndep_over_cstar (U := U) t₀ ht₀ D hD c' hli
    (fun k => ((g (e.symm k) : algB U K D) : UPow Kb U)) (fun k => (g (e.symm k)).2) (by
      rw [← hg, ← Finset.sum_coe_sort s, ← e.symm.sum_comp (fun j : s => g j • (⇑(algA U K D).val ∘ ⇑a) j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply, Subalgebra.coe_val, c']
      rw [Subalgebra.smul_def, hc]; rfl)
  have := hrel (e ⟨i, hi⟩)
  simp only [Equiv.symm_apply_apply] at this
  exact Subtype.ext this

/-! ### The automorphism `σ_A` of `A = diag(K^sep)` -/

set_option synthInstance.maxHeartbeats 400000

/-- `K^sep → A`. -/
def fA (D : HasseStr ℤ (separableClosure K Kb)) : separableClosure K Kb →+* algA U K D where
  toFun y := ⟨dK (K := K) U y, y, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

/-- `K^sep ≃+* A`. -/
def eA (D : HasseStr ℤ (separableClosure K Kb)) : separableClosure K Kb ≃+* algA U K D :=
  RingEquiv.ofBijective (fA (U := U) D)
    ⟨fun x y h => (dK (K := K) U).injective (congrArg Subtype.val h),
      fun z => by obtain ⟨y, hy⟩ := z.2; exact ⟨y, Subtype.ext hy⟩⟩

theorem eA_val (D : HasseStr ℤ (separableClosure K Kb)) (y : separableClosure K Kb) :
    ((eA (U := U) D y : algA U K D) : UPow Kb U) = dK (K := K) U y := rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- `σ_A = σ` on `A`, `κ`-linear when `σ` fixes the constants. -/
def sigmaA (D : HasseStr ℤ (separableClosure K Kb)) (σ : Kb ≃ₐ[K] Kb)
    (hfix : ∀ y ∈ D.constField, σ (y : Kb) = y) : algA U K D ≃ₐ[kappaF U K D] algA U K D :=
  AlgEquiv.ofRingEquiv (f := ((eA (U := U) D).symm.trans (sigmaS σ)).trans (eA (U := U) D)) (by
    intro r
    obtain ⟨y, hy, hyr⟩ := Subfield.mem_map.1 r.2
    have h1 : algebraMap (kappaF U K D) (algA U K D) r = eA (U := U) D y :=
      Subtype.ext (by rw [eA_val, dK_apply]; exact hyr.symm.trans rfl)
    rw [h1]
    simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    congr 1
    exact Subtype.ext (hfix y hy))

theorem sigmaA_val (D : HasseStr ℤ (separableClosure K Kb)) (σ : Kb ≃ₐ[K] Kb)
    (hfix : ∀ y ∈ D.constField, σ (y : Kb) = y) (y : separableClosure K Kb) :
    ((sigmaA (U := U) D σ hfix (eA (U := U) D y) : algA U K D) : UPow Kb U) =
      diag U (σ (y : Kb)) := by
  show ((eA (U := U) D (sigmaS σ ((eA (U := U) D).symm (eA (U := U) D y))) : algA U K D) : UPow Kb U) = _
  rw [RingEquiv.symm_apply_apply, eA_val, dK_apply]
  rfl

/-! ### `𝓛` is the fraction field of `A ⊔ B` -/

theorem cstar_sub_frakL (D : HasseStr ℤ (separableClosure K Kb)) :
    Cstar' U K D ⊆ frakL' U K D := fun _ h => Subfield.subset_closure (Or.inr h)

theorem diag_sub_frakL (D : HasseStr ℤ (separableClosure K Kb)) (y : separableClosure K Kb) :
    dK (K := K) U y ∈ frakL' U K D := Subfield.subset_closure (Or.inl ⟨y, y.2, rfl⟩)

set_option synthInstance.maxHeartbeats 400000 in
theorem sup_le_frakL (D : HasseStr ℤ (separableClosure K Kb)) :
    ∀ z ∈ algA U K D ⊔ algB U K D, z ∈ frakL' U K D := by
  let Lalg : Subalgebra (kappaF U K D) (UPow Kb U) :=
    { (frakL' U K D).toSubring with
      algebraMap_mem' := fun r => cstar_sub_frakL D ((algB U K D).algebraMap_mem r) }
  have h : algA U K D ⊔ algB U K D ≤ Lalg := sup_le
    (fun z hz => by obtain ⟨y, rfl⟩ := hz; exact diag_sub_frakL D y)
    (fun z hz => cstar_sub_frakL D hz)
  exact fun z hz => h hz

set_option synthInstance.maxHeartbeats 400000 in
/-- The inclusion `A ⊔ B → 𝓛`. -/
def iotaL (D : HasseStr ℤ (separableClosure K Kb)) :
    ↥(algA U K D ⊔ algB U K D) →+* frakL' U K D where
  toFun z := ⟨z.1, sup_le_frakL D z.1 z.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem isFractionRing_frakL (D : HasseStr ℤ (separableClosure K Kb)) :
    letI := (iotaL (U := U) D).toAlgebra
    IsFractionRing ↥(algA U K D ⊔ algB U K D) (frakL' U K D) := by
  letI := (iotaL (U := U) D).toAlgebra
  haveI : FaithfulSMul ↥(algA U K D ⊔ algB U K D) (frakL' U K D) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (by
      intro x y h
      have := congrArg (fun t : frakL' U K D => (t : UPow Kb U)) h
      exact Subtype.ext this)
  refine IsFractionRing.of_field _ _ fun z => ?_
  have hz := z.2
  unfold frakL' at hz
  rw [Subfield.mem_closure_iff] at hz
  obtain ⟨y, hy, x, hx, hxy⟩ := hz
  have hle : Subring.closure ((diag U '' (separableClosure K Kb : Set Kb)) ∪ Cstar' U K D) ≤
      (algA U K D ⊔ algB U K D).toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | hc)
    · exact (le_sup_left : algA U K D ≤ _) ⟨⟨c, hc⟩, rfl⟩
    · exact (le_sup_right : algB U K D ≤ _) hc
  refine ⟨⟨y, hle hy⟩, ⟨x, hle hx⟩, Subtype.ext ?_⟩
  rw [← hxy]
  show _ = ((iotaL (U := U) D ⟨y, hle hy⟩ / iotaL (U := U) D ⟨x, hle hx⟩ : frakL' U K D) : UPow Kb U)
  rw [Subfield.coe_div]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The extension `σ ⊗ 1`** (exact statement `Sec9Draft.sigma_ext_exists`, definitions unfolded). -/
theorem sigma_ext_exists_proof [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U₁ : Ultrafilter ℕ)
    (M : ℕ → ℝ) (hq : Fintype.card Fq = p ^ w)
    (hU : (U₁ : Filter ℕ) ≤ cofinite ∧ (∀ n, 0 < M n) ∧ Tendsto M atTop atTop)
    (K₁ : IntermediateField (RatFunc Fq) Kb) (hKf : FiniteDimensional (RatFunc Fq) K₁)
    (t₀ : Kb) (ht₀ : t₀ ∈ K₁ ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K₁, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K₁ Kb))
    (hD : D.IsTaylor (algebraMap K₁ (separableClosure K₁ Kb) ⟨t₀, ht₀.1⟩))
    (σ : Kb ≃ₐ[K₁] Kb)
    (hσ : ∀ x : Kb, (∃ j : ℕ, 0 < j ∧ x ^ (Fintype.card Fq ^ j) = x) → σ x = twistPow Fq 0 x) :
    ∃ σL : frakL' U₁ K₁ D ≃+* frakL' U₁ K₁ D, IsSigmaExt' U₁ K₁ D σ σL := by
  classical
  have hfix : ∀ y ∈ D.constField, σ (y : Kb) = y := by
    intro y hy
    obtain ⟨j, hj, hyj⟩ := (hasse_b_proof K₁ t₀ ht₀ D hD y).1 hy
    rw [hσ _ ⟨j, hj, hyj⟩]
    simp [twistPow]
  have hLD := linDisj (U := U₁) t₀ ht₀ D hD
  let σA := sigmaA (U := U₁) D σ hfix
  let Φ : ↥(algA U₁ K₁ D ⊔ algB U₁ K₁ D) ≃ₐ[kappaF U₁ K₁ D] ↥(algA U₁ K₁ D ⊔ algB U₁ K₁ D) :=
    hLD.mulMap.symm.trans ((Algebra.TensorProduct.congr σA AlgEquiv.refl).trans hLD.mulMap)
  letI := (iotaL (U := U₁) D).toAlgebra
  haveI := isFractionRing_frakL (U := U₁) D
  let σL : frakL' U₁ K₁ D ≃+* frakL' U₁ K₁ D :=
    IsFractionRing.ringEquivOfRingEquiv Φ.toRingEquiv
  have hσL : ∀ z, σL (iotaL (U := U₁) D z) = iotaL (U := U₁) D (Φ z) := fun z =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ.toRingEquiv z
  have hΦ : ∀ (a : algA U₁ K₁ D) (b : algB U₁ K₁ D),
      Φ (hLD.mulMap (a ⊗ₜ b)) = hLD.mulMap (σA a ⊗ₜ b) := by
    intro a b
    simp only [Φ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨σL, ?_, ?_⟩
  · intro y hy
    have hyB : (y : UPow Kb U₁) ∈ algB U₁ K₁ D := hy
    have hz : y = iotaL (U := U₁) D (hLD.mulMap (1 ⊗ₜ ⟨y, hyB⟩)) := Subtype.ext (by
      show (y : UPow Kb U₁) = 1 * (y : UPow Kb U₁)
      rw [one_mul])
    rw [hz, hσL, hΦ, map_one]
  · intro y c hc hy
    let a : algA U₁ K₁ D := eA (U := U₁) D ⟨c, hc⟩
    have hz : y = iotaL (U := U₁) D (hLD.mulMap (a ⊗ₜ 1)) := Subtype.ext (by
      show (y : UPow Kb U₁) = (a : UPow Kb U₁) * 1
      rw [mul_one, hy]
      rfl)
    rw [hz, hσL, hΦ]
    show ((σA a : algA U₁ K₁ D) : UPow Kb U₁) * 1 = _
    rw [mul_one]
    exact sigmaA_val (U := U₁) D σ hfix ⟨c, hc⟩

end

end ZilberPinkLowDim.Sec9Proofs
