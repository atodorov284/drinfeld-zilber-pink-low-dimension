module

public import Mathlib
public import DrinfeldZilberPinkLowDim.Infra.Colength

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Truncated local lengths and formal substitutions (infrastructure for ZL-13)

The truncated comparison in the first paragraph of the proof of `lem:multiplicity` in
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`: for `s ∈ k⟦w⟧^n` with
`s_i ≡ w_i mod 𝔪^2` (e.g. `s = exp_G(w)`), a point `P` and an ideal `I ⊆ k[Y]`,

`length 𝒪_{𝔸^n,P} ⧸ (I + 𝔪_P^j) = length k⟦w⟧ ⧸ (I(P + s) + 𝔪^j)`.

The ring map `θ : k[Y] → k⟦w⟧`, `f ↦ f(P + s)`, factors as translation by `P`, inclusion of
polynomials, and the substitution `Φ : w ↦ s`. Modulo `𝔪^j`, `Φ` is bijective (it is the identity
on the associated graded ring), polynomials surject, and `θ⁻¹(𝔪^j) = 𝔪_P^j`. Hence `θ` extends to
a surjection `𝒪_{𝔸^n,P} → k⟦w⟧ ⧸ (I(P + s) + 𝔪^j)` with kernel `I 𝒪 + 𝔪^j`.
-/

namespace ZilberPinkLowDim.TruncLocal

open MvPowerSeries Colength

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-! ### The substitution `Φ : w ↦ s` modulo `𝔪^j` -/

section Phi

variable (s : Fin n → MvPowerSeries (Fin n) k) (hs0 : ∀ i, constantCoeff (s i) = 0)

/-- The substitution `w ↦ s`. -/
def Φ : MvPowerSeries (Fin n) k →ₐ[k] MvPowerSeries (Fin n) k :=
  substAlgHom (hasSubst_of_constantCoeff_zero hs0)

theorem Φ_X (i : Fin n) : Φ s hs0 (X i) = s i := substAlgHom_X _ i

theorem mem_maxI_iff (f : MvPowerSeries (Fin n) k) : f ∈ maxI k n ↔ constantCoeff f = 0 := by
  constructor
  · intro hf
    have := lowZero_of_mem_pow (k := k) (n := n) 1 (f := f) (by rw [pow_one]; exact hf) 0 (by simp)
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using this
  · intro hf
    simpa [hf] using sub_C_mem_maxI f

theorem map_maxI_le : Ideal.map (Φ s hs0) (maxI k n) ≤ maxI k n := by
  rw [maxI, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Φ_X]
  exact (mem_maxI_iff _).2 (hs0 i)

theorem Φ_mem_pow {d : ℕ} {f : MvPowerSeries (Fin n) k} (hf : f ∈ maxI k n ^ d) :
    Φ s hs0 f ∈ maxI k n ^ d := by
  have h : Ideal.map (Φ s hs0) (maxI k n ^ d) ≤ maxI k n ^ d := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maxI_le s hs0) d
  exact h (Ideal.mem_map_of_mem _ hf)

theorem Φ_mem_maxI {f : MvPowerSeries (Fin n) k} (hf : f ∈ maxI k n) : Φ s hs0 f ∈ maxI k n := by
  have := Φ_mem_pow s hs0 (d := 1) (by rw [pow_one]; exact hf)
  rwa [pow_one] at this

theorem Φ_C (c : k) : Φ s hs0 (MvPowerSeries.C c) = MvPowerSeries.C c := by
  rw [show MvPowerSeries.C c = algebraMap k (MvPowerSeries (Fin n) k) c by
    simp [MvPowerSeries.algebraMap_apply], AlgHom.commutes]

theorem Φ_sub_mem_maxI (f : MvPowerSeries (Fin n) k) : Φ s hs0 f - f ∈ maxI k n := by
  have hg := sub_C_mem_maxI f
  set g := f - MvPowerSeries.C (constantCoeff f)
  have hf : f = MvPowerSeries.C (constantCoeff f) + g := by simp [g]
  have hC := Φ_C s hs0 (constantCoeff f)
  rw [hf, map_add, hC, add_sub_add_left_eq_sub]
  exact Ideal.sub_mem _ (Φ_mem_maxI s hs0 hg) hg

variable (hs : ∀ i, s i - X i ∈ maxI k n ^ 2)
include hs

theorem Φ_sub_mem_sq {a : MvPowerSeries (Fin n) k} (ha : a ∈ maxI k n) :
    Φ s hs0 a - a ∈ maxI k n ^ 2 := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [Φ_X]
    exact hs i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, map_mul,
      show Φ s hs0 c * Φ s hs0 x - c * x = (Φ s hs0 c - c) * Φ s hs0 x + c * (Φ s hs0 x - x) by
        ring]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hx)
    rw [pow_two]
    exact Ideal.mul_mem_mul (Φ_sub_mem_maxI s hs0 c) (Φ_mem_maxI s hs0 hxm)

theorem Φ_sub_mem_pow (d : ℕ) {f : MvPowerSeries (Fin n) k} (hf : f ∈ maxI k n ^ d) :
    Φ s hs0 f - f ∈ maxI k n ^ (d + 1) := by
  induction d generalizing f with
  | zero => simpa using Φ_sub_mem_maxI s hs0 f
  | succ d ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [map_mul,
        show Φ s hs0 a * Φ s hs0 b - a * b = (Φ s hs0 a - a) * Φ s hs0 b + a * (Φ s hs0 b - b) by
          ring]
      refine Ideal.add_mem _ ?_ ?_
      · rw [show d + 1 + 1 = 2 + d by omega, pow_add]
        exact Ideal.mul_mem_mul (Φ_sub_mem_sq s hs0 hs ha) (Φ_mem_pow s hs0 hb)
      · rw [show d + 1 + 1 = 1 + (d + 1) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul ha (ih hb)
    · rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ hx hy

theorem mem_pow_of_Φ_mem {j : ℕ} {f : MvPowerSeries (Fin n) k} (hf : Φ s hs0 f ∈ maxI k n ^ j) :
    f ∈ maxI k n ^ j := by
  suffices ∀ d ≤ j, f ∈ maxI k n ^ d from this j le_rfl
  intro d
  induction d with
  | zero => intro; simp
  | succ d ih =>
    intro hd
    have h1 := Φ_sub_mem_pow s hs0 hs d (ih (by omega))
    have h2 : Φ s hs0 f ∈ maxI k n ^ (d + 1) := Ideal.pow_le_pow_right hd hf
    have := Ideal.sub_mem _ h2 h1
    simpa using this

theorem exists_Φ_sub_mem (r : ℕ) (g : MvPowerSeries (Fin n) k) :
    ∃ f, g - Φ s hs0 f ∈ maxI k n ^ r := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f + (g - Φ s hs0 f), ?_⟩
    have := Φ_sub_mem_pow s hs0 hs r hf
    have h' : g - Φ s hs0 (f + (g - Φ s hs0 f)) =
        -(Φ s hs0 (g - Φ s hs0 f) - (g - Φ s hs0 f)) := by
      rw [map_add]; ring
    rw [h']
    exact (Ideal.neg_mem_iff _).2 this

end Phi

/-! ### Polynomials modulo `𝔪^j` -/

theorem exists_poly_sub_mem (j : ℕ) (g : MvPowerSeries (Fin n) k) :
    ∃ q : MvPolynomial (Fin n) k, g - (q : MvPowerSeries (Fin n) k) ∈ maxI k n ^ j := by
  classical
  refine ⟨∑ d ∈ monos n j, MvPolynomial.monomial d (MvPowerSeries.coeff d g), ?_⟩
  refine mem_pow_of_lowZero j fun d hd => ?_
  rw [map_sub, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single d (fun b _ hb => by rw [MvPolynomial.coeff_monomial, if_neg hb])
    (fun h => absurd (mem_monos.2 hd) h), MvPolynomial.coeff_monomial, if_pos rfl, sub_self]

theorem mem_pow_idealOfVars_of_coe {j : ℕ} {q : MvPolynomial (Fin n) k}
    (hq : (q : MvPowerSeries (Fin n) k) ∈ maxI k n ^ j) :
    q ∈ MvPolynomial.idealOfVars (Fin n) k ^ j := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff]
  intro x hx
  by_contra h
  have := lowZero_of_mem_pow j hq x (by omega)
  rw [MvPolynomial.coeff_coe] at this
  exact (MvPolynomial.mem_support_iff.1 hx) this

/-! ### Translation by `P` -/

/-- `f ↦ f(P + Y)`. -/
def τ (P : Fin n → k) : MvPolynomial (Fin n) k ≃ₐ[k] MvPolynomial (Fin n) k :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun i => MvPolynomial.C (P i) + MvPolynomial.X i)
    (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C (P i))
    (MvPolynomial.algHom_ext fun i => by simp)
    (MvPolynomial.algHom_ext fun i => by simp)

theorem τ_X (P : Fin n → k) (i : Fin n) :
    τ P (MvPolynomial.X i) = MvPolynomial.C (P i) + MvPolynomial.X i := by
  simp [τ]

/-- The maximal ideal of `P`. -/
abbrev ptIdeal (P : Fin n → k) : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (MvPolynomial.eval P)

instance ptIdeal_isPrime (P : Fin n → k) : (ptIdeal P).IsPrime := RingHom.ker_isPrime _

theorem eval_zero_τ (P : Fin n → k) (f : MvPolynomial (Fin n) k) :
    MvPolynomial.eval 0 (τ P f) = MvPolynomial.eval P f := by
  have : (MvPolynomial.eval (0 : Fin n → k)).comp (τ P : MvPolynomial (Fin n) k →+* _) =
      MvPolynomial.eval P := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [τ]
    · simp [τ]
  exact congrArg (fun φ => φ f) this

theorem comap_τ_idealOfVars (P : Fin n → k) :
    Ideal.comap (τ P) (MvPolynomial.idealOfVars (Fin n) k) = ptIdeal P := by
  ext f
  rw [Ideal.mem_comap, RingHom.mem_ker, ← eval_zero_τ, ← pow_one (MvPolynomial.idealOfVars _ _),
    MvPolynomial.mem_pow_idealOfVars_iff, MvPolynomial.eval_zero]
  constructor
  · intro h
    by_contra h'
    have := h 0 (MvPolynomial.mem_support_iff.2 h')
    simp at this
  · intro h x hx
    by_contra h'
    have hx0 : x = 0 := (Finsupp.degree_eq_zero_iff x).1 (by omega)
    subst hx0
    exact MvPolynomial.mem_support_iff.1 hx h

theorem mem_ptIdeal_pow_iff (P : Fin n → k) (j : ℕ) (u : MvPolynomial (Fin n) k) :
    u ∈ ptIdeal P ^ j ↔ τ P u ∈ MvPolynomial.idealOfVars (Fin n) k ^ j := by
  have h : Ideal.comap (τ P) (MvPolynomial.idealOfVars (Fin n) k ^ j) = ptIdeal P ^ j := by
    let e := (τ P).toRingEquiv
    have hc : ∀ I : Ideal (MvPolynomial (Fin n) k),
        Ideal.comap (τ P) I = Ideal.map (e.symm : MvPolynomial (Fin n) k →+* _) I := fun I => by
      have := Ideal.map_comap_of_equiv (I := I) e.symm
      rw [RingEquiv.symm_symm] at this
      rw [this]
      rfl
    rw [← comap_τ_idealOfVars, hc, hc, Ideal.map_pow]
  rw [← h, Ideal.mem_comap]

/-! ### The map `θ : f ↦ f(P + s)` -/

section Theta

variable (s : Fin n → MvPowerSeries (Fin n) k) (hs0 : ∀ i, constantCoeff (s i) = 0)
  (P : Fin n → k)
include hs0

theorem substHom_eq (f : MvPolynomial (Fin n) k) :
    substHom s P f = Φ s hs0 ((τ P f : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k) := by
  have : substHom s P = ((Φ s hs0 : MvPowerSeries (Fin n) k →+* _).comp
      (MvPolynomial.coeToMvPowerSeries.ringHom)).comp (τ P : MvPolynomial (Fin n) k →+* _) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [substHom, τ, MvPolynomial.coeToMvPowerSeries.ringHom_apply, Φ_C,
        MvPowerSeries.algebraMap_apply, MvPolynomial.coe_C]
    · simp [substHom, τ, MvPolynomial.coeToMvPowerSeries.ringHom_apply, Φ_X, Φ_C,
        MvPowerSeries.algebraMap_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
        MvPolynomial.coe_add]
  exact congrArg (fun φ => φ f) this

theorem constantCoeff_substHom (f : MvPolynomial (Fin n) k) :
    constantCoeff (substHom s P f) = MvPolynomial.eval P f := by
  have : (constantCoeff : MvPowerSeries (Fin n) k →+* k).comp (substHom s P) =
      MvPolynomial.eval P := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [substHom, MvPowerSeries.algebraMap_apply]
    · simp [substHom, hs0, MvPowerSeries.algebraMap_apply]
  exact congrArg (fun φ => φ f) this

theorem substHom_mem_pow {j : ℕ} {u : MvPolynomial (Fin n) k} (hu : u ∈ ptIdeal P ^ j) :
    substHom s P u ∈ maxI k n ^ j := by
  have h1 : Ideal.map (substHom s P) (ptIdeal P) ≤ maxI k n := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, mem_maxI_iff, constantCoeff_substHom s hs0]
    exact hf
  have h : Ideal.map (substHom s P) (ptIdeal P ^ j) ≤ maxI k n ^ j := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono h1 j
  exact h (Ideal.mem_map_of_mem _ hu)

variable (hs : ∀ i, s i - X i ∈ maxI k n ^ 2)
include hs

theorem exists_substHom_sub_mem (j : ℕ) (g : MvPowerSeries (Fin n) k) :
    ∃ u, g - substHom s P u ∈ maxI k n ^ j := by
  obtain ⟨f, hf⟩ := exists_Φ_sub_mem s hs0 hs j g
  obtain ⟨q, hq⟩ := exists_poly_sub_mem j f
  refine ⟨(τ P).symm q, ?_⟩
  rw [substHom_eq s hs0, AlgEquiv.apply_symm_apply]
  have := Φ_mem_pow s hs0 hq
  rw [map_sub] at this
  have h := Ideal.add_mem _ hf this
  simpa using h

theorem mem_ptIdeal_pow_of_substHom {j : ℕ} {u : MvPolynomial (Fin n) k}
    (hu : substHom s P u ∈ maxI k n ^ j) : u ∈ ptIdeal P ^ j := by
  rw [substHom_eq s hs0] at hu
  rw [mem_ptIdeal_pow_iff]
  exact mem_pow_idealOfVars_of_coe (mem_pow_of_Φ_mem s hs0 hs hu)

/-- **Core.** `θ(a) ∈ θ(I) k⟦w⟧ + 𝔪^j` implies `a ∈ I + 𝔪_P^j`. -/
theorem mem_of_substHom_mem (I : Ideal (MvPolynomial (Fin n) k)) (j : ℕ)
    {a : MvPolynomial (Fin n) k} (ha : substHom s P a ∈ Ideal.map (substHom s P) I ⊔ maxI k n ^ j) :
    a ∈ I ⊔ ptIdeal P ^ j := by
  let D : Ideal (MvPowerSeries (Fin n) k) :=
    { carrier := {y | ∃ u ∈ I, y - substHom s P u ∈ maxI k n ^ j}
      add_mem' := by
        rintro x y ⟨u, hu, hxu⟩ ⟨v, hv, hyv⟩
        refine ⟨u + v, I.add_mem hu hv, ?_⟩
        rw [map_add, add_sub_add_comm]
        exact Ideal.add_mem _ hxu hyv
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      smul_mem' := by
        rintro c x ⟨u, hu, hxu⟩
        obtain ⟨c', hc'⟩ := exists_substHom_sub_mem s hs0 P hs j c
        refine ⟨c' * u, I.mul_mem_left _ hu, ?_⟩
        rw [smul_eq_mul, map_mul,
          show c * x - substHom s P c' * substHom s P u =
            c * (x - substHom s P u) + (c - substHom s P c') * substHom s P u by ring]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxu) (Ideal.mul_mem_right _ _ hc') }
  have hle : Ideal.map (substHom s P) I ⊔ maxI k n ^ j ≤ D := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro u hu
      exact ⟨u, hu, by simp⟩
    · intro y hy
      exact ⟨0, I.zero_mem, by simpa using hy⟩
  obtain ⟨u, hu, hau⟩ := hle ha
  rw [← map_sub] at hau
  have := mem_ptIdeal_pow_of_substHom s hs0 P hs hau
  have h := Ideal.add_mem _ ((le_sup_left : I ≤ I ⊔ ptIdeal P ^ j) hu)
    ((le_sup_right : ptIdeal P ^ j ≤ I ⊔ ptIdeal P ^ j) this)
  simpa using h

/-! ### Localization -/

/-- **The truncated comparison.** -/
theorem length_loc_eq_truncLength (I : Ideal (MvPolynomial (Fin n) k)) (j : ℕ) :
    Module.length (Localization.AtPrime (ptIdeal P))
      (Localization.AtPrime (ptIdeal P) ⧸ (Ideal.map (algebraMap (MvPolynomial (Fin n) k)
        (Localization.AtPrime (ptIdeal P))) I ⊔
          IsLocalRing.maximalIdeal (Localization.AtPrime (ptIdeal P)) ^ j)) =
      truncLength (Ideal.map (substHom s P) I) j := by
  set L := Localization.AtPrime (ptIdeal P)
  set J := Ideal.map (substHom s P) I ⊔ maxI k n ^ j
  set Q := MvPowerSeries (Fin n) k ⧸ J
  have hunit : ∀ y : (ptIdeal P).primeCompl, IsUnit (substHom s P y) := by
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_substHom s hs0]
    exact isUnit_iff_ne_zero.2 y.2
  let Θ : L →+* MvPowerSeries (Fin n) k := IsLocalization.lift hunit
  let Ψ : L →+* Q := (Ideal.Quotient.mk J).comp Θ
  have hΨ : ∀ u, Ψ (algebraMap _ L u) = Ideal.Quotient.mk J (substHom s P u) := fun u => by
    simp [Ψ, Θ, IsLocalization.lift_eq]
  have hsurj : Function.Surjective Ψ := by
    intro q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨u, hu⟩ := exists_substHom_sub_mem s hs0 P hs j g
    refine ⟨algebraMap _ L u, ?_⟩
    rw [hΨ, Ideal.Quotient.eq]
    have := (le_sup_right : maxI k n ^ j ≤ J) hu
    rw [← neg_sub]
    exact (Ideal.neg_mem_iff _).2 this
  have hmax : IsLocalRing.maximalIdeal L ^ j =
      Ideal.map (algebraMap _ L) (ptIdeal P ^ j) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  have hker : RingHom.ker Ψ = Ideal.map (algebraMap _ L) I ⊔ IsLocalRing.maximalIdeal L ^ j := by
    refine le_antisymm (fun z hz => ?_) (sup_le ?_ ?_)
    · obtain ⟨⟨a, y⟩, rfl⟩ := IsLocalization.mk'_surjective (ptIdeal P).primeCompl z
      rw [RingHom.mem_ker] at hz
      have hz' : Ψ (algebraMap _ L a) = 0 := by
        rw [← IsLocalization.mk'_spec L a y, map_mul]
        simp only at hz
        rw [hz, zero_mul]
      rw [hΨ, Ideal.Quotient.eq_zero_iff_mem] at hz'
      have ha := mem_of_substHom_mem s hs0 P hs I j hz'
      have ha' : algebraMap _ L a ∈ Ideal.map (algebraMap _ L) I ⊔
          IsLocalRing.maximalIdeal L ^ j := by
        rw [hmax, ← Ideal.map_sup]
        exact Ideal.mem_map_of_mem _ ha
      simp only
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ ha'
    · rw [Ideal.map_le_iff_le_comap]
      intro u hu
      rw [Ideal.mem_comap, RingHom.mem_ker, hΨ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hu)
    · rw [hmax, Ideal.map_le_iff_le_comap]
      intro u hu
      rw [Ideal.mem_comap, RingHom.mem_ker, hΨ, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (substHom_mem_pow s hs0 P hu)
  let : Algebra L Q := Ψ.toAlgebra
  have hsurj' : Function.Surjective (algebraMap L Q) := hsurj
  let f : L →ₐ[L] Q := Algebra.ofId L Q
  have hkerf : RingHom.ker f = RingHom.ker Ψ := rfl
  rw [← hker, ← hkerf]
  rw [(Ideal.quotientKerAlgEquivOfSurjective (f := f) hsurj').toLinearEquiv.length_eq,
    Module.length_eq_of_surjective (R := Q) (S := L) hsurj', truncLength,
    ← Module.length_eq_of_surjective (R := Q) (S := MvPowerSeries (Fin n) k) (M := Q)
      Ideal.Quotient.mk_surjective]

end Theta

end

end ZilberPinkLowDim.TruncLocal
