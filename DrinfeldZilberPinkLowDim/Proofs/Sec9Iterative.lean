module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.Hasse
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseB
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Iterativity of the Taylor structure (`isIterative_of_taylor`)

The Taylor structure `D(t_0) = t_0 + U` on `K^sep` is iterative:
`D^{(μ)} D^{(ν)} = binom(μ+ν, μ) D^{(μ+ν)}`.

Proof. Two ring maps `K^sep → K^sep⟦U, V⟧` (`MvPowerSeries (Option Unit)`, `U = X none`,
`V = X (some ())`):
* `Φ₁(w) = ∑_{μ,ν} D^{(μ)} D^{(ν)}(w) V^μ U^ν` (apply `D` to the coefficients of `D(w)`),
* `Φ₂(w) = D(w)(U + V)` (substitution).
Both reduce to the identity mod `(U, V)`, both are the identity on joint constants (in particular
on `𝔽_q`), and both send `t_0` to `t_0 + U + V`. So they agree on `𝔽_q(t_0)`, on `K` (separable
over `𝔽_q(t_0)`) and on `K^sep` (separable over `K`), by the Hensel argument in the domain
`K^sep⟦U, V⟧` (`eq_of_simple_root`). Comparing the coefficients of `U^ν V^μ` gives iterativity.

Author: `opus-zpl-s9b` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open DenisAxSchanuel WeakZilberPink ZilberPink Polynomial

noncomputable section

/-! ### Hensel uniqueness -/

/-- Two ring maps `L → R` into a domain that agree on the coefficients of `f`, and are sections of
a common `π : R → L`, agree on every simple root of `f`. -/
theorem eq_of_simple_root {L R : Type*} [Field L] [CommRing R] [IsDomain R] (π : R →+* L)
    (Φ Ψ : L →+* R) (hΦ : ∀ y, π (Φ y) = y) (hΨ : ∀ y, π (Ψ y) = y) (f : L[X])
    (hf : ∀ i, Φ (f.coeff i) = Ψ (f.coeff i)) (y : L) (h0 : f.eval y = 0)
    (h1 : f.derivative.eval y ≠ 0) : Φ y = Ψ y := by
  have hg : f.map Φ = f.map Ψ := by ext i; rw [coeff_map, coeff_map, hf i]
  have hΦy : (f.map Φ).eval (Φ y) = 0 := by rw [eval_map, eval₂_at_apply, h0, map_zero]
  have hΨy : (f.map Φ).eval (Ψ y) = 0 := by rw [hg, eval_map, eval₂_at_apply, h0, map_zero]
  have hd : (f.map Φ).derivative.eval (Φ y) = Φ (f.derivative.eval y) := by
    rw [derivative_map, eval_map, eval₂_at_apply]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (f.map Φ) (Φ y) (Ψ y - Φ y)
  rw [add_sub_cancel, hΨy, hΦy, hd, zero_add] at hk
  have hprod : (Ψ y - Φ y) * (Φ (f.derivative.eval y) + k * (Ψ y - Φ y)) = 0 := by
    rw [hk]; ring
  rcases mul_eq_zero.1 hprod with h | h
  · exact (sub_eq_zero.1 h).symm
  · exfalso
    have hc := congrArg π h
    rw [map_add, map_mul, map_sub, hΦ, hΨ, hΦ, sub_self, mul_zero, add_zero, map_zero] at hc
    exact h1 hc

/-! ### The two maps -/

section Maps

variable {L : Type*} [Field L] (D : HasseStr ℤ L)

open MvPowerSeries

/-- `Φ₁(w) = ∑ D^{(μ)} D^{(ν)}(w) V^μ U^ν`. -/
def phi1 : L →+* MvPowerSeries (Option Unit) L :=
  ((optionEquivLeft Unit L).symm.toRingEquiv.toRingHom.comp
    (PowerSeries.map D.toRingHom)).comp D.toRingHom

theorem coeff_phi1 (w : L) (n : ℕ) (x : Unit →₀ ℕ) :
    coeff (x.optionElim n) (phi1 D w) = D.hasse (x ()) (D.hasse n w) := by
  have := coeff_coeff_optionEquivLeft (R := L) (σ := Unit) (phi1 D w) n x
  rw [← this]
  simp only [phi1, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply, PowerSeries.coeff_map]
  conv_lhs => rw [HasseStr.single_unit_eq x]
  rfl

theorem hasSubst_UV : HasSubst (fun _ : Unit => (MvPowerSeries.X none + MvPowerSeries.X (some ()) :
    MvPowerSeries (Option Unit) L)) :=
  hasSubst_of_constantCoeff_zero fun _ => by simp

/-- `Φ₂(w) = D(w)(U + V)`. -/
def phi2 : L →+* MvPowerSeries (Option Unit) L :=
  (substAlgHom (hasSubst_UV (L := L))).toRingHom.comp D.toRingHom

theorem phi2_apply (w : L) :
    phi2 D w = subst (fun _ : Unit => (MvPowerSeries.X none + MvPowerSeries.X (some ()) : MvPowerSeries (Option Unit) L)) (D w) := by
  simp only [phi2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    HSStructure.coe_toRingHom]
  rw [coe_substAlgHom]

theorem constantCoeff_phi1 (w : L) : constantCoeff (phi1 D w) = w := by
  have h0 : ((0 : Unit →₀ ℕ).optionElim 0) = 0 := by
    ext o; cases o <;> simp
  rw [← coeff_zero_eq_constantCoeff_apply, ← h0, coeff_phi1]
  simp

theorem constantCoeff_phi2 (w : L) : constantCoeff (phi2 D w) = w := by
  rw [phi2_apply]
  have hsplit : D w = MvPowerSeries.C w + (D w - MvPowerSeries.C w) := by ring
  rw [hsplit, subst_add (hasSubst_UV (L := L)), map_add, subst_C, constantCoeff_C,
    constantCoeff_subst_eq_zero (hasSubst_UV (L := L)) (fun _ => by simp)
      (HSStructure.constantCoeff_sub_C D w), add_zero]

theorem phi1_const {c : L} (hc : c ∈ D.constField) : phi1 D c = MvPowerSeries.C c := by
  rw [HSStructure.mem_constField] at hc
  simp only [phi1, RingHom.comp_apply, HSStructure.coe_toRingHom, hc]
  rw [show (MvPowerSeries.C c : MvPowerSeries Unit L) = PowerSeries.C c from rfl, PowerSeries.map_C]
  simp only [HSStructure.coe_toRingHom, hc, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  show (optionEquivLeft Unit L).symm _ = _
  rw [AlgEquiv.symm_apply_eq, optionEquivLeft_C]

theorem phi2_const {c : L} (hc : c ∈ D.constField) : phi2 D c = MvPowerSeries.C c := by
  rw [phi2_apply, (HSStructure.mem_constField D).1 hc, subst_C]

theorem phi1_taylor {t₀ : L} (ht : D.IsTaylor t₀) :
    phi1 D t₀ = MvPowerSeries.C t₀ + MvPowerSeries.X (some ()) + MvPowerSeries.X none := by
  have h1 : D 1 = MvPowerSeries.C 1 := (HSStructure.mem_constField D).1 D.constField.one_mem
  simp only [phi1, RingHom.comp_apply, HSStructure.coe_toRingHom]
  rw [show D t₀ = MvPowerSeries.C t₀ + MvPowerSeries.X () from ht]
  rw [show (MvPowerSeries.C t₀ + MvPowerSeries.X () : MvPowerSeries Unit L) = PowerSeries.C t₀ + PowerSeries.X from rfl,
    map_add, PowerSeries.map_C, PowerSeries.map_X]
  simp only [HSStructure.coe_toRingHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  show (optionEquivLeft Unit L).symm _ = _
  rw [AlgEquiv.symm_apply_eq, map_add, map_add, optionEquivLeft_C, optionEquivLeft_X_some,
    optionEquivLeft_X_none, show D t₀ = MvPowerSeries.C t₀ + MvPowerSeries.X () from ht, map_add]

theorem phi2_taylor {t₀ : L} (ht : D.IsTaylor t₀) :
    phi2 D t₀ = MvPowerSeries.C t₀ + MvPowerSeries.X (some ()) + MvPowerSeries.X none := by
  rw [phi2_apply, show D t₀ = MvPowerSeries.C t₀ + MvPowerSeries.X () from ht, subst_add (hasSubst_UV (L := L)), subst_C,
    subst_X (hasSubst_UV (L := L))]
  ring

theorem optionElim_single_eq (μ ν m k : ℕ) :
    (Finsupp.single none m + Finsupp.single (some ()) k : Option Unit →₀ ℕ) =
      (Finsupp.single () μ).optionElim ν ↔ m = ν ∧ k = μ := by
  constructor
  · intro h
    have h1 := DFunLike.congr_fun h none
    have h2 := DFunLike.congr_fun h (some ())
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    ext o; cases o <;> simp

theorem coeff_UV_pow (μ ν n : ℕ) :
    coeff ((Finsupp.single () μ).optionElim ν)
      ((MvPowerSeries.X none + MvPowerSeries.X (some ()) : MvPowerSeries (Option Unit) L) ^ n) =
      if n = μ + ν then ((μ + ν).choose ν : L) else 0 := by
  classical
  rw [(Commute.all _ _).add_pow, map_sum]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      coeff ((Finsupp.single () μ).optionElim ν)
        ((MvPowerSeries.X none : MvPowerSeries (Option Unit) L) ^ m *
          MvPowerSeries.X (some ()) ^ (n - m) * (n.choose m : MvPowerSeries (Option Unit) L)) =
      if m = ν ∧ n - m = μ then (n.choose m : L) else 0 := by
    intro m _
    rw [X_pow_eq, X_pow_eq, MvPowerSeries.monomial_mul_monomial,
      ← map_natCast (MvPowerSeries.C (σ := Option Unit) (R := L)),
      MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_monomial, one_mul]
    by_cases h : m = ν ∧ n - m = μ
    · rw [if_pos ((optionElim_single_eq μ ν m (n - m)).2 h).symm, if_pos h, one_mul]
    · rw [if_neg (fun h' => h ((optionElim_single_eq μ ν m (n - m)).1 h'.symm)), if_neg h, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hn
  · rw [Finset.sum_eq_single ν]
    · rw [if_pos ⟨rfl, by omega⟩, hn]
    · intro m _ hm; rw [if_neg (fun h => hm h.1)]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  · refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg]
    rintro ⟨rfl, h2⟩
    have := Finset.mem_range.1 hm
    omega

theorem coeff_phi2 (w : L) (μ ν : ℕ) :
    coeff ((Finsupp.single () μ).optionElim ν) (phi2 D w) =
      ((μ + ν).choose ν : L) * D.hasse (μ + ν) w := by
  classical
  rw [phi2_apply, coeff_subst (hasSubst_UV (L := L))]
  have hprod : ∀ d : Unit →₀ ℕ, (d.prod fun s e =>
      ((fun _ : Unit => (MvPowerSeries.X none + MvPowerSeries.X (some ()) :
        MvPowerSeries (Option Unit) L)) s) ^ e) =
      (MvPowerSeries.X none + MvPowerSeries.X (some ())) ^ (d ()) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp
  simp_rw [hprod, coeff_UV_pow]
  rw [finsum_eq_single _ (Finsupp.single () (μ + ν))]
  · rw [Finsupp.single_eq_same, if_pos rfl, smul_eq_mul, mul_comm]
    rfl
  · intro d hd
    rw [if_neg, smul_zero]
    intro h
    exact hd (by rw [HasseStr.single_unit_eq d, h])

end Maps

/-! ### Iterativity from uniqueness -/

/-- If `Φ₁ = Φ₂` then `D` is iterative. -/
theorem isIterative_of_phi_eq {L : Type*} [Field L] (D : HasseStr ℤ L)
    (h : ∀ w, phi1 D w = phi2 D w) : D.IsIterative := by
  intro μ ν x
  have := congrArg (MvPowerSeries.coeff ((Finsupp.single () μ).optionElim ν)) (h x)
  rw [coeff_phi1, coeff_phi2, Finsupp.single_eq_same] at this
  rw [this, add_comm μ ν, Nat.choose_symm_add, add_comm ν μ]

/-! ### The setting of `lem:hasse` -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
variable (K : IntermediateField (RatFunc Fq) Kb)

/-- The equalizer of `Φ₁, Φ₂` on `K^sep`, as a subfield of `k̄`. -/
def eqFld (D : HasseStr ℤ (separableClosure K Kb)) : Subfield Kb where
  carrier := {z | ∃ h : z ∈ separableClosure K Kb, phi1 D ⟨z, h⟩ = phi2 D ⟨z, h⟩}
  zero_mem' := ⟨zero_mem _, by
    rw [show (⟨0, zero_mem _⟩ : separableClosure K Kb) = 0 from rfl, RingHom.map_zero, RingHom.map_zero]⟩
  one_mem' := ⟨one_mem _, by
    rw [show (⟨1, one_mem _⟩ : separableClosure K Kb) = 1 from rfl, RingHom.map_one, RingHom.map_one]⟩
  add_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨add_mem ha hb, ?_⟩
    rw [show (⟨a + b, add_mem ha hb⟩ : separableClosure K Kb) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl,
      RingHom.map_add, RingHom.map_add, ea, eb]
  mul_mem' := by
    rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [show (⟨a * b, mul_mem ha hb⟩ : separableClosure K Kb) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl,
      RingHom.map_mul, RingHom.map_mul, ea, eb]
  neg_mem' := by
    rintro a ⟨ha, ea⟩
    refine ⟨neg_mem ha, ?_⟩
    rw [show (⟨-a, neg_mem ha⟩ : separableClosure K Kb) = -⟨a, ha⟩ from rfl, RingHom.map_neg, RingHom.map_neg, ea]
  inv_mem' := by
    rintro a ⟨ha, ea⟩
    refine ⟨inv_mem ha, ?_⟩
    rw [show (⟨a⁻¹, inv_mem ha⟩ : separableClosure K Kb) = (⟨a, ha⟩)⁻¹ from rfl]
    set y : separableClosure K Kb := ⟨a, ha⟩
    by_cases hy : y = 0
    · rw [hy, inv_zero, RingHom.map_zero, RingHom.map_zero]
    · have h1 : phi1 D y * phi1 D y⁻¹ = 1 := by rw [← RingHom.map_mul, mul_inv_cancel₀ hy, RingHom.map_one]
      have h2 : phi2 D y * phi2 D y⁻¹ = 1 := by rw [← RingHom.map_mul, mul_inv_cancel₀ hy, RingHom.map_one]
      rw [ea] at h1
      calc phi1 D y⁻¹ = phi1 D y⁻¹ * (phi2 D y * phi2 D y⁻¹) := by rw [h2, mul_one]
        _ = (phi2 D y * phi1 D y⁻¹) * phi2 D y⁻¹ := by ring
        _ = phi2 D y⁻¹ := by rw [h1, one_mul]

omit [Fintype Fq] [IsAlgClosed Kb] in
theorem mem_ksep_of_mem {x : Kb} (hx : x ∈ K) : x ∈ separableClosure K Kb :=
  (separableClosure K Kb).algebraMap_mem (⟨x, hx⟩ : K)

/-- **`isIterative_of_taylor`.** The Taylor structure of a separating `t_0` on `K^sep` is
iterative. -/
theorem isIterative_of_taylor_proof (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) :
    D.IsIterative := by
  classical
  set F0 : Subfield Kb := Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀}) with hF0
  have : IsDomain (MvPowerSeries (Option Unit) (separableClosure K Kb)) := NoZeroDivisors.to_isDomain _
  set π : MvPowerSeries (Option Unit) (separableClosure K Kb) →+* (separableClosure K Kb) := MvPowerSeries.constantCoeff
  have hπ1 : ∀ y, π (phi1 D y) = y := constantCoeff_phi1 D
  have hπ2 : ∀ y, π (phi2 D y) = y := constantCoeff_phi2 D
  -- `F_0 ⊆ K`
  have hF0K : ∀ z ∈ F0, z ∈ K := by
    intro z hz
    have : F0 ≤ K.toSubfield := by
      rw [hF0, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | h)
      · exact K.algebraMap_mem _
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact ht₀.1
    exact this hz
  -- Step A: `F_0 ⊆` equalizer
  have hA : F0 ≤ eqFld K D := by
    rw [hF0, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | h)
    · have hm : algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c) ∈ (separableClosure K Kb) :=
        mem_ksep_of_mem K (K.algebraMap_mem _)
      refine ⟨hm, ?_⟩
      have hc : (⟨_, hm⟩ : (separableClosure K Kb)) ∈ D.constField := by
        refine mem_constField_of_pow_card K D _ ⟨1, one_pos, ?_⟩
        simp only [pow_one]
        rw [← map_pow, ← map_pow, FiniteField.pow_card]
      rw [phi1_const D hc, phi2_const D hc]
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      refine ⟨mem_ksep_of_mem K ht₀.1, ?_⟩
      have : (⟨_, mem_ksep_of_mem K ht₀.1⟩ : (separableClosure K Kb)) = algebraMap K (separableClosure K Kb) ⟨_, ht₀.1⟩ := rfl
      rw [this, phi1_taylor D hD, phi2_taylor D hD]
  -- Step B: `K ⊆` equalizer
  have hB : ∀ x (hx : x ∈ K), phi1 D ⟨x, mem_ksep_of_mem K hx⟩ = phi2 D ⟨x, mem_ksep_of_mem K hx⟩ := by
    intro x hx
    have hsep : IsSeparable F0 x := ht₀.2.2 x hx
    let φ : F0 →+* (separableClosure K Kb) :=
      { toFun := fun c => ⟨c, mem_ksep_of_mem K (hF0K c c.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : (algebraMap (separableClosure K Kb) Kb).comp φ = algebraMap F0 Kb := RingHom.ext fun _ => rfl
    have hinj : Function.Injective (algebraMap (separableClosure K Kb) Kb) := (algebraMap (separableClosure K Kb) Kb).injective
    set y : (separableClosure K Kb) := ⟨x, mem_ksep_of_mem K hx⟩
    have hval : algebraMap (separableClosure K Kb) Kb y = x := rfl
    have h0 : (minpoly F0 x).eval₂ φ y = 0 := by
      apply hinj
      rw [Polynomial.hom_eval₂, hφ, hval, map_zero]
      exact minpoly.aeval F0 x
    refine eq_of_simple_root π (phi1 D) (phi2 D) hπ1 hπ2 ((minpoly F0 x).map φ) (fun i => ?_) y
      (by rw [eval_map]; exact h0) ?_
    · rw [coeff_map]
      obtain ⟨_, h⟩ := hA ((minpoly F0 x).coeff i).2
      exact h
    · rw [derivative_map, eval_map]
      exact hsep.eval₂_derivative_ne_zero φ h0
  -- Step C: all of `K^sep`
  have hC : ∀ y : (separableClosure K Kb), phi1 D y = phi2 D y := by
    intro y
    have hsep : IsSeparable K y := Algebra.IsSeparable.isSeparable K y
    have h0 : (minpoly K y).eval₂ (algebraMap K (separableClosure K Kb)) y = 0 := minpoly.aeval K y
    refine eq_of_simple_root π (phi1 D) (phi2 D) hπ1 hπ2 ((minpoly K y).map (algebraMap K (separableClosure K Kb)))
      (fun i => ?_) y (by rw [eval_map]; exact h0) ?_
    · rw [coeff_map]
      exact hB _ ((minpoly K y).coeff i).2
    · rw [derivative_map, eval_map]
      exact hsep.eval₂_derivative_ne_zero _ h0
  exact isIterative_of_phi_eq D hC

end

end ZilberPinkLowDim.Sec9Proofs
