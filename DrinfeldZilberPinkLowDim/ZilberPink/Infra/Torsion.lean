module

public import DrinfeldZilberPinkLowDim.ZilberPink.Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.InvariantCurves
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Periodic
public import Mathlib.Algebra.Module.PID
public import Mathlib.FieldTheory.Separable

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Torsion of Drinfeld modules and of their products

Goal document: `goals/full-zilber-pink/INFRA.md`, gap item H4 (a) to (c), task T7.
Strategy-independent infrastructure, no statement of the frozen interface is touched.

Let `φ` be a Drinfeld module over `𝔽_q[T]` with coefficients in a field `K₀ ⊇ k = 𝔽_q(T)`
(`DenisAxSchanuel.DrinfeldData`, generic characteristic is built in: `φ_T = θZ + ∑ κ_j Z^{q^j}`)
and let `Ω` be a field extension of `K₀`. Write `φ_a` for the additive polynomial
`WeakZilberPink.phiAG φ a` and `φ_a(z)` for its value `evalAdd q (phiAG φ a) z` at `z ∈ Ω`.

## Contents

1. `phiEnd φ Ω : 𝔽_q[T] →+* AddMonoid.End Ω`, the action `a ↦ φ_a` of `A = 𝔽_q[T]` on `Ω`
   (`φ_{a+b} = φ_a + φ_b`, `φ_{ab} = φ_a ∘ φ_b`, each `φ_a` additive).
2. The `a`-torsion `phiTors φ Ω a = φ[a] = ker φ_a` as an additive subgroup of `Ω`, its
   `A`-module and `A/(a)`-module structures, and for `a ≠ 0`:
   * `card_phiTors_le`: `|φ[a](Ω)| ≤ q^{r deg a}` for every `Ω`,
   * `card_phiTors`: `|φ[a](Ω)| = q^{r deg a}` for algebraically closed `Ω` (`φ_a` is separable
     because its derivative is the constant `a(θ) ≠ 0`),
   * `phiTors_linearEquiv`: `φ[a](Ω) ≅ (A/(a))^r` as `A/(a)`-modules for algebraically
     closed `Ω` (structure theorem over the PID `A` plus the count above for every divisor of
     `a`).
3. Products `G = φ_1 × ⋯ × φ_n` (`WeakZilberPink.ProdModule`) and the frozen
   `ZilberPink.IsTorsion`: `Φ_a` additive and multiplicative in `a` over any field `C ⊇ k̄`,
   the torsion subgroup `torsionAddSubgroup G C` stable under every `Φ_b` (so an
   `A`-submodule of `G(C)`), coordinatewise torsion, the count `|G[a](C)| = q^{(r_1+⋯+r_n) deg a}`,
   and torsion points of `G(C)` are `k̄`-points (`isTorsion_mem_range`).
-/

universe u v w

namespace ZilberPink.Infra

open WeakZilberPink DenisAxSchanuel Polynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]

/-! ## 1. The action of `A = 𝔽_q[T]` on a field -/

section Action

variable {K₀ : Type v} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (φ : DrinfeldData Fq K₀) (Ω : Type u) [Field Ω] [Algebra K₀ Ω]

/-- `Ω ⊇ K₀ ⊇ k` has characteristic `p = ringChar 𝔽_q`. -/
theorem charP_of_algebra (K₀ : Type v) [Field K₀] [Algebra (RatFunc Fq) K₀] (Ω : Type u) [Field Ω]
    [Algebra K₀ Ω] : CharP Ω (ringChar Fq) := by
  have : CharP K₀ (ringChar Fq) := Invariant.charP_K (Fq := Fq) (K := K₀)
  exact charP_of_injective_algebraMap (algebraMap K₀ Ω).injective (ringChar Fq)

omit [Algebra (RatFunc Fq) K₀] in
/-- A finitely supported `q`-additive polynomial `∑ c_i Z^{q^i}` is additive on `Ω`. -/
theorem evalAdd_add_of_supp [CharP Ω (ringChar Fq)] {c : ℕ → K₀} {N : ℕ}
    (hc : ∀ i, N < i → c i = 0) (y z : Ω) :
    evalAdd (Fintype.card Fq) c (y + z) =
      evalAdd (Fintype.card Fq) c y + evalAdd (Fintype.card Fq) c z := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  rw [Periodic.evalAdd_eq_range' _ hc, Periodic.evalAdd_eq_range' _ hc,
    Periodic.evalAdd_eq_range' _ hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, hq, ← pow_mul, add_pow_char_pow]

/-- `φ_T` is additive on `Ω`. -/
theorem evalAdd_phiCoeffsG_add (y z : Ω) :
    evalAdd (Fintype.card Fq) φ.phiCoeffsG (y + z) =
      evalAdd (Fintype.card Fq) φ.phiCoeffsG y + evalAdd (Fintype.card Fq) φ.phiCoeffsG z := by
  have := charP_of_algebra (Fq := Fq) K₀ Ω
  exact evalAdd_add_of_supp Ω (fun i hi => Invariant.phiCoeffsG_eq_zero_of_lt φ hi) y z

/-- `φ_T` as an additive endomorphism of `Ω`. -/
def phiTEnd : AddMonoid.End Ω where
  toFun := evalAdd (Fintype.card Fq) φ.phiCoeffsG
  map_zero' := by
    have h := evalAdd_phiCoeffsG_add φ Ω 0 0
    simpa using h
  map_add' := evalAdd_phiCoeffsG_add φ Ω

/-- The scalars `𝔽_q ⊆ K₀` acting on `Ω` by multiplication. -/
def scalarEnd : Fq →+* AddMonoid.End Ω where
  toFun := fun c => AddMonoid.End.mulLeft (Periodic.iotaK (Kb := K₀) Ω c)
  map_one' := AddMonoidHom.ext fun x => by
    show Periodic.iotaK (Kb := K₀) Ω 1 * x = x
    simp [Periodic.iotaK]
  map_mul' := fun c d => AddMonoidHom.ext fun x => by
    show Periodic.iotaK (Kb := K₀) Ω (c * d) * x =
      Periodic.iotaK (Kb := K₀) Ω c * (Periodic.iotaK (Kb := K₀) Ω d * x)
    simp [Periodic.iotaK, mul_assoc]
  map_zero' := AddMonoidHom.ext fun x => by
    show Periodic.iotaK (Kb := K₀) Ω 0 * x = 0
    simp [Periodic.iotaK]
  map_add' := fun c d => AddMonoidHom.ext fun x => by
    show Periodic.iotaK (Kb := K₀) Ω (c + d) * x =
      Periodic.iotaK (Kb := K₀) Ω c * x + Periodic.iotaK (Kb := K₀) Ω d * x
    simp [Periodic.iotaK, add_mul]

theorem commute_scalarEnd_phiTEnd (c : Fq) : Commute (scalarEnd (Fq := Fq) Ω (K₀ := K₀) c)
    (phiTEnd φ Ω) := by
  refine AddMonoidHom.ext fun w => ?_
  show Periodic.iotaK (Kb := K₀) Ω c * evalAdd (Fintype.card Fq) φ.phiCoeffsG w =
    evalAdd (Fintype.card Fq) φ.phiCoeffsG (Periodic.iotaK (Kb := K₀) Ω c * w)
  exact (Periodic.evalAdd_phiCoeffsG_smul φ c w).symm

/-- The action `a ↦ φ_a` of `A = 𝔽_q[T]` on `Ω` by additive endomorphisms, a ring
homomorphism `A →+* End(Ω, +)`. -/
def phiEnd : Polynomial Fq →+* AddMonoid.End Ω :=
  Polynomial.eval₂RingHom' (scalarEnd Ω) (phiTEnd φ Ω) (commute_scalarEnd_phiTEnd φ Ω)

@[simp]
theorem phiEnd_apply (a : Polynomial Fq) (z : Ω) :
    phiEnd φ Ω a z = evalAdd (Fintype.card Fq) (phiAG φ a) z := by
  classical
  rw [Periodic.evalAdd_phiAG_eq_sum]
  show (Polynomial.eval₂ (scalarEnd Ω) (phiTEnd φ Ω) a) z = _
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → AddMonoid.End Ω), (∑ k ∈ s, g k) z = ∑ k ∈ s, g k z := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]; rfl
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show Periodic.iotaK (Kb := K₀) Ω (a.coeff k) * (phiTEnd φ Ω ^ k) z = _
  rw [AddMonoid.End.coe_pow]
  rfl

/-- `φ_a(z)` is the value at `z` of the polynomial `φ_a ∈ K₀[X]` (`Invariant.phiAPoly`). -/
theorem evalAdd_phiAG_eq_aeval (a : Polynomial Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ a) z = aeval z (Invariant.phiAPoly φ a) := by
  have hc : ∀ m, a.natDegree * φ.r < m → phiAG φ a m = 0 := fun m hm =>
    Invariant.phiAG_eq_zero_of_lt φ a hm
  rw [Periodic.evalAdd_eq_range' _ hc]
  simp [Invariant.phiAPoly, Invariant.addPoly, map_sum, aeval_C, aeval_X, phiAG, Invariant.phiAG]

/-- Each `φ_a` is additive on `Ω`. -/
theorem evalAdd_phiAG_add (a : Polynomial Fq) (y z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ a) (y + z) =
      evalAdd (Fintype.card Fq) (phiAG φ a) y + evalAdd (Fintype.card Fq) (phiAG φ a) z := by
  simp only [← phiEnd_apply, map_add]

/-- `φ_{a+b} = φ_a + φ_b`. -/
theorem evalAdd_phiAG_add_left (a b : Polynomial Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ (a + b)) z =
      evalAdd (Fintype.card Fq) (phiAG φ a) z + evalAdd (Fintype.card Fq) (phiAG φ b) z := by
  simp only [← phiEnd_apply, map_add]
  rfl

/-- `φ_{ab} = φ_a ∘ φ_b`. -/
theorem evalAdd_phiAG_mul (a b : Polynomial Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ (a * b)) z =
      evalAdd (Fintype.card Fq) (phiAG φ a) (evalAdd (Fintype.card Fq) (phiAG φ b) z) := by
  simp only [← phiEnd_apply, map_mul]
  rfl

/-- `φ_1 = id`. -/
theorem evalAdd_phiAG_one (z : Ω) : evalAdd (Fintype.card Fq) (phiAG φ 1) z = z := by
  simp only [← phiEnd_apply, map_one]
  rfl

theorem evalAdd_phiAG_zero (a : Polynomial Fq) :
    evalAdd (Fintype.card Fq) (phiAG φ a) (0 : Ω) = 0 := by
  simp only [← phiEnd_apply, map_zero]

/-- `φ_0 = 0`. -/
theorem evalAdd_phiAG_zero_left (z : Ω) : evalAdd (Fintype.card Fq) (phiAG φ 0) z = 0 := by
  simp only [← phiEnd_apply, map_zero]
  rfl

theorem evalAdd_phiAG_neg (a : Polynomial Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ a) (-z) = -evalAdd (Fintype.card Fq) (phiAG φ a) z := by
  simp only [← phiEnd_apply, map_neg]

theorem evalAdd_phiAG_sub (a : Polynomial Fq) (y z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ a) (y - z) =
      evalAdd (Fintype.card Fq) (phiAG φ a) y - evalAdd (Fintype.card Fq) (phiAG φ a) z := by
  simp only [← phiEnd_apply, map_sub]

/-- `φ_a ∘ φ_b = φ_b ∘ φ_a`. -/
theorem evalAdd_phiAG_comm (a b : Polynomial Fq) (z : Ω) :
    evalAdd (Fintype.card Fq) (phiAG φ a) (evalAdd (Fintype.card Fq) (phiAG φ b) z) =
      evalAdd (Fintype.card Fq) (phiAG φ b) (evalAdd (Fintype.card Fq) (phiAG φ a) z) := by
  rw [← evalAdd_phiAG_mul, ← evalAdd_phiAG_mul, mul_comm]

end Action

/-! ## 2a. Modules over `𝔽_q[T]` with the torsion counts of `(A/(a))^r`

A module `M` over `A = 𝔽_q[T]` killed by `a ≠ 0` with `|M| = q^{r deg a}` and
`|M[d]| ≤ q^{r deg d}` for every `d ∣ a` is isomorphic to `(A/(a))^r`. Induction on the prime factors of `a`: for `a' = p a` the induction
hypothesis gives a basis `y_i` of `M[a] ≅ (A/(a))^r`; counting gives `pM = M[a]` and
`M[p] ≅ (A/(p))^r`, and lifts `x_i` of the `y_i` along `p` (chosen through a basis of `M[p]`
when `p ∤ a`) span `M`, so `c ↦ ∑ c_i x_i` is a surjection `(A/(pa))^r → M` between sets of the
same size. -/

section Counts

/-- `|𝔽_q[T]/(d)| = q^{deg d}` for `d ≠ 0`. -/
theorem finite_quotient_span {d : Polynomial Fq} (hd : d ≠ 0) :
    Finite (Polynomial Fq ⧸ Ideal.span {d}) := by
  have : Module.Finite Fq (AdjoinRoot d) := (AdjoinRoot.powerBasis hd).finite
  have : Finite (AdjoinRoot d) := Module.finite_of_finite Fq
  exact this

theorem natCard_quotient_span {d : Polynomial Fq} (hd : d ≠ 0) :
    Nat.card (Polynomial Fq ⧸ Ideal.span {d}) = Fintype.card Fq ^ d.natDegree := by
  have : Module.Finite Fq (AdjoinRoot d) := (AdjoinRoot.powerBasis hd).finite
  have : Module.Finite Fq (Polynomial Fq ⧸ Ideal.span {d}) := this
  rw [Module.natCard_eq_pow_finrank (K := Fq), finrank_quotient_span_eq_natDegree,
    Nat.card_eq_fintype_card]

variable {M : Type u} [AddCommGroup M] [Module (Polynomial Fq) M]

omit [Fintype Fq] in
/-- For `d ∣ a`, the `d`-torsion of `M[a]` is the `d`-torsion of `M`. -/
theorem natCard_torsionBy_torsionBy {a d : Polynomial Fq} (hda : d ∣ a) :
    Nat.card (Submodule.torsionBy (Polynomial Fq) (Submodule.torsionBy (Polynomial Fq) M a) d) =
      Nat.card (Submodule.torsionBy (Polynomial Fq) M d) := by
  obtain ⟨e, rfl⟩ := hda
  refine Nat.card_congr
    { toFun := fun z => ⟨z.1.1, by
        have h := (Submodule.mem_torsionBy_iff _ _).mp z.2
        rw [Submodule.mem_torsionBy_iff]
        exact congrArg Subtype.val h⟩
      invFun := fun z => ⟨⟨z.1, by
        rw [Submodule.mem_torsionBy_iff, mul_comm, mul_smul,
          (Submodule.mem_torsionBy_iff _ _).mp z.2, smul_zero]⟩, by
        rw [Submodule.mem_torsionBy_iff]
        exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp z.2)⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }

omit [Fintype Fq] in
theorem natCard_eq_of_isTorsionBy {a : Polynomial Fq} (hM : Module.IsTorsionBy (Polynomial Fq) M a) :
    Nat.card (Submodule.torsionBy (Polynomial Fq) M a) = Nat.card M := by
  rw [(Module.isTorsionBy_iff_torsionBy_eq_top a).mp hM]
  exact Nat.card_congr (Submodule.topEquiv.toEquiv)

omit [Fintype Fq] in
theorem eq_of_mul_eq_of_le {x y A B : ℕ} (hx : x ≤ A) (hy : y ≤ B) (h : x * y = A * B)
    (hA : 0 < A) (hB : 0 < B) : x = A ∧ y = B := by
  have hyB : y = B := by
    refine le_antisymm hy ?_
    have : A * B ≤ A * y := h ▸ Nat.mul_le_mul_right y hx
    exact Nat.le_of_mul_le_mul_left this hA
  subst hyB
  exact ⟨Nat.eq_of_mul_eq_mul_right hB h, rfl⟩

/-- The induction step of `nonempty_linearEquiv_of_natCard_torsionBy`: from `a` to `p a`,
`p` prime. -/
theorem nonempty_linearEquiv_step (r : ℕ) {a p : Polynomial Fq} (ha : a ≠ 0) (hp : Prime p)
    (M : Type u) [AddCommGroup M] [Module (Polynomial Fq) M]
    (hM : Module.IsTorsionBy (Polynomial Fq) M (p * a))
    (hle : ∀ d, d ∣ p * a → Nat.card (Submodule.torsionBy (Polynomial Fq) M d) ≤
      Fintype.card Fq ^ (r * d.natDegree))
    (hcard : Nat.card M = Fintype.card Fq ^ (r * (p * a).natDegree))
    (ih : ∀ (N : Type u) [AddCommGroup N] [Module (Polynomial Fq) N],
      Module.IsTorsionBy (Polynomial Fq) N a →
      (∀ d, d ∣ a → Nat.card (Submodule.torsionBy (Polynomial Fq) N d) ≤
        Fintype.card Fq ^ (r * d.natDegree)) →
      Nat.card N = Fintype.card Fq ^ (r * a.natDegree) →
      Nonempty ((Fin r → Polynomial Fq ⧸ Ideal.span {a}) ≃ₗ[Polynomial Fq] N)) :
    Nonempty ((Fin r → Polynomial Fq ⧸ Ideal.span {p * a}) ≃ₗ[Polynomial Fq] M) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpa0 : p * a ≠ 0 := mul_ne_zero hp0 ha
  have hdeg : (p * a).natDegree = p.natDegree + a.natDegree := natDegree_mul hp0 ha
  have hq : 0 < Fintype.card Fq := Fintype.card_pos
  have hfin : Finite M := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  -- multiplication by `p`
  let μ : M →ₗ[Polynomial Fq] M := p • LinearMap.id
  have hrange_le : LinearMap.range μ ≤ Submodule.torsionBy (Polynomial Fq) M a := by
    rintro _ ⟨m, rfl⟩
    rw [Submodule.mem_torsionBy_iff]
    simp only [μ, LinearMap.smul_apply, LinearMap.id_apply]
    rw [smul_smul, mul_comm]
    exact @hM m
  have hkr : Nat.card (Submodule.torsionBy (Polynomial Fq) M p) *
      Nat.card (LinearMap.range μ) = Nat.card M := by
    have h := AddSubgroup.card_ker_mul_card_range μ.toAddMonoidHom
    have e1 : Nat.card μ.toAddMonoidHom.ker =
        Nat.card (Submodule.torsionBy (Polynomial Fq) M p) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun m => by
        rw [AddMonoidHom.mem_ker, Submodule.mem_torsionBy_iff]
        rfl)
    have e2 : Nat.card μ.toAddMonoidHom.range = Nat.card (LinearMap.range μ) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun m => by
        rw [AddMonoidHom.mem_range, LinearMap.mem_range]
        rfl)
    rw [← e1, ← e2, h]
  have hk_le := hle p (dvd_mul_right p a)
  have ha_le := hle a (dvd_mul_left a p)
  have hr_le : Nat.card (LinearMap.range μ) ≤
      Nat.card (Submodule.torsionBy (Polynomial Fq) M a) :=
    Nat.card_le_card_of_injective _ (Submodule.inclusion_injective hrange_le)
  obtain ⟨hkp, hra⟩ := eq_of_mul_eq_of_le hk_le (hr_le.trans ha_le)
    (by rw [hkr, hcard, hdeg, mul_add, pow_add]) (by positivity) (by positivity)
  have hMa : Nat.card (Submodule.torsionBy (Polynomial Fq) M a) =
      Fintype.card Fq ^ (r * a.natDegree) := le_antisymm ha_le (hra ▸ hr_le)
  have hrange : LinearMap.range μ = Submodule.torsionBy (Polynomial Fq) M a := by
    apply Submodule.toAddSubgroup_injective
    exact AddSubgroup.eq_of_le_of_card_ge hrange_le (by
      show Nat.card (Submodule.torsionBy (Polynomial Fq) M a) ≤ Nat.card (LinearMap.range μ)
      rw [hMa, hra])
  -- the induction hypothesis on `M[a]`
  obtain ⟨g⟩ := ih (Submodule.torsionBy (Polynomial Fq) M a)
    (Submodule.torsionBy_isTorsionBy a)
    (fun d hd => (natCard_torsionBy_torsionBy hd).trans_le (hle d (hd.mul_left p))) hMa
  let y : Fin r → M := fun i => (g (Pi.single i 1) : M)
  have hy : ∀ i, a • y i = 0 := fun i => (Submodule.mem_torsionBy_iff _ _).mp (g _).2
  have hrep : ∀ w ∈ Submodule.torsionBy (Polynomial Fq) M a,
      ∃ c : Fin r → Polynomial Fq, w = ∑ i, c i • y i := by
    intro w hw
    choose c hc using fun i => Ideal.Quotient.mk_surjective (g.symm ⟨w, hw⟩ i)
    refine ⟨c, ?_⟩
    have hsum : g.symm ⟨w, hw⟩ = ∑ i, c i • (Pi.single i 1 : Fin r → _) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← hc j, ← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
    have := congrArg (fun t => (g t : M)) hsum
    simp only [LinearEquiv.apply_symm_apply, map_sum, map_smul, Submodule.coe_sum,
      Submodule.coe_smul] at this
    exact this
  have hlift : ∀ i, ∃ x : M, p • x = y i := by
    intro i
    have : y i ∈ LinearMap.range μ := hrange ▸ (g _).2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hx⟩
  -- `M[p]` is an `A/(p)`-vector space of dimension `r`
  have : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  letI : Field (Polynomial Fq ⧸ Ideal.span {p}) := Ideal.Quotient.field _
  have hVt : Module.IsTorsionBySet (Polynomial Fq) (Submodule.torsionBy (Polynomial Fq) M p)
      (Ideal.span {p} : Set (Polynomial Fq)) :=
    (Module.isTorsionBySet_span_singleton_iff p).mpr (Submodule.torsionBy_isTorsionBy p)
  letI : Module (Polynomial Fq ⧸ Ideal.span {p}) (Submodule.torsionBy (Polynomial Fq) M p) :=
    hVt.module
  have : IsScalarTower (Polynomial Fq) (Polynomial Fq ⧸ Ideal.span {p})
      (Submodule.torsionBy (Polynomial Fq) M p) := hVt.isScalarTower
  have hfr : Module.finrank (Polynomial Fq ⧸ Ideal.span {p})
      (Submodule.torsionBy (Polynomial Fq) M p) = r := by
    have h := Module.natCard_eq_pow_finrank (K := Polynomial Fq ⧸ Ideal.span {p})
      (V := Submodule.torsionBy (Polynomial Fq) M p)
    rw [hkp, natCard_quotient_span hp0, ← pow_mul, mul_comm r] at h
    have h2 : 2 ≤ Fintype.card Fq ^ p.natDegree := by
      have hd : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr
        (degree_pos_of_irreducible hp.irreducible)
      calc 2 ≤ Fintype.card Fq := Fintype.one_lt_card
        _ ≤ Fintype.card Fq ^ p.natDegree := Nat.le_self_pow hd.ne' _
    rw [pow_mul, pow_mul] at h
    exact (Nat.pow_right_injective h2 h).symm
  let e := Module.finBasisOfFinrankEq _ _ hfr
  -- lifts of the `y_i` along `p` whose span contains `M[p]`
  have key : ∃ x : Fin r → M, (∀ i, p • x i = y i) ∧
      ∀ z ∈ Submodule.torsionBy (Polynomial Fq) M p, z ∈ Submodule.span (Polynomial Fq) (Set.range x) := by
    by_cases hpa : p ∣ a
    · choose x hx using hlift
      refine ⟨x, hx, fun z hz => ?_⟩
      have hza : z ∈ Submodule.torsionBy (Polynomial Fq) M a := by
        obtain ⟨b, rfl⟩ := hpa
        rw [Submodule.mem_torsionBy_iff, mul_comm, mul_smul,
          (Submodule.mem_torsionBy_iff _ _).mp hz, smul_zero]
      obtain ⟨c, rfl⟩ := hrep z hza
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← hx i, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · obtain ⟨u, v, huv⟩ := (hp.coprime_iff_not_dvd).mpr hpa
      refine ⟨fun i => u • y i + (e i : M), fun i => ?_, fun z hz => ?_⟩
      · rw [smul_add, smul_smul, (Submodule.mem_torsionBy_iff _ _).mp (e i).2, add_zero]
        have : p * u = 1 - v * a := by rw [← huv]; ring
        rw [this, sub_smul, one_smul, mul_smul, hy i, smul_zero, sub_zero]
      · have hz' : z = v • a • z := by
          have h1 : z = (u * p + v * a) • z := by rw [huv, one_smul]
          rw [add_smul, mul_smul, (Submodule.mem_torsionBy_iff _ _).mp hz, smul_zero, zero_add,
            mul_smul] at h1
          exact h1
        choose c hc using fun i => Ideal.Quotient.mk_surjective (e.repr ⟨z, hz⟩ i)
        have hz2 : z = ∑ i, c i • (e i : M) := by
          have h1 : ((∑ i, e.repr ⟨z, hz⟩ i • e i : Submodule.torsionBy (Polynomial Fq) M p) : M)
              = z := congrArg Subtype.val (e.sum_repr ⟨z, hz⟩)
          rw [← h1, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hc i, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, Submodule.coe_smul]
        have hae : ∀ i, a • (e i : M) = a • (u • y i + (e i : M)) := by
          intro i
          rw [smul_add, smul_comm a u, hy i, smul_zero, zero_add]
        rw [hz', hz2, Finset.smul_sum, Finset.smul_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [smul_comm a (c i), hae i]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, rfl⟩)))
  obtain ⟨x, hx, hsub⟩ := key
  have htop : ∀ m : M, m ∈ Submodule.span (Polynomial Fq) (Set.range x) := by
    intro m
    have hpm : p • m ∈ Submodule.torsionBy (Polynomial Fq) M a := by
      rw [Submodule.mem_torsionBy_iff, smul_smul, mul_comm]
      exact @hM m
    obtain ⟨c, hc⟩ := hrep _ hpm
    have hdiff : m - ∑ i, c i • x i ∈ Submodule.torsionBy (Polynomial Fq) M p := by
      rw [Submodule.mem_torsionBy_iff, smul_sub, hc, Finset.smul_sum]
      simp_rw [smul_comm p (c _), hx]
      exact sub_self _
    have hs : ∑ i, c i • x i ∈ Submodule.span (Polynomial Fq) (Set.range x) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have := Submodule.add_mem _ (hsub _ hdiff) hs
    simpa using this
  -- the surjection `(A/(pa))^r → M`, `c ↦ ∑ c_i x_i`
  have hMt : Module.IsTorsionBySet (Polynomial Fq) M (Ideal.span {p * a} : Set (Polynomial Fq)) :=
    (Module.isTorsionBySet_span_singleton_iff _).mpr hM
  letI : Module (Polynomial Fq ⧸ Ideal.span {p * a}) M := hMt.module
  have : IsScalarTower (Polynomial Fq) (Polynomial Fq ⧸ Ideal.span {p * a}) M := hMt.isScalarTower
  let f : (Fin r → Polynomial Fq ⧸ Ideal.span {p * a}) →ₗ[Polynomial Fq] M :=
    { toFun := fun c => ∑ i, c i • x i
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s c => by simp [Finset.smul_sum, smul_assoc] }
  have hfx : ∀ i, f (Pi.single i 1) = x i := by
    intro i
    show ∑ j, (Pi.single i 1 : Fin r → Polynomial Fq ⧸ Ideal.span {p * a}) j • x j = x i
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; exact zero_smul _ _)
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    exact one_smul _ _
  have hsurj : Function.Surjective f := by
    intro m
    have : Submodule.span (Polynomial Fq) (Set.range x) ≤ LinearMap.range f :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact ⟨_, hfx i⟩)
    exact this (htop m)
  have : Finite (Polynomial Fq ⧸ Ideal.span {p * a}) := finite_quotient_span hpa0
  have hbij : Function.Bijective f := hsurj.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_fin, natCard_quotient_span hpa0, hcard, ← pow_mul, mul_comm])
  exact ⟨LinearEquiv.ofBijective f hbij⟩

/-- **Structure from torsion counts.** An `𝔽_q[T]`-module `M` killed by `a ≠ 0` with
`|M| = q^{r deg a}` and `|M[d]| ≤ q^{r deg d}` for every `d ∣ a` is isomorphic to `(A/(a))^r`. -/
theorem nonempty_linearEquiv_of_natCard_torsionBy (r : ℕ) (a : Polynomial Fq) :
    a ≠ 0 → ∀ (M : Type u) [AddCommGroup M] [Module (Polynomial Fq) M],
      Module.IsTorsionBy (Polynomial Fq) M a →
      (∀ d, d ∣ a → Nat.card (Submodule.torsionBy (Polynomial Fq) M d) ≤
        Fintype.card Fq ^ (r * d.natDegree)) →
      Nat.card M = Fintype.card Fq ^ (r * a.natDegree) →
      Nonempty ((Fin r → Polynomial Fq ⧸ Ideal.span {a}) ≃ₗ[Polynomial Fq] M) := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ x hx =>
      intro _ M _ _ hM _ _
      have : Subsingleton M := ⟨fun m n => by
        obtain ⟨w, rfl⟩ := hx
        have h1 : ∀ m : M, m = 0 := fun m => by
          have h2 : (↑w⁻¹ * ↑w : Polynomial Fq) • m = 0 := by rw [mul_smul, hM, smul_zero]
          rwa [Units.inv_mul, one_smul] at h2
        rw [h1 m, h1 n]⟩
      have : Subsingleton (Polynomial Fq ⧸ Ideal.span {x}) :=
        Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hx)
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | h₃ a p ha hp ih =>
      intro _ M _ _ hM hle hcard
      exact nonempty_linearEquiv_step r ha hp M hM hle hcard (fun N _ _ => ih ha N)

end Counts

/-! ## 2. The `a`-torsion `φ[a]` -/

section Kernel

variable {K₀ : Type v} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (φ : DrinfeldData Fq K₀) (Ω : Type u) [Field Ω] [Algebra K₀ Ω]

/-- The `a`-torsion `φ[a](Ω) = ker φ_a ⊆ Ω`. -/
def phiTors (a : Polynomial Fq) : AddSubgroup Ω where
  carrier := {z | evalAdd (Fintype.card Fq) (phiAG φ a) z = 0}
  zero_mem' := evalAdd_phiAG_zero φ Ω a
  add_mem' {y z} hy hz := by
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    rw [evalAdd_phiAG_add, hy, hz, add_zero]
  neg_mem' {z} hz := by
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [evalAdd_phiAG_neg, hz, neg_zero]

variable {φ Ω} in
@[simp]
theorem mem_phiTors {a : Polynomial Fq} {z : Ω} :
    z ∈ phiTors φ Ω a ↔ evalAdd (Fintype.card Fq) (phiAG φ a) z = 0 := by
  rfl

/-- `φ[a]` is stable under every `φ_b`. -/
theorem phiTors_mapsTo (a b : Polynomial Fq) {z : Ω} (hz : z ∈ phiTors φ Ω a) :
    evalAdd (Fintype.card Fq) (phiAG φ b) z ∈ phiTors φ Ω a := by
  rw [mem_phiTors] at hz ⊢
  rw [evalAdd_phiAG_comm, hz, evalAdd_phiAG_zero]

/-- The action of `A` on `φ[a]`, as a ring homomorphism to its additive endomorphisms. -/
def phiTorsEnd (a : Polynomial Fq) : Polynomial Fq →+* AddMonoid.End (phiTors φ Ω a) where
  toFun b :=
    { toFun := fun z => ⟨evalAdd (Fintype.card Fq) (phiAG φ b) (z : Ω), phiTors_mapsTo φ Ω a b z.2⟩
      map_zero' := Subtype.ext (evalAdd_phiAG_zero φ Ω b)
      map_add' := fun y z => Subtype.ext (evalAdd_phiAG_add φ Ω b y z) }
  map_one' := AddMonoidHom.ext fun z => Subtype.ext (evalAdd_phiAG_one φ Ω (z : Ω))
  map_mul' b c := AddMonoidHom.ext fun z => Subtype.ext (evalAdd_phiAG_mul φ Ω b c (z : Ω))
  map_zero' := AddMonoidHom.ext fun z => Subtype.ext (evalAdd_phiAG_zero_left φ Ω (z : Ω))
  map_add' b c := AddMonoidHom.ext fun z => Subtype.ext (evalAdd_phiAG_add_left φ Ω b c (z : Ω))

/-- `φ[a]` is an `A`-module through `φ`. -/
instance (a : Polynomial Fq) : Module (Polynomial Fq) (phiTors φ Ω a) :=
  Module.compHom (phiTors φ Ω a) (phiTorsEnd φ Ω a)

@[simp]
theorem coe_smul_phiTors (a b : Polynomial Fq) (z : phiTors φ Ω a) :
    ((b • z : phiTors φ Ω a) : Ω) = evalAdd (Fintype.card Fq) (phiAG φ b) (z : Ω) :=
  rfl

/-- `a` kills `φ[a]`. -/
theorem isTorsionBySet_phiTors (a : Polynomial Fq) :
    Module.IsTorsionBySet (Polynomial Fq) (phiTors φ Ω a) (Ideal.span {a} : Set (Polynomial Fq)) := by
  refine (Module.isTorsionBySet_span_singleton_iff a).mpr fun z => ?_
  apply Subtype.ext
  rw [coe_smul_phiTors]
  exact mem_phiTors.mp z.2

/-- `φ[a]` is an `A/(a)`-module. -/
instance (a : Polynomial Fq) : Module (Polynomial Fq ⧸ Ideal.span {a}) (phiTors φ Ω a) :=
  (isTorsionBySet_phiTors φ Ω a).module

instance (a : Polynomial Fq) :
    IsScalarTower (Polynomial Fq) (Polynomial Fq ⧸ Ideal.span {a}) (phiTors φ Ω a) :=
  (isTorsionBySet_phiTors φ Ω a).isScalarTower

/-- `φ[a](Ω)` is the set of roots in `Ω` of the polynomial `φ_a`. -/
theorem coe_phiTors_eq_rootSet {a : Polynomial Fq} (ha : a ≠ 0) :
    (phiTors φ Ω a : Set Ω) = (Invariant.phiAPoly φ a).rootSet Ω := by
  have hp : Invariant.phiAPoly φ a ≠ 0 := by
    intro h
    have := Invariant.phiAPoly_natDegree' φ ha
    rw [h, natDegree_zero] at this
    exact (pow_pos Fintype.card_pos _).ne this
  ext z
  rw [SetLike.mem_coe, mem_phiTors, mem_rootSet, evalAdd_phiAG_eq_aeval]
  exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩

theorem finite_phiTors {a : Polynomial Fq} (ha : a ≠ 0) : Finite (phiTors φ Ω a) := by
  have h := coe_phiTors_eq_rootSet φ Ω ha
  have : Finite ((Invariant.phiAPoly φ a).rootSet Ω) := inferInstance
  rw [← h] at this
  exact this

theorem natCard_phiTors_eq {a : Polynomial Fq} (ha : a ≠ 0) :
    Nat.card (phiTors φ Ω a) = Nat.card ((Invariant.phiAPoly φ a).rootSet Ω) := by
  show Nat.card ((phiTors φ Ω a : Set Ω)) = _
  rw [coe_phiTors_eq_rootSet φ Ω ha]

/-- `|φ[a](Ω)| ≤ q^{r deg a}` for `a ≠ 0` and every field `Ω ⊇ K₀`. -/
theorem card_phiTors_le {a : Polynomial Fq} (ha : a ≠ 0) :
    Nat.card (phiTors φ Ω a) ≤ Fintype.card Fq ^ (φ.r * a.natDegree) := by
  classical
  rw [natCard_phiTors_eq φ Ω ha, Nat.card_eq_fintype_card, ← Invariant.phiAPoly_natDegree' φ ha]
  simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  refine (Multiset.toFinset_card_le _).trans ?_
  refine (card_roots' _).trans ?_
  rw [natDegree_map]

/-- **`|φ[a]| = q^{r deg a}`** over an algebraically closed field `Ω ⊇ K₀`, for `a ≠ 0`
(generic characteristic makes `φ_a` separable). -/
theorem card_phiTors [IsAlgClosed Ω] {a : Polynomial Fq} (ha : a ≠ 0) :
    Nat.card (phiTors φ Ω a) = Fintype.card Fq ^ (φ.r * a.natDegree) := by
  rw [natCard_phiTors_eq φ Ω ha, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree (Invariant.separable_phiAPoly φ ha) (IsAlgClosed.splits _),
    Invariant.phiAPoly_natDegree' φ ha]

/-- The count of INFRA.md H4(a) in its literal form. -/
theorem card_ker_phi {C : Type v} [Field C] [IsAlgClosed C] [Algebra (RatFunc Fq) C]
    (φ : DrinfeldData Fq C) {a : Polynomial Fq} (ha : a ≠ 0) :
    Nat.card {z : C // evalAdd (Fintype.card Fq) (phiAG φ a) z = 0} =
      Fintype.card Fq ^ (φ.r * a.natDegree) := by
  rw [← card_phiTors φ C ha]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun z => mem_phiTors.symm)

/-- For `d ∣ a`, the `d`-torsion of the `A`-module `φ[a]` injects into `φ[d]`. -/
theorem natCard_torsionBy_phiTors_le {a d : Polynomial Fq} (hd0 : d ≠ 0) (hd : d ∣ a) :
    Nat.card (Submodule.torsionBy (Polynomial Fq) (phiTors φ Ω a) d) ≤
      Nat.card (phiTors φ Ω d) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : ∀ z : Submodule.torsionBy (Polynomial Fq) (phiTors φ Ω (d * e)) d,
      ((z : phiTors φ Ω (d * e)) : Ω) ∈ phiTors φ Ω d := by
    intro z
    have h := congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).mp z.2)
    rw [coe_smul_phiTors] at h
    exact mem_phiTors.mpr h
  let f : Submodule.torsionBy (Polynomial Fq) (phiTors φ Ω (d * e)) d → phiTors φ Ω d :=
    fun z => ⟨((z : phiTors φ Ω (d * e)) : Ω), h1 z⟩
  have hf : Function.Injective f := by
    intro z w hzw
    have : ((z : phiTors φ Ω (d * e)) : Ω) = ((w : phiTors φ Ω (d * e)) : Ω) :=
      congrArg (fun t : phiTors φ Ω d => (t : Ω)) hzw
    exact Subtype.ext (Subtype.ext this)
  have := finite_phiTors φ Ω hd0
  exact Nat.card_le_card_of_injective f hf

/-- **`φ[a] ≅ (A/(a))^r`** as `A`-modules, over an algebraically closed `Ω ⊇ K₀`, `a ≠ 0`. -/
theorem phiTors_linearEquiv_poly [IsAlgClosed Ω] {a : Polynomial Fq} (ha : a ≠ 0) :
    Nonempty ((Fin φ.r → Polynomial Fq ⧸ Ideal.span {a}) ≃ₗ[Polynomial Fq] phiTors φ Ω a) := by
  refine nonempty_linearEquiv_of_natCard_torsionBy φ.r a ha (phiTors φ Ω a)
    ((Module.isTorsionBySet_span_singleton_iff a).mp (isTorsionBySet_phiTors φ Ω a))
    (fun d hd => ?_) (card_phiTors φ Ω ha)
  have hd0 : d ≠ 0 := fun h => ha (zero_dvd_iff.mp (h ▸ hd))
  rw [← card_phiTors φ Ω hd0]
  exact natCard_torsionBy_phiTors_le φ Ω hd0 hd

/-- **`φ[a]` is a free `A/(a)`-module of rank `r`**: `φ[a] ≅ (A/(a))^r`, over an algebraically
closed `Ω ⊇ K₀`, `a ≠ 0`. -/
theorem phiTors_linearEquiv [IsAlgClosed Ω] {a : Polynomial Fq} (ha : a ≠ 0) :
    Nonempty ((Fin φ.r → Polynomial Fq ⧸ Ideal.span {a}) ≃ₗ[Polynomial Fq ⧸ Ideal.span {a}]
      phiTors φ Ω a) := by
  obtain ⟨e⟩ := phiTors_linearEquiv_poly φ Ω ha
  exact ⟨e.extendScalarsOfSurjective Ideal.Quotient.mk_surjective⟩

end Kernel

/-! ## 3. Products of Drinfeld modules -/

section Product

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

theorem Phi_apply (a : Polynomial Fq) (x : Fin G.n → C) (i : Fin G.n) :
    G.Phi C a x i = evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (x i) := rfl

/-- `Φ_a` is additive on `G(C)` for every field `C ⊇ k̄`. -/
theorem Phi_add' (a : Polynomial Fq) (x y : Fin G.n → C) :
    G.Phi C a (x + y) = G.Phi C a x + G.Phi C a y := by
  funext i
  exact evalAdd_phiAG_add (G.φ i) C a (x i) (y i)

theorem Phi_zero' (a : Polynomial Fq) : G.Phi C a 0 = 0 := by
  funext i
  exact evalAdd_phiAG_zero (G.φ i) C a

theorem Phi_neg' (a : Polynomial Fq) (x : Fin G.n → C) : G.Phi C a (-x) = -G.Phi C a x := by
  funext i
  exact evalAdd_phiAG_neg (G.φ i) C a (x i)

theorem Phi_sub' (a : Polynomial Fq) (x y : Fin G.n → C) :
    G.Phi C a (x - y) = G.Phi C a x - G.Phi C a y := by
  funext i
  exact evalAdd_phiAG_sub (G.φ i) C a (x i) (y i)

/-- `Φ_{ab} = Φ_a ∘ Φ_b` on `G(C)` for every field `C ⊇ k̄`. -/
theorem Phi_mul' (a b : Polynomial Fq) (x : Fin G.n → C) :
    G.Phi C (a * b) x = G.Phi C a (G.Phi C b x) := by
  funext i
  exact evalAdd_phiAG_mul (G.φ i) C a b (x i)

theorem Phi_add_left (a b : Polynomial Fq) (x : Fin G.n → C) :
    G.Phi C (a + b) x = G.Phi C a x + G.Phi C b x := by
  funext i
  exact evalAdd_phiAG_add_left (G.φ i) C a b (x i)

theorem Phi_one (x : Fin G.n → C) : G.Phi C 1 x = x := by
  funext i
  exact evalAdd_phiAG_one (G.φ i) C (x i)

/-- `Φ_a ∘ Φ_b = Φ_b ∘ Φ_a`. -/
theorem Phi_comm (a b : Polynomial Fq) (x : Fin G.n → C) :
    G.Phi C a (G.Phi C b x) = G.Phi C b (G.Phi C a x) := by
  rw [← Phi_mul', ← Phi_mul', mul_comm]

/-- If `Φ_a x = 0` then `Φ_{ba} x = 0`. -/
theorem Phi_mul_eq_zero (a b : Polynomial Fq) {x : Fin G.n → C} (hx : G.Phi C a x = 0) :
    G.Phi C (b * a) x = 0 := by
  rw [Phi_mul', hx, Phi_zero']

variable {G C}

theorem isTorsion_zero : IsTorsion G C 0 :=
  ⟨1, one_ne_zero, Phi_zero' G C 1⟩

theorem isTorsion_add {x y : Fin G.n → C} (hx : IsTorsion G C x) (hy : IsTorsion G C y) :
    IsTorsion G C (x + y) := by
  obtain ⟨a, ha, hax⟩ := hx
  obtain ⟨b, hb, hby⟩ := hy
  refine ⟨b * a, mul_ne_zero hb ha, ?_⟩
  rw [Phi_add', Phi_mul_eq_zero G C a b hax, mul_comm, Phi_mul_eq_zero G C b a hby, add_zero]

theorem isTorsion_neg {x : Fin G.n → C} (hx : IsTorsion G C x) : IsTorsion G C (-x) := by
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a, ha, by rw [Phi_neg', hax, neg_zero]⟩

theorem isTorsion_sub {x y : Fin G.n → C} (hx : IsTorsion G C x) (hy : IsTorsion G C y) :
    IsTorsion G C (x - y) := by
  rw [sub_eq_add_neg]
  exact isTorsion_add hx (isTorsion_neg hy)

/-- Torsion is stable under every `Φ_b`. -/
theorem isTorsion_Phi (b : Polynomial Fq) {x : Fin G.n → C} (hx : IsTorsion G C x) :
    IsTorsion G C (G.Phi C b x) := by
  obtain ⟨a, ha, hax⟩ := hx
  exact ⟨a, ha, by rw [Phi_comm, hax, Phi_zero']⟩

/-- A point is torsion iff each coordinate is torsion for its factor. -/
theorem isTorsion_iff_forall {x : Fin G.n → C} :
    IsTorsion G C x ↔ ∀ i, ∃ a : Polynomial Fq, a ≠ 0 ∧
      evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (x i) = 0 := by
  classical
  constructor
  · rintro ⟨a, ha, hax⟩ i
    exact ⟨a, ha, congrFun hax i⟩
  · intro h
    choose a ha hax using h
    refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.mpr fun i _ => ha i, funext fun i => ?_⟩
    rw [Phi_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), evalAdd_phiAG_mul, hax i,
      evalAdd_phiAG_zero]
    rfl

variable (G C)

/-- The torsion subgroup `G(C)_tors`, stable under every `Φ_b` (`isTorsion_Phi`), i.e. the
torsion `A`-submodule of `G(C)`. -/
def torsionAddSubgroup : AddSubgroup (Fin G.n → C) where
  carrier := {x | IsTorsion G C x}
  zero_mem' := isTorsion_zero
  add_mem' := isTorsion_add
  neg_mem' := isTorsion_neg

@[simp]
theorem mem_torsionAddSubgroup {x : Fin G.n → C} : x ∈ torsionAddSubgroup G C ↔ IsTorsion G C x :=
  Iff.rfl

/-- `|G[a](C)| = ∏_i q^{r_i deg a}` for algebraically closed `C ⊇ k̄` and `a ≠ 0`. -/
theorem card_ker_Phi [IsAlgClosed C] {a : Polynomial Fq} (ha : a ≠ 0) :
    Nat.card {x : Fin G.n → C // G.Phi C a x = 0} =
      ∏ i, Fintype.card Fq ^ ((G.φ i).r * a.natDegree) := by
  have e : {x : Fin G.n → C // G.Phi C a x = 0} ≃ ∀ i, phiTors (G.φ i) C a :=
    (Equiv.subtypeEquivRight fun x => by
      rw [funext_iff]
      rfl).trans (Equiv.subtypePiEquivPi)
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_phiTors (G.φ i) C ha

variable {G C}

/-- Torsion is invariant under extension of scalars from `k̄` to `C`. -/
theorem isTorsion_algebraMap_iff (y : Fin G.n → Kb) :
    IsTorsion G C (fun i => algebraMap Kb C (y i)) ↔ IsTorsion G Kb y := by
  have key : ∀ a : Polynomial Fq, G.Phi C a (fun i => algebraMap Kb C (y i)) =
      fun i => algebraMap Kb C (G.Phi Kb a y i) := by
    intro a
    funext i
    rw [Phi_apply, Phi_apply, evalAdd_phiAG_eq_aeval, evalAdd_phiAG_eq_aeval,
      aeval_algebraMap_apply]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a, ha, funext fun i => ?_⟩
    have := congrFun ((key a).symm.trans h) i
    exact (map_eq_zero_iff _ (algebraMap Kb C).injective).mp this
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, by rw [key a, h]; funext i; simp⟩

/-- **Torsion points of `G(C)` are `k̄`-points** (`k̄ = Kb` algebraically closed, `C ⊇ k̄` any
field). -/
theorem isTorsion_mem_range [IsAlgClosed Kb] {x : Fin G.n → C} (hx : IsTorsion G C x) :
    ∃ y : Fin G.n → Kb, IsTorsion G Kb y ∧ x = fun i => algebraMap Kb C (y i) := by
  obtain ⟨a, ha, hax⟩ := hx
  have hmem : ∀ i, x i ∈ (algebraMap Kb C).range := by
    intro i
    have hroot : aeval (x i) (Invariant.phiAPoly (G.φ i) a) = 0 := by
      rw [← evalAdd_phiAG_eq_aeval]
      exact congrFun hax i
    have hp : Invariant.phiAPoly (G.φ i) a ≠ 0 := by
      intro h
      have := Invariant.phiAPoly_natDegree' (G.φ i) ha
      rw [h, natDegree_zero] at this
      exact (pow_pos Fintype.card_pos _).ne this
    have hint : IsIntegral Kb (x i) := (isAlgebraic_iff_isIntegral).mp ⟨_, hp, hroot⟩
    exact minpoly.mem_range_of_degree_eq_one Kb (x i)
      (IsAlgClosed.degree_eq_one_of_irreducible Kb (minpoly.irreducible hint))
  choose y hy using hmem
  have hxy : x = fun i => algebraMap Kb C (y i) := funext fun i => (hy i).symm
  refine ⟨y, ?_, hxy⟩
  rw [← isTorsion_algebraMap_iff (C := C), ← hxy]
  exact ⟨a, ha, hax⟩

end Product

end

end ZilberPink.Infra
