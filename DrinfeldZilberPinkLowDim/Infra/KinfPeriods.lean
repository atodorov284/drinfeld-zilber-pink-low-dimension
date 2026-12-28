module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7FinitePres
public import DrinfeldZilberPinkLowDim.Infra.RigidPeriods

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
# Periods lie in a finite extension of `k_∞`

For a Drinfeld module `φ` over a `C_∞`-like field `Ki` whose coefficients `κ_j` are algebraic over
`k_∞`, every period `ω` (`e_φ(ω) = 0`) lies in a field `k_∞(T)` generated over `k_∞` by finitely
many elements algebraic over `k_∞` (`period_mem_closure`). This is the `F_v ∋ ω_{λ,i}` of the
manuscript (start of `sec:count`).

Proof. `e_φ` is injective on a disc `|z| ≤ ρ`, and for every closed subfield `S` of `Ki`
containing the coefficients of `e_φ`, `e_φ` maps `S ∩ {|z| ≤ ρ}` onto `S ∩ {|v| ≤ ρ}`
(`exists_local_inverse`: Banach's fixed point theorem for `z ↦ v - (e_φ(z) - z)`, a contraction
on the disc, applied inside the complete set `S ∩ {|z| ≤ ρ}`; `ρ` depends only on `φ`, not on
`S`). Take `t = ω / θ^N` with `|t| ≤ ρ`. Then `x = e_φ(t)` is algebraic over `k_∞`: from
`e_φ(θ^N t) = 0` and the functional equation `e_φ(θ z) = θ e_φ(z) + ∑ κ_j e_φ(z)^{Q₀^j}`, each
`e_φ(θ^k t)` is a root of a nonzero polynomial over the algebraic closure of `k_∞` in `Ki` whose
coefficients involve `e_φ(θ^{k+1} t)`. The field `S = k_∞(x, κ_1, …, κ_r)` is finite over the
complete field `k_∞`, hence complete and closed, and contains the coefficients of `e_φ`; so the
unique solution `t` of `e_φ(t) = x` in the disc lies in `S`, and so does `ω = θ^N t`.
-/

universe u w

namespace ZilberPinkLowDim.KinfPeriods

open DenisAxSchanuel ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [Algebra (RatFunc Fq) Ki] [CinfField Fq Ki]

/-! ## Algebraic elements over `k_∞` -/

omit [CinfField Fq Ki] in
theorem algebraMap_mem_kinf (a : RatFunc Fq) : algebraMap (RatFunc Fq) Ki a ∈ kinf Fq Ki :=
  Subfield.le_topologicalClosure _ ⟨a, rfl⟩

omit [CinfField Fq Ki] in
theorem theta_mem_kinf : theta Fq Ki ∈ kinf Fq Ki := algebraMap_mem_kinf _

omit [CinfField Fq Ki] in
/-- An element algebraic over `k` is algebraic over `k_∞`. -/
theorem isAlgebraic_kinf_of_ratFunc {x : Ki} (h : IsAlgebraic (RatFunc Fq) x) :
    IsAlgebraic (kinf Fq Ki) x := by
  let f : RatFunc Fq →+* kinf Fq Ki :=
    { toFun := fun a => ⟨algebraMap (RatFunc Fq) Ki a, algebraMap_mem_kinf a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }
  letI : Algebra (RatFunc Fq) (kinf Fq Ki) := f.toAlgebra
  haveI : IsScalarTower (RatFunc Fq) (kinf Fq Ki) Ki :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  exact h.extendScalars f.injective

omit [CinfField Fq Ki] in
theorem isAlgebraic_kinf_of_mem {x : Ki} (h : x ∈ kinf Fq Ki) : IsAlgebraic (kinf Fq Ki) x :=
  isAlgebraic_algebraMap (⟨x, h⟩ : kinf Fq Ki)

/-! ## Finite extensions of `k_∞` are closed -/

omit [CinfField Fq Ki] in
theorem closure_eq_adjoin (T : Set Ki) :
    Subfield.closure ((kinf Fq Ki : Set Ki) ∪ T) =
      (IntermediateField.adjoin (kinf Fq Ki) T).toSubfield := by
  rw [IntermediateField.adjoin_toSubfield]
  congr 2
  ext x
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩; exact y.2

/-- `k_∞(T)`, `T` finite and algebraic over `k_∞`, is closed in `Ki`. -/
theorem isClosed_closure (T : Finset Ki) (hT : ∀ x ∈ T, IsAlgebraic (kinf Fq Ki) x) :
    IsClosed (Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (T : Set Ki)) : Set Ki) := by
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  haveI : IsUltrametricDist Ki := CinfField.ultrametric (Fq := Fq)
  set K0 : Subfield Ki := kinf Fq Ki with hK0
  have hcl : IsClosed (K0 : Set Ki) :=
    Subfield.isClosed_topologicalClosure (algebraMap (RatFunc Fq) Ki).fieldRange
  letI : NontriviallyNormedField K0 :=
    NontriviallyNormedField.ofNormNeOne (Sec7FinitePres.kinf_exists_norm_ne_one Fq Ki)
  haveI : CompleteSpace K0 := hcl.completeSpace_coe
  set L : IntermediateField K0 Ki := IntermediateField.adjoin K0 (T : Set Ki) with hL
  haveI : FiniteDimensional K0 L :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hT x hx).isIntegral
  letI : NormedSpace K0 L := ⟨fun c x => by
    change ‖(c : Ki) * (x : Ki)‖ ≤ ‖(c : Ki)‖ * ‖(x : Ki)‖
    rw [norm_mul]⟩
  haveI : CompleteSpace L := FiniteDimensional.complete K0 L
  rw [closure_eq_adjoin]
  have : IsComplete (L : Set Ki) := completeSpace_coe_iff_isComplete.mp ‹CompleteSpace L›
  exact this.isClosed

/-! ## The exponential on closed subfields -/

theorem expCoeff_mem (φ : DrinfeldData Fq Ki) (S : Subfield Ki) (hθ : theta Fq Ki ∈ S)
    (hκ : ∀ j, φ.κ j ∈ S) (m : ℕ) : φ.expCoeff m ∈ S := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [DrinfeldData.expCoeff]; exact S.one_mem
    | succ n =>
      rw [DrinfeldData.expCoeff]
      exact S.mul_mem (S.inv_mem (S.sub_mem (S.pow_mem hθ _) hθ))
        (S.sum_mem fun j hj => S.mul_mem (hκ _) (S.pow_mem (ih _ (by omega)) _))

theorem expVal_mem (φ : DrinfeldData Fq Ki) (S : Subfield Ki) (hS : IsClosed (S : Set Ki))
    (hc : ∀ m, φ.expCoeff m ∈ S) {z : Ki} (hz : z ∈ S) : φ.expVal z ∈ S := by
  have hs := (summable_expCoeff φ z).hasSum
  unfold DrinfeldData.expVal addConst
  exact hS.mem_of_tendsto hs.tendsto_sum_nat (Filter.Eventually.of_forall fun N =>
    S.sum_mem fun m _ => S.mul_mem (hc m) (S.pow_mem hz _))

omit [CinfField Fq Ki] in
theorem norm_le_of_hasSum [IsUltrametricDist Ki] {f : ℕ → Ki} {a : Ki} (h : HasSum f a) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ m, ‖f m‖ ≤ M) : ‖a‖ ≤ M := by
  have : ∀ N, ‖∑ m ∈ Finset.range N, f m‖ ≤ M := fun N =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM (fun m _ => hf m)
  exact le_of_tendsto' h.tendsto_sum_nat.norm this

omit [CinfField Fq Ki] in
theorem norm_pow_sub_pow_le' [IsUltrametricDist Ki] {x y : Ki} {R : ℝ} (hx : ‖x‖ ≤ R)
    (hy : ‖y‖ ≤ R) (hR : 0 ≤ R) (N : ℕ) : ‖x ^ N - y ^ N‖ ≤ ‖x - y‖ * R ^ (N - 1) := by
  have hfactor : x ^ N - y ^ N = (x - y) * ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i) :=
    ((Commute.all x y).mul_geom_sum₂ N).symm
  rw [hfactor, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hR _) fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖x‖ ^ i * ‖y‖ ^ (N - 1 - i) ≤ R ^ i * R ^ (N - 1 - i) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx i) (pow_le_pow_left₀ (norm_nonneg _) hy _)
          (pow_nonneg (norm_nonneg _) _) (pow_nonneg hR _)
    _ = R ^ (N - 1) := by rw [← pow_add]; congr 1; omega

/-- **Local inverse of `e_φ` on closed subfields.** There is `ρ > 0` (depending only on `φ`) such
that `e_φ` is injective on `|z| ≤ ρ`, maps this disc into itself, and for every closed subfield `S`
containing the coefficients of `e_φ`, every `v ∈ S` with `|v| ≤ ρ` is `e_φ(x)` for some `x ∈ S`
with `|x| ≤ ρ`. -/
theorem exists_local_inverse (φ : DrinfeldData Fq Ki) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ x y : Ki, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → φ.expVal x = φ.expVal y → x = y) ∧
      (∀ x : Ki, ‖x‖ ≤ ρ → ‖φ.expVal x‖ ≤ ρ) ∧
      ∀ S : Subfield Ki, IsClosed (S : Set Ki) → (∀ m, φ.expCoeff m ∈ S) →
        ∀ v ∈ S, ‖v‖ ≤ ρ → ∃ x ∈ S, ‖x‖ ≤ ρ ∧ φ.expVal x = v := by
  haveI : IsUltrametricDist Ki := CinfField.ultrametric (Fq := Fq)
  haveI : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  -- a bound for the coefficients
  have hsum1 := summable_expCoeff φ 1
  simp only [one_pow, mul_one] at hsum1
  obtain ⟨B₀, hB₀⟩ := hsum1.tendsto_atTop_zero.norm.bddAbove_range
  set B : ℝ := max B₀ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hcB : ∀ m, ‖φ.expCoeff m‖ ≤ B := fun m => (hB₀ ⟨m, rfl⟩).trans (le_max_left _ _)
  set ρ : ℝ := 1 / (2 * (B + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]; linarith
  have hBρ : B * ρ ≤ 1 / 2 := by
    rw [hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hQ2 : 2 ≤ φ.Q0 := two_le_Q0 φ
  -- the contraction estimate for `e(z) - z`
  have hcontr : ∀ x y : Ki, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
      ‖(φ.expVal x - x) - (φ.expVal y - y)‖ ≤ 1 / 2 * ‖x - y‖ := by
    intro x y hx hy
    have hx' := (summable_expCoeff φ x).hasSum
    have hy' := (summable_expCoeff φ y).hasSum
    have hd := (hx'.sub hy').sub (hasSum_ite_eq 0 (x - y))
    have heq : φ.expVal x - φ.expVal y - (x - y) = (φ.expVal x - x) - (φ.expVal y - y) := by ring
    unfold DrinfeldData.expVal addConst at heq
    rw [heq] at hd
    unfold DrinfeldData.expVal addConst
    refine norm_le_of_hasSum hd (by positivity) fun m => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [DrinfeldData.expCoeff]
    · rw [if_neg hm.ne', sub_zero, ← mul_sub, norm_mul]
      have hN : 1 ≤ φ.Q0 ^ m - 1 := by
        have : φ.Q0 ≤ φ.Q0 ^ m := Nat.le_self_pow hm.ne' _
        omega
      calc ‖φ.expCoeff m‖ * ‖x ^ φ.Q0 ^ m - y ^ φ.Q0 ^ m‖
          ≤ B * (‖x - y‖ * ρ ^ (φ.Q0 ^ m - 1)) :=
            mul_le_mul (hcB m) (norm_pow_sub_pow_le' hx hy hρ0.le _) (norm_nonneg _) hB0
        _ ≤ B * (‖x - y‖ * ρ) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hB0
            calc ρ ^ (φ.Q0 ^ m - 1) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1 hN
              _ = ρ := pow_one ρ
        _ = (B * ρ) * ‖x - y‖ := by ring
        _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right hBρ (norm_nonneg _)
  have he0 : φ.expVal 0 = 0 := by
    unfold DrinfeldData.expVal addConst
    have : ∀ m, φ.expCoeff m * (0 : Ki) ^ (φ.Q0 ^ m) = 0 := fun m => by
      rw [zero_pow (pow_pos (by omega) m).ne', mul_zero]
    simp [this]
  have htail : ∀ x : Ki, ‖x‖ ≤ ρ → ‖φ.expVal x - x‖ ≤ 1 / 2 * ‖x‖ := fun x hx => by
    have := hcontr x 0 hx (by simpa using hρ0.le)
    simpa [he0] using this
  refine ⟨ρ, hρ0, fun x y hx hy hxy => ?_, fun x hx => ?_, fun S hS hc v hv hvρ => ?_⟩
  · have h := hcontr x y hx hy
    have : (φ.expVal x - x) - (φ.expVal y - y) = -(x - y) := by rw [hxy]; ring
    rw [this, norm_neg] at h
    have : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · have : φ.expVal x = x + (φ.expVal x - x) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
    exact (htail x hx).trans (by linarith [norm_nonneg x])
  -- the fixed point inside `S`
  let s : Set Ki := {x | x ∈ S ∧ ‖x‖ ≤ ρ}
  have hscl : IsClosed s := hS.inter (isClosed_le continuous_norm continuous_const)
  have h0s : (0 : Ki) ∈ s := ⟨S.zero_mem, by simpa using hρ0.le⟩
  have hmaps : ∀ x ∈ s, v - (φ.expVal x - x) ∈ s := by
    rintro x ⟨hxS, hxρ⟩
    refine ⟨S.sub_mem hv (S.sub_mem (expVal_mem φ S hS hc hxS) hxS), ?_⟩
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hvρ ?_)
    rw [norm_neg]
    exact (htail x hxρ).trans (by linarith [norm_nonneg x])
  let F : s → s := fun a => ⟨v - (φ.expVal a.1 - a.1), hmaps a.1 a.2⟩
  have hFlip : LipschitzWith ⟨1 / 2, by norm_num⟩ F := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have : (F a).1 - (F b).1 = -((φ.expVal a.1 - a.1) - (φ.expVal b.1 - b.1)) := by
      simp only [F]; ring
    rw [this, norm_neg]
    exact hcontr a.1 b.1 a.2.2 b.2.2
  have hK : (⟨1 / 2, by norm_num⟩ : NNReal) < 1 := by
    apply NNReal.coe_lt_coe.mp; show (1 / 2 : ℝ) < 1; norm_num
  haveI : CompleteSpace s := hscl.isComplete.completeSpace_coe
  obtain ⟨a, hafix, -⟩ := (show ContractingWith _ F from ⟨hK, hFlip⟩).exists_fixedPoint ⟨0, h0s⟩
    (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
  refine ⟨a.1, a.2.1, a.2.2, ?_⟩
  have := congrArg Subtype.val hafix
  simp only [F] at this
  linear_combination -this

/-! ## Torsion values are algebraic -/

/-- If `w = θ u + ∑ κ_{j+1} u^{Q₀^{j+1}}` is algebraic over `k_∞` and the `κ_j` are, so is `u`. -/
theorem isAlgebraic_of_functional (φ : DrinfeldData Fq Ki)
    (hκ : ∀ j, IsAlgebraic (kinf Fq Ki) (φ.κ j)) (u : Ki)
    (hw : IsAlgebraic (kinf Fq Ki)
      (theta Fq Ki * u + ∑ j ∈ Finset.range φ.r, φ.κ (j + 1) * u ^ (φ.Q0 ^ (j + 1)))) :
    IsAlgebraic (kinf Fq Ki) u := by
  classical
  set A := algebraicClosure (kinf Fq Ki) Ki with hA
  have hmem : ∀ x : Ki, IsAlgebraic (kinf Fq Ki) x → x ∈ A := fun x hx =>
    mem_algebraicClosure_iff.mpr hx
  set w := theta Fq Ki * u + ∑ j ∈ Finset.range φ.r, φ.κ (j + 1) * u ^ (φ.Q0 ^ (j + 1)) with hwdef
  let θA : A := ⟨theta Fq Ki, hmem _ (isAlgebraic_kinf_of_mem theta_mem_kinf)⟩
  let κA : ℕ → A := fun j => ⟨φ.κ j, hmem _ (hκ j)⟩
  let wA : A := ⟨w, hmem _ hw⟩
  let p : Polynomial A := Polynomial.C θA * Polynomial.X +
    ∑ j ∈ Finset.range φ.r, Polynomial.C (κA (j + 1)) * Polynomial.X ^ (φ.Q0 ^ (j + 1)) -
      Polynomial.C wA
  have hQ2 : 2 ≤ φ.Q0 := two_le_Q0 φ
  have hp1 : p.coeff 1 = θA := by
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    have : ∀ j ∈ Finset.range φ.r, (if 1 = φ.Q0 ^ (j + 1) then κA (j + 1) else 0) = 0 := by
      intro j _
      have : φ.Q0 ≤ φ.Q0 ^ (j + 1) := Nat.le_self_pow (by omega) _
      exact if_neg (by omega)
    rw [Finset.sum_eq_zero this]
    simp
  have hθA : θA ≠ 0 := by
    intro h
    have : theta Fq Ki = 0 := congrArg Subtype.val h
    have hn := CinfField.norm_theta (Fq := Fq) (K := Ki)
    rw [this, norm_zero] at hn
    have : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    linarith
  have hp0 : p ≠ 0 := fun h => hθA (by rw [← hp1, h, Polynomial.coeff_zero])
  have hev : Polynomial.aeval u p = 0 := by
    simp only [p, map_sub, map_add, map_mul, map_sum, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, IntermediateField.algebraMap_apply, θA, κA, wA]
    rw [hwdef]; ring
  have hu : IsAlgebraic A u := ⟨p, hp0, hev⟩
  exact hu.restrictScalars (kinf Fq Ki)

/-! ## Periods -/

/-- **Periods lie in a finite extension of `k_∞`.** -/
theorem period_mem_closure (φ : DrinfeldData Fq Ki) (hκ : ∀ j, IsAlgebraic (kinf Fq Ki) (φ.κ j))
    (ω : Ki) (hω : φ.expVal ω = 0) :
    ∃ T : Finset Ki, (∀ x ∈ T, IsAlgebraic (kinf Fq Ki) x) ∧
      ω ∈ Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (T : Set Ki)) := by
  classical
  obtain ⟨ρ, hρ0, hinj, hball, hsurj⟩ := exists_local_inverse φ
  set θ := theta Fq Ki with hθ
  have hθn : ‖θ‖ = Fintype.card Fq := CinfField.norm_theta (Fq := Fq) (K := Ki)
  have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  have hθ0 : θ ≠ 0 := fun h => by rw [h, norm_zero] at hθn; linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖ω‖ / ρ) hq
  set t : Ki := ω * (θ ^ N)⁻¹ with ht
  have htρ : ‖t‖ ≤ ρ := by
    rw [ht, norm_mul, norm_inv, norm_pow, hθn, mul_inv_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hρ0] at hN
    linarith
  have hωt : θ ^ N * t = ω := by rw [ht]; field_simp
  -- `e(θ^k t)` is algebraic, downwards from `k = N`
  have halg : ∀ j, j ≤ N → IsAlgebraic (kinf Fq Ki) (φ.expVal (θ ^ (N - j) * t)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, hωt, hω]
      exact isAlgebraic_zero
    | succ j ih =>
      intro hj
      refine isAlgebraic_of_functional φ hκ _ ?_
      rw [← Rigid.expVal_theta_mul_eq φ, ← mul_assoc, ← pow_succ']
      have : N - (j + 1) + 1 = N - j := by omega
      rw [this]
      exact ih (by omega)
  have hx : IsAlgebraic (kinf Fq Ki) (φ.expVal t) := by
    simpa using halg N le_rfl
  set T : Finset Ki := insert (φ.expVal t) ((Finset.range (φ.r + 1)).image φ.κ) with hT
  have hTalg : ∀ x ∈ T, IsAlgebraic (kinf Fq Ki) x := by
    intro x hx'
    rcases Finset.mem_insert.mp hx' with rfl | hx'
    · exact hx
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'
      exact hκ j
  set S := Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (T : Set Ki)) with hS
  have hSθ : θ ∈ S := Subfield.subset_closure (Or.inl theta_mem_kinf)
  have hSκ : ∀ j, φ.κ j ∈ S := by
    intro j
    by_cases hj : j ≤ φ.r
    · exact Subfield.subset_closure (Or.inr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)))
    · rw [φ.κ_supp j (Or.inr (by omega))]; exact S.zero_mem
  have hxS : φ.expVal t ∈ S := Subfield.subset_closure (Or.inr (Finset.mem_insert_self _ _))
  obtain ⟨y, hyS, hyρ, hy⟩ := hsurj S (isClosed_closure T hTalg) (expCoeff_mem φ S hSθ hSκ) _
    hxS (hball t htρ)
  have hyt : y = t := hinj y t hyρ htρ hy
  refine ⟨T, hTalg, ?_⟩
  rw [← hωt, ← hyt]
  exact S.mul_mem (S.pow_mem hSθ N) hyS

end

end ZilberPinkLowDim.KinfPeriods
