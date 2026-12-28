module

public import Mathlib
public import DrinfeldZilberPinkLowDim.Unified.Varieties.Hermann

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Colengths of ideals of `k⟦w_1, …, w_n⟧` (infrastructure for task ZL-13)

The second paragraph of the proof of `lem:multiplicity` in
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`: for an ideal `J` of
`A = k⟦w⟧` with colength `e = length (A ⧸ J) ≤ ∞`, the length of `A ⧸ (J + 𝔪^j)` increases
strictly with `j` until it reaches `e` (Nakayama), so `min j e ≤ length (A ⧸ (J + 𝔪^j)) ≤ e`, and
`e ≥ M` iff `length (A ⧸ (J + 𝔪^M)) ≥ M`.
-/

namespace ZilberPinkLowDim.Colength

open MvPowerSeries

noncomputable section

variable {k : Type*} [Field k] {n : ℕ}

/-- The ideal `𝔪 = (w_1, …, w_n)` of `k⟦w⟧`. -/
def maxI (k : Type*) [Field k] (n : ℕ) : Ideal (MvPowerSeries (Fin n) k) :=
  Ideal.span (Set.range MvPowerSeries.X)

theorem maxI_fg : (maxI k n).FG :=
  ⟨(Set.finite_range (MvPowerSeries.X (σ := Fin n) (R := k))).toFinset, by simp [maxI]⟩

theorem maxI_le_jacobson : maxI k n ≤ Ring.jacobson (MvPowerSeries (Fin n) k) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine Ring.mem_jacobson_iff.2 fun y => ?_
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

/-- **Nakayama.** If `J + 𝔪^{j+1} = J + 𝔪^j` then `𝔪^j ⊆ J`. -/
theorem pow_le_of_sup_eq (J : Ideal (MvPowerSeries (Fin n) k)) (j : ℕ)
    (h : J ⊔ maxI k n ^ (j + 1) = J ⊔ maxI k n ^ j) : maxI k n ^ j ≤ J := by
  have hfg : (maxI k n ^ j).FG := Ideal.FG.pow maxI_fg
  refine Submodule.le_of_le_smul_of_le_jacobson hfg maxI_le_jacobson ?_
  rw [Ideal.smul_eq_mul, ← pow_succ', h]
  exact le_sup_right

/-- The truncated colength `length (A ⧸ (J + 𝔪^j))`. -/
def truncLength (J : Ideal (MvPowerSeries (Fin n) k)) (j : ℕ) : ℕ∞ :=
  Module.length (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k ⧸ (J ⊔ maxI k n ^ j))

/-- The colength `length (A ⧸ J)`. -/
def colength (J : Ideal (MvPowerSeries (Fin n) k)) : ℕ∞ :=
  Module.length (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k ⧸ J)

theorem colength_eq_coheight (J : Ideal (MvPowerSeries (Fin n) k)) :
    colength J = Order.coheight J :=
  Module.length_quotient

theorem truncLength_le (J : Ideal (MvPowerSeries (Fin n) k)) (j : ℕ) :
    truncLength J j ≤ colength J := by
  rw [truncLength, colength, Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti le_sup_left

theorem min_le_truncLength (J : Ideal (MvPowerSeries (Fin n) k)) (j : ℕ) :
    min (j : ℕ∞) (colength J) ≤ truncLength J j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [truncLength, Module.length_quotient] at ih ⊢
    rw [colength_eq_coheight] at ih ⊢
    by_cases h : J ⊔ maxI k n ^ (j + 1) = J ⊔ maxI k n ^ j
    · have hle := pow_le_of_sup_eq J j h
      have : J ⊔ maxI k n ^ (j + 1) = J :=
        sup_eq_left.2 ((Ideal.pow_le_pow_right (Nat.le_succ j)).trans hle)
      rw [this]
      exact min_le_right _ _
    · have hlt : J ⊔ maxI k n ^ (j + 1) < J ⊔ maxI k n ^ j :=
        lt_of_le_of_ne (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ j)) _) h
      have h1 := Order.coheight_add_one_le hlt
      calc min ((j + 1 : ℕ) : ℕ∞) (Order.coheight J)
          ≤ min (j : ℕ∞) (Order.coheight J) + 1 := by
            rcases le_total (j : ℕ∞) (Order.coheight J) with hj | hj
            · rw [min_eq_left hj]
              push_cast
              exact min_le_left _ _
            · rw [min_eq_right hj]
              exact (min_le_right _ _).trans le_self_add
        _ ≤ Order.coheight (J ⊔ maxI k n ^ j) + 1 := by gcongr
        _ ≤ Order.coheight (J ⊔ maxI k n ^ (j + 1)) := h1

/-- `e ≥ M` iff `length (A ⧸ (J + 𝔪^M)) ≥ M`. -/
theorem le_colength_iff (J : Ideal (MvPowerSeries (Fin n) k)) (M : ℕ) :
    (M : ℕ∞) ≤ colength J ↔ (M : ℕ∞) ≤ truncLength J M := by
  constructor
  · intro h
    have := min_le_truncLength J M
    rwa [min_eq_left h] at this
  · intro h
    exact h.trans (truncLength_le J M)

/-! ### Noetherian stabilization -/

/-- If every superlevel set `{x | M ≤ e x}` of `e : k^σ → ℕ∞` is Zariski closed, then the finite
values of `e` are bounded (the closed sets `Z_M` decrease, hence stabilize at the set where `e = ∞`). -/
theorem exists_bound_of_closed {σ : Type*} [Finite σ] (e : (σ → k) → ℕ∞)
    (hZ : ∀ M : ℕ, ∃ T : Ideal (MvPolynomial σ k), ∀ x, (M : ℕ∞) ≤ e x ↔
      x ∈ MvPolynomial.zeroLocus k T) :
    ∃ M₀ : ℕ, ∀ x, e x < ⊤ → e x ≤ M₀ := by
  classical
  choose T hT using hZ
  let Z : ℕ → Set (σ → k) := fun M => {x | (M : ℕ∞) ≤ e x}
  have hZT : ∀ M, Z M = MvPolynomial.zeroLocus k (T M) := fun M => Set.ext fun x => hT M x
  let U : ℕ →o Ideal (MvPolynomial σ k) :=
    ⟨fun M => MvPolynomial.vanishingIdeal k (Z M), fun a b hab =>
      MvPolynomial.vanishingIdeal_anti_mono fun x (hx : (b : ℕ∞) ≤ e x) =>
        (show (a : ℕ∞) ≤ e x from le_trans (by exact_mod_cast hab) hx)⟩
  obtain ⟨M₀, hM₀⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) U
  have hcl : ∀ M, MvPolynomial.zeroLocus k (U M) = Z M := by
    intro M
    refine le_antisymm ?_ (MvPolynomial.zeroLocus_vanishingIdeal_le _)
    rw [hZT M]
    refine MvPolynomial.zeroLocus_anti_mono ?_
    show T M ≤ MvPolynomial.vanishingIdeal k (Z M)
    rw [hZT M]
    exact MvPolynomial.le_vanishingIdeal_zeroLocus _
  refine ⟨M₀, fun x hx => ?_⟩
  obtain ⟨e₀, he₀⟩ := ENat.ne_top_iff_exists.1 hx.ne
  rw [← he₀]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hle : M₀ ≤ e₀ := by exact_mod_cast hlt.le
  have hxM : x ∈ Z M₀ := show ((M₀ : ℕ) : ℕ∞) ≤ e x by rw [← he₀]; exact_mod_cast hle
  have heq : Z (e₀ + 1) = Z M₀ := by
    rw [← hcl, ← hcl, hM₀ (e₀ + 1) (by omega)]
  rw [← heq] at hxM
  have : ((e₀ + 1 : ℕ) : ℕ∞) ≤ (e₀ : ℕ∞) := by
    have h' : ((e₀ + 1 : ℕ) : ℕ∞) ≤ e x := hxM
    rwa [← he₀] at h'
  have : e₀ + 1 ≤ e₀ := by exact_mod_cast this
  omega

/-! ### Upper semicontinuity of the colength -/

/-- `g : (σ → k) → A` has **polynomial coefficients**: every coefficient of `g x` is a polynomial
function of `x`. -/
def PolyCoeff {σ : Type*} (g : (σ → k) → MvPowerSeries (Fin n) k) : Prop :=
  ∀ d : Fin n →₀ ℕ, ∃ F : MvPolynomial σ k, ∀ x, MvPowerSeries.coeff d (g x) = MvPolynomial.eval x F

/-! ### Families with polynomial coefficients -/

theorem PolyCoeff.comp {σ τ : Type*} {g : (σ → k) → MvPowerSeries (Fin n) k} (hg : PolyCoeff g)
    (ι : σ → τ) : PolyCoeff (fun x : τ → k => g (x ∘ ι)) := by
  intro d
  obtain ⟨F, hF⟩ := hg d
  exact ⟨MvPolynomial.rename ι F, fun x => by rw [hF, MvPolynomial.eval_rename]⟩

/-- The substitution `f ↦ f(P + s)` (for `s = exp_G(w)` this is `f ↦ f(P + exp_G(w))`). -/
def substHom (s : Fin n → MvPowerSeries (Fin n) k) (P : Fin n → k) :
    MvPolynomial (Fin n) k →+* MvPowerSeries (Fin n) k :=
  MvPolynomial.eval₂Hom (algebraMap k (MvPowerSeries (Fin n) k))
    (fun i => algebraMap k (MvPowerSeries (Fin n) k) (P i) + s i)

theorem polyCoeff_substHom (s : Fin n → MvPowerSeries (Fin n) k) (f : MvPolynomial (Fin n) k) :
    PolyCoeff (fun P => substHom s P f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro d
    refine ⟨if d = 0 then MvPolynomial.C a else 0, fun P => ?_⟩
    simp only [substHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.coeff_C]
    split_ifs <;> simp
  | add p q hp hq =>
    intro d
    obtain ⟨Fp, hFp⟩ := hp d
    obtain ⟨Fq, hFq⟩ := hq d
    exact ⟨Fp + Fq, fun P => by simp [map_add, hFp, hFq]⟩
  | mul_X p i hp =>
    intro d
    choose Fp hFp using hp
    refine ⟨∑ q ∈ Finset.HasAntidiagonal.antidiagonal d, Fp q.1 *
      ((if q.2 = 0 then MvPolynomial.X i else 0) +
        MvPolynomial.C (MvPowerSeries.coeff q.2 (s i))), fun P => ?_⟩
    show MvPowerSeries.coeff d (substHom s P (p * MvPolynomial.X i)) = _
    rw [map_mul, MvPowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show MvPowerSeries.coeff q.1 (substHom s P p) = _ from hFp q.1 P, map_mul]
    congr 1
    simp only [substHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, map_add,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      MvPowerSeries.coeff_C]
    split_ifs <;> simp

/-- The linear form `∑_i b_i w_i`. -/
def linForm (b : Fin n → k) : MvPowerSeries (Fin n) k := ∑ i, b i • MvPowerSeries.X i

theorem polyCoeff_linForm {σ : Type*} (ι : Fin n → σ) :
    PolyCoeff (fun x : σ → k => linForm (n := n) (fun i => x (ι i))) := by
  classical
  intro d
  refine ⟨∑ i, if d = Finsupp.single i 1 then MvPolynomial.X (ι i) else 0, fun x => ?_⟩
  simp only [linForm, map_sum, map_smul, MvPowerSeries.coeff_X, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- An ideal generated by linear forms is generated by `n` linear forms. -/
theorem exists_linForm_span (S : Set (MvPowerSeries (Fin n) k))
    (hS : S ⊆ (Submodule.span k (Set.range (MvPowerSeries.X (σ := Fin n) (R := k))) :
      Set (MvPowerSeries (Fin n) k))) :
    ∃ B : Fin n → Fin n → k, Ideal.span S = Ideal.span (Set.range fun r => linForm (B r)) := by
  classical
  set W := Submodule.span k (Set.range (MvPowerSeries.X (σ := Fin n) (R := k)))
  set U := Submodule.span k S
  have hUW : U ≤ W := Submodule.span_le.2 hS
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range _)
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hUW
  have hdW : Module.finrank k W ≤ n := by
    exact (finrank_range_le_card (R := k) (b := MvPowerSeries.X (σ := Fin n) (R := k))).trans
      (by simp)
  have hd : Module.finrank k U ≤ n := (Submodule.finrank_mono hUW).trans hdW
  set d := Module.finrank k U
  let bas := Module.finBasis k U
  let v : Fin n → MvPowerSeries (Fin n) k := fun r => if h : r.1 < d then (bas ⟨r.1, h⟩ : MvPowerSeries (Fin n) k) else 0
  have hvU : ∀ r, v r ∈ U := by
    intro r
    simp only [v]
    split_ifs
    · exact (bas _).2
    · exact U.zero_mem
  have hvW : ∀ r, ∃ b : Fin n → k, ∑ i, b i • MvPowerSeries.X i = v r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun k).1 (hUW (hvU r))
  choose B hB using hvW
  refine ⟨B, ?_⟩
  have hrange : (Set.range fun r => linForm (B r)) = Set.range v := by
    congr 1
    funext r
    exact hB r
  rw [hrange]
  have hkI : ∀ T : Set (MvPowerSeries (Fin n) k), Submodule.span k T ≤ (Ideal.span T).restrictScalars k :=
    fun T => Submodule.span_le.2 (Ideal.subset_span (s := T))
  refine le_antisymm (Ideal.span_le.2 fun x hx => ?_) (Ideal.span_le.2 ?_)
  · -- `x ∈ U = span (range bas) ⊆ span (range v)`
    have hxU : x ∈ U := Submodule.subset_span hx
    have hsum := congrArg Subtype.val (bas.sum_repr ⟨x, hxU⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
    rw [← hsum]
    refine Ideal.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ?_)
    refine ⟨⟨i.1, i.2.trans_le hd⟩, ?_⟩
    have hi : (i : ℕ) < d := i.2
    simp only [v, dif_pos hi]
  · rintro _ ⟨r, rfl⟩
    exact hkI S (hvU r)


/-! ### `𝔪^M` is the set of series without terms of degree `< M` -/

/-- `f` has no terms of degree `< M`. -/
def LowZero (M : ℕ) (f : MvPowerSeries (Fin n) k) : Prop :=
  ∀ d : Fin n →₀ ℕ, d.degree < M → MvPowerSeries.coeff d f = 0

theorem lowZero_mul {p q : ℕ} {a b : MvPowerSeries (Fin n) k} (ha : LowZero p a)
    (hb : LowZero q b) : LowZero (p + q) (a * b) := by
  intro d hd
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun uv huv => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  have hdeg : uv.1.degree + uv.2.degree = d.degree := by rw [← map_add, huv]
  rcases lt_or_ge uv.1.degree p with h | h
  · rw [ha _ h, zero_mul]
  · rw [hb _ (by omega), mul_zero]

theorem lowZero_one_of_mem_maxI {f : MvPowerSeries (Fin n) k} (hf : f ∈ maxI k n) :
    LowZero 1 f := by
  have hker : maxI k n ≤ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := k)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    simp
  intro d hd
  have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
  subst hd0
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hker hf

theorem lowZero_of_mem_pow (M : ℕ) {f : MvPowerSeries (Fin n) k} (hf : f ∈ maxI k n ^ M) :
    LowZero M f := by
  induction M generalizing f with
  | zero => intro d hd; omega
  | succ M ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · have := lowZero_mul (lowZero_one_of_mem_maxI ha) (ih hb)
      rwa [add_comm] at this
    · intro d hd
      rw [map_add, hx d hd, hy d hd, add_zero]

theorem mem_pow_of_lowZero (M : ℕ) {f : MvPowerSeries (Fin n) k} (hf : LowZero M f) :
    f ∈ maxI k n ^ M := by
  classical
  induction M generalizing f with
  | zero => simp
  | succ M ih =>
    let g : Fin n → MvPowerSeries (Fin n) k := fun i e' =>
      if ∀ j < i, e' j = 0 then MvPowerSeries.coeff (e' + Finsupp.single i 1) f else 0
    have hg : ∀ i, LowZero M (g i) := by
      intro i d hd
      show (if ∀ j < i, d j = 0 then MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0) = 0
      split_ifs
      · exact hf _ (by rw [map_add, Finsupp.degree_single]; omega)
      · rfl
    have hfg : f = ∑ i, MvPowerSeries.X i * g i := by
      ext e
      rw [map_sum]
      simp only [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, one_mul]
      by_cases he : e = 0
      · subst he
        rw [hf 0 (by simp)]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        rw [if_neg]
        intro h
        have := h i
        simp at this
      · have hne : e.support.Nonempty := Finsupp.support_nonempty_iff.2 he
        set i₀ := e.support.min' hne
        have hi₀ : e i₀ ≠ 0 := Finsupp.mem_support_iff.1 (e.support.min'_mem hne)
        have hlt : ∀ j < i₀, e j = 0 := fun j hj => by
          by_contra h
          exact absurd (e.support.min'_le j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
        have hterm : ∀ i, (if Finsupp.single i 1 ≤ e then
            MvPowerSeries.coeff (e - Finsupp.single i 1) (g i) else 0) =
            if i = i₀ then MvPowerSeries.coeff e f else 0 := by
          intro i
          have hsub : ∀ j, j ≠ i → (e - Finsupp.single i 1 : Fin n →₀ ℕ) j = e j := fun j hj => by
            simp [Finsupp.single_apply, Ne.symm hj]
          by_cases hle : Finsupp.single i 1 ≤ e
          · rw [if_pos hle]
            show (if ∀ j < i, (e - Finsupp.single i 1 : Fin n →₀ ℕ) j = 0 then
              MvPowerSeries.coeff (e - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
            rw [tsub_add_cancel_of_le hle]
            have hei : e i ≠ 0 := by
              have := hle i
              simp at this
              omega
            by_cases hii : i = i₀
            · rw [if_pos hii, if_pos]
              intro j hj
              subst hii
              rw [hsub j (ne_of_lt hj), hlt j hj]
            · rw [if_neg hii, if_neg]
              intro h
              rcases lt_or_gt_of_ne hii with h' | h'
              · exact hei (hlt i h')
              · exact hi₀ (by rw [← hsub i₀ (ne_of_lt h')]; exact h i₀ h')
          · rw [if_neg hle]
            by_cases hii : i = i₀
            · subst hii
              exact absurd (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi₀)) hle
            · rw [if_neg hii]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _)]
    rw [hfg, pow_succ']
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih (hg i))

theorem mem_pow_iff_lowZero (M : ℕ) (f : MvPowerSeries (Fin n) k) :
    f ∈ maxI k n ^ M ↔ LowZero M f :=
  ⟨lowZero_of_mem_pow M, mem_pow_of_lowZero M⟩

/-! ### Length over `A` equals dimension over `k` for modules killed by a power of `𝔪` -/

theorem sub_C_mem_maxI (a : MvPowerSeries (Fin n) k) :
    a - MvPowerSeries.C (MvPowerSeries.constantCoeff a) ∈ maxI k n := by
  have := mem_pow_of_lowZero (k := k) (n := n) 1
    (f := a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)) (fun d hd => by
      have hd0 : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
      subst hd0
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply])
  simpa using this

/-- For a module killed by `𝔪`, `A`-submodules and `k`-submodules agree. -/
theorem length_eq_of_killed (N : Type*) [AddCommGroup N] [Module (MvPowerSeries (Fin n) k) N]
    [Module k N] [IsScalarTower k (MvPowerSeries (Fin n) k) N]
    (h : ∀ a ∈ maxI k n, ∀ z : N, a • z = 0) :
    Module.length (MvPowerSeries (Fin n) k) N = Module.length k N := by
  have hact : ∀ (a : MvPowerSeries (Fin n) k) (z : N),
      a • z = (MvPowerSeries.constantCoeff a) • z := by
    intro a z
    have h1 := h _ (sub_C_mem_maxI a) z
    rw [sub_smul, sub_eq_zero] at h1
    rw [h1, ← algebraMap_smul (MvPowerSeries (Fin n) k) (MvPowerSeries.constantCoeff a) z]
    rfl
  let e : Submodule (MvPowerSeries (Fin n) k) N ≃o Submodule k N :=
    { toFun := fun p => p.restrictScalars k
      invFun := fun q =>
        { carrier := q
          add_mem' := q.add_mem
          zero_mem' := q.zero_mem
          smul_mem' := fun a z hz => by rw [hact]; exact q.smul_mem _ hz }
      left_inv := fun p => rfl
      right_inv := fun q => rfl
      map_rel_iff' := Iff.rfl }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length, Order.krullDim_eq_of_orderIso e]

theorem length_eq_of_killed_pow (j : ℕ) (N : Type*) [AddCommGroup N]
    [Module (MvPowerSeries (Fin n) k) N] [Module k N] [IsScalarTower k (MvPowerSeries (Fin n) k) N]
    (h : ∀ a ∈ maxI k n ^ j, ∀ z : N, a • z = 0) :
    Module.length (MvPowerSeries (Fin n) k) N = Module.length k N := by
  induction j generalizing N with
  | zero =>
    have : Subsingleton N := ⟨fun z w => by
      have hz := h 1 (by simp) z
      have hw := h 1 (by simp) w
      rw [one_smul] at hz hw
      rw [hz, hw]⟩
    rw [Module.length_eq_zero, Module.length_eq_zero]
  | succ j ih =>
    set N' : Submodule (MvPowerSeries (Fin n) k) N := maxI k n ^ j • ⊤
    have hN' : ∀ a ∈ maxI k n, ∀ z : N', a • z = 0 := by
      intro a ha z
      ext
      have hmem : a • (z : N) ∈ (maxI k n ^ (j + 1)) • (⊤ : Submodule (MvPowerSeries (Fin n) k) N) := by
        rw [pow_succ', Submodule.mul_smul]
        exact Submodule.smul_mem_smul ha z.2
      have hbot : (maxI k n ^ (j + 1)) • (⊤ : Submodule (MvPowerSeries (Fin n) k) N) ≤ ⊥ :=
        Submodule.smul_le.2 fun r hr z _ => by rw [h r hr z]; exact Submodule.zero_mem _
      simpa using hbot hmem
    have hQ : ∀ a ∈ maxI k n ^ j, ∀ z : N ⧸ N', a • z = 0 := by
      intro a ha z
      induction z using Submodule.Quotient.induction_on with
      | H w =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hA := Module.length_eq_add_of_exact N'.subtype N'.mkQ N'.injective_subtype
      N'.mkQ_surjective (LinearMap.exact_subtype_mkQ N')
    have hk := Module.length_eq_add_of_exact (N'.subtype.restrictScalars k)
      (N'.mkQ.restrictScalars k) N'.injective_subtype N'.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N')
    rw [hA, hk, length_eq_of_killed N' hN', ih (N ⧸ N') hQ]

/-! ### Truncation to degree `< M` -/

/-- The monomials of degree `< M`. -/
def monos (n M : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => M)).filter (·.degree < M)

theorem mem_monos {M : ℕ} {d : Fin n →₀ ℕ} : d ∈ monos n M ↔ d.degree < M := by
  simp only [monos, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h i
  simpa using (Finsupp.le_degree i d).trans h.le

/-- The truncation `A → k^{monos}`, `f ↦ (coeff_d f)_{deg d < M}`. -/
def truncL (k : Type*) [Field k] (n M : ℕ) : MvPowerSeries (Fin n) k →ₗ[k] (monos n M → k) :=
  LinearMap.pi fun d => MvPowerSeries.coeff d.1

theorem truncL_apply (M : ℕ) (f : MvPowerSeries (Fin n) k) (d : monos n M) :
    truncL k n M f d = MvPowerSeries.coeff d.1 f := rfl

theorem truncL_eq_zero_iff (M : ℕ) (f : MvPowerSeries (Fin n) k) :
    truncL k n M f = 0 ↔ f ∈ maxI k n ^ M := by
  rw [mem_pow_iff_lowZero]
  constructor
  · intro h d hd
    exact congrFun h ⟨d, mem_monos.2 hd⟩
  · intro h
    funext d
    exact h d.1 (mem_monos.1 d.2)

theorem truncL_surjective (M : ℕ) : Function.Surjective (truncL k n M) := by
  classical
  intro v
  refine ⟨∑ d : monos n M, MvPowerSeries.monomial d.1 (v d), funext fun d => ?_⟩
  rw [truncL_apply, map_sum]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    rw [MvPowerSeries.coeff_monomial, if_neg]
    exact fun h => hb (Subtype.ext h.symm)
  · simp

/-- `length_A (A ⧸ I) = #monos - dim_k (trunc I)` for `I ⊇ 𝔪^M`. -/
theorem length_quot_eq (M : ℕ) (I : Ideal (MvPowerSeries (Fin n) k)) (hI : maxI k n ^ M ≤ I) :
    Module.length (MvPowerSeries (Fin n) k) (MvPowerSeries (Fin n) k ⧸ I) =
      ((Fintype.card (monos n M) -
        Module.finrank k ((I.restrictScalars k).map (truncL k n M)) : ℕ) : ℕ∞) := by
  rw [length_eq_of_killed_pow M (MvPowerSeries (Fin n) k ⧸ I) (fun a ha z => by
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right w (hI ha))]
  set W := (I.restrictScalars k).map (truncL k n M)
  let φ := (I.restrictScalars k).mapQ W (truncL k n M) (Submodule.le_comap_map _ _)
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | H w =>
        rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hz
        obtain ⟨b, hb, hbw⟩ := hz
        rw [Submodule.Quotient.mk_eq_zero]
        have hsub : w - b ∈ I := by
          refine hI ((truncL_eq_zero_iff M _).1 ?_)
          rw [map_sub, hbw, sub_self]
        have : w = (w - b) + b := by ring
        rw [this]
        exact I.add_mem hsub hb
    · intro z
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        obtain ⟨w, rfl⟩ := truncL_surjective M v
        exact ⟨Submodule.Quotient.mk w, rfl⟩
  let e := ((Submodule.Quotient.restrictScalarsEquiv k I).symm).trans (LinearEquiv.ofBijective φ hφ)
  rw [e.length_eq, Module.length_eq_finrank, Submodule.finrank_quotient,
    Module.finrank_fintype_fun_eq_card]

/-- The truncation of `J + 𝔪^M`, for `J = (h_1, …, h_m)`, is spanned by the truncations of the
`w^α h_r`, `deg α < M`. -/
theorem map_truncL_sup {m : ℕ} (M : ℕ) (h : Fin m → MvPowerSeries (Fin n) k) :
    ((Ideal.span (Set.range h) ⊔ maxI k n ^ M).restrictScalars k).map (truncL k n M) =
      Submodule.span k (Set.range fun p : Fin m × monos n M =>
        truncL k n M (MvPowerSeries.monomial p.2.1 1 * h p.1)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, (truncL_eq_zero_iff M b).2 hb, add_zero]
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ha
    rw [map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    set tc := ∑ d : monos n M, MvPowerSeries.monomial d.1 (MvPowerSeries.coeff d.1 (c r))
    have hct : truncL k n M (c r * h r) = truncL k n M (tc * h r) := by
      rw [← sub_eq_zero, ← map_sub, ← sub_mul, truncL_eq_zero_iff]
      refine Ideal.mul_mem_right _ _ ((truncL_eq_zero_iff M _).1 ?_)
      rw [map_sub, sub_eq_zero]
      exact (congrArg (truncL k n M) rfl).trans (by
        funext d
        rw [truncL_apply, truncL_apply, map_sum, Finset.sum_eq_single d]
        · simp
        · intro b _ hb
          rw [MvPowerSeries.coeff_monomial, if_neg]
          exact fun h => hb (Subtype.ext h.symm)
        · simp)
    rw [hct, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    have : MvPowerSeries.monomial d.1 (MvPowerSeries.coeff d.1 (c r)) * h r =
        MvPowerSeries.coeff d.1 (c r) • (MvPowerSeries.monomial d.1 1 * h r) := by
      rw [Algebra.smul_def, ← mul_assoc]
      congr 1
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial, zero_add,
        mul_one]
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, d), rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨_, Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p.1, rfl⟩)), rfl⟩

/-! ### Rank via minors -/

theorem le_rank_iff_minor {ι D : Type*} [Fintype ι] [Fintype D] [DecidableEq D]
    (A : Matrix ι D k) (s : ℕ) :
    s ≤ A.rank ↔ ∃ t, s ≤ t ∧ ∃ (R : Fin t → ι) (C : Fin t → D), (A.submatrix R C).det ≠ 0 := by
  classical
  constructor
  · intro hs
    let eι := Fintype.equivFin ι
    let eD := Fintype.equivFin D
    let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card D)) k := A.submatrix eι.symm eD.symm
    have hrank : A'.rank = A.rank := Matrix.rank_submatrix A eι.symm eD.symm
    obtain ⟨R0, C0, hdet, -⟩ := DenisAxSchanuel.Var.exists_nonzero_maximal_minor A'
    refine ⟨A'.rank, hrank ▸ hs, fun i => eι.symm (R0 i), fun i => eD.symm (C0 i), ?_⟩
    exact hdet
  · rintro ⟨t, hst, R, C, hdet⟩
    have hu : IsUnit (A.submatrix R C) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    have h1 := Matrix.rank_of_isUnit _ hu
    have h2 := Matrix.rank_submatrix_le A R C
    simp only [Fintype.card_fin] at h1
    omega

/-! ### The colength as a supremum of truncated colengths (any ring) -/

/-- `min j e ≤ coheight (J + 𝔪^j)` for an f.g. ideal `𝔪` inside the Jacobson radical
(Nakayama, as in `min_le_truncLength`). -/
theorem min_le_coheight_sup_pow {R : Type*} [CommRing R] (𝔪 : Ideal R) (h𝔪 : 𝔪.FG)
    (hjac : 𝔪 ≤ Ring.jacobson R) (J : Ideal R) (j : ℕ) :
    min (j : ℕ∞) (Order.coheight J) ≤ Order.coheight (J ⊔ 𝔪 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : J ⊔ 𝔪 ^ (j + 1) = J ⊔ 𝔪 ^ j
    · have hle : 𝔪 ^ j ≤ J := by
        refine Submodule.le_of_le_smul_of_le_jacobson (Ideal.FG.pow h𝔪) hjac ?_
        rw [Ideal.smul_eq_mul, ← pow_succ', h]
        exact le_sup_right
      have : J ⊔ 𝔪 ^ (j + 1) = J :=
        sup_eq_left.2 ((Ideal.pow_le_pow_right (Nat.le_succ j)).trans hle)
      rw [this]
      exact min_le_right _ _
    · have hlt : J ⊔ 𝔪 ^ (j + 1) < J ⊔ 𝔪 ^ j :=
        lt_of_le_of_ne (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ j)) _) h
      have h1 := Order.coheight_add_one_le hlt
      calc min ((j + 1 : ℕ) : ℕ∞) (Order.coheight J)
          ≤ min (j : ℕ∞) (Order.coheight J) + 1 := by
            rcases le_total (j : ℕ∞) (Order.coheight J) with hj | hj
            · rw [min_eq_left hj]
              push_cast
              exact min_le_left _ _
            · rw [min_eq_right hj]
              exact (min_le_right _ _).trans le_self_add
        _ ≤ Order.coheight (J ⊔ 𝔪 ^ j) + 1 := by gcongr
        _ ≤ Order.coheight (J ⊔ 𝔪 ^ (j + 1)) := h1

/-- `length (R ⧸ J) = ⨆_j length (R ⧸ (J + 𝔪^j))`. -/
theorem length_quot_eq_iSup {R : Type*} [CommRing R] (𝔪 : Ideal R) (h𝔪 : 𝔪.FG)
    (hjac : 𝔪 ≤ Ring.jacobson R) (J : Ideal R) :
    Module.length R (R ⧸ J) = ⨆ j : ℕ, Module.length R (R ⧸ (J ⊔ 𝔪 ^ j)) := by
  simp only [Module.length_quotient]
  refine le_antisymm ?_ (iSup_le fun j => Order.coheight_anti le_sup_left)
  refine ENat.forall_natCast_le_iff_le.1 fun a ha => ?_
  have := min_le_coheight_sup_pow 𝔪 h𝔪 hjac J a
  rw [min_eq_left ha] at this
  exact this.trans (le_iSup (fun j : ℕ => Order.coheight (J ⊔ 𝔪 ^ j)) a)

theorem colength_eq_iSup (J : Ideal (MvPowerSeries (Fin n) k)) :
    colength J = ⨆ j : ℕ, truncLength J j :=
  length_quot_eq_iSup (maxI k n) maxI_fg maxI_le_jacobson J


/-! ### Upper semicontinuity, assembled -/

/-- **Upper semicontinuity of the colength** (second paragraph of the proof of `lem:multiplicity`):
for finitely many generators with polynomial coefficients, `{x | M ≤ colength (g_1(x), …, g_m(x))}`
is Zariski closed. By `le_colength_iff` the condition is `dim_k A ⧸ (J_x + 𝔪^M) ≥ M`, a rank
condition on the truncations of the `w^α g_r(x)`, `|α| < M`, whose coordinates are polynomial in
`x`. -/
theorem colength_ge_closed {σ : Type*} {m : ℕ} (g : Fin m → (σ → k) → MvPowerSeries (Fin n) k)
    (hg : ∀ r, PolyCoeff (g r)) (M : ℕ) :
    ∃ T : Ideal (MvPolynomial σ k), ∀ x, (M : ℕ∞) ≤ colength (Ideal.span (Set.range (g · x))) ↔
      x ∈ MvPolynomial.zeroLocus k T := by
  classical
  choose F hF using hg
  let Fm : Matrix (Fin m × monos n M) (monos n M) (MvPolynomial σ k) :=
    fun p β => if p.2.1 ≤ β.1 then F p.1 (β.1 - p.2.1) else 0
  let Mat : (σ → k) → Matrix (Fin m × monos n M) (monos n M) k :=
    fun x p => truncL k n M (MvPowerSeries.monomial p.2.1 1 * g p.1 x)
  have hMat : ∀ x, Fm.map (MvPolynomial.eval x) = Mat x := by
    intro x
    ext p β
    rw [Matrix.map_apply]
    simp only [Fm, Mat, truncL_apply,
      MvPowerSeries.coeff_monomial_mul, one_mul]
    split_ifs
    · exact (hF _ _ x).symm
    · simp
  let s := Fintype.card (monos n M) + 1 - M
  let Tset : Set (MvPolynomial σ k) := {f | ∃ t, s ≤ t ∧ ∃ (R : Fin t → Fin m × monos n M)
    (C : Fin t → monos n M), f = (Fm.submatrix R C).det}
  refine ⟨Ideal.span Tset, fun x => ?_⟩
  rw [le_colength_iff, truncLength, length_quot_eq M _ le_sup_right, map_truncL_sup,
    MvPolynomial.zeroLocus_span]
  have hrank : Module.finrank k (Submodule.span k (Set.range fun p : Fin m × monos n M =>
      truncL k n M (MvPowerSeries.monomial p.2.1 1 * g p.1 x))) = (Mat x).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    rfl
  have hle : (Mat x).rank ≤ Fintype.card (monos n M) := (Mat x).rank_le_card_width
  rw [hrank]
  have key : ((M : ℕ) : ℕ∞) ≤ ((Fintype.card (monos n M) - (Mat x).rank : ℕ) : ℕ∞) ↔
      ¬ s ≤ (Mat x).rank := by
    rw [Nat.cast_le]
    omega
  rw [key, le_rank_iff_minor]
  have hdet : ∀ {t : ℕ} (R : Fin t → Fin m × monos n M) (C : Fin t → monos n M),
      MvPolynomial.aeval x (Fm.submatrix R C).det = ((Mat x).submatrix R C).det := by
    intro t R C
    change MvPolynomial.eval x _ = _
    rw [RingHom.map_det]
    rw [RingHom.mapMatrix_apply, ← hMat x]
    rfl
  constructor
  · rintro h f ⟨t, hst, R, C, rfl⟩
    rw [hdet]
    by_contra hne
    exact h ⟨t, hst, R, C, hne⟩
  · rintro h ⟨t, hst, R, C, hne⟩
    have := h _ ⟨t, hst, R, C, rfl⟩
    rw [hdet] at this
    exact hne this

/-- **Uniform bound for the colength** of `(f_1(P + s), …, f_m(P + s)) + (linear forms)`. -/
theorem exists_colength_bound (s : Fin n → MvPowerSeries (Fin n) k) {m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) :
    ∃ M₀ : ℕ, ∀ (P : Fin n → k) (B : Fin n → Fin n → k),
      colength (Ideal.span (Set.range fun j => substHom s P (f j)) ⊔
        Ideal.span (Set.range fun r => linForm (B r))) < ⊤ →
      colength (Ideal.span (Set.range fun j => substHom s P (f j)) ⊔
        Ideal.span (Set.range fun r => linForm (B r))) ≤ M₀ := by
  let σ := Fin n ⊕ (Fin n × Fin n)
  let g : Fin m ⊕ Fin n → (σ → k) → MvPowerSeries (Fin n) k :=
    Sum.elim (fun j x => substHom s (fun i => x (Sum.inl i)) (f j))
      (fun r x => linForm (fun i => x (Sum.inr (r, i))))
  have hg : ∀ r, PolyCoeff (g r) := by
    rintro (j | r)
    · exact (polyCoeff_substHom s (f j)).comp (fun i => (Sum.inl i : σ))
    · exact polyCoeff_linForm (fun i => (Sum.inr (r, i) : σ))
  let e : (σ → k) → ℕ∞ := fun x => colength (Ideal.span (Set.range (g · x)))
  -- reindex `Fin m ⊕ Fin n` as `Fin (m + n)`
  have hZ : ∀ M : ℕ, ∃ T : Ideal (MvPolynomial σ k), ∀ x, (M : ℕ∞) ≤ e x ↔
      x ∈ MvPolynomial.zeroLocus k T := by
    intro M
    obtain ⟨T, hT⟩ := colength_ge_closed (fun r => g (finSumFinEquiv.symm r))
      (fun r => hg _) M
    refine ⟨T, fun x => ?_⟩
    rw [← hT x]
    have : Set.range (fun r => g (finSumFinEquiv.symm r) x) = Set.range (g · x) :=
      (finSumFinEquiv.symm.surjective.range_comp (g · x))
    rw [this]
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_closed e hZ
  refine ⟨M₀, fun P B h => ?_⟩
  have hx : Ideal.span (Set.range fun j => substHom s P (f j)) ⊔
      Ideal.span (Set.range fun r => linForm (B r)) =
      Ideal.span (Set.range (g · (Sum.elim P (fun p => B p.1 p.2)))) := by
    have hfun : (g · (Sum.elim P (fun p => B p.1 p.2))) =
        Sum.elim (fun j => substHom s P (f j)) (fun r => linForm (B r)) := by
      funext r
      rcases r with j | r <;> rfl
    rw [hfun, Set.Sum.elim_range, Ideal.span_union]
  rw [hx] at h ⊢
  exact hM₀ _ h

end

end ZilberPinkLowDim.Colength
