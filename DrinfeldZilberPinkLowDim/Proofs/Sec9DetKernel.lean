module

public import DrinfeldZilberPinkLowDim.Infra.Sec9Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9UltraFields
public import DrinfeldZilberPinkLowDim.Infra.DetHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Ultrametric determinant bound on the ultrapower and Cramer kernels (`lem:smallheight`)

* `stdH_det_le`: `h(det X) ≤ ∑_{i,j} h(X_{ij})` for the standard absolute height on `k̄`
  (from `Infra/DetHeight.lean`, no dependence on the size of `X`).
* `hgt_det_le_sum`: the same for `𝔥` on `𝒦 = (k̄)^*`, componentwise.
* `Dst`: componentwise Hasse derivatives on `(K^sep)^* = Sst`, with additivity, Leibniz,
  iterativity, and `C^* = {x ∈ (K^sep)^* : D^{(ν)} x = 0 for ν > 0}` (`mem_cstar_of`).
* `rel_Dst_stable`: relations among the columns `(D^{(ν)} w_c)_ν` are stable under `D^{(μ)}`.
* `cstar_kernel`: the `C^*`-kernel of `b ↦ ∑ b_c w_c` is spanned by vectors with entries of
  `𝔥 ≤ 2 |ι|^2 ε` if all `D^{(ν)} w_c` have `𝔥 ≤ ε` (Cramer on a maximal nonzero minor).

No `sorry`; standard axioms.

Author: `opus-zpl-f9c` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs.DetKernel

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim.Sec9Draft Filter
open ZilberPink.Infra.FFHeight
open scoped ENNReal

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `h(det X) ≤ ∑_{i,j} h(X_{ij})` for the standard height on `k̄`. -/
theorem stdH_det_le {r : ℕ} (X : Matrix (Fin r) (Fin r) Kb) :
    stdHeight Fq Kb X.det ≤ ∑ i, ∑ j, stdHeight Fq Kb (X i j) := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  have : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  unfold stdHeight
  exact ZilberPinkLowDim.Infra.DetHeight.absLogHeight_det_le _ _ _ X

variable (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- **Ultrametric determinant bound on `𝒦`:** `𝔥(det X) ≤ ∑_{i,j} 𝔥(X_{ij})`. -/
theorem hgt_det_le_sum (hM : ∀ n, 0 < M n) {r : ℕ} (X : Matrix (Fin r) (Fin r) (Kst (Kb := Kb) U)) :
    hgt (Fq := Fq) U M X.det ≤ ∑ i, ∑ j, hgt (Fq := Fq) U M (X i j) := by
  classical
  choose a ha using fun ij : Fin r × Fin r => Sec9Proofs.exists_mk U (X ij.1 ij.2)
  let A : ℕ → Matrix (Fin r) (Fin r) Kb := fun n i j => a (i, j) n
  have hX : X = (fun i j => Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => A n i j)) := by
    ext i j; exact ha (i, j)
  have hdet : X.det = Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => (A n).det) := by
    have h1 : X = (Matrix.of fun i j => fun n => A n i j).map
        (Ultraproduct.mk U (fun _ : ℕ => Kb)) := by rw [hX]; rfl
    rw [h1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    congr 1
    funext n
    exact RingHom.map_det (Pi.evalRingHom (fun _ : ℕ => Kb) n) _
  have hsum : ∑ i, ∑ j, hgt (Fq := Fq) U M (X i j) =
      ∑ ij ∈ (Finset.univ : Finset (Fin r × Fin r)), seqHt (stdHeight Fq Kb) M U (a ij) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hgt, ha (i, j), frakH_mk]
  rw [hsum, hgt, hdet, frakH_mk]
  refine Sec9Proofs.seqHt_le_sum U M hM _ _ _ (Eventually.of_forall fun n => ?_)
  refine (stdH_det_le (A n)).trans (le_of_eq ?_)
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-! ### Componentwise Hasse derivatives on `(K^sep)^*` -/

section Dst

variable (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))

/-- `D^{(ν)}` on `𝒦`, componentwise (`0` on components outside `K^sep`). -/
def Dst (ν : ℕ) (x : Kst (Kb := Kb) U) : Kst (Kb := Kb) U :=
  Ultraproduct.mk U _ (fun n => hasseKb K D ν ((Sec9Proofs.exists_mk U x).choose n))

theorem Dst_mk (ν : ℕ) (a : ℕ → Kb) :
    Dst U K D ν (Ultraproduct.mk U _ a) = Ultraproduct.mk U _ (fun n => hasseKb K D ν (a n)) := by
  unfold Dst
  have h := (Sec9Proofs.exists_mk U (Ultraproduct.mk U (fun _ : ℕ => Kb) a)).choose_spec
  rw [Ultraproduct.mk_eq_mk_iff] at h ⊢
  filter_upwards [h] with n hn
  rw [hn]

/-- Sequences in `K^sep`, mapped to `𝒦`. -/
def mkK : (ℕ → Ksep K) →+* Kst (Kb := Kb) U :=
  (Ultraproduct.mk U (fun _ : ℕ => Kb)).comp
    (Pi.ringHom fun n => (Ksep K).val.toRingHom.comp (Pi.evalRingHom (fun _ : ℕ => Ksep K) n))

theorem mkK_apply (f : ℕ → Ksep K) :
    mkK U K f = Ultraproduct.mk U (fun _ : ℕ => Kb) (fun n => (f n : Kb)) := rfl

theorem Dst_mkK (ν : ℕ) (f : ℕ → Ksep K) :
    Dst U K D ν (mkK U K f) = mkK U K (fun n => D.hasse ν (f n)) := by
  rw [mkK_apply, Dst_mk, mkK_apply]
  congr 1
  funext n
  simp only [hasseKb, dif_pos (f n).2]

/-- `(K^sep)^*` as a subfield of `𝒦`. -/
def Sst : Subfield (Kst (Kb := Kb) U) where
  toSubring := (mkK U K).range
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    refine ⟨fun n => (f n)⁻¹, ?_⟩
    simp only [mkK_apply]
    rw [Sec9Proofs.mk_inv]
    congr 1

theorem mem_Sst_iff (x : Kst (Kb := Kb) U) :
    x ∈ Sst U K ↔ ∃ f : ℕ → Ksep K, x = mkK U K f := by
  constructor
  · rintro ⟨f, rfl⟩; exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩; exact ⟨f, rfl⟩

theorem mem_Sst_of_upowOf (x : Kst (Kb := Kb) U) (hx : x ∈ upowOf U (Ksep K : Set Kb)) :
    x ∈ Sst U K := by
  classical
  obtain ⟨a, rfl, ha⟩ := hx
  refine (mem_Sst_iff U K _).2 ⟨fun n => if h : a n ∈ Ksep K then ⟨a n, h⟩ else 0, ?_⟩
  rw [mkK_apply, Ultraproduct.mk_eq_mk_iff]
  filter_upwards [ha] with n hn
  rw [dif_pos (show a n ∈ Ksep K from hn)]

theorem Dst_add (ν : ℕ) {x y : Kst (Kb := Kb) U} (hx : x ∈ Sst U K) (hy : y ∈ Sst U K) :
    Dst U K D ν (x + y) = Dst U K D ν x + Dst U K D ν y := by
  obtain ⟨f, rfl⟩ := (mem_Sst_iff U K x).1 hx
  obtain ⟨g, rfl⟩ := (mem_Sst_iff U K y).1 hy
  rw [← (mkK U K).map_add, Dst_mkK, Dst_mkK, Dst_mkK, ← (mkK U K).map_add]
  congr 1; funext n; exact D.hasse_add ν _ _

theorem Dst_mem (ν : ℕ) {x : Kst (Kb := Kb) U} (hx : x ∈ Sst U K) : Dst U K D ν x ∈ Sst U K := by
  obtain ⟨f, rfl⟩ := (mem_Sst_iff U K x).1 hx
  rw [Dst_mkK]; exact ⟨_, rfl⟩

theorem Dst_zero_ord {x : Kst (Kb := Kb) U} (hx : x ∈ Sst U K) : Dst U K D 0 x = x := by
  obtain ⟨f, rfl⟩ := (mem_Sst_iff U K x).1 hx
  rw [Dst_mkK]; congr 1; funext n; exact D.hasse_zero _

set_option synthInstance.maxHeartbeats 1000000 in
theorem Dst_mul (ν : ℕ) {x y : Kst (Kb := Kb) U} (hx : x ∈ Sst U K) (hy : y ∈ Sst U K) :
    Dst U K D ν (x * y) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal ν, Dst U K D ij.1 x * Dst U K D ij.2 y := by
  obtain ⟨f, rfl⟩ := (mem_Sst_iff U K x).1 hx
  obtain ⟨g, rfl⟩ := (mem_Sst_iff U K y).1 hy
  rw [← (mkK U K).map_mul, Dst_mkK]
  simp only [Dst_mkK, ← (mkK U K).map_mul]
  rw [← map_sum]
  congr 1; funext n
  rw [Finset.sum_apply]
  exact D.hasse_mul ν (f n) (g n)

theorem Dst_iter (hD : D.IsIterative) (μ ν : ℕ) {x : Kst (Kb := Kb) U} (hx : x ∈ Sst U K) :
    Dst U K D μ (Dst U K D ν x) = ((μ + ν).choose μ : Kst (Kb := Kb) U) * Dst U K D (μ + ν) x := by
  obtain ⟨f, rfl⟩ := (mem_Sst_iff U K x).1 hx
  rw [Dst_mkK, Dst_mkK, Dst_mkK, ← map_natCast (mkK U K), ← (mkK U K).map_mul]
  congr 1; funext n
  rw [hD μ ν, Pi.mul_apply, Pi.natCast_apply]

theorem Dst_const (ν : ℕ) (hν : 0 < ν) (c : Kb) (hc : c = 0 ∨ c = 1) :
    Dst U K D ν (dg U c) = 0 := by
  unfold dg diag
  rw [Dst_mk]
  have : ∀ n : ℕ, hasseKb K D ν c = 0 := fun n => by
    rcases hc with rfl | rfl
    · have h0 : (0 : Kb) ∈ Ksep K := (Ksep K).zero_mem
      simp only [hasseKb, dif_pos h0]
      have : (⟨0, h0⟩ : Ksep K) = 0 := rfl
      rw [this, Sec9Proofs.HasseStr.hasse_zero_apply]; rfl
    · have h1 : (1 : Kb) ∈ Ksep K := (Ksep K).one_mem
      simp only [hasseKb, dif_pos h1]
      have : (⟨1, h1⟩ : Ksep K) = 1 := rfl
      rw [this, Sec9Proofs.HasseStr.hasse_one_pos D hν]; rfl
  rw [show (fun _ : ℕ => hasseKb K D ν c) = fun _ => 0 from funext this]
  exact map_zero _

theorem Dst_zero_el (ν : ℕ) : Dst U K D ν (0 : Kst (Kb := Kb) U) = 0 := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · exact Dst_zero_ord U K D (Sst U K).zero_mem
  · have := Dst_const U K D ν hν 0 (Or.inl rfl)
    rwa [show dg U (0 : Kb) = 0 from map_zero _] at this

theorem Dst_one_el (ν : ℕ) (hν : 0 < ν) : Dst U K D ν (1 : Kst (Kb := Kb) U) = 0 := by
  have := Dst_const U K D ν hν 1 (Or.inr rfl)
  rwa [show dg U (1 : Kb) = 1 from map_one _] at this

theorem Dst_sum (ν : ℕ) {ι : Type*} (s : Finset ι) (f : ι → Kst (Kb := Kb) U)
    (hf : ∀ i ∈ s, f i ∈ Sst U K) :
    Dst U K D ν (∑ i ∈ s, f i) = ∑ i ∈ s, Dst U K D ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dst_zero_el U K D ν
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Dst_add U K D ν (hf a (Finset.mem_insert_self a s))
        (Subfield.sum_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `C^*` is the set of elements of `(K^sep)^*` killed by every `D^{(ν)}`, `ν > 0`. -/
theorem mem_cstar_of (x : Kst (Kb := Kb) U) (hx : x ∈ Sst U K)
    (h0 : ∀ ν, 0 < ν → Dst U K D ν x = 0) : x ∈ Cstar U K D := by
  obtain ⟨f, rfl⟩ := (mem_Sst_iff U K x).1 hx
  refine ⟨fun n => (f n : Kb), rfl, Eventually.of_forall fun n => (f n).2, fun ν hν => ?_⟩
  have := h0 ν hν
  rw [mkK_apply, Dst_mk, Ultraproduct.mk_eq_zero_iff] at this
  exact this

theorem cstar_sub_Sst (x : Kst (Kb := Kb) U) (hx : x ∈ Cstar U K D) : x ∈ Sst U K := by
  obtain ⟨a, rfl, ha, -⟩ := hx
  exact mem_Sst_of_upowOf U K _ ⟨a, rfl, ha⟩

theorem Dst_cstar (ν : ℕ) (hν : 0 < ν) (x : Kst (Kb := Kb) U) (hx : x ∈ Cstar U K D) :
    Dst U K D ν x = 0 := by
  obtain ⟨a, rfl, -, ha⟩ := hx
  rw [Dst_mk, Ultraproduct.mk_eq_zero_iff]
  exact ha ν hν

/-- `D^{(ν)}(c y) = c D^{(ν)} y` for `c ∈ C^*`. -/
theorem Dst_cstar_mul (ν : ℕ) {c y : Kst (Kb := Kb) U} (hc : c ∈ Cstar U K D) (hy : y ∈ Sst U K) :
    Dst U K D ν (c * y) = c * Dst U K D ν y := by
  rw [Dst_mul U K D ν (cstar_sub_Sst U K D c hc) hy,
    Finset.sum_eq_single_of_mem ((0, ν) : ℕ × ℕ) (by simp)]
  · rw [Dst_zero_ord U K D (cstar_sub_Sst U K D c hc)]
  · rintro ⟨i, k⟩ hik hne
    have hi : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hik; exact absurd (by simp [hik]) hne
      · exact h
    simp only
    rw [Dst_cstar U K D i hi c hc, zero_mul]

/-- **Stability of relations under `D^{(μ)}`** (the induction of `lem:hasse`(c), in `(K^sep)^*`). -/
theorem rel_Dst_stable (hD : D.IsIterative) {ι : Type*} [Fintype ι] (wc : ι → Kst (Kb := Kb) U)
    (hw : ∀ c, wc c ∈ Sst U K) (v : ι → Kst (Kb := Kb) U) (hv : ∀ c, v c ∈ Sst U K)
    (hrel : ∀ ν, ∑ c, v c * Dst U K D ν (wc c) = 0) (μ : ℕ) :
    ∀ ν, ∑ c, Dst U K D μ (v c) * Dst U K D ν (wc c) = 0 := by
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
  intro ν
  have h0 : Dst U K D μ (∑ c, v c * Dst U K D ν (wc c)) = 0 := by rw [hrel ν, Dst_zero_el]
  rw [Dst_sum U K D μ _ _ fun c _ => Subfield.mul_mem _ (hv c) (Dst_mem U K D ν (hw c))] at h0
  rw [Finset.sum_congr rfl fun c _ => Dst_mul U K D μ (hv c) (Dst_mem U K D ν (hw c))] at h0
  rw [Finset.sum_comm] at h0
  rw [Finset.sum_eq_single_of_mem ((μ, 0) : ℕ × ℕ) (by simp)] at h0
  · simpa [Dst_zero_ord U K D (Dst_mem U K D ν (hw _))] using h0
  · rintro ⟨i, k⟩ hik hne
    replace hik : i + k = μ := by simpa using hik
    show ∑ c, Dst U K D i (v c) * Dst U K D k (Dst U K D ν (wc c)) = 0
    have hi : i < μ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd (by simp at hik; simp [hik]) hne
      · omega
    have : ∑ c, Dst U K D i (v c) * Dst U K D k (Dst U K D ν (wc c)) =
        ((k + ν).choose k : Kst (Kb := Kb) U) * ∑ c, Dst U K D i (v c) * Dst U K D (k + ν) (wc c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Dst_iter U K D hD k ν (hw c)]; ring
    rw [this, ih i hi (k + ν), mul_zero]

/-! ### The `C^*`-kernel by Cramer's rule on a maximal nonzero minor -/

theorem det_mem_subfield (S : Subfield (Kst (Kb := Kb) U)) {r : ℕ}
    (X : Matrix (Fin r) (Fin r) (Kst (Kb := Kb) U)) (hX : ∀ i j, X i j ∈ S) : X.det ∈ S := by
  let X' : Matrix (Fin r) (Fin r) S := fun i j => ⟨X i j, hX i j⟩
  have : X = X'.map S.subtype := by ext i j; rfl
  rw [this, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (X'.det).2

theorem hgt_det_le_card (hM : ∀ n, 0 < M n) {r : ℕ} (X : Matrix (Fin r) (Fin r) (Kst (Kb := Kb) U))
    (ε : ℝ≥0∞) (hX : ∀ i j, hgt (Fq := Fq) U M (X i j) ≤ ε) :
    hgt (Fq := Fq) U M X.det ≤ (r : ℝ≥0∞) ^ 2 * ε := by
  refine (hgt_det_le_sum U M hM X).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hX i j).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The `C^*`-kernel of the derivative matrix** (proof of `lem:smallheight`). Let
`w_c ∈ (K^sep)^*` (`c ∈ ι`) have all derivatives `D^{(ν)} w_c` of `𝔥 ≤ ε`. The `C^*`-vectors `b`
with `∑ b_c w_c = 0` are spanned over `C^*` by finitely many such vectors `v_k` (`k ∈ F`) whose
entries have `𝔥 ≤ 2 |ι|^2 ε`, and every such `b` is `∑_{k ∈ F} b_k v_k`. (Cramer's rule on a
maximal nonzero minor of `(D^{(ν)} w_c)_{ν, c}`; the normalized kernel vectors are `C^*`-vectors
because the kernel is stable under `D^{(μ)}`, and `𝔥(det) ≤ ∑ 𝔥(entries)`.) -/
theorem cstar_kernel (hD : D.IsIterative) (hM : ∀ n, 0 < M n) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (wc : ι → Kst (Kb := Kb) U) (hw : ∀ c, wc c ∈ Sst U K) (ε : ℝ≥0∞)
    (hε : ∀ ν c, hgt (Fq := Fq) U M (Dst U K D ν (wc c)) ≤ ε) :
    ∃ (F : Finset ι) (v : ι → ι → Kst (Kb := Kb) U),
      (∀ k ∈ F, ∀ c, v k c ∈ Cstar U K D ∧
        hgt (Fq := Fq) U M (v k c) ≤ 2 * (Fintype.card ι : ℝ≥0∞) ^ 2 * ε) ∧
      (∀ k ∈ F, ∑ c, v k c * wc c = 0) ∧
      ∀ b : ι → Kst (Kb := Kb) U, (∀ c, b c ∈ Cstar U K D) → ∑ c, b c * wc c = 0 →
        b = ∑ k ∈ F, b k • v k := by
  classical
  set r : ℕ → ι → Kst (Kb := Kb) U := fun ν c => Dst U K D ν (wc c) with hr
  have hrS : ∀ ν c, r ν c ∈ Sst U K := fun ν c => Dst_mem U K D ν (hw c)
  let P : ℕ → Prop := fun ρ => ∃ (R : Fin ρ → ℕ) (J : Fin ρ → ι), Function.Injective J ∧
    (Matrix.of fun k i => r (R k) (J i)).det ≠ 0
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  have hPle : ∀ ρ, P ρ → ρ ≤ Fintype.card ι := fun ρ h => by
    obtain ⟨_, J, hJ, _⟩ := h
    simpa using Fintype.card_le_of_injective J hJ
  set ρ := Nat.findGreatest P (Fintype.card ι) with hρ
  have hPρ : P ρ := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hPρ1 : ¬ P (ρ + 1) := by
    intro h
    have h1 := hPle _ h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self ρ) h1 h
  obtain ⟨R, J, hJ, hB⟩ := hPρ
  set B : Matrix (Fin ρ) (Fin ρ) (Kst (Kb := Kb) U) := Matrix.of fun k i => r (R k) (J i) with hBdef
  let col : ι → Fin ρ → Kst (Kb := Kb) U := fun c k => r (R k) c
  let xv : ι → Fin ρ → Kst (Kb := Kb) U := fun c => -(Matrix.mulVec B⁻¹ (col c))
  let v : ι → ι → Kst (Kb := Kb) U := fun c => Pi.single c 1 + ∑ i, xv c i • Pi.single (J i) 1
  let F : Finset ι := Finset.univ.filter fun c => c ∉ Set.range J
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  -- Cramer
  have hxv : ∀ c i, xv c i = -((B.det)⁻¹ * (B.updateCol i (col c)).det) := by
    intro c i
    simp only [xv, Pi.neg_apply]
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      Matrix.cramer_apply, Ring.inverse_eq_inv, smul_eq_mul]
  -- evaluation of `v`
  have hvJ : ∀ k ∈ F, ∀ i, v k (J i) = xv k i := by
    intro k hk i
    have hkJ : J i ≠ k := fun h => (Finset.mem_filter.1 hk).2 ⟨i, h⟩
    simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, hkJ, if_false,
      smul_eq_mul, mul_ite, mul_one, mul_zero, zero_add, hJ.eq_iff]
    simp
  have hvF : ∀ k c, c ∉ Set.range J → v k c = if c = k then 1 else 0 := by
    intro k c hc
    have : ∀ i, c ≠ J i := fun i h => hc ⟨i, h.symm⟩
    simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, this, if_false,
      smul_zero, Finset.sum_const_zero, add_zero]
  -- `∑_{c'} v c c' r ν c' = r ν c + ∑_i xv c i r ν (J i)`
  have hvsum : ∀ (c : ι) (f : ι → Kst (Kb := Kb) U),
      ∑ c', v c c' * f c' = f c + ∑ i, xv c i * f (J i) := by
    intro c f
    simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp
  -- uniqueness
  have huniq : ∀ u : ι → Kst (Kb := Kb) U, (∀ k : Fin ρ, ∑ c, u c * r (R k) c = 0) →
      (∀ c ∈ F, u c = 0) → u = 0 := by
    intro u hu hF
    have hoff : ∀ c, c ∉ Set.range J → u c = 0 := fun c hc =>
      hF c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    have hsplit : ∀ f : ι → Kst (Kb := Kb) U, ∑ c, u c * f c = ∑ i, u (J i) * f (J i) := by
      intro f
      rw [← Finset.sum_image (f := fun c => u c * f c) (fun i _ j _ h => hJ h)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).symm
      have : c ∉ Set.range J := fun ⟨i, hi⟩ => hc (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
      rw [hoff c this, zero_mul]
    have hmv : Matrix.mulVec B (u ∘ J) = 0 := by
      funext k
      have := hu k
      rw [hsplit] at this
      simp only [Matrix.mulVec, dotProduct, hBdef, Matrix.of_apply, Function.comp, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have huJ : u ∘ J = 0 := Matrix.eq_zero_of_mulVec_eq_zero hB hmv
    funext c
    by_cases hc : c ∈ Set.range J
    · obtain ⟨i, rfl⟩ := hc
      exact congrFun huJ i
    · exact hoff c hc
  -- the Schur complement: `v c` is a relation for every row
  have hrel : ∀ c ∈ F, ∀ ν, ∑ c', v c c' * r ν c' = 0 := by
    intro c hc ν
    have hcJ : c ∉ Set.range J := (Finset.mem_filter.1 hc).2
    rw [hvsum]
    letI : Invertible B := B.invertibleOfIsUnitDet hBu
    let big : Matrix (Fin ρ ⊕ Fin 1) (Fin ρ ⊕ Fin 1) (Kst (Kb := Kb) U) :=
      Matrix.fromBlocks B (Matrix.of fun k (_ : Fin 1) => col c k)
        (Matrix.of fun (_ : Fin 1) i => r ν (J i)) (Matrix.of fun _ _ => r ν c)
    have hbig0 : big.det = 0 := by
      by_contra hne
      apply hPρ1
      refine ⟨Fin.append R ![ν], Fin.append J ![c], ?_, ?_⟩
      · intro a b hab
        refine (finSumFinEquiv.symm.injective) ?_
        rcases h1 : finSumFinEquiv.symm a with a' | a' <;>
          rcases h2 : finSumFinEquiv.symm b with b' | b' <;>
          · have ha := finSumFinEquiv.apply_symm_apply a
            have hb := finSumFinEquiv.apply_symm_apply b
            rw [h1] at ha; rw [h2] at hb
            rw [← ha, ← hb] at hab
            simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
              Fin.append_right, Matrix.cons_val_fin_one] at hab
            first
            | exact congrArg Sum.inl (hJ hab)
            | exact (hcJ ⟨_, hab⟩).elim
            | exact (hcJ ⟨_, hab.symm⟩).elim
            | exact congrArg Sum.inr (Subsingleton.elim a' b')
      · have : big = (Matrix.of fun k i => r (Fin.append R ![ν] k) (Fin.append J ![c] i)).submatrix
            finSumFinEquiv finSumFinEquiv := by
          ext a b
          rcases a with a | a <;> rcases b with b | b <;>
            simp [big, hBdef, col, Matrix.fromBlocks, Fin.append_left, Fin.append_right]
        rw [this, Matrix.det_submatrix_equiv_self] at hne
        exact hne
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv] at hbig0
    have hS := (mul_eq_zero.1 hbig0).resolve_left hB
    rw [Matrix.det_unique] at hS
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply] at hS
    rw [sub_eq_zero] at hS
    simp only [xv, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
    rw [hS]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- entries of `v` lie in `(K^sep)^*`
  have hxvS : ∀ c i, xv c i ∈ Sst U K := by
    intro c i
    rw [hxv]
    refine Subfield.neg_mem _ (Subfield.mul_mem _ (Subfield.inv_mem _ ?_) ?_)
    · exact det_mem_subfield U _ B fun k i => hrS _ _
    · refine det_mem_subfield U _ _ fun k j => ?_
      rw [Matrix.updateCol_apply]; split_ifs
      · exact hrS _ _
      · exact hrS _ _
  have hvS : ∀ k c, v k c ∈ Sst U K := by
    intro k c
    simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    refine Subfield.add_mem _ ?_ (Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hxvS k i) ?_)
    · split_ifs; exacts [(Sst U K).one_mem, (Sst U K).zero_mem]
    · split_ifs; exacts [(Sst U K).one_mem, (Sst U K).zero_mem]
  refine ⟨F, v, fun k hk c => ⟨?_, ?_⟩, fun k hk => ?_, fun b hb hb0 => ?_⟩
  · -- `C^*`
    refine mem_cstar_of U K D _ (hvS k c) fun μ hμ => ?_
    have hstab := rel_Dst_stable U K D hD wc hw (v k) (hvS k) (hrel k hk) μ
    have h0 := huniq (fun c' => Dst U K D μ (v k c')) (fun k' => hstab (R k')) (fun c' hc' => ?_)
    · exact congrFun h0 c
    · rw [hvF k c' (Finset.mem_filter.1 hc').2]
      split_ifs
      · exact Dst_one_el U K D μ hμ
      · exact Dst_zero_el U K D μ
  · -- heights
    have hεB : ∀ k' i, hgt (Fq := Fq) U M (B k' i) ≤ ε := fun k' i => hε _ _
    by_cases hc : c ∈ Set.range J
    · obtain ⟨i, rfl⟩ := hc
      rw [hvJ k hk i, hxv, hgt, frakH_neg]
      refine (frakH_mul_le (Fq := Fq) U M hM _ _).trans ?_
      rw [frakH_inv]
      have h1 := hgt_det_le_card U M hM B ε hεB
      have h2 := hgt_det_le_card U M hM (B.updateCol i (col k)) ε fun k' j => by
        rw [Matrix.updateCol_apply]; split_ifs
        · exact hε _ _
        · exact hε _ _
      have hρc : (ρ : ℝ≥0∞) ≤ Fintype.card ι := by exact_mod_cast hPle ρ ⟨R, J, hJ, hB⟩
      calc _ ≤ (ρ : ℝ≥0∞) ^ 2 * ε + (ρ : ℝ≥0∞) ^ 2 * ε := add_le_add h1 h2
        _ = 2 * (ρ : ℝ≥0∞) ^ 2 * ε := by ring
        _ ≤ _ := by gcongr
    · rw [hvF k c hc]
      split_ifs
      · rw [hgt, frakH_one]; exact zero_le
      · rw [hgt, frakH_zero]; exact zero_le
  · -- relation at `ν = 0`
    have := hrel k hk 0
    simpa [hr, Dst_zero_ord U K D (hw _)] using this
  · -- spanning
    have hbrel : ∀ ν, ∑ c, b c * r ν c = 0 := by
      intro ν
      have h0 : Dst U K D ν (∑ c, b c * wc c) = 0 := by rw [hb0, Dst_zero_el]
      rw [Dst_sum U K D ν _ _ fun c _ => Subfield.mul_mem _ (cstar_sub_Sst U K D _ (hb c)) (hw c)]
        at h0
      simpa only [Dst_cstar_mul U K D ν (hb _) (hw _)] using h0
    have hu := huniq (b - ∑ k ∈ F, b k • v k) (fun k' => ?_) (fun c hc => ?_)
    · exact sub_eq_zero.1 hu
    · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul]
      rw [hbrel, Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_eq_zero fun k hk => by rw [hrel k hk, mul_zero], sub_zero]
    · have hcJ : c ∉ Set.range J := (Finset.mem_filter.1 hc).2
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single_of_mem c hc fun k hk hkc => by
        rw [hvF k c hcJ, if_neg (Ne.symm hkc), mul_zero]]
      rw [hvF c c hcJ, if_pos rfl, mul_one, sub_self]

end Dst

end

end ZilberPinkLowDim.Sec9Proofs.DetKernel
