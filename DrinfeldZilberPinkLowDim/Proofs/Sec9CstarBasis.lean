module

public import DrinfeldZilberPinkLowDim.Proofs.Sec9DetKernel
public import DrinfeldZilberPinkLowDim.Proofs.Sec9SigmaExt

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

/-!
# A basis of `I_N` with coefficients in `C^*`-spans (`CstarSpan.cstar_span_basis`)

"Choose an `𝓛`-basis of `I` and clear denominators. Since `𝓛` is the fraction field of
`K^sep ⊗_κ C^*`, its coefficients lie in the `C^*`-span of a finite list in `K^sep`. Translating by
`u_N` (`lem:truncML`(ii)) gives a basis of `I_N` with coefficients in the `C^*`-span of a list
`β_1, …, β_l ∈ K^sep` with `l = O((g(N+1))^{d'})`, consisting of the old list times products of at
most `d'` of the `z_{j,-i}` with `i ≤ N`."

* `InSpan S y`: `y = ∑_{β ∈ S} b_β β` with `b_β ∈ C^*`; closed under sums, products
  (`S * S'`), and contains `A ⊔ B = K^sep ⊗ C^*` (`exists_inSpan_of_mem_sup`).
* `Good k Z Q`: `deg Q ≤ k` and the coefficients of `Q` lie in `InSpan Z`; multiplicative.
* The translation `φ_w = aeval (X_i + w_i)` preserves degrees, is inverted by `φ_{-w}`, and maps
  coefficients in `InSpan S_0` to coefficients in `InSpan (S_0 W^{d'})`, `W = {1} ∪ {z_{j,-i}}`.

Author: `opus-zpl-f9d` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs.CstarBasis

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim.Sec9Draft Filter
open ZilberPinkLowDim.Sec9Proofs.DetKernel
open scoped Pointwise

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
variable (U : Ultrafilter ℕ) (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))

/-- `C^*` as a subfield. -/
abbrev cF : Subfield (Kst (Kb := Kb) U) := cstarFld (U := U) (K := K) D

theorem mem_cF {y : Kst (Kb := Kb) U} : y ∈ cF U K D ↔ y ∈ Cstar U K D := Iff.rfl

/-- `y` is a `C^*`-combination of the diagonal elements `β ∈ S`. -/
def InSpan (S : Finset Kb) (y : Kst (Kb := Kb) U) : Prop :=
  ∃ b : Kb → Kst (Kb := Kb) U, (∀ β, b β ∈ Cstar U K D) ∧ y = ∑ β ∈ S, b β * dg U β

variable {U K D}

theorem inSpan_of_sum {ι : Type*} [DecidableEq Kb] (s : Finset ι) (f : ι → Kb)
    (γ : ι → Kst (Kb := Kb) U) (hγ : ∀ i, γ i ∈ Cstar U K D) :
    InSpan U K D (s.image f) (∑ i ∈ s, γ i * dg U (f i)) := by
  classical
  refine ⟨fun β => ∑ i ∈ s with f i = β, γ i, fun β =>
    Subfield.sum_mem (cF U K D) fun i _ => (mem_cF U K D).2 (hγ i), ?_⟩
  simp only [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := s.image f)
    (fun i hi => Finset.mem_image_of_mem f hi)]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

theorem inSpan_zero (S : Finset Kb) : InSpan U K D S 0 :=
  ⟨fun _ => 0, fun _ => (cF U K D).zero_mem, by simp⟩

theorem inSpan_mono {S S' : Finset Kb} (h : S ⊆ S') {y : Kst (Kb := Kb) U}
    (hy : InSpan U K D S y) : InSpan U K D S' y := by
  classical
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun β => if β ∈ S then b β else 0, fun β => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hb β
    · exact (cF U K D).zero_mem
  · rw [← Finset.sum_subset h fun β _ hβ => by simp [hβ]]
    exact Finset.sum_congr rfl fun β hβ => by simp [hβ]

theorem inSpan_add {S : Finset Kb} {y y' : Kst (Kb := Kb) U} (hy : InSpan U K D S y)
    (hy' : InSpan U K D S y') : InSpan U K D S (y + y') := by
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨b', hb', rfl⟩ := hy'
  refine ⟨b + b', fun β => (cF U K D).add_mem (hb β) (hb' β), ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun β _ => by simp [add_mul]

theorem inSpan_sum {ι : Type*} (s : Finset ι) {S : Finset Kb} (f : ι → Kst (Kb := Kb) U)
    (hf : ∀ i ∈ s, InSpan U K D S (f i)) : InSpan U K D S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSpan_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inSpan_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem inSpan_mul [DecidableEq Kb] {S S' : Finset Kb} {y y' : Kst (Kb := Kb) U}
    (hy : InSpan U K D S y) (hy' : InSpan U K D S' y') : InSpan U K D (S * S') (y * y') := by
  obtain ⟨b, hb, rfl⟩ := hy
  obtain ⟨b', hb', rfl⟩ := hy'
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have := inSpan_of_sum (U := U) (K := K) (D := D) (S ×ˢ S') (fun p => p.1 * p.2)
    (fun p => b p.1 * b' p.2) (fun p => (cF U K D).mul_mem (hb p.1) (hb' p.2))
  rw [← Finset.image_mul_product]
  convert this using 2 with p
  rw [show dg U (p.1 * p.2) = dg U p.1 * dg U p.2 from map_mul _ _ _]
  ring

theorem inSpan_dg {S : Finset Kb} {β : Kb} (hβ : β ∈ S) : InSpan U K D S (dg U β) := by
  classical
  refine ⟨fun γ => if γ = β then 1 else 0, fun γ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact (cF U K D).one_mem
    · exact (cF U K D).zero_mem
  · rw [Finset.sum_eq_single β (fun γ _ h => by simp [h]) (fun h => absurd hβ h)]
    simp

theorem inSpan_cmul {S : Finset Kb} {c y : Kst (Kb := Kb) U} (hc : c ∈ Cstar U K D)
    (hy : InSpan U K D S y) : InSpan U K D S (c * y) := by
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨fun β => c * b β, fun β => (cF U K D).mul_mem hc (hb β), ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

theorem inSpan_one_mul {c : Kst (Kb := Kb) U} (hc : c ∈ Cstar U K D) :
    InSpan U K D {1} c := by
  have := inSpan_cmul hc (inSpan_dg (U := U) (K := K) (D := D) (Finset.mem_singleton_self (1 : Kb)))
  rwa [show dg U (1 : Kb) = 1 from map_one _, mul_one] at this

variable (U K D) in
/-- The `κ`-subalgebra of finite `C^*`-combinations of diagonal elements of `K^sep`. -/
def spanAlg [DecidableEq Kb] : Subalgebra (kappaF U K D) (Kst (Kb := Kb) U) where
  carrier := {y | ∃ S : Finset Kb, (S : Set Kb) ⊆ (Ksep K : Set Kb) ∧ InSpan U K D S y}
  mul_mem' := by
    rintro y y' ⟨S, hS, hy⟩ ⟨S', hS', hy'⟩
    refine ⟨S * S', fun β hβ => ?_, inSpan_mul hy hy'⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hβ
    exact (Ksep K).mul_mem (hS ha) (hS' hb)
  add_mem' := by
    rintro y y' ⟨S, hS, hy⟩ ⟨S', hS', hy'⟩
    refine ⟨S ∪ S', ?_, inSpan_add (inSpan_mono Finset.subset_union_left hy)
      (inSpan_mono Finset.subset_union_right hy')⟩
    rw [Finset.coe_union]; exact Set.union_subset hS hS'
  algebraMap_mem' := by
    intro r
    obtain ⟨y, -, hy⟩ := Subfield.mem_map.1 r.2
    refine ⟨{(y : Kb)}, by simp, ?_⟩
    show InSpan U K D {(y : Kb)} (r : Kst (Kb := Kb) U)
    rw [← hy]
    exact inSpan_dg (Finset.mem_singleton_self _)

theorem exists_inSpan_of_mem_sup [DecidableEq Kb] {z : Kst (Kb := Kb) U}
    (hz : z ∈ algA U K D ⊔ algB U K D) :
    ∃ S : Finset Kb, (S : Set Kb) ⊆ (Ksep K : Set Kb) ∧ InSpan U K D S z := by
  have h : algA U K D ⊔ algB U K D ≤ spanAlg U K D := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · obtain ⟨c, rfl⟩ := hy
      exact ⟨{(c : Kb)}, by simp, inSpan_dg (Finset.mem_singleton_self _)⟩
    · exact ⟨{1}, by simp [(Ksep K).one_mem], inSpan_one_mul hy⟩
  exact h hz

theorem frakL_eq : frakL U K D = frakL' U K D := rfl

/-! ### Polynomials with coefficients in `C^*`-spans -/

section Good

variable {σv : Type*} [DecidableEq σv] [DecidableEq Kb]

theorem coe_sum_L {ι : Type*} (s : Finset ι) (f : ι → frakL U K D) :
    ((∑ i ∈ s, f i : frakL U K D) : Kst (Kb := Kb) U) = ∑ i ∈ s, (f i : Kst (Kb := Kb) U) :=
  map_sum (frakL U K D).subtype f s

variable (U K D) in
/-- `deg Q ≤ k` and every coefficient of `Q` lies in `InSpan Z`. -/
def Good (k : ℕ) (Z : Finset Kb) (Q : MvPolynomial σv (frakL U K D)) : Prop :=
  Q.totalDegree ≤ k ∧ ∀ m, InSpan U K D Z ((Q.coeff m : frakL U K D) : Kst (Kb := Kb) U)

theorem good_mono {k k' : ℕ} {Z Z' : Finset Kb} {Q : MvPolynomial σv (frakL U K D)}
    (h : Good U K D k Z Q) (hk : k ≤ k') (hZ : Z ⊆ Z') : Good U K D k' Z' Q :=
  ⟨h.1.trans hk, fun m => inSpan_mono hZ (h.2 m)⟩

theorem good_add {k : ℕ} {Z : Finset Kb} {Q Q' : MvPolynomial σv (frakL U K D)}
    (h : Good U K D k Z Q) (h' : Good U K D k Z Q') : Good U K D k Z (Q + Q') :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le h.1 h'.1), fun m => by
    rw [MvPolynomial.coeff_add, Subfield.coe_add]; exact inSpan_add (h.2 m) (h'.2 m)⟩

theorem good_sum {ι : Type*} (s : Finset ι) {k : ℕ} {Z : Finset Kb}
    (Q : ι → MvPolynomial σv (frakL U K D)) (h : ∀ i ∈ s, Good U K D k Z (Q i)) :
    Good U K D k Z (∑ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨by simp, fun m => by simpa using inSpan_zero Z⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact good_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem good_mul {k k' : ℕ} {Z Z' : Finset Kb} {Q Q' : MvPolynomial σv (frakL U K D)}
    (h : Good U K D k Z Q) (h' : Good U K D k' Z' Q') : Good U K D (k + k') (Z * Z') (Q * Q') :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add h.1 h'.1), fun m => by
    rw [MvPolynomial.coeff_mul, coe_sum_L]
    exact inSpan_sum _ _ fun x _ => by
      rw [Subfield.coe_mul]; exact inSpan_mul (h.2 x.1) (h'.2 x.2)⟩

theorem good_one : Good U K D 0 (1 : Finset Kb) (1 : MvPolynomial σv (frakL U K D)) :=
  ⟨by simp, fun m => by
    rw [MvPolynomial.coeff_one]
    split_ifs
    · rw [Subfield.coe_one, show (1 : Kst (Kb := Kb) U) = dg U 1 from
        (map_one _).symm]
      exact inSpan_dg Finset.one_mem_one
    · rw [Subfield.coe_zero]; exact inSpan_zero _⟩

theorem good_C {Z : Finset Kb} {c : frakL U K D} (hc : InSpan U K D Z (c : Kst (Kb := Kb) U)) :
    Good U K D 0 Z (MvPolynomial.C c : MvPolynomial σv (frakL U K D)) :=
  ⟨by simp, fun m => by
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hc
    · rw [Subfield.coe_zero]; exact inSpan_zero _⟩

theorem good_lin {W : Finset Kb} (h1 : (1 : Kb) ∈ W) (i : σv) {c : frakL U K D}
    (hc : InSpan U K D W (c : Kst (Kb := Kb) U)) :
    Good U K D 1 W (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial σv (frakL U K D)) := by
  refine good_add ⟨by rw [MvPolynomial.totalDegree_X], fun m => ?_⟩
    (good_mono (good_C hc) zero_le_one subset_rfl)
  rw [MvPolynomial.coeff_X]
  split_ifs
  · rw [Subfield.coe_one, show (1 : Kst (Kb := Kb) U) = dg U 1 from (map_one _).symm]
    exact inSpan_dg h1
  · rw [Subfield.coe_zero]; exact inSpan_zero _

theorem good_pow {k : ℕ} {Z : Finset Kb} {Q : MvPolynomial σv (frakL U K D)}
    (h : Good U K D k Z Q) (e : ℕ) : Good U K D (k * e) (Z ^ e) (Q ^ e) := by
  induction e with
  | zero => simpa using good_one (U := U) (K := K) (D := D) (σv := σv)
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact good_mul ih h

theorem good_prod {ι : Type*} (s : Finset ι) {W : Finset Kb} (f : ι → MvPolynomial σv (frakL U K D))
    (hf : ∀ i, Good U K D 1 W (f i)) (e : ι → ℕ) :
    Good U K D (∑ i ∈ s, e i) (W ^ (∑ i ∈ s, e i)) (∏ i ∈ s, f i ^ e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_one (U := U) (K := K) (D := D) (σv := σv)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    have := good_mul (by simpa using good_pow (hf a) (e a)) ih
    exact this

/-- **Translation.** If `deg P ≤ d`, the coefficients of `P` lie in `InSpan S₀` and every `w_i` in
`InSpan W` with `1 ∈ W`, then `P(X + w)` has degree `≤ d` and coefficients in `InSpan (S₀ W^d)`. -/
theorem good_translate {W : Finset Kb} (h1 : (1 : Kb) ∈ W) (wv : σv → frakL U K D)
    (hw : ∀ i, InSpan U K D W (wv i : Kst (Kb := Kb) U)) (S₀ : Finset Kb) (d : ℕ)
    (P : MvPolynomial σv (frakL U K D)) (hP : P.totalDegree ≤ d)
    (hPc : ∀ m, InSpan U K D S₀ ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U)) :
    Good U K D d (S₀ * W ^ d)
      (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (wv i)) P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine good_sum _ _ fun m hm => ?_
  have hdeg : (∑ i ∈ m.support, m i) ≤ d :=
    (MvPolynomial.le_totalDegree hm).trans hP
  have := good_mul (good_C (σv := σv) (hPc m))
    (good_prod m.support (fun i => MvPolynomial.X i + MvPolynomial.C (wv i))
      (fun i => good_lin h1 i (hw i)) (fun i => m i))
  refine good_mono this (by simpa using hdeg) (Finset.mul_subset_mul_left
    (Finset.pow_subset_pow_right h1 hdeg))

end Good

/-! ### The translation `P ↦ P(X + w)` -/

section Translate

variable {σv : Type*} {L : Type*} [Field L]

/-- `φ_w P = P(X + w)`. -/
abbrev transl (wv : σv → L) : MvPolynomial σv L →ₐ[L] MvPolynomial σv L :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (wv i)

theorem aeval_transl {B : Type*} [CommRing B] [Algebra L B] (wv : σv → L) (y : σv → B)
    (P : MvPolynomial σv L) :
    MvPolynomial.aeval y (transl wv P) =
      MvPolynomial.aeval (fun i => y i + algebraMap L B (wv i)) P := by
  have := congrArg (fun φ : MvPolynomial σv L →ₐ[L] B => φ P)
    (MvPolynomial.comp_aeval (R := L) (fun i => MvPolynomial.X i + MvPolynomial.C (wv i))
      (MvPolynomial.aeval y))
  simp only [AlgHom.comp_apply, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this
  exact this

theorem transl_neg (wv : σv → L) (P : MvPolynomial σv L) :
    transl (-wv) (transl wv P) = P := by
  rw [aeval_transl]
  have : (fun i => (MvPolynomial.X i + MvPolynomial.C (-wv i) : MvPolynomial σv L) +
      algebraMap L (MvPolynomial σv L) (wv i)) = MvPolynomial.X := by
    funext i
    rw [MvPolynomial.algebraMap_eq, map_neg]; ring
  simp only [Pi.neg_apply]
  rw [this, MvPolynomial.aeval_X_left, AlgHom.id_apply]

theorem totalDegree_transl (wv : σv → L) (P : MvPolynomial σv L) :
    (transl wv P).totalDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hm))
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h1 : (MvPolynomial.X i + MvPolynomial.C (wv i) : MvPolynomial σv L).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (by
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; simp)
  calc _ ≤ m i * 1 := Nat.mul_le_mul_left _ h1
    _ = _ := by simp

end Translate

end

/-! ### The frozen helper -/

noncomputable section Frozen

open WeakZilberPink.ProdModule

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

theorem subset_ksep_mul [DecidableEq Kb] (K : IntermediateField (RatFunc Fq) Kb) {S S' : Finset Kb}
    (h : (S : Set Kb) ⊆ (Ksep K : Set Kb)) (h' : (S' : Set Kb) ⊆ (Ksep K : Set Kb)) :
    ((S * S' : Finset Kb) : Set Kb) ⊆ (Ksep K : Set Kb) := by
  intro β hβ
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hβ
  exact (Ksep K).mul_mem (h ha) (h' hb)

theorem subset_ksep_pow [DecidableEq Kb] (K : IntermediateField (RatFunc Fq) Kb) {W : Finset Kb}
    (h : (W : Set Kb) ⊆ (Ksep K : Set Kb)) (n : ℕ) :
    ((W ^ n : Finset Kb) : Set Kb) ⊆ (Ksep K : Set Kb) := by
  induction n with
  | zero =>
    intro β hβ
    rw [pow_zero, Finset.coe_one, Set.mem_one] at hβ
    rw [hβ]; exact (Ksep K).one_mem
  | succ n ih =>
    rw [pow_succ]; exact subset_ksep_mul K ih h

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **`CstarSpan.cstar_span_basis`** (exact statement). -/
theorem cstar_span_basis_proof (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩))
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    (Λ : Fin G.n → Set Kb) (hΛ : ∀ j, IsFGPsiModuleIn (G.cd.ψ (G.cd.cls j)) K (Λ j))
    (x : Fin G.n → Kst (Kb := Kb) U) (hx : ∀ j, x j ∈ upowOf U (Λ j))
    (hxh : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U)
    (hTr : TruncML p w U M G K D Zc x Y c)
    (t d₀ : ℕ) (α : Fin t → (Fin G.n →₀ ℕ)) (hα : ∀ k, (α k).degree ≤ d₀)
    (hαinj : Function.Injective α)
    (a : Fin t → Kst (Kb := Kb) U)
    (ha : ∀ k, a k ∈ upowOf U (K : Set Kb) ∧ hgt (Fq := Fq) U M (a k) = 0) (ha0 : a ≠ 0)
    (hrel : ∑ k, a k * ∏ j, x j ^ (α k j) = 0) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ N : ℕ, ∃ (l : ℕ) (β : Fin l → Kb)
      (Sp : Finset (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))),
      (∀ i, β i ∈ Ksep K) ∧ (l : ℝ) ≤ B₀ * ((N : ℝ) + 1) ^ (d₀ + 1) ∧
      Submodule.span (frakL U K D) (Sp : Set (MvPolynomial (Fin G.n ⊕ Fin t) (frakL U K D))) =
        idealW U (frakL U K D) (d₀ + 1)
          (fun j => x j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
            c Y j N) a ∧
      ∀ P ∈ Sp, ∀ m, ∃ b : Fin l → Kst (Kb := Kb) U, (∀ i, b i ∈ Cstar U K D) ∧
        ((P.coeff m : frakL U K D) : Kst (Kb := Kb) U) = ∑ i, b i * dg U (β i) := by
  classical
  set L := frakL U K D with hLdef
  set I := idealW U L (d₀ + 1) x a with hIdef
  have hfd : FiniteDimensional L I :=
    Submodule.finiteDimensional_of_le (inf_le_left : I ≤ MvPolynomial.restrictTotalDegree _ L _)
  obtain ⟨B, hB⟩ := (Submodule.fg_iff_finiteDimensional I).2 hfd
  -- a common denominator for the coefficients of `B`
  letI : Algebra ↥(algA U K D ⊔ algB U K D) L := (iotaL (U := U) (K := K) D).toAlgebra
  haveI : IsFractionRing ↥(algA U K D ⊔ algB U K D) L := isFractionRing_frakL (U := U) (K := K) D
  let coeffs : Finset L := B.biUnion fun b => b.support.image b.coeff
  obtain ⟨b0, hb0⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ↥(algA U K D ⊔ algB U K D)) coeffs
  set dd : L := algebraMap ↥(algA U K D ⊔ algB U K D) L b0 with hdd
  have hdd0 : dd ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b0.2
  have hint : ∀ cc : L, ∃ S : Finset Kb, cc ∈ coeffs →
      (S : Set Kb) ⊆ (Ksep K : Set Kb) ∧ InSpan U K D S ((dd * cc : L) : Kst (Kb := Kb) U) := by
    intro cc
    by_cases hcc : cc ∈ coeffs
    · obtain ⟨r, hr⟩ := hb0 cc hcc
      have hr' : ((dd * cc : L) : Kst (Kb := Kb) U) = (r : Kst (Kb := Kb) U) := by
        rw [← Algebra.smul_def, ← hr]; rfl
      obtain ⟨S, hS, hSp⟩ := exists_inSpan_of_mem_sup (U := U) (K := K) (D := D) r.2
      exact ⟨S, fun _ => ⟨hS, hr' ▸ hSp⟩⟩
    · exact ⟨∅, fun h => absurd h hcc⟩
  choose Sof hSof using hint
  set S0 : Finset Kb := coeffs.biUnion Sof with hS0
  have hS0K : (S0 : Set Kb) ⊆ (Ksep K : Set Kb) := by
    intro β hβ
    obtain ⟨cc, hcc, hβc⟩ := Finset.mem_biUnion.1 hβ
    exact (hSof cc hcc).1 hβc
  set Sp1 : Finset (MvPolynomial (Fin G.n ⊕ Fin t) L) := B.image fun P => dd • P with hSp1
  have hSp1span : Submodule.span L (Sp1 : Set (MvPolynomial (Fin G.n ⊕ Fin t) L)) = I := by
    rw [hSp1, Finset.coe_image, Set.image_smul, Submodule.span_smul_eq_of_isUnit _ _
      (IsUnit.mk0 dd hdd0), hB]
  have hSp1I : ∀ P ∈ Sp1, P ∈ I := fun P hP => by
    rw [← hSp1span]; exact Submodule.subset_span hP
  have hSp1c : ∀ P ∈ Sp1, ∀ m, InSpan U K D S0 ((P.coeff m : L) : Kst (Kb := Kb) U) := by
    intro P hP m
    obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.1 hP
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : m ∈ P0.support
    · have hcc : P0.coeff m ∈ coeffs :=
        Finset.mem_biUnion.2 ⟨P0, hP0, Finset.mem_image_of_mem _ hm⟩
      exact inSpan_mono (Finset.subset_biUnion_of_mem Sof hcc) (hSof _ hcc).2
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero, Subfield.coe_zero]
      exact inSpan_zero _
  have hCL : ∀ y, y ∈ Cstar U K D → y ∈ L := fun y hy => Subfield.subset_closure (Or.inr hy)
  have hdgL : ∀ z ∈ Ksep K, dg U z ∈ L := fun z hz => Subfield.subset_closure (Or.inl ⟨z, hz, rfl⟩)
  have hzK : ∀ j (i : ℤ), Zc (G.cd.cls j) i ∈ Ksep K := fun j i =>
    mem_separableClosure_iff.2 ((hZc (G.cd.cls j)).2.2.1 i)
  refine ⟨(S0.card : ℝ) * ((G.n : ℝ) + 1) ^ (d₀ + 1), by positivity, fun N => ?_⟩
  -- the `z_{j,-i}`, `i ≤ N`
  set W : Finset Kb := insert 1 (Finset.univ.biUnion fun j : Fin G.n =>
    (Finset.range (N + 1)).image fun i : ℕ => Zc (G.cd.cls j) (-(i : ℤ))) with hW
  have h1W : (1 : Kb) ∈ W := Finset.mem_insert_self _ _
  have hWK : (W : Set Kb) ⊆ (Ksep K : Set Kb) := by
    intro β hβ
    rcases Finset.mem_insert.1 hβ with rfl | hβ
    · exact (Ksep K).one_mem
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hβ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact hzK j _
  have hu : ∀ j, ∃ hL : uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
      c Y j N ∈ L, InSpan U K D W (uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
        (fun j => Zc (G.cd.cls j)) c Y j N) := by
    intro j
    obtain ⟨γ, hγ, hγu⟩ := hTr.2.2.2.2.2.2.2.1 j N
    have hγu' : uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N =
        ∑ i ∈ Finset.range (N + 1), γ i * dg U (Zc (G.cd.cls j) (-(i : ℤ))) := hγu
    rw [hγu']
    refine ⟨Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hCL _ (hγ i)) (hdgL _ (hzK j _)),
      inSpan_mono ?_ (inSpan_of_sum (Finset.range (N + 1)) _ γ hγ)⟩
    intro β hβ
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hβ⟩)
  let wv : Fin G.n ⊕ Fin t → L := Sum.elim (fun j => ⟨_, (hu j).1⟩) 0
  have hwv : ∀ i, InSpan U K D W ((wv i : L) : Kst (Kb := Kb) U) := by
    rintro (j | k)
    · exact (hu j).2
    · exact inSpan_zero _
  set Sfin : Finset Kb := S0 * W ^ (d₀ + 1) with hSfin
  have hSfinK : (Sfin : Set Kb) ⊆ (Ksep K : Set Kb) :=
    subset_ksep_mul K hS0K (subset_ksep_pow K hWK _)
  set l := Sfin.card with hl
  let β : Fin l → Kb := fun i => (Sfin.equivFin.symm i : Kb)
  set yN : Fin G.n → Kst (Kb := Kb) U := fun j => x j - uTrunc p w U G
    (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N with hyN
  have hev : ∀ i, Sum.elim yN a i + algebraMap L (Kst (Kb := Kb) U) (wv i) = Sum.elim x a i := by
    rintro (j | k)
    · exact sub_add_cancel (x j) _
    · show a k + ((0 : L) : Kst (Kb := Kb) U) = a k
      rw [Subfield.coe_zero, add_zero]
  have hev' : ∀ i, Sum.elim x a i + algebraMap L (Kst (Kb := Kb) U) ((-wv) i) = Sum.elim yN a i := by
    intro i
    rw [← hev i, Pi.neg_apply, map_neg]; ring
  refine ⟨l, β, Sp1.image (transl wv), fun i => hSfinK (Sfin.equivFin.symm i).2, ?_, ?_, ?_⟩
  · -- the count
    have hWc : W.card ≤ G.n * (N + 1) + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ j : Fin G.n, ((Finset.range (N + 1)).image fun i : ℕ => Zc (G.cd.cls j) (-(i : ℤ))).card
          ≤ ∑ _j : Fin G.n, (N + 1) := Finset.sum_le_sum fun j _ =>
            Finset.card_image_le.trans (Finset.card_range _).le
        _ = G.n * (N + 1) := by simp
    have hlc : l ≤ S0.card * (W.card ^ (d₀ + 1)) :=
      Finset.card_mul_le.trans (Nat.mul_le_mul_left _ Finset.card_pow_le)
    have hW' : (W.card : ℝ) ≤ ((G.n : ℝ) + 1) * ((N : ℝ) + 1) := by
      have : (W.card : ℝ) ≤ (G.n : ℝ) * (N + 1) + 1 := by exact_mod_cast hWc
      nlinarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    calc (l : ℝ) ≤ S0.card * (W.card : ℝ) ^ (d₀ + 1) := by exact_mod_cast hlc
      _ ≤ S0.card * (((G.n : ℝ) + 1) * ((N : ℝ) + 1)) ^ (d₀ + 1) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · -- the span
    rw [Finset.coe_image, show ⇑(transl wv) = ⇑(transl wv).toLinearMap from rfl,
      Submodule.span_image]
    erw [hSp1span]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun P hP => ?_) fun Q hQ => ?_
    · obtain ⟨hPd, hPe⟩ := hP
      refine ⟨?_, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hPd ⊢
        exact (totalDegree_transl wv P).trans hPd
      · show MvPolynomial.aeval (Sum.elim yN a) (transl wv P) = 0
        rw [aeval_transl]
        simp only [hev]
        exact hPe
    · obtain ⟨hQd, hQe⟩ := hQ
      refine ⟨transl (-wv) Q, ⟨?_, ?_⟩, ?_⟩
      · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hQd ⊢
        exact (totalDegree_transl _ Q).trans hQd
      · show MvPolynomial.aeval (Sum.elim x a) (transl (-wv) Q) = 0
        rw [aeval_transl]
        simp only [hev']
        exact hQe
      · show transl wv (transl (-wv) Q) = Q
        have := transl_neg (-wv) Q
        rwa [neg_neg] at this
  · -- the coefficients
    intro P hP m
    obtain ⟨P1, hP1, rfl⟩ := Finset.mem_image.1 hP
    have hP1d : P1.totalDegree ≤ d₀ + 1 :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).1 (hSp1I P1 hP1).1
    obtain ⟨bb, hbb, hbbe⟩ :=
      (good_translate h1W wv hwv S0 (d₀ + 1) P1 hP1d (hSp1c P1 hP1)).2 m
    refine ⟨fun i => bb (β i), fun i => hbb _, ?_⟩
    rw [hbbe, ← Finset.sum_coe_sort Sfin (fun β => bb β * dg U β)]
    exact (Equiv.sum_comp Sfin.equivFin.symm (fun β : Sfin => bb (β : Kb) * dg U (β : Kb))).symm

end Frozen

end ZilberPinkLowDim.Sec9Proofs.CstarBasis
