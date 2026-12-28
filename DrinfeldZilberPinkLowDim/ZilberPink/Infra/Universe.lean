module

public import DrinfeldZilberPinkLowDim.Unified.DefsC
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.MonoidAlgebra.Cardinal
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Universe transfer for `H_Pink` and `H_Tate`

Goal document: `goals/full-zilber-pink/README.md`, audit §7.3 ("Universe of `H_Pink`, `H_Tate`")
and `goals/full-zilber-pink/INFRA.md`. First infrastructure task of the proof phase, no statement
change.

The frozen full Zilber-Pink targets (`ZilberPink.Statement`) carry `H_Pink.{u} Fq` and
`H_Tate.{u} Fq` at the universe `u` of the algebraically closed field `C`, while the frozen weak
Zilber-Pink theorems over `k̄ = Kb : Type v` carry them at the universe `v`. Both hypotheses
quantify over finitely generated fields `K₀ ⊇ k` in one universe. A finitely generated extension
of `k = 𝔽_q(T)` is countable, hence isomorphic over `k` to a field in every universe
(`Shrink`), and both statements are invariant under `k`-isomorphisms `K₀ ≃ K₁` (the algebraic
closures are identified by `IsAlgClosure.equivOfEquiv`). So the universe does not matter:

* `H_Pink_univ : H_Pink.{a} Fq → H_Pink.{b} Fq`,
* `H_Tate_univ : H_Tate.{a} Fq → H_Tate.{b} Fq`

for all universes `a`, `b`.

Contents: countability of finitely generated extensions of `k` (`countable_of_fg_top`), the
transport of Drinfeld data along a `k`-isomorphism (`DrinfeldData.mapEquiv`), the transport of
`evalAdd`, `mapPoly`, `TateTower`, `IsInterSeq`, `IsMorphG`, `IsTowerAut`, `towerConst` and `actPS`
along a ring isomorphism of algebraic closures extending it, and the two transfer theorems.
-/

universe a b w

namespace ZilberPink.Infra

open DenisAxSchanuel

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]

/-! ### Countability -/

/-- `k = 𝔽_q(T)` is countable. -/
theorem countable_ratFunc : Countable (RatFunc Fq) := by
  have hP : Countable (Polynomial Fq) := inferInstance
  have hs : Function.Surjective (fun p : Polynomial Fq × Polynomial Fq =>
      algebraMap (Polynomial Fq) (RatFunc Fq) p.1 / algebraMap (Polynomial Fq) (RatFunc Fq) p.2) := by
    intro z
    obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective (A := Polynomial Fq) z
    exact ⟨(x, y), h⟩
  exact hs.countable

/-- A finitely generated field extension of `k` is countable. -/
theorem countable_of_fg_top {K : Type a} [Field K] [Algebra (RatFunc Fq) K]
    (h : (⊤ : IntermediateField (RatFunc Fq) K).FG) : Countable K := by
  obtain ⟨t, ht⟩ := h
  have hk : Countable (RatFunc Fq) := countable_ratFunc
  have h1 := IntermediateField.lift_cardinalMk_adjoin_le (RatFunc Fq) (t : Set K)
  rw [ht] at h1
  have hkc : Cardinal.lift.{a} (Cardinal.mk (RatFunc Fq)) ≤ Cardinal.aleph0 := by
    rw [← Cardinal.lift_aleph0.{a, w}, Cardinal.lift_le]
    exact Cardinal.mk_le_aleph0
  have htc : Cardinal.lift.{w} (Cardinal.mk (t : Set K)) ≤ Cardinal.aleph0 := by
    rw [← Cardinal.lift_aleph0.{w, a}, Cardinal.lift_le]
    exact Cardinal.mk_le_aleph0
  have h2 : Cardinal.lift.{w} (Cardinal.mk (⊤ : IntermediateField (RatFunc Fq) K)) ≤
      Cardinal.aleph0 :=
    h1.trans (sup_le (sup_le hkc htc) le_rfl)
  rw [← Cardinal.lift_aleph0.{w, a}, Cardinal.lift_le, Cardinal.mk_le_aleph0_iff] at h2
  exact (IntermediateField.topEquiv (F := RatFunc Fq) (E := K)).toEquiv.symm.injective.countable

/-- Finite generation of `⊤` is invariant under `k`-isomorphisms. -/
theorem fg_top_of_algEquiv {K₀ : Type a} [Field K₀] [Algebra (RatFunc Fq) K₀]
    {K₁ : Type b} [Field K₁] [Algebra (RatFunc Fq) K₁] (e : K₀ ≃ₐ[RatFunc Fq] K₁)
    (h : (⊤ : IntermediateField (RatFunc Fq) K₀).FG) :
    (⊤ : IntermediateField (RatFunc Fq) K₁).FG := by
  classical
  obtain ⟨t, ht⟩ := h
  refine ⟨t.image e, ?_⟩
  rw [Finset.coe_image, show (e : K₀ → K₁) '' (t : Set K₀) = (e.toAlgHom : K₀ → K₁) '' t from rfl,
    ← IntermediateField.adjoin_map (RatFunc Fq) (t : Set K₀) e.toAlgHom]
  · rw [ht]
    ext x
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
    exact ⟨e.symm x, by simp⟩

/-! ### Transport of the generic algebra along ring isomorphisms -/

section Generic

variable {C : Type a} [Field C] {D : Type b} [Field D]

theorem addCompG_map (f : C →+* D) (Q : ℕ) (u v : ℕ → C) (n : ℕ) :
    f (addCompG Q u v n) = addCompG Q (fun i => f (u i)) (fun i => f (v i)) n := by
  simp [addCompG, map_sum, map_mul, map_pow]

theorem isInterSeq_map_iff (f : C →+* D) (hf : Function.Injective f) (Q : ℕ) (c c' u : ℕ → C) :
    IsInterSeq Q (fun i => f (c i)) (fun i => f (c' i)) (fun i => f (u i)) ↔
      IsInterSeq Q c c' u := by
  unfold IsInterSeq
  have h0 : ∀ x : C, f x = 0 ↔ x = 0 := fun x => map_eq_zero_iff f hf
  simp only [h0]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · funext n
    apply hf
    have := congrFun h n
    rwa [addCompG_map, addCompG_map]
  · funext n
    rw [← addCompG_map, ← addCompG_map, h]

end Generic

section Field

variable {K₀ : Type a} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable {K₁ : Type b} [Field K₁] [Algebra (RatFunc Fq) K₁]
variable (e : K₀ ≃ₐ[RatFunc Fq] K₁)

/-- Transport of Drinfeld data along a `k`-isomorphism `e : K₀ ≃ K₁`. -/
def DrinfeldData.mapEquiv (ψ : DrinfeldData Fq K₀) : DrinfeldData Fq K₁ where
  s := ψ.s
  s_pos := ψ.s_pos
  r := ψ.r
  r_pos := ψ.r_pos
  κ := fun j => e (ψ.κ j)
  κ_alg := fun j => (ψ.κ_alg j).algHom e.toAlgHom
  κ_top := by
    intro h
    exact ψ.κ_top (e.injective (by rw [h, map_zero]))
  κ_supp := fun j hj => by simp [ψ.κ_supp j hj]

@[simp] theorem DrinfeldData.mapEquiv_s (ψ : DrinfeldData Fq K₀) :
    (DrinfeldData.mapEquiv e ψ).s = ψ.s := rfl

theorem DrinfeldData.mapEquiv_phiCoeffsG (ψ : DrinfeldData Fq K₀) :
    (DrinfeldData.mapEquiv e ψ).phiCoeffsG = fun j => e (ψ.phiCoeffsG j) := by
  funext j
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp [theta]
  · rfl

theorem isMorphG_mapEquiv_iff (φ ψ : DrinfeldData Fq K₀) (u : ℕ → K₀) :
    IsMorphG (DrinfeldData.mapEquiv e φ) (DrinfeldData.mapEquiv e ψ) (fun i => e (u i)) ↔
      IsMorphG φ ψ u := by
  unfold IsMorphG
  rw [DrinfeldData.mapEquiv_phiCoeffsG, DrinfeldData.mapEquiv_phiCoeffsG]
  simp only [DrinfeldData.mapEquiv_s]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (isInterSeq_map_iff (e : K₀ →+* K₁) e.injective _ _ _ _))

variable {Ω₀ : Type*} [Field Ω₀] [Algebra K₀ Ω₀]
variable {Ω₁ : Type*} [Field Ω₁] [Algebra K₁ Ω₁]
variable (E : Ω₀ ≃+* Ω₁)

/-- The componentwise transport of sequences along `E`. -/
def seqEquiv : (ℕ → Ω₀) ≃ (ℕ → Ω₁) where
  toFun x := fun c => E (x c)
  invFun y := fun c => E.symm (y c)
  left_inv x := by funext c; simp
  right_inv y := by funext c; simp

@[simp] theorem seqEquiv_apply (x : ℕ → Ω₀) (c : ℕ) : seqEquiv E x c = E (x c) := rfl
@[simp] theorem seqEquiv_symm_apply (y : ℕ → Ω₁) (c : ℕ) :
    (seqEquiv E).symm y c = E.symm (y c) := rfl

variable {e E}
variable (hE : ∀ x : K₀, E (algebraMap K₀ Ω₀ x) = algebraMap K₁ Ω₁ (e x))
include hE

theorem evalAdd_map (Q : ℕ) (u : ℕ → K₀) (x : Ω₀) :
    E (evalAdd Q u x) = evalAdd Q (fun i => e (u i)) (E x) := by
  unfold evalAdd
  rw [show E (∑ᶠ i, algebraMap K₀ Ω₀ (u i) * x ^ (Q ^ i)) =
      (E : Ω₀ →+* Ω₁).toAddMonoidHom (∑ᶠ i, algebraMap K₀ Ω₀ (u i) * x ^ (Q ^ i)) from rfl,
    AddMonoidHom.map_finsum_of_injective _ E.injective]
  congr 1
  funext i
  simp [hE]

theorem mapPoly_map (u : ℕ → K₀) (x : ℕ → Ω₀) :
    seqEquiv E (mapPoly (Fq := Fq) Ω₀ u x) =
      mapPoly (Fq := Fq) Ω₁ (fun i => e (u i)) (seqEquiv E x) := by
  funext c
  simp [mapPoly, evalAdd_map hE]

theorem mem_tateTower_map_iff (ψ : DrinfeldData Fq K₀) (x : ℕ → Ω₀) :
    seqEquiv E x ∈ TateTower Ω₁ (DrinfeldData.mapEquiv e ψ) ↔ x ∈ TateTower Ω₀ ψ := by
  simp only [TateTower, Set.mem_ofPred_eq, DrinfeldData.mapEquiv_phiCoeffsG, seqEquiv_apply,
    ← evalAdd_map hE, map_eq_zero_iff E E.injective, E.injective.eq_iff]

theorem mem_tateTower_symm_iff (ψ : DrinfeldData Fq K₀) (y : ℕ → Ω₁) :
    (seqEquiv E).symm y ∈ TateTower Ω₀ ψ ↔ y ∈ TateTower Ω₁ (DrinfeldData.mapEquiv e ψ) := by
  rw [← mem_tateTower_map_iff hE, Equiv.apply_symm_apply]

/-- Conjugation of a map of sequences by `E`. -/
def conjSeq (g : (ℕ → Ω₀) → (ℕ → Ω₀)) : (ℕ → Ω₁) → (ℕ → Ω₁) :=
  fun y => seqEquiv E (g ((seqEquiv E).symm y))

omit hE in
theorem conjSeq_seqEquiv (g : (ℕ → Ω₀) → (ℕ → Ω₀)) (x : ℕ → Ω₀) :
    conjSeq (E := E) g (seqEquiv E x) = seqEquiv E (g x) := by
  simp [conjSeq]

omit hE in
theorem seqEquiv_add (x y : ℕ → Ω₀) : seqEquiv E (x + y) = seqEquiv E x + seqEquiv E y := by
  funext c; simp

omit hE in
theorem seqEquiv_symm_add (x y : ℕ → Ω₁) :
    (seqEquiv E).symm (x + y) = (seqEquiv E).symm x + (seqEquiv E).symm y := by
  funext c; simp

theorem isTowerAut_conj (ψ : DrinfeldData Fq K₀) (g : (ℕ → Ω₀) → (ℕ → Ω₀))
    (hg : IsTowerAut Ω₀ ψ g) :
    IsTowerAut Ω₁ (DrinfeldData.mapEquiv e ψ) (conjSeq (E := E) g) := by
  have hb1 : Set.BijOn (seqEquiv E) (TateTower Ω₀ ψ) (TateTower Ω₁ (DrinfeldData.mapEquiv e ψ)) :=
    Equiv.bijOn _ (fun x => mem_tateTower_map_iff hE ψ x)
  have hb2 : Set.BijOn (seqEquiv E).symm (TateTower Ω₁ (DrinfeldData.mapEquiv e ψ))
      (TateTower Ω₀ ψ) :=
    Equiv.bijOn _ (fun y => mem_tateTower_symm_iff hE ψ y)
  refine ⟨?_, ?_, ?_⟩
  · exact hb1.comp (hg.bij.comp hb2)
  · intro x hx y hy
    have hx' := (mem_tateTower_symm_iff hE ψ x).2 hx
    have hy' := (mem_tateTower_symm_iff hE ψ y).2 hy
    simp only [conjSeq, seqEquiv_symm_add, hg.add _ hx' _ hy', seqEquiv_add]
  · intro e' he' x hx
    set u : ℕ → K₀ := fun i => e.symm (e' i) with hu
    have hue : (fun i => e (u i)) = e' := by funext i; simp [u]
    have hmu : IsMorphG ψ ψ u := by
      rw [← isMorphG_mapEquiv_iff e, hue]; exact he'
    have hx' := (mem_tateTower_symm_iff hE ψ x).2 hx
    have h1 : mapPoly (Fq := Fq) Ω₁ e' x =
        seqEquiv E (mapPoly (Fq := Fq) Ω₀ u ((seqEquiv E).symm x)) := by
      rw [mapPoly_map hE, hue, Equiv.apply_symm_apply]
    rw [h1, conjSeq_seqEquiv, hg.comm u hmu _ hx', mapPoly_map hE, hue]
    rfl

omit hE in
theorem seqEquiv_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → Ω₀) :
    seqEquiv E (∑ i ∈ s, F i) = ∑ i ∈ s, seqEquiv E (F i) := by
  funext c; simp [Finset.sum_apply, map_sum]

omit hE in
theorem towerConst_map [Algebra (RatFunc Fq) Ω₀] [Algebra (RatFunc Fq) Ω₁]
    (hEk : ∀ r : RatFunc Fq, E (algebraMap (RatFunc Fq) Ω₀ r) = algebraMap (RatFunc Fq) Ω₁ r)
    (c : Fq) (x : ℕ → Ω₀) :
    seqEquiv E (towerConst Ω₀ c x) = towerConst Ω₁ c (seqEquiv E x) := by
  funext n; simp [towerConst, hEk]

theorem actPS_map [Algebra (RatFunc Fq) Ω₀] [Algebra (RatFunc Fq) Ω₁]
    (hEk : ∀ r : RatFunc Fq, E (algebraMap (RatFunc Fq) Ω₀ r) = algebraMap (RatFunc Fq) Ω₁ r)
    (ψ : DrinfeldData Fq K₀) (α : PowerSeries Fq) (y : ℕ → Ω₀) :
    seqEquiv E (actPS Ω₀ ψ α y) = actPS Ω₁ (DrinfeldData.mapEquiv e ψ) α (seqEquiv E y) := by
  have hsc : Function.Semiconj E (fun z : Ω₀ => evalAdd (Fintype.card Fq) ψ.phiCoeffsG z)
      (fun z : Ω₁ => evalAdd (Fintype.card Fq) (DrinfeldData.mapEquiv e ψ).phiCoeffsG z) := by
    intro z
    rw [DrinfeldData.mapEquiv_phiCoeffsG]
    exact evalAdd_map hE _ _ z
  funext n
  simp only [actPS, seqEquiv_apply, map_sum, map_mul, hEk]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [(hsc.iterate_right j) (y n)]

/-- Conjugation of a Galois automorphism by `E`. -/
def conjAlg (σ₁ : Ω₁ ≃ₐ[K₁] Ω₁) : Ω₀ ≃ₐ[K₀] Ω₀ :=
  AlgEquiv.ofRingEquiv (f := (E.trans σ₁.toRingEquiv).trans E.symm) (by
    intro x
    simp only [RingEquiv.trans_apply, hE, AlgEquiv.coe_toRingEquiv, AlgEquiv.commutes]
    rw [RingEquiv.symm_apply_eq, hE])

theorem conjAlg_apply (σ₁ : Ω₁ ≃ₐ[K₁] Ω₁) (z : Ω₀) : E (conjAlg hE σ₁ z) = σ₁ (E z) := by
  simp [conjAlg]

end Field

/-! ### `H_Pink` -/

/-- The body of `H_Pink` for one field `K₀` (after the finite generation hypothesis). -/
def PinkAt (K₀ : Type a) [Field K₀] [Algebra (RatFunc Fq) K₀] : Prop :=
  ∀ ψ : DrinfeldData Fq K₀, ψ.s = 1 →
    (∀ e : ℕ → AlgebraicClosure K₀,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j)) e →
      ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) →
    ∃ b : ℕ, ∀ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
      IsTowerAut (AlgebraicClosure K₀) ψ g →
      (∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ c < b, g x c = x c) →
      ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
        ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, g x = fun c => σ (x c)

theorem H_Pink_iff : H_Pink.{a} Fq ↔ ∀ (K₀ : Type a) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG → PinkAt (Fq := Fq) K₀ := Iff.rfl

/-- `PinkAt` is invariant under `k`-isomorphisms. -/
theorem pinkAt_of_algEquiv {K₀ : Type a} [Field K₀] [Algebra (RatFunc Fq) K₀]
    {K₁ : Type b} [Field K₁] [Algebra (RatFunc Fq) K₁] (e : K₀ ≃ₐ[RatFunc Fq] K₁)
    (h : PinkAt (Fq := Fq) K₁) : PinkAt (Fq := Fq) K₀ := by
  intro ψ hs hEnd
  set E : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure K₀) (AlgebraicClosure K₁) e.toRingEquiv
  have hE : ∀ x : K₀, E (algebraMap K₀ _ x) = algebraMap K₁ (AlgebraicClosure K₁) (e x) :=
    fun x => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  have hEnd₁ : ∀ e₁ : ℕ → AlgebraicClosure K₁,
      IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₁ (AlgebraicClosure K₁) ((DrinfeldData.mapEquiv e ψ).phiCoeffsG j))
        (fun j => algebraMap K₁ (AlgebraicClosure K₁) ((DrinfeldData.mapEquiv e ψ).phiCoeffsG j))
        e₁ →
      ∀ i, e₁ i ∈ Set.range (algebraMap K₁ (AlgebraicClosure K₁)) := by
    intro e₁ he₁ i
    have h0 : IsInterSeq (Fintype.card Fq)
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffsG j))
        (fun j => E.symm (e₁ j)) := by
      rw [← isInterSeq_map_iff (E : AlgebraicClosure K₀ →+* AlgebraicClosure K₁) E.injective]
      simp only [RingEquiv.coe_toRingHom, hE, RingEquiv.apply_symm_apply]
      rw [DrinfeldData.mapEquiv_phiCoeffsG] at he₁
      exact he₁
    obtain ⟨y, hy⟩ := hEnd _ h0 i
    refine ⟨e y, ?_⟩
    rw [← hE, hy, RingEquiv.apply_symm_apply]
  obtain ⟨b, hb⟩ := h (DrinfeldData.mapEquiv e ψ) hs hEnd₁
  refine ⟨b, fun g hg hfix => ?_⟩
  have hg₁ := isTowerAut_conj hE ψ g hg
  have hfix₁ : ∀ x ∈ TateTower (AlgebraicClosure K₁) (DrinfeldData.mapEquiv e ψ), ∀ c < b,
      conjSeq (E := E) g x c = x c := by
    intro x hx c hc
    have hx' := (mem_tateTower_symm_iff hE ψ x).2 hx
    simp only [conjSeq, seqEquiv_apply, hfix _ hx' c hc, seqEquiv_symm_apply,
      RingEquiv.apply_symm_apply]
  obtain ⟨σ₁, hσ₁⟩ := hb _ hg₁ hfix₁
  have hσ : ∀ x : K₀, ((E.trans σ₁.toRingEquiv).trans E.symm) (algebraMap K₀ _ x) =
      algebraMap K₀ (AlgebraicClosure K₀) x := by
    intro x
    simp only [RingEquiv.trans_apply, hE, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.commutes]
    rw [RingEquiv.symm_apply_eq, hE]
  refine ⟨AlgEquiv.ofRingEquiv hσ, fun x hx => ?_⟩
  have h1 := hσ₁ (seqEquiv E x) ((mem_tateTower_map_iff hE ψ x).2 hx)
  rw [conjSeq_seqEquiv] at h1
  funext c
  have h2 := congrFun h1 c
  simp only [seqEquiv_apply] at h2
  simp only [AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply]
  rw [RingEquiv.eq_symm_apply]
  exact h2

/-- **Universe transfer for `H_Pink`.** `H_Pink` in one universe implies `H_Pink` in every
universe. -/
theorem H_Pink_univ (h : H_Pink.{a} Fq) : H_Pink.{b} Fq := by
  intro K₀ _ _ hfg
  have : Countable K₀ := countable_of_fg_top hfg
  have : Small.{a} K₀ := Countable.toSmall K₀
  let e : K₀ ≃ₐ[RatFunc Fq] Shrink.{a} K₀ :=
    (Shrink.algEquiv (RatFunc Fq) K₀ : Shrink.{a} K₀ ≃ₐ[RatFunc Fq] K₀).symm
  exact pinkAt_of_algEquiv e (h (Shrink.{a} K₀) (fg_top_of_algEquiv e hfg))


/-! ### `H_Tate` -/

/-- The body of `H_Tate` for one field `K₀` (after the finite generation hypothesis). -/
def TateAt (K₀ : Type a) [Field K₀] [Algebra (RatFunc Fq) K₀] : Prop :=
  ∀ φ ψ : DrinfeldData Fq K₀, φ.s = 1 → ψ.s = 1 →
    ∀ f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
      Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ) →
      (∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
        f (x + y) = f x + f y) →
      (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
        f (towerConst _ c x) = towerConst _ c (f x)) →
      (∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
        f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffsG x) =
          mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffsG (f x)) →
      (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
        ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b)) →
      ∃ (k : ℕ) (e : Fin k → ℕ → K₀) (α : Fin k → PowerSeries Fq),
        (∀ i, IsMorphG φ ψ (e i)) ∧
        ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f x = ∑ i, actPS (AlgebraicClosure K₀) ψ (α i)
            (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e i) x)

theorem H_Tate_iff : H_Tate.{a} Fq ↔ ∀ (K₀ : Type a) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG → TateAt (Fq := Fq) K₀ := Iff.rfl

/-- `TateAt` is invariant under `k`-isomorphisms. -/
theorem tateAt_of_algEquiv {K₀ : Type a} [Field K₀] [Algebra (RatFunc Fq) K₀]
    {K₁ : Type b} [Field K₁] [Algebra (RatFunc Fq) K₁] (e : K₀ ≃ₐ[RatFunc Fq] K₁)
    (h : TateAt (Fq := Fq) K₁) : TateAt (Fq := Fq) K₀ := by
  intro φ ψ hφ hψ f hmap hadd hconst hphi hgal
  set E : AlgebraicClosure K₀ ≃+* AlgebraicClosure K₁ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure K₀) (AlgebraicClosure K₁) e.toRingEquiv
  have hE : ∀ x : K₀, E (algebraMap K₀ _ x) = algebraMap K₁ (AlgebraicClosure K₁) (e x) :=
    fun x => IsAlgClosure.equivOfEquiv_algebraMap _ _ _ x
  have hEk : ∀ r : RatFunc Fq, E (algebraMap (RatFunc Fq) (AlgebraicClosure K₀) r) =
      algebraMap (RatFunc Fq) (AlgebraicClosure K₁) r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (RatFunc Fq) K₀ (AlgebraicClosure K₀), hE,
      AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have hsurj : ∀ y : ℕ → AlgebraicClosure K₁, ∃ x, y = seqEquiv E x :=
    fun y => ⟨(seqEquiv E).symm y, (Equiv.apply_symm_apply _ _).symm⟩
  have key := h (DrinfeldData.mapEquiv e φ) (DrinfeldData.mapEquiv e ψ) hφ hψ (conjSeq (E := E) f)
  obtain ⟨k, e₁, α, hmor, hrep⟩ := key
    (by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      rw [conjSeq_seqEquiv, mem_tateTower_map_iff hE]
      exact hmap ((mem_tateTower_map_iff hE φ x).1 hy)
    )
    (by
      intro y hy z hz
      obtain ⟨x, rfl⟩ := hsurj y
      obtain ⟨w, rfl⟩ := hsurj z
      rw [mem_tateTower_map_iff hE] at hy hz
      rw [← seqEquiv_add, conjSeq_seqEquiv, conjSeq_seqEquiv, conjSeq_seqEquiv, hadd _ hy _ hz,
        seqEquiv_add]
    )
    (by
      intro c y hy
      obtain ⟨x, rfl⟩ := hsurj y
      rw [mem_tateTower_map_iff hE] at hy
      rw [← towerConst_map hEk, conjSeq_seqEquiv, conjSeq_seqEquiv, hconst c _ hy,
        towerConst_map hEk]
    )
    (by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      rw [mem_tateTower_map_iff hE] at hy
      rw [DrinfeldData.mapEquiv_phiCoeffsG, DrinfeldData.mapEquiv_phiCoeffsG, ← mapPoly_map hE,
        conjSeq_seqEquiv, conjSeq_seqEquiv, hphi _ hy, mapPoly_map hE]
    )
    (by
      intro σ₁ y hy
      obtain ⟨x, rfl⟩ := hsurj y
      rw [mem_tateTower_map_iff hE] at hy
      have h1 : (fun b => σ₁ (seqEquiv E x b)) = seqEquiv E (fun b => conjAlg hE σ₁ (x b)) := by
        funext b; simp [conjAlg_apply hE]
      rw [h1, conjSeq_seqEquiv, conjSeq_seqEquiv, hgal _ _ hy]
      funext b
      simp [conjAlg_apply hE]
    )
  refine ⟨k, fun i j => e.symm (e₁ i j), α, fun i => ?_, fun x hx => ?_⟩
  · rw [← isMorphG_mapEquiv_iff e]
    simpa using hmor i
  · apply (seqEquiv E).injective
    rw [← conjSeq_seqEquiv, hrep _ ((mem_tateTower_map_iff hE φ x).2 hx), seqEquiv_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [actPS_map hE hEk, mapPoly_map hE]
    simp

/-- **Universe transfer for `H_Tate`.** `H_Tate` in one universe implies `H_Tate` in every
universe. -/
theorem H_Tate_univ (h : H_Tate.{a} Fq) : H_Tate.{b} Fq := by
  intro K₀ _ _ hfg
  have : Countable K₀ := countable_of_fg_top hfg
  have : Small.{a} K₀ := Countable.toSmall K₀
  let e : K₀ ≃ₐ[RatFunc Fq] Shrink.{a} K₀ :=
    (Shrink.algEquiv (RatFunc Fq) K₀ : Shrink.{a} K₀ ≃ₐ[RatFunc Fq] K₀).symm
  exact tateAt_of_algEquiv e (h (Shrink.{a} K₀) (fg_top_of_algEquiv e hfg))

end

end ZilberPink.Infra
