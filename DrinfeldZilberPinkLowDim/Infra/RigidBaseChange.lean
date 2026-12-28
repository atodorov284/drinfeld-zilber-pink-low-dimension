module

public import DrinfeldZilberPinkLowDim.Infra.RigidChart
public import DrinfeldZilberPinkLowDim.Proofs.Descent
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Anomalous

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
# Section 7 infrastructure: `lem:anclosed` over `C_∞` (base change of `V^{an,s}`)

Proof of `ZilberPinkLowDim.Rigid.anLocus_baseExt_subset` (stated in
`ZilberPinkLowDim.Infra.RigidFacts`, deviation E8 of the Section 7 draft):
if a set `𝒜 ⊆ k̄^n` contains `V^{an,s}` (over `k̄`), then `V(C_∞)^{an,s} ⊆ 𝒜(C_∞)`.

## Route

* A point `v` of `V(Ω)^{an,s}` lies on an `s`-anomalous `Z ⊆ v + H_R(Ω)`, so `v` lies in the
  locus `{v : dim_v (V ∩ (v + H_R)) ≥ e_R}` over `Ω` (`WeakZilberPink.Anomalous.locus`), with
  `e_R = max(1, s + dim H_R - n + 1)` (no finiteness of `Σ(V)` is needed for this inclusion).
* **Base change of the locus** (`locus_baseExt_subset`, the content of "upper semicontinuity
  compatible with base change"). Let `v ∈ Ω^σ` lie on an irreducible `X ⊆ V_Ω ∩ (v + H_Ω)` of
  dimension `≥ k`, with `V, H` closed over `k̄`. Let `𝒵 ⊆ k̄^σ` be the `k̄`-locus of `v` (zeros of
  the `k̄`-polynomials vanishing at `v`) and `𝒰 ⊆ k̄^{σ ⊔ σ}` the `k̄`-locus of `X × {v}`. Then
  `𝒰` is irreducible, lies in the incidence `{(w, a) : w ∈ V, w - a ∈ H, a ∈ 𝒵}`, contains the
  diagonal of `𝒵`, and `dim 𝒰 ≥ k + dim 𝒵` (coordinates independent on `X` over `Ω` together with
  coordinates of `v` independent over `k̄` are independent on `𝒰` over `k̄`). The fibre lemma
  `mem_locus_of_fibre` (step (v) of the proof of `WeakZilberPink.Anomalous.isZarClosed_locus`,
  Krull's principal ideal theorem) puts every point of `𝒵` in the locus over `k̄`. A polynomial
  over `k̄` vanishing on that locus vanishes on `𝒵`, hence at `v`.
* Over `k̄` the locus lies in `V^{an,s} ⊆ 𝒜`, and `H_R(Ω)` is the base change of `H_R(k̄)`
  (`Proofs.Descent.transl_specialSet_eq_bc`).

`H_Pink`, `H_Tate` and the closedness of `𝒜` are not used.
-/

universe u v w

namespace ZilberPinkLowDim.RigidBaseChange

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule WeakZilberPink.Anomalous ZilberPink
  ZilberPinkLowDim.Rigid MvPolynomial
open ZilberPinkLowDim hiding polyMap

noncomputable section

/-! ## 1. The fibre lemma (single field) -/

section Fibre

variable {C : Type*} [Field C] [IsAlgClosed C] {σ : Type*} [Fintype σ]

/-- **Fibre lemma.** If an irreducible `Y` lies in the incidence
`{(w, a) : w ∈ V, w - a ∈ H, a ∈ Z}`, contains `(z, z)` and has dimension `≥ k + dim Z`, then `z`
lies on an irreducible `X ⊆ V ∩ (z + H)` of dimension `≥ k`. (Step (v) of the proof of
`WeakZilberPink.Anomalous.isZarClosed_locus`.) -/
theorem mem_locus_of_fibre {V H : Set (σ → C)} (k : ℕ) {Z : Set (σ → C)} (hZirr : IsIrred Z)
    {z : σ → C} (hzp : z ∈ Z) {dZ : ℕ} (hdZ : varDim Z = dZ) {Y : Set (σ ⊕ σ → C)}
    (hYirr : IsIrred Y)
    (hYT : ∀ y ∈ Y, (fun i => y (Sum.inl i)) ∈ V ∧
      (fun i => y (Sum.inl i) - y (Sum.inr i)) ∈ H ∧ (fun i => y (Sum.inr i)) ∈ Z)
    (hdiag : Sum.elim z z ∈ Y) (hYdim : ((k + dZ : ℕ) : WithBot ℕ∞) ≤ varDim Y) :
    z ∈ locus V H k := by
  classical
  -- (v) the fibre over `z`
  have hZcl : IsZarClosed Z := hZirr.1
  set Z' := transl (-z) Z with hZ'def
  have hZ'irr : IsIrred Z' := by
    refine ⟨Optimal.isZarClosed_transl _ hZcl, ?_⟩
    rw [hZ'def, transl_eq_image_polyMap]
    exact DimCoset.isPrime_image_polyMap _ hZirr.2
  have h0 : (0 : σ → C) ∈ Z' := ⟨z, hzp, by simp⟩
  have hZ'dim : varDim Z' = dZ := by rw [hZ'def, varDim_transl, hdZ]
  obtain ⟨s', hs'card, hs'0, hs'prop⟩ := DimCoset.exists_params hZ'irr h0
  let P : σ → MvPolynomial (σ ⊕ σ) C := fun i => X (Sum.inr i) - MvPolynomial.C (z i)
  have hPm : ∀ y : σ ⊕ σ → C, WeakZilberPink.polyMap P y = fun i => y (Sum.inr i) - z i := by
    intro y; funext i; simp [P, WeakZilberPink.polyMap]
  let g : MvPolynomial σ C → MvPolynomial (σ ⊕ σ) C := fun f => aeval P f
  have hg : ∀ (y : σ ⊕ σ → C) (f : MvPolynomial σ C),
      aeval y (g f) = aeval (fun i => y (Sum.inr i) - z i) f := by
    intro y f
    have := eval_aeval_polyMap P y f
    rw [hPm] at this
    exact this
  set s'' := s'.image g with hs''def
  set pt : σ ⊕ σ → C := Sum.elim z z with hptdef
  have hpt : pt ∈ Y ∩ zeroLocus C (Ideal.span (s'' : Set (MvPolynomial (σ ⊕ σ) C))) := by
    refine ⟨hdiag, ?_⟩
    rw [mem_zeroLocus_span_iff]
    intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
    rw [hg]
    have : (fun i => pt (Sum.inr i) - z i) = 0 := by funext i; simp [pt]
    rw [this]
    exact hs'0 f₀ hf₀
  obtain ⟨W, hW, hptW⟩ := DimCoset.exists_component_superset' (isIrred_singleton pt)
    (Optimal.isZarClosed_inter hYirr.1 ⟨_, rfl⟩) (Set.singleton_subset_iff.2 hpt)
  have hptW : pt ∈ W := hptW rfl
  have hKr := DimCoset.varDim_le_component_add_card hYirr s'' hW
  obtain ⟨dW, hdW⟩ := Optimal.varDim_irred_nat hW.1
  have hcard : s''.card ≤ dZ := by
    have h1 : s''.card ≤ s'.card := Finset.card_image_le
    have h2 : (s'.card : WithBot ℕ∞) ≤ dZ := hZ'dim ▸ hs'card
    have : s'.card ≤ dZ := by exact_mod_cast h2
    omega
  have hkW : k ≤ dW := by
    have := hYdim.trans hKr
    rw [hdW] at this
    have : k + dZ ≤ dW + s''.card := by exact_mod_cast this
    omega
  -- the base points of `W` are `z`
  have hbase : ∀ y ∈ W, ∀ i, y (Sum.inr i) = z i := by
    set M := WeakZilberPink.polyMap P '' W with hMdef
    have hMirr : IsIrred (zeroLocus C (vanishingIdeal C M)) :=
      DimCoset.isIrred_closure (DimCoset.isPrime_image_polyMap P hW.1.2)
    have hMsub : zeroLocus C (vanishingIdeal C M) ⊆
        Z' ∩ zeroLocus C (Ideal.span (s' : Set (MvPolynomial σ C))) := by
      apply DimCoset.closure_subset (Optimal.isZarClosed_inter hZ'irr.1 ⟨_, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩
      have hyY := hW.2.1 hy
      refine ⟨⟨fun i => y (Sum.inr i), (hYT y hyY.1).2.2, ?_⟩, ?_⟩
      · rw [hPm]; funext i; simp only [Pi.add_apply, Pi.neg_apply]; abel
      · rw [mem_zeroLocus_span_iff]
        intro f hf
        rw [hPm, ← hg]
        exact (mem_zeroLocus_span_iff _ _).1 hyY.2 _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_coe.1 hf)))
    have h0M : (0 : σ → C) ∈ zeroLocus C (vanishingIdeal C M) := by
      have : (0 : σ → C) ∈ M := ⟨pt, hptW, by rw [hPm]; funext i; simp [pt]⟩
      rw [mem_zeroLocus_iff]
      intro f hf
      exact (mem_vanishingIdeal_iff.1 hf) _ this
    have hT := hs'prop _ hMirr h0M (fun x hx => (hMsub hx).1)
      (fun f hf x hx => (mem_zeroLocus_span_iff _ _).1 (hMsub hx).2 f hf)
    intro y hy i
    have hyM : WeakZilberPink.polyMap P y ∈ zeroLocus C (vanishingIdeal C M) := by
      rw [mem_zeroLocus_iff]
      intro f hf
      exact (mem_vanishingIdeal_iff.1 hf) _ ⟨y, hy, rfl⟩
    have hy0 := hT hyM
    rw [Set.mem_singleton_iff, hPm] at hy0
    have := congrFun hy0 i
    simpa [sub_eq_zero] using this
  -- the fibre `X_z`
  set Xz : Set (σ → C) := {w | Sum.elim w z ∈ W} with hXzdef
  have hWeq : W = (fun w => Sum.elim w z) '' Xz := by
    ext y
    constructor
    · intro hy
      have hyeq : Sum.elim (fun i => y (Sum.inl i)) z = y := by
        funext j
        cases j with
        | inl i => rfl
        | inr i => exact (hbase y hy i).symm
      refine ⟨fun i => y (Sum.inl i), ?_, hyeq⟩
      show Sum.elim _ z ∈ W
      rw [hyeq]; exact hy
    · rintro ⟨w, hw, rfl⟩; exact hw
  have hXzirr : IsIrred Xz := by
    refine ⟨?_, ?_⟩
    · have := isZarClosed_preimage_polyMap
        (Sum.elim (fun i => (X i : MvPolynomial σ C)) (fun i => MvPolynomial.C (z i))) hW.1.1
      rw [polyMap_elim] at this
      exact this
    · have hXz : Xz = WeakZilberPink.polyMap (fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ σ) C)) '' W := by
        rw [polyMap_inl]
        ext w
        constructor
        · intro hw; exact ⟨_, hw, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rw [hWeq] at hy
          obtain ⟨w', hw', rfl⟩ := hy
          exact hw'
      rw [hXz]
      exact DimCoset.isPrime_image_polyMap _ hW.1.2
  have hXzdim : varDim Xz = varDim W := by
    have hsurj : Function.Surjective (aeval (Sum.elim (fun i => (X i : MvPolynomial σ C))
        (fun i => MvPolynomial.C (z i))) : MvPolynomial (σ ⊕ σ) C →ₐ[C] MvPolynomial σ C) := by
      intro f
      refine ⟨rename Sum.inl f, ?_⟩
      rw [aeval_rename, Sum.elim_comp_inl, aeval_X_left_apply]
    have := varDim_image_polyMap _ hsurj Xz
    rw [polyMap_elim, ← hWeq] at this
    exact this.symm
  refine ⟨Xz, hXzirr, hptW, ?_, ?_, ?_⟩
  · intro w hw
    exact (hYT _ (hW.2.1 hw).1).1
  · intro w hw
    refine ⟨fun i => w i - z i, (hYT _ (hW.2.1 hw).1).2.1, ?_⟩
    funext i; simp
  · rw [hXzdim, hdW]; exact_mod_cast hkW

end Fibre

/-! ## 2. Base change of the locus -/

section BaseChange

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] {Ki : Type u} [Field Ki] [IsAlgClosed Ki]
  [Algebra Kb Ki] {σ : Type*} [Fintype σ]

theorem mem_baseExt_iff (A : Set (σ → Kb)) (x : σ → Ki) :
    x ∈ (baseExt A : Set (σ → Ki)) ↔ ∀ f ∈ vanishingIdeal Kb A, aeval x f = 0 := by
  unfold baseExt
  rw [mem_zeroLocus_iff]
  constructor
  · intro h f hf
    have := h _ (Ideal.mem_map_of_mem _ hf)
    rwa [MvPolynomial.aeval_map_algebraMap] at this
  · intro h g hg
    have hle : Ideal.map (MvPolynomial.map (algebraMap Kb Ki)) (vanishingIdeal Kb A) ≤
        RingHom.ker (aeval x : MvPolynomial σ Ki →ₐ[Ki] Ki).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change aeval x (MvPolynomial.map (algebraMap Kb Ki) f) = 0
      rw [MvPolynomial.aeval_map_algebraMap]
      exact h f hf
    exact hle hg

theorem baseExt_mono {A B : Set (σ → Kb)} (h : A ⊆ B) :
    (baseExt A : Set (σ → Ki)) ⊆ baseExt B := fun x hx =>
  (mem_baseExt_iff B x).2 fun f hf => (mem_baseExt_iff A x).1 hx f (vanishingIdeal_anti_mono h hf)

omit [IsAlgClosed Kb] [IsAlgClosed Ki] [Fintype σ] in
/-- Evaluation through `sumAlgEquiv`, with values in an extension. -/
theorem eval_map_sumAlgEquiv {α β : Type*} (a : α → Ki) (b : β → Ki)
    (p : MvPolynomial (α ⊕ β) Kb) :
    eval a (map (aeval b : MvPolynomial β Kb →ₐ[Kb] Ki).toRingHom (sumAlgEquiv Kb α β p)) =
      aeval (Sum.elim a b) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_C_inl]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    cases i with
    | inl i => simp [sumAlgEquiv_X_inl]
    | inr i => simp [sumAlgEquiv_X_inr]

omit [IsAlgClosed Kb] [IsAlgClosed Ki] [Fintype σ] in
theorem eval_theta (v w : σ → Ki) (g : MvPolynomial (σ ⊕ σ) Kb) :
    eval w (aeval (R := Kb) (Sum.elim (fun i => (X i : MvPolynomial σ Ki))
      (fun i => MvPolynomial.C (v i))) g) = aeval (Sum.elim w v) g := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases j <;> simp

/-- **Base change of the locus.** For `V, H ⊆ k̄^σ` closed and `Ω ⊇ k̄` algebraically closed, the
locus `{v : dim_v (V_Ω ∩ (v + H_Ω)) ≥ k}` over `Ω` lies in the base change of the locus over
`k̄`. -/
theorem locus_baseExt_subset {V H : Set (σ → Kb)} (hV : IsZarClosed V) (hH : IsZarClosed H)
    (k : ℕ) : locus (baseExt V : Set (σ → Ki)) (baseExt H) k ⊆ baseExt (locus V H k) := by
  classical
  rintro v ⟨Xs, hX, hvX, hXV, hXH, hk⟩
  haveI := hX.2
  -- the `k̄`-locus `Zk` of `v`
  let ev : MvPolynomial σ Kb →ₐ[Kb] Ki := aeval v
  set P := RingHom.ker ev.toRingHom with hPdef
  have hmemP : ∀ f, f ∈ P ↔ aeval v f = 0 := fun f => RingHom.mem_ker
  haveI : P.IsPrime := RingHom.ker_isPrime _
  set Zk := zeroLocus Kb P with hZk
  have hZkirr : IsIrred Zk := DimCoset.isIrred_zeroLocus_prime P
  have hIZk : vanishingIdeal Kb Zk = P := IsPrime.vanishingIdeal_zeroLocus P
  -- the `k̄`-locus `U` of `X × {v}`
  let θ : MvPolynomial (σ ⊕ σ) Kb →ₐ[Kb] MvPolynomial σ Ki :=
    aeval (Sum.elim (fun i => (X i : MvPolynomial σ Ki)) (fun i => MvPolynomial.C (v i)))
  set Q := Ideal.comap θ.toRingHom (vanishingIdeal Ki Xs) with hQdef
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hmemQ : ∀ g, g ∈ Q ↔ ∀ w ∈ Xs, aeval (Sum.elim w v) g = 0 := by
    intro g
    rw [hQdef, Ideal.mem_comap, mem_vanishingIdeal_iff]
    refine forall₂_congr fun w _ => ?_
    change eval w (θ g) = 0 ↔ _
    rw [show eval w (θ g) = aeval (Sum.elim w v) g from eval_theta v w g]
  set U := zeroLocus Kb Q with hU
  have hUirr : IsIrred U := DimCoset.isIrred_zeroLocus_prime Q
  have hIU : vanishingIdeal Kb U = Q := IsPrime.vanishingIdeal_zeroLocus Q
  -- pulling back closed conditions to `U`
  have hpull : ∀ (B : Set (σ → Kb)), IsZarClosed B → ∀ (Φ : σ → MvPolynomial (σ ⊕ σ) Kb),
      (∀ w ∈ Xs, (fun i => aeval (Sum.elim w v) (Φ i)) ∈ (baseExt B : Set (σ → Ki))) →
      ∀ y ∈ U, (fun i => eval y (Φ i)) ∈ B := by
    intro B hB Φ hΦ y hy
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hB, mem_zeroLocus_iff]
    intro f hf
    have hg : aeval Φ f ∈ Q := by
      rw [hmemQ]
      intro w hw
      have h1 : aeval (Sum.elim w v) (aeval Φ f) =
          aeval (fun i => aeval (Sum.elim w v) (Φ i)) f := aeval_bind₁ _ _ _
      rw [h1]
      exact (mem_baseExt_iff B _).1 (hΦ w hw) f hf
    have h2 := (mem_zeroLocus_iff.1 hy) _ hg
    have h3 : aeval y (aeval Φ f) = aeval (fun i => aeval y (Φ i)) f := aeval_bind₁ _ _ _
    rw [h3] at h2
    simpa using h2
  have hYT : ∀ y ∈ U, (fun i => y (Sum.inl i)) ∈ V ∧
      (fun i => y (Sum.inl i) - y (Sum.inr i)) ∈ H ∧ (fun i => y (Sum.inr i)) ∈ Zk := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · have := hpull V hV (fun i => X (Sum.inl i)) (fun w hw => by simpa using hXV hw) y hy
      simpa using this
    · have := hpull H hH (fun i => X (Sum.inl i) - X (Sum.inr i)) (fun w hw => by
        obtain ⟨h, hh, rfl⟩ := hXH hw
        simpa using hh) y hy
      simpa using this
    · have := hpull Zk ⟨P, rfl⟩ (fun i => X (Sum.inr i)) (fun w hw => by
        simp only [aeval_X, Sum.elim_inr]
        refine (mem_baseExt_iff Zk v).2 fun f hf => ?_
        rw [hIZk] at hf
        exact (hmemP f).1 hf) y hy
      simpa using this
  have hdiag : ∀ z ∈ Zk, Sum.elim z z ∈ U := by
    intro z hz
    rw [hU, mem_zeroLocus_iff]
    intro g hg
    set g' : MvPolynomial σ Kb :=
      aeval (Sum.elim (fun i => (X i : MvPolynomial σ Kb)) (fun i => X i)) g with hg'
    have hsplit : ∀ (x : σ → Ki), aeval x g' = aeval (Sum.elim x x) g := by
      intro x
      rw [hg']
      have : aeval x (aeval (Sum.elim (fun i => (X i : MvPolynomial σ Kb)) (fun i => X i)) g) =
          aeval (fun j => aeval x (Sum.elim (fun i => (X i : MvPolynomial σ Kb))
            (fun i => X i) j)) g := aeval_bind₁ _ _ _
      rw [this]
      refine congrArg (fun f => aeval f g) (funext fun j => ?_)
      cases j <;> simp
    have hsplit' : ∀ (x : σ → Kb), aeval x g' = aeval (Sum.elim x x) g := by
      intro x
      rw [hg']
      have : aeval x (aeval (Sum.elim (fun i => (X i : MvPolynomial σ Kb)) (fun i => X i)) g) =
          aeval (fun j => aeval x (Sum.elim (fun i => (X i : MvPolynomial σ Kb))
            (fun i => X i) j)) g := aeval_bind₁ _ _ _
      rw [this]
      refine congrArg (fun f => aeval f g) (funext fun j => ?_)
      cases j <;> simp
    have hgP : g' ∈ P := by
      rw [hmemP, hsplit]
      exact (hmemQ g).1 hg v hvX
    rw [← hsplit']
    exact (mem_zeroLocus_iff.1 hz) g' hgP
  -- dimensions
  obtain ⟨dZ, hdZ⟩ := Optimal.varDim_irred_nat hZkirr
  obtain ⟨t, htc, htI⟩ := Optimal.exists_indepOn (Z := Xs) (k := k) hk
  obtain ⟨r, hrc, hrI⟩ := Optimal.exists_indepOn (Z := Zk) (k := dZ) hdZ.ge
  let u : Finset (σ ⊕ σ) := t.disjSum r
  let φ : t ⊕ r → u := Sum.elim (fun i => ⟨Sum.inl i.1, Finset.inl_mem_disjSum.2 i.2⟩)
    (fun i => ⟨Sum.inr i.1, Finset.inr_mem_disjSum.2 i.2⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) h
      · have h' : (Sum.inl i.1 : σ ⊕ σ) = Sum.inl j.1 := congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective h'))
      · have h' : (Sum.inl i.1 : σ ⊕ σ) = Sum.inr j.1 := congrArg Subtype.val h
        exact absurd h' Sum.inl_ne_inr
      · have h' : (Sum.inr i.1 : σ ⊕ σ) = Sum.inl j.1 := congrArg Subtype.val h
        exact absurd h' Sum.inr_ne_inl
      · have h' : (Sum.inr i.1 : σ ⊕ σ) = Sum.inr j.1 := congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (Sum.inr_injective h'))
    · rintro ⟨i | i, hi⟩
      · exact ⟨Sum.inl ⟨i, Finset.inl_mem_disjSum.1 hi⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, Finset.inr_mem_disjSum.1 hi⟩, rfl⟩
  let e := Equiv.ofBijective φ hφ
  have hind : Optimal.IndepOn U u := by
    intro P' hP'
    rw [hIU] at hP'
    let p₁ := rename e.symm P'
    let p₂ := sumAlgEquiv Kb t r p₁
    have hval : ∀ w a : σ → Ki, aeval (Sum.elim w a) (rename Subtype.val P') =
        aeval (Sum.elim (fun i : t => w i) (fun i : r => a i)) p₁ := by
      intro w a
      rw [aeval_rename, aeval_rename]
      refine congrArg (fun f => aeval f P') (funext fun i => ?_)
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
      cases j <;> rfl
    have h2 : p₂ = 0 := by
      refine MvPolynomial.ext _ _ fun m => ?_
      rw [MvPolynomial.coeff_zero]
      apply hrI
      rw [hIZk, hmemP, aeval_rename]
      have hr : map (aeval (fun i : r => v i) : MvPolynomial r Kb →ₐ[Kb] Ki).toRingHom p₂ = 0 := by
        apply htI
        rw [mem_vanishingIdeal_iff]
        intro w hw
        rw [aeval_rename]
        change eval (fun i : t => w i) _ = 0
        rw [eval_map_sumAlgEquiv, ← hval]
        exact (hmemQ _).1 hP' w hw
      have := congrArg (fun q : MvPolynomial t Ki => q.coeff m) hr
      simp only [MvPolynomial.coeff_map] at this
      exact this
    have h1 : p₁ = 0 := (sumAlgEquiv Kb t r).injective (by rw [map_zero]; exact h2)
    have : P' = rename e p₁ := by
      simp only [p₁, rename_rename]
      simp
    rw [this, h1, map_zero]
  have hUdim : ((k + dZ : ℕ) : WithBot ℕ∞) ≤ varDim U := by
    have := Optimal.card_le_varDim_of_indepOn hUirr hind
    rw [Finset.card_disjSum, htc, hrc] at this
    exact this
  -- every point of `Zk` lies in the locus over `k̄`
  have hZkΛ : Zk ⊆ locus V H k := fun z hz =>
    mem_locus_of_fibre k hZkirr hz hdZ hUirr hYT (hdiag z hz) hUdim
  refine (mem_baseExt_iff _ v).2 fun f hf => ?_
  have : f ∈ vanishingIdeal Kb Zk := vanishingIdeal_anti_mono hZkΛ hf
  rw [hIZk] at this
  exact (hmemP f).1 this

end BaseChange

/-! ## 3. `lem:anclosed` over `C_∞` -/

section Final

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- `H_R(Ω)` is the base change of `H_R(k̄)`. -/
theorem specialSet_eq_baseExt {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (G : ProdModule Fq Kb) (R : G.RelSys) :
    (R.specialSet C : Set (Fin G.n → C)) = baseExt (R.specialSet Kb) := by
  have h := Proofs.Descent.transl_specialSet_eq_bc G (C := C) 0 R
  have e1 : ∀ X : Set (Fin G.n → C), transl 0 X = X := fun X => by simp [transl]
  have e2 : ∀ X : Set (Fin G.n → Kb), transl 0 X = X := fun X => by simp [transl]
  have h0' : (fun i => algebraMap Kb C ((0 : Fin G.n → Kb) i)) = 0 := by funext i; simp
  rw [h0', e1, e2] at h
  rw [h]
  ext x
  rw [mem_baseExt_iff]
  rfl

/-- **`lem:anclosed` over `C_∞`**, exact type of `ZilberPinkLowDim.Rigid.anLocus_baseExt_subset`
(`ZilberPinkLowDim.Infra.RigidFacts`). -/
theorem anLocus_baseExt_subset_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (G : ProdModule Fq Kb) (V : Set (Fin G.n → Kb)) (hV : IsIrred V) (s : ℕ)
    (A : Set (Fin G.n → Kb)) (hA : IsZarClosed A) (hanA : anLocus G Kb s V ⊆ A) :
    anLocus G Ki s (baseExt V) ⊆ baseExt A := by
  haveI : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  rintro v ⟨Z, ⟨hZ, y, R, hZJ, h1, hlt⟩, hZV, hvZ⟩
  obtain ⟨dZ, hdZ⟩ := Optimal.varDim_irred_nat hZ
  have h1' : 1 ≤ dZ := by rw [hdZ] at h1; exact_mod_cast h1
  have hlt' : s + R.dim + 1 ≤ dZ + G.n := by rw [hdZ] at hlt; exact_mod_cast hlt
  have hloc : v ∈ locus (baseExt V : Set (Fin G.n → Ki)) (baseExt (R.specialSet Kb))
      (max 1 (s + R.dim + 1 - G.n)) := by
    refine ⟨Z, hZ, hvZ, hZV, ?_, ?_⟩
    · rw [← specialSet_eq_baseExt G R]
      exact SpecialGeneric.subset_transl_of_mem Ki R hZJ hvZ
    · rw [hdZ]
      exact_mod_cast (show max 1 (s + R.dim + 1 - G.n) ≤ dZ by omega)
  refine baseExt_mono ?_ (locus_baseExt_subset hV.1 ⟨_, rfl⟩ _ hloc)
  rintro w ⟨X, hX, hwX, hXV, hXH, hk⟩
  apply hanA
  obtain ⟨d, hd⟩ := Optimal.varDim_irred_nat hX
  rw [hd] at hk
  have hk' : max 1 (s + R.dim + 1 - G.n) ≤ d := by exact_mod_cast hk
  refine ⟨X, ⟨hX, w, R, hXH, ?_, ?_⟩, hXV, hwX⟩
  · rw [hd]; exact_mod_cast (show 1 ≤ d by omega)
  · rw [hd]; exact_mod_cast (show s + R.dim + 1 ≤ d + G.n by omega)

end Final

end

end ZilberPinkLowDim.RigidBaseChange
