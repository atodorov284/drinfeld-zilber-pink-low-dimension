module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Periodic
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.AtypicalBasic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Identity components and cosets of algebraic subgroups of `𝔾_a^m`

Infrastructure for `lem:normalized` (tasks ZL-1, ZL-2, ZL-3 of
`goals/zilber-pink-low-dim/STATEMENTS.md`). For a Zariski closed additive subgroup `M ⊆ C^m`
(`C` algebraically closed):

* `idComp M` is the irreducible component of `M` through `0` (`idComp_eq`), it is a connected
  algebraic subgroup (`idComp_isConnAlgSubgroup`), and every irreducible set through `0` inside `M`
  lies in it (`subset_idComp`);
* the irreducible components of a coset `x + M` are exactly the cosets `w + M^0`, `w ∈ x + M`
  (`component_transl_eq`, `isComponentOf_transl_idComp`);
* `M` is covered by finitely many cosets of `M^0` (`exists_finset_cosets`).

The key tool is that the closure of `Y + Z` is irreducible for irreducible `Y`, `Z`
(`isPrime_vanishingIdeal_add`).
-/

namespace ZilberPinkLowDim.Infra.AlgGroup

open WeakZilberPink MvPolynomial

variable {C : Type*} [Field C] {m : ℕ}

/-- The Zariski closure. -/
abbrev zcl (S : Set (Fin m → C)) : Set (Fin m → C) := zeroLocus C (vanishingIdeal C S)

theorem subset_zcl (S : Set (Fin m → C)) : S ⊆ zcl S := zeroLocus_vanishingIdeal_le S

theorem transl_zero (X : Set (Fin m → C)) : transl 0 X = X := by
  simp [transl]

theorem mem_transl_iff (γ : Fin m → C) (X : Set (Fin m → C)) (y : Fin m → C) :
    y ∈ transl γ X ↔ y - γ ∈ X := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨y - γ, h, by abel⟩

theorem image2_add_eq_polyMap (Y Z : Set (Fin m → C)) :
    Set.image2 (· + ·) Y Z =
      WeakZilberPink.polyMap (fun i : Fin m => (X (Sum.inl i) + X (Sum.inr i) :
        MvPolynomial (Fin m ⊕ Fin m) C)) '' DimCoset.prodPts Y Z := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine ⟨Sum.elim y z, ⟨by simpa [Function.comp_def] using hy,
      by simpa [Function.comp_def] using hz⟩, ?_⟩
    funext i
    simp [WeakZilberPink.polyMap]
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨z ∘ Sum.inl, h1, z ∘ Sum.inr, h2, ?_⟩
    funext i
    simp [WeakZilberPink.polyMap]

theorem neg_image_eq_polyMap (Y : Set (Fin m → C)) :
    (fun x => -x) '' Y =
      WeakZilberPink.polyMap (fun i : Fin m => (-X i : MvPolynomial (Fin m) C)) '' Y := by
  congr 1
  funext x i
  simp [WeakZilberPink.polyMap]

variable [IsAlgClosed C]

/-- The closure of `Y + Z` is irreducible. -/
theorem isPrime_vanishingIdeal_add {Y Z : Set (Fin m → C)} (hY : IsIrred Y) (hZ : IsIrred Z) :
    (vanishingIdeal C (Set.image2 (· + ·) Y Z)).IsPrime := by
  rw [image2_add_eq_polyMap]
  exact DimCoset.isPrime_image_polyMap _
    (DimCoset.isIrred_prodPts hY hZ (DimCoset.nonempty_of_irred hY)
      (DimCoset.nonempty_of_irred hZ)).2

theorem isPrime_vanishingIdeal_neg {Y : Set (Fin m → C)}
    (hY : (vanishingIdeal C Y).IsPrime) : (vanishingIdeal C ((fun x => -x) '' Y)).IsPrime := by
  rw [neg_image_eq_polyMap]
  exact DimCoset.isPrime_image_polyMap _ hY

section Comp

variable {M : Set (Fin m → C)}

/-- Every set with prime vanishing ideal through `0` inside `M` lies in the component `Z0` of `M`
through `0`. -/
theorem subset_comp0 (hM : IsAlgSubgroup M) {Z0 : Set (Fin m → C)} (hZ0 : IsComponentOf Z0 M)
    (h0 : (0 : Fin m → C) ∈ Z0) {Y : Set (Fin m → C)} (hY : (vanishingIdeal C Y).IsPrime)
    (hY0 : (0 : Fin m → C) ∈ Y) (hYM : Y ⊆ M) : Y ⊆ Z0 := by
  have hY' : IsIrred (zcl Y) := DimCoset.isIrred_closure hY
  have hY'M : zcl Y ⊆ M := DimCoset.closure_subset hM.closed hYM
  have hY'0 : (0 : Fin m → C) ∈ zcl Y := subset_zcl Y hY0
  have hWirr : IsIrred (zcl (Set.image2 (· + ·) (zcl Y) Z0)) :=
    DimCoset.isIrred_closure (isPrime_vanishingIdeal_add hY' hZ0.1)
  have hWM : zcl (Set.image2 (· + ·) (zcl Y) Z0) ⊆ M := by
    refine DimCoset.closure_subset hM.closed ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact hM.add_mem _ (hY'M hy) _ (hZ0.2.1 hz)
  have hZW : Z0 ⊆ zcl (Set.image2 (· + ·) (zcl Y) Z0) := fun z hz =>
    subset_zcl _ ⟨0, hY'0, z, hz, zero_add z⟩
  have heq := hZ0.2.2 _ hWirr hZW hWM
  intro y hy
  rw [← heq]
  exact subset_zcl _ ⟨y, subset_zcl Y hy, 0, h0, add_zero y⟩

theorem exists_comp0 (hM : IsAlgSubgroup M) :
    ∃ Z0 : Set (Fin m → C), IsComponentOf Z0 M ∧ (0 : Fin m → C) ∈ Z0 := by
  obtain ⟨V, hV, h0⟩ := DimCoset.exists_component_superset' (Anomalous.isIrred_singleton 0)
    hM.closed (by simpa using hM.zero_mem)
  exact ⟨V, hV, h0 rfl⟩

theorem idComp_eq (hM : IsAlgSubgroup M) {Z0 : Set (Fin m → C)} (hZ0 : IsComponentOf Z0 M)
    (h0 : (0 : Fin m → C) ∈ Z0) : idComp M = Z0 := by
  apply Set.Subset.antisymm
  · rintro y ⟨Y, ⟨hY, hY0, hYM⟩, hy⟩
    exact subset_comp0 hM hZ0 h0 hY.2 hY0 hYM hy
  · intro y hy
    exact ⟨Z0, ⟨hZ0.1, h0, hZ0.2.1⟩, hy⟩

theorem idComp_isComponentOf (hM : IsAlgSubgroup M) : IsComponentOf (idComp M) M := by
  obtain ⟨Z0, hZ0, h0⟩ := exists_comp0 hM
  rw [idComp_eq hM hZ0 h0]
  exact hZ0

theorem zero_mem_idComp (hM : IsAlgSubgroup M) : (0 : Fin m → C) ∈ idComp M := by
  obtain ⟨Z0, hZ0, h0⟩ := exists_comp0 hM
  rw [idComp_eq hM hZ0 h0]
  exact h0

theorem idComp_subset (M : Set (Fin m → C)) : idComp M ⊆ M := by
  rintro y ⟨Y, ⟨_, _, hYM⟩, hy⟩
  exact hYM hy

theorem subset_idComp (hM : IsAlgSubgroup M) {Y : Set (Fin m → C)}
    (hY : (vanishingIdeal C Y).IsPrime) (hY0 : (0 : Fin m → C) ∈ Y) (hYM : Y ⊆ M) :
    Y ⊆ idComp M := by
  obtain ⟨Z0, hZ0, h0⟩ := exists_comp0 hM
  rw [idComp_eq hM hZ0 h0]
  exact subset_comp0 hM hZ0 h0 hY hY0 hYM

theorem idComp_isConnAlgSubgroup (hM : IsAlgSubgroup M) : IsConnAlgSubgroup (idComp M) := by
  have hc := idComp_isComponentOf hM
  have h0 := zero_mem_idComp hM
  refine ⟨⟨hc.1.1, h0, ?_, ?_⟩, hc.1.2⟩
  · intro x hx y hy
    have hsub : Set.image2 (· + ·) (idComp M) (idComp M) ⊆ idComp M := by
      refine subset_idComp hM (isPrime_vanishingIdeal_add hc.1 hc.1) ⟨0, h0, 0, h0, add_zero 0⟩ ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hM.add_mem _ (hc.2.1 ha) _ (hc.2.1 hb)
    exact hsub ⟨x, hx, y, hy, rfl⟩
  · intro x hx
    have hsub : (fun x => -x) '' idComp M ⊆ idComp M := by
      refine subset_idComp hM (isPrime_vanishingIdeal_neg hc.1.2) ⟨0, h0, neg_zero⟩ ?_
      rintro _ ⟨a, ha, rfl⟩
      exact hM.neg_mem _ (hc.2.1 ha)
    exact hsub ⟨x, hx, rfl⟩

theorem transl_eq_of_mem (hM : IsAlgSubgroup M) {x w : Fin m → C} (hw : w ∈ transl x M) :
    transl w M = transl x M := by
  rw [mem_transl_iff] at hw
  ext y
  rw [mem_transl_iff, mem_transl_iff]
  constructor
  · intro h
    have := hM.add_mem _ h _ hw
    simpa [sub_add_sub_cancel] using this
  · intro h
    have := hM.add_mem _ h _ (hM.neg_mem _ hw)
    have e : y - x + -(w - x) = y - w := by abel
    rwa [e] at this

/-- Components of a coset `x + M` are the cosets of `M^0` through their points. -/
theorem component_transl_eq (hM : IsAlgSubgroup M) {x : Fin m → C} {Z : Set (Fin m → C)}
    (hZ : IsComponentOf Z (transl x M)) {w : Fin m → C} (hw : w ∈ Z) :
    Z = transl w (idComp M) := by
  have hwX : w ∈ transl x M := hZ.2.1 hw
  have hXw := transl_eq_of_mem hM hwX
  have hirr : IsIrred (transl (-w) Z) := Periodic.isIrred_transl hZ.1 (-w)
  have hsub : transl (-w) Z ⊆ idComp M := by
    refine subset_idComp hM hirr.2 ⟨w, hw, by simp⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have := hZ.2.1 hz
    rw [← hXw, mem_transl_iff] at this
    simpa [neg_add_eq_sub] using this
  have h1 : Z ⊆ transl w (idComp M) := by
    intro z hz
    rw [mem_transl_iff]
    have := hsub ⟨z, hz, rfl⟩
    simpa [neg_add_eq_sub] using this
  have h2 : transl w (idComp M) ⊆ transl x M := by
    rw [← hXw]
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, idComp_subset M hh, rfl⟩
  exact (hZ.2.2 _ (Periodic.isIrred_transl (idComp_isComponentOf hM).1 w) h1 h2).symm

/-- Conversely every coset of `M^0` inside `x + M` is a component. -/
theorem isComponentOf_transl_idComp (hM : IsAlgSubgroup M) {x w : Fin m → C}
    (hw : w ∈ transl x M) : IsComponentOf (transl w (idComp M)) (transl x M) := by
  have hXw := transl_eq_of_mem hM hw
  have hc := idComp_isComponentOf hM
  refine ⟨Periodic.isIrred_transl hc.1 w, ?_, ?_⟩
  · rw [← hXw]
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, idComp_subset M hh, rfl⟩
  · intro X' hX' hsub hX'M
    apply Set.Subset.antisymm _ hsub
    have hirr : IsIrred (transl (-w) X') := Periodic.isIrred_transl hX' (-w)
    have hs : transl (-w) X' ⊆ idComp M := by
      refine subset_idComp hM hirr.2 ⟨w, hsub ⟨0, zero_mem_idComp hM, add_zero w⟩, by simp⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have := hX'M hz
      rw [← hXw, mem_transl_iff] at this
      simpa [neg_add_eq_sub] using this
    intro z hz
    rw [mem_transl_iff]
    have := hs ⟨z, hz, rfl⟩
    simpa [neg_add_eq_sub] using this

/-- `M` is covered by finitely many cosets of `M^0`. -/
theorem exists_finset_cosets (hM : IsAlgSubgroup M) :
    ∃ S : Finset (Fin m → C), (↑S ⊆ M) ∧ ∀ y ∈ M, ∃ r ∈ S, y - r ∈ idComp M := by
  classical
  have hfin := ZilberPink.Infra.setOf_isComponentOf_finite (C := C) hM.closed
  have hne : ∀ Z ∈ {W | IsComponentOf W M}, Z.Nonempty := fun Z hZ =>
    DimCoset.nonempty_of_irred hZ.1
  let pick : Set (Fin m → C) → (Fin m → C) := fun Z =>
    if h : Z ∈ {W | IsComponentOf W M} then (hne Z h).some else 0
  refine ⟨hfin.toFinset.image pick, ?_, ?_⟩
  · intro r hr
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hr
    obtain ⟨Z, hZ, rfl⟩ := hr
    rw [show pick Z = (hne Z hZ).some from dif_pos hZ]
    exact hZ.2.1 (hne Z hZ).some_mem
  · intro y hy
    obtain ⟨Z, hZ, hyZ⟩ := DimCoset.exists_component_superset' (Anomalous.isIrred_singleton y)
      hM.closed (by simpa using hy)
    have hZ' : IsComponentOf Z (transl 0 M) := by rwa [transl_zero]
    have hZm : Z ∈ {W | IsComponentOf W M} := hZ
    refine ⟨pick Z, Finset.mem_image.2 ⟨Z, by simpa using hZ, rfl⟩, ?_⟩
    have hp : pick Z ∈ Z := by
      rw [show pick Z = (hne Z hZm).some from dif_pos hZm]
      exact (hne Z hZm).some_mem
    have hZeq := component_transl_eq hM hZ' (hyZ rfl)
    generalize pick Z = r at hp ⊢
    rw [hZeq, mem_transl_iff] at hp
    have h := (idComp_isConnAlgSubgroup hM).1.neg_mem _ hp
    simpa using h

end Comp

end ZilberPinkLowDim.Infra.AlgGroup
