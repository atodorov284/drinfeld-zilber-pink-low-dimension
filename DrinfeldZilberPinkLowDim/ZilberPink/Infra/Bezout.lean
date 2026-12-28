module

public import DrinfeldZilberPinkLowDim.Unified.Varieties.DegreeFacts
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Bezout inequalities for affine algebraic sets

Task T9 of `goals/full-zilber-pink/INFRA.md` (gap item H5). The three degree inequalities of
zp-doc §`ssec:homotheties` (Fulton, *Intersection Theory*, Example 8.4.6; Heintz 1983,
Theorem 1 and Lemma 2), for the degree `DenisAxSchanuel.Var.deg` of closed subsets of `Ω^m`
(Heintz's convention: the sum of the degrees of all components):

* (B1) `deg_inter_le`: `deg (X ∩ Y) ≤ deg X * deg Y`,
* (B2) `deg_preimage_le`: `deg f⁻¹(Y) ≤ D^n * deg Y` for a polynomial map `f : Ω^m → Ω^n`
  with coordinates of degree at most `D ≥ 1`,
* (B3) `deg_closure_add_le`: `deg closure (W + H) ≤ deg W * deg H`, and more generally
  `deg_closure_image_prodSet_le` for the closure of the image of `W × H` under an affine map.

Route. Everything goes through the product `prodSet X Y ⊆ Ω^(m+n)`:

1. Components. Irreducible closed sets are prime-avoiding (`subset_of_subset_biUnion`), so the
   components of `A ∪ B`, of `Z ∩ Z(f)` and of `X × Y` are controlled by the components of the
   pieces. This gives `deg_union_le` and the hypersurface Bezout inequality for closed (not only
   irreducible) sets, `deg_inter_hypersurface_le`, from `components_inter_hypersurface`.
2. Products of irreducible sets are irreducible (`isIrredOver_prodSet`, a two-step argument with
   the prime avoidance of step 1).
3. Hilbert functions of products (`HF_prodSet_le`, `HF_prodSet_ge`). In the space of functions
   on `C × D` the degree-`≤ H` part is contained in `∑_{i+j=H} F_i(C) · F_j(D)`, which has
   dimension at most `∑_{i+j=H} (HF_C(i) - HF_C(i-1)) HF_D(j)`. Conversely products of linearly
   independent functions on `C` and on `D` are linearly independent on `C × D`, so
   `HF_C(H) HF_D(H) ≤ HF_{C×D}(2H)`.
4. Asymptotics (`conv_bound`). With the binomial series `(1 - X)^{-k}` the convolution bound of
   step 3 gives `HF_{C×D}(H) ≤ (δ_C δ_D + ε) H^(e+f)/(e+f)!` for large `H`, and the lower bound
   pins down `dim (C × D) = dim C + dim D`. Hence `degIrr (C × D) ≤ degIrr C * degIrr D`
   (`degIrr_prodSet_le`) and `deg (X × Y) ≤ deg X * deg Y` (`deg_prodSet_le`).
5. (B1) is the diagonal argument: `X ∩ Y` is the projection of `(X × Y) ∩ Δ`, with
   `deg_inter_affineSubspace_le` and `deg_closure_image_le`. (B2): `f⁻¹(Y)` is the projection of
   `(Ω^m × Y) ∩ {y = f(x)}`, cut out from `Ω^m × Y` by `n` hypersurfaces of degree at most `D`.
   (B3): `W + H` is the image of `W × H` under the addition map.
-/

namespace ZilberPink.Infra.Bezout

open MvPolynomial DenisAxSchanuel.Var Filter

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω]

/-! ### 1. Components -/

section Components

variable {m : ℕ}

/-- A closed set is the zero locus of its vanishing ideal. -/
theorem zeroLocus_vanishingIdeal_of_isClosedOver {Z : Set (Fin m → Ω)}
    (hZ : IsClosedOver Ω Ω Z) : zeroLocus Ω (vanishingIdeal Ω Z) = Z := by
  obtain ⟨I, rfl⟩ := hZ
  exact Set.Subset.antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus I))
    (zeroLocus_vanishingIdeal_le _)

theorem isClosedOver_union {A B : Set (Fin m → Ω)} (hA : IsClosedOver Ω Ω A)
    (hB : IsClosedOver Ω Ω B) : IsClosedOver Ω Ω (A ∪ B) := by
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  refine ⟨I * J, ?_⟩
  ext x
  simp only [Set.mem_union, mem_zeroLocus_iff]
  constructor
  · rintro (h | h) p hp
    · exact h p (Ideal.mul_le_left hp)
    · exact h p (Ideal.mul_le_right hp)
  · intro h
    by_contra hne
    simp only [not_or, not_forall] at hne
    obtain ⟨⟨p, hp, hpx⟩, ⟨q, hq, hqx⟩⟩ := hne
    have h1 := h (p * q) (Ideal.mul_mem_mul hp hq)
    rw [map_mul] at h1
    exact mul_ne_zero hpx hqx h1

theorem isClosedOver_inter {A B : Set (Fin m → Ω)} (hA : IsClosedOver Ω Ω A)
    (hB : IsClosedOver Ω Ω B) : IsClosedOver Ω Ω (A ∩ B) := by
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  refine ⟨I ⊔ J, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, mem_zeroLocus_iff]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 y hy, h2 z hz, add_zero]
  · intro h
    exact ⟨fun p hp => h p (le_sup_left (a := I) hp), fun p hp => h p (le_sup_right (a := I) hp)⟩

theorem isClosedOver_setOf_eval_eq_zero (f : MvPolynomial (Fin m) Ω) :
    IsClosedOver Ω Ω {x : Fin m → Ω | eval x f = 0} := by
  refine ⟨Ideal.span {f}, ?_⟩
  rw [zeroLocus_span]
  ext x
  simp [MvPolynomial.coe_aeval_eq_eval]

/-- An irreducible set contained in a finite union of closed sets lies in one of them. -/
theorem subset_of_subset_biUnion {ι : Type*} {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V)
    (s : Finset ι) (A : ι → Set (Fin m → Ω)) (hA : ∀ i ∈ s, IsClosedOver Ω Ω (A i))
    (h : V ⊆ ⋃ i ∈ s, A i) : ∃ i ∈ s, V ⊆ A i := by
  classical
  by_contra hne
  push Not at hne
  have key : ∀ i ∈ s, ∃ p : MvPolynomial (Fin m) Ω,
      (∀ z ∈ A i, aeval z p = 0) ∧ p ∉ vanishingIdeal Ω V := by
    intro i hi
    obtain ⟨I, hI⟩ := hA i hi
    obtain ⟨x, hxV, hxA⟩ := Set.not_subset.mp (hne i hi)
    rw [hI, mem_zeroLocus_iff] at hxA
    push Not at hxA
    obtain ⟨p, hp, hpx⟩ := hxA
    refine ⟨p, fun z hz => ?_, fun hmem => hpx (hmem x hxV)⟩
    rw [hI] at hz
    exact hz p hp
  choose! p hp1 hp2 using key
  have : (vanishingIdeal Ω V).IsPrime := hV.2.2
  have hprod : ∏ i ∈ s, p i ∈ vanishingIdeal Ω V := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (h hz)
    rw [map_prod]
    exact Finset.prod_eq_zero hi (hp1 i hi z hzi)
  obtain ⟨i, hi, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  exact hp2 i hi hmem

/-- An irreducible set contained in the union of two closed sets lies in one of them. -/
theorem subset_or_subset_of_isIrredOver {V A B : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V)
    (hA : IsClosedOver Ω Ω A) (hB : IsClosedOver Ω Ω B) (h : V ⊆ A ∪ B) : V ⊆ A ∨ V ⊆ B := by
  classical
  obtain ⟨i, hi, hsub⟩ := subset_of_subset_biUnion hV ({true, false} : Finset Bool)
    (fun b => if b then A else B) (by intro b _; cases b <;> simpa)
    (by intro x hx; rcases h hx with hx | hx <;> simp [hx])
  cases i
  · exact Or.inr (by simpa using hsub)
  · exact Or.inl (by simpa using hsub)

/-- An irreducible closed subset of a closed set lies in one of its components. -/
theorem exists_mem_components_superset {V Z : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V)
    (hZ : IsClosedOver Ω Ω Z) (h : V ⊆ Z) : ∃ C ∈ components Z, V ⊆ C := by
  obtain ⟨hfin, hunion⟩ := components_finite hZ
  obtain ⟨C, hC, hVC⟩ := subset_of_subset_biUnion hV hfin.toFinset id
    (fun C hC => ((hfin.mem_toFinset.mp hC).2.1).1)
    (by
      intro x hx
      have hx' : x ∈ ⋃₀ components Z := hunion ▸ h hx
      obtain ⟨C, hC, hxC⟩ := hx'
      exact Set.mem_iUnion₂.mpr ⟨C, hfin.mem_toFinset.mpr hC, hxC⟩)
  exact ⟨C, hfin.mem_toFinset.mp hC, hVC⟩

/-- A component of `Z` contained in a smaller `Y ⊆ Z` is a component of `Y`. -/
theorem mem_components_of_subset {C Y Z : Set (Fin m → Ω)} (hC : C ∈ components Z)
    (hCY : C ⊆ Y) (hYZ : Y ⊆ Z) : C ∈ components Y :=
  ⟨hCY, hC.2.1, fun C' h1 h2 h3 => hC.2.2 C' h1 (h2.trans hYZ) h3⟩

theorem components_of_isIrredOver {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    components V = {V} := by
  ext C
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hC
    exact (hC.2.2 V hC.1 subset_rfl hV).symm
  · rintro rfl
    exact ⟨subset_rfl, hV, fun C' h1 h2 _ => Set.Subset.antisymm h2 h1⟩

theorem deg_eq_degIrr {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) : deg V = degIrr V := by
  unfold deg
  rw [components_of_isIrredOver hV]
  exact finsum_mem_singleton

theorem deg_eq_sum {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z) :
    deg Z = ∑ C ∈ (components_finite hZ).1.toFinset, degIrr C := by
  unfold deg
  exact finsum_mem_eq_finite_toFinset_sum _ _

/-- If the components of `Z` lie in a finite set `T`, then `deg Z ≤ ∑_{C ∈ T} degIrr C`. -/
theorem deg_le_sum_of_components_subset {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z)
    (T : Finset (Set (Fin m → Ω))) (h : components Z ⊆ T) : deg Z ≤ ∑ C ∈ T, degIrr C := by
  rw [deg_eq_sum hZ]
  exact Finset.sum_le_sum_of_subset (fun C hC => h (((components_finite hZ).1.mem_toFinset).mp hC))

theorem sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℕ∞) :
    ∑ x ∈ s ∪ t, g x ≤ ∑ x ∈ s, g x + ∑ x ∈ t, g x := by
  rw [← Finset.sum_union_inter]
  exact le_self_add

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (g : α → ℕ∞) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le' _ _ g).trans (add_le_add le_rfl ih)

/-- Degree is subadditive on unions. -/
theorem deg_union_le {A B : Set (Fin m → Ω)} (hA : IsClosedOver Ω Ω A)
    (hB : IsClosedOver Ω Ω B) : deg (A ∪ B) ≤ deg A + deg B := by
  classical
  have hAf := (components_finite hA).1
  have hBf := (components_finite hB).1
  have hsub : components (A ∪ B) ⊆ ((hAf.toFinset ∪ hBf.toFinset : Finset _) : Set _) := by
    intro C hC
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    rcases subset_or_subset_of_isIrredOver hC.2.1 hA hB hC.1 with h | h
    · exact Or.inl (mem_components_of_subset hC h Set.subset_union_left)
    · exact Or.inr (mem_components_of_subset hC h Set.subset_union_right)
  refine (deg_le_sum_of_components_subset (isClosedOver_union hA hB) _ hsub).trans ?_
  rw [deg_eq_sum hA, deg_eq_sum hB]
  exact sum_union_le' _ _ _

/-- Irreducible sets have natural dimension. -/
theorem exists_dim_eq {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) : ∃ e : ℕ, dim V = e := by
  haveI : (vanishingIdeal Ω V).IsPrime := hV.2.2
  let A := MvPolynomial (Fin m) Ω ⧸ vanishingIdeal Ω V
  have hfin : Algebra.trdeg Ω A < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  let e : ℕ := (Algebra.trdeg Ω A).toNat
  have hcard : Algebra.trdeg Ω A = (e : Cardinal) :=
    (Cardinal.toNat_eq_iff_of_lt_aleph0 e hfin).mp rfl
  refine ⟨e, ?_⟩
  change ringKrullDim A = (e : WithBot ℕ∞)
  rw [ringKrullDim_eq_trdeg_of_fg (F := Ω) (A := A) e]
  exact hcard

/-- Hypersurface Bezout for an irreducible set, including the case `f = 0` on `V`. -/
theorem deg_inter_hypersurface_le_of_irred {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V)
    (f : MvPolynomial (Fin m) Ω) (hf : f ≠ 0) :
    deg (V ∩ {x | eval x f = 0}) ≤ f.totalDegree * degIrr V := by
  classical
  have hZf : {x : Fin m → Ω | eval x f = 0} = zeroLocus Ω (Ideal.span {f}) := by
    rw [zeroLocus_span]; ext x; simp [MvPolynomial.coe_aeval_eq_eval]
  by_cases hvan : ∀ x ∈ V, eval x f = 0
  · have hVeq : V ∩ {x | eval x f = 0} = V :=
      Set.inter_eq_left.mpr (fun x hx => hvan x hx)
    rw [hVeq, deg_eq_degIrr hV]
    have h1 : 1 ≤ f.totalDegree := by
      by_contra h0
      push Not at h0
      have hC : f = MvPolynomial.C (f.coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp (by omega)
      obtain ⟨x, hx⟩ := hV.2.1
      have := hvan x hx
      rw [hC, eval_C] at this
      exact hf (by rw [hC, this, map_zero])
    calc degIrr V = 1 * degIrr V := (one_mul _).symm
      _ ≤ f.totalDegree * degIrr V := by
        gcongr
        exact_mod_cast h1
  · push Not at hvan
    obtain ⟨e, he⟩ := exists_dim_eq hV
    have h := (components_inter_hypersurface hV f hvan he).2
    rw [hZf]
    unfold deg
    exact h

/-- Hypersurface Bezout for closed sets: `deg (Z ∩ Z(f)) ≤ deg f · deg Z` for `f ≠ 0`. -/
theorem deg_inter_hypersurface_le {Z : Set (Fin m → Ω)} (hZ : IsClosedOver Ω Ω Z)
    (f : MvPolynomial (Fin m) Ω) (hf : f ≠ 0) :
    deg (Z ∩ {x | eval x f = 0}) ≤ f.totalDegree * deg Z := by
  classical
  have hZf := isClosedOver_setOf_eval_eq_zero f
  have hZfin := (components_finite hZ).1
  let t : Set (Fin m → Ω) → Finset (Set (Fin m → Ω)) := fun C =>
    if h : IsClosedOver Ω Ω C then
      (components_finite (isClosedOver_inter h hZf)).1.toFinset else ∅
  have ht : ∀ C, (hC : IsClosedOver Ω Ω C) →
      t C = (components_finite (isClosedOver_inter hC hZf)).1.toFinset := by
    intro C hC
    change (if h : IsClosedOver Ω Ω C then _ else ∅) = _
    rw [dif_pos hC]
  have hsub : components (Z ∩ {x | eval x f = 0}) ⊆
      ((hZfin.toFinset.biUnion t : Finset _) : Set _) := by
    intro W hW
    obtain ⟨C, hC, hWC⟩ := exists_mem_components_superset hW.2.1 hZ (hW.1.trans
      Set.inter_subset_left)
    rw [Finset.coe_biUnion]
    refine Set.mem_iUnion₂.mpr ⟨C, hZfin.mem_toFinset.mpr hC, ?_⟩
    rw [ht C hC.2.1.1, Set.Finite.coe_toFinset]
    exact mem_components_of_subset hW (Set.subset_inter hWC (hW.1.trans Set.inter_subset_right))
      (Set.inter_subset_inter_left _ hC.1)
  refine (deg_le_sum_of_components_subset (isClosedOver_inter hZ hZf) _ hsub).trans ?_
  refine (sum_biUnion_le' _ _ _).trans ?_
  rw [deg_eq_sum hZ, Finset.mul_sum]
  refine Finset.sum_le_sum fun C hC => ?_
  have hCc := hZfin.mem_toFinset.mp hC
  rw [ht C hCc.2.1.1, ← deg_eq_sum (isClosedOver_inter hCc.2.1.1 hZf)]
  exact deg_inter_hypersurface_le_of_irred hCc.2.1 f hf

/-- Iterated hypersurface Bezout: `deg (Z ∩ Z(f_i, i ∈ ι)) ≤ (∏ deg f_i) · deg Z`. -/
theorem deg_inter_zeroSet_le {ι : Type*} [Fintype ι] {Z : Set (Fin m → Ω)}
    (hZ : IsClosedOver Ω Ω Z) (f : ι → MvPolynomial (Fin m) Ω) (hf : ∀ i, f i ≠ 0) :
    deg (Z ∩ {x | ∀ i, eval x (f i) = 0}) ≤ (∏ i, (f i).totalDegree : ℕ) * deg Z := by
  classical
  have key : ∀ s : Finset ι, IsClosedOver Ω Ω (Z ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) ∧
      deg (Z ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) ≤ (∏ i ∈ s, (f i).totalDegree : ℕ) * deg Z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h : Z ∩ {x : Fin m → Ω | ∀ i ∈ (∅ : Finset ι), eval x (f i) = 0} = Z := by
        ext x; simp
      rw [h]; simp [hZ]
    | insert a s ha ih =>
      have h : Z ∩ {x : Fin m → Ω | ∀ i ∈ insert a s, eval x (f i) = 0} =
          (Z ∩ {x | ∀ i ∈ s, eval x (f i) = 0}) ∩ {x | eval x (f a) = 0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_insert, forall_eq_or_imp]
        tauto
      rw [h]
      refine ⟨isClosedOver_inter ih.1 (isClosedOver_setOf_eval_eq_zero _), ?_⟩
      refine (deg_inter_hypersurface_le ih.1 (f a) (hf a)).trans ?_
      rw [Finset.prod_insert ha, Nat.cast_mul, mul_assoc]
      gcongr
      exact ih.2
  have h := (key Finset.univ).2
  have hset : Z ∩ {x : Fin m → Ω | ∀ i ∈ (Finset.univ : Finset ι), eval x (f i) = 0} =
      Z ∩ {x | ∀ i, eval x (f i) = 0} := by ext x; simp
  rw [hset] at h
  exact h

end Components

/-! ### 2. Products -/

section Products

variable {m n : ℕ}

/-- The first block of coordinates of a point of `Ω^(m+n)`. -/
def fstPt (z : Fin (m + n) → Ω) : Fin m → Ω := fun i => z (Fin.castAdd n i)

/-- The second block of coordinates of a point of `Ω^(m+n)`. -/
def sndPt (z : Fin (m + n) → Ω) : Fin n → Ω := fun j => z (Fin.natAdd m j)

/-- The product `X × Y ⊆ Ω^(m+n)` of `X ⊆ Ω^m` and `Y ⊆ Ω^n`. -/
def prodSet (X : Set (Fin m → Ω)) (Y : Set (Fin n → Ω)) : Set (Fin (m + n) → Ω) :=
  {z | fstPt z ∈ X ∧ sndPt z ∈ Y}

/-- Preimages of closed sets under polynomial maps are closed. -/
theorem isClosedOver_preimage_poly {k : ℕ} {Y : Set (Fin n → Ω)} (hY : IsClosedOver Ω Ω Y)
    (g : Fin n → MvPolynomial (Fin k) Ω) :
    IsClosedOver Ω Ω {x : Fin k → Ω | (fun j => eval x (g j)) ∈ Y} := by
  obtain ⟨J, rfl⟩ := hY
  refine ⟨Ideal.span (bind₁ g '' (J : Set (MvPolynomial (Fin n) Ω))), ?_⟩
  rw [zeroLocus_span]
  ext x
  simp only [Set.mem_setOf_eq, mem_zeroLocus_iff, Set.mem_image, SetLike.mem_coe,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, aeval_bind₁]
  simp [MvPolynomial.coe_aeval_eq_eval]

theorem isClosedOver_setOf_forall_eval {ι : Type*} (f : ι → MvPolynomial (Fin m) Ω) :
    IsClosedOver Ω Ω {x : Fin m → Ω | ∀ i, eval x (f i) = 0} := by
  refine ⟨Ideal.span (Set.range f), ?_⟩
  rw [zeroLocus_span]
  ext x
  simp [MvPolynomial.coe_aeval_eq_eval]

@[simp] theorem fstPt_append (x : Fin m → Ω) (y : Fin n → Ω) : fstPt (Fin.append x y) = x := by
  funext i; simp [fstPt]

@[simp] theorem sndPt_append (x : Fin m → Ω) (y : Fin n → Ω) : sndPt (Fin.append x y) = y := by
  funext i; simp [sndPt]

theorem append_fstPt_sndPt (z : Fin (m + n) → Ω) : Fin.append (fstPt z) (sndPt z) = z := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [fstPt]
  · simp [sndPt]

theorem isClosedOver_prodSet {X : Set (Fin m → Ω)} {Y : Set (Fin n → Ω)}
    (hX : IsClosedOver Ω Ω X) (hY : IsClosedOver Ω Ω Y) : IsClosedOver Ω Ω (prodSet X Y) := by
  have h1 := isClosedOver_preimage_poly hX (fun i => (MvPolynomial.X (Fin.castAdd n i) :
    MvPolynomial (Fin (m + n)) Ω))
  have h2 := isClosedOver_preimage_poly hY (fun j => (MvPolynomial.X (Fin.natAdd m j) :
    MvPolynomial (Fin (m + n)) Ω))
  convert isClosedOver_inter h1 h2 using 1
  ext z
  simp [prodSet]
  exact Iff.rfl

theorem eval_bind₁' {k l : ℕ} (x : Fin k → Ω) (φ : Fin l → MvPolynomial (Fin k) Ω)
    (f : MvPolynomial (Fin l) Ω) : eval x (bind₁ φ f) = eval (fun i => eval x (φ i)) f := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using aeval_bind₁ x φ f

theorem aeval_eq_eval' {k : ℕ} (x : Fin k → Ω) (p : MvPolynomial (Fin k) Ω) :
    aeval x p = eval x p := by
  simp [MvPolynomial.coe_aeval_eq_eval]

theorem isClosedOver_append_fst (f : MvPolynomial (Fin (m + n)) Ω) (S : Set (Fin n → Ω)) :
    IsClosedOver Ω Ω {c : Fin m → Ω | ∀ d ∈ S, eval (Fin.append c d) f = 0} := by
  let φ : S → Fin (m + n) → MvPolynomial (Fin m) Ω := fun d =>
    Fin.append (fun i => MvPolynomial.X i) (fun j => MvPolynomial.C (d.1 j))
  convert isClosedOver_setOf_forall_eval (fun d : S => bind₁ (φ d) f) using 1
  ext c
  simp only [Set.mem_setOf_eq, eval_bind₁', Subtype.forall]
  have h : ∀ d : Fin n → Ω, (fun i => eval c (Fin.append (fun i => MvPolynomial.X i)
      (fun j => MvPolynomial.C (d j)) i)) = Fin.append c d := by
    intro d
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  simp only [φ, h]

theorem isClosedOver_append_snd (f : MvPolynomial (Fin (m + n)) Ω) (S : Set (Fin m → Ω)) :
    IsClosedOver Ω Ω {d : Fin n → Ω | ∀ c ∈ S, eval (Fin.append c d) f = 0} := by
  let φ : S → Fin (m + n) → MvPolynomial (Fin n) Ω := fun c =>
    Fin.append (fun i => MvPolynomial.C (c.1 i)) (fun j => MvPolynomial.X j)
  convert isClosedOver_setOf_forall_eval (fun c : S => bind₁ (φ c) f) using 1
  ext d
  simp only [Set.mem_setOf_eq, eval_bind₁', Subtype.forall]
  have h : ∀ c : Fin m → Ω, (fun i => eval d (Fin.append (fun i => MvPolynomial.C (c i))
      (fun j => MvPolynomial.X j) i)) = Fin.append c d := by
    intro c
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  simp only [φ, h]

/-- The product of two irreducible sets is irreducible. -/
theorem isIrredOver_prodSet {C : Set (Fin m → Ω)} {D : Set (Fin n → Ω)}
    (hC : IsIrredOver Ω Ω C) (hD : IsIrredOver Ω Ω D) : IsIrredOver Ω Ω (prodSet C D) := by
  classical
  obtain ⟨c0, hc0⟩ := hC.2.1
  obtain ⟨d0, hd0⟩ := hD.2.1
  have hpt : ∀ c ∈ C, ∀ d ∈ D, Fin.append c d ∈ prodSet C D := fun c hc d hd =>
    ⟨by simpa using hc, by simpa using hd⟩
  refine ⟨isClosedOver_prodSet hC.1 hD.1, ⟨_, hpt c0 hc0 d0 hd0⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin (m + n)) Ω) ∈ vanishingIdeal Ω (prodSet C D) :=
      htop ▸ Submodule.mem_top
    have := h1 _ (hpt c0 hc0 d0 hd0)
    simp at this
  · intro f g hfg
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hf, hg⟩ := hne
    have hfg' : ∀ c ∈ C, ∀ d ∈ D,
        eval (Fin.append c d) f = 0 ∨ eval (Fin.append c d) g = 0 := by
      intro c hc d hd
      have := hfg _ (hpt c hc d hd)
      rw [aeval_eq_eval', map_mul] at this
      exact mul_eq_zero.mp this
    have hcov : C ⊆ {c | ∀ d ∈ D, eval (Fin.append c d) f = 0} ∪
        {c | ∀ d ∈ D, eval (Fin.append c d) g = 0} := by
      intro c hc
      have hD' : D ⊆ {d | ∀ c' ∈ ({c} : Set (Fin m → Ω)), eval (Fin.append c' d) f = 0} ∪
          {d | ∀ c' ∈ ({c} : Set (Fin m → Ω)), eval (Fin.append c' d) g = 0} := by
        intro d hd
        rcases hfg' c hc d hd with h | h
        · left; intro c' hc'; rw [Set.mem_singleton_iff.mp hc']; exact h
        · right; intro c' hc'; rw [Set.mem_singleton_iff.mp hc']; exact h
      rcases subset_or_subset_of_isIrredOver hD (isClosedOver_append_snd f _)
        (isClosedOver_append_snd g _) hD' with h | h
      · exact Or.inl fun d hd => h hd c rfl
      · exact Or.inr fun d hd => h hd c rfl
    have hvan : ∀ p : MvPolynomial (Fin (m + n)) Ω,
        C ⊆ {c | ∀ d ∈ D, eval (Fin.append c d) p = 0} → p ∈ vanishingIdeal Ω (prodSet C D) := by
      intro p hp z hz
      rw [aeval_eq_eval', ← append_fstPt_sndPt z]
      exact hp hz.1 _ hz.2
    rcases subset_or_subset_of_isIrredOver hC (isClosedOver_append_fst f D)
      (isClosedOver_append_fst g D) hcov with h | h
    · exact hf (hvan f h)
    · exact hg (hvan g h)

/-- First differences of a sequence: `dfirst a 0 = a 0`, `dfirst a (i+1) = a (i+1) - a i`. -/
def dfirst (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | i + 1 => a (i + 1) - a i

/-! #### Hilbert functions as dimensions of spaces of functions -/

section LinAlg

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrank_map_eq_of_ker_eq {N₁ N₂ : Type*} [AddCommGroup N₁] [Module K N₁]
    [AddCommGroup N₂] [Module K N₂] (f : V →ₗ[K] N₁) (g : V →ₗ[K] N₂)
    (h : LinearMap.ker f = LinearMap.ker g) (S : Submodule K V) [Module.Finite K S] :
    Module.finrank K (S.map f) = Module.finrank K (S.map g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  have h2 := LinearMap.finrank_range_add_finrank_ker (g.domRestrict S)
  rw [LinearMap.range_domRestrict] at h1 h2
  rw [LinearMap.ker_domRestrict, h] at h1
  rw [LinearMap.ker_domRestrict] at h2
  omega

/-- A complement of `A` inside `B ⊇ A`. -/
theorem exists_sup_eq_finrank (A B : Submodule K V) (hAB : A ≤ B) [FiniteDimensional K B] :
    ∃ G : Submodule K V, A ⊔ G = B ∧ Module.finrank K G = Module.finrank K B -
      Module.finrank K A := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (Submodule.comap B.subtype A)
  refine ⟨q.map B.subtype, ?_, ?_⟩
  · have h1 : (Submodule.comap B.subtype A ⊔ q).map B.subtype = B := by
      rw [hq.sup_eq_top, Submodule.map_subtype_top]
    rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.mpr hAB] at h1
    exact h1
  · have h2 := Submodule.finrank_add_eq_of_isCompl hq
    have h3 : Module.finrank K (Submodule.comap B.subtype A) = Module.finrank K A :=
      (Submodule.comapSubtypeEquivOfLe hAB).finrank_eq
    rw [Submodule.finrank_map_subtype_eq]
    omega

/-- `dim (M · N) ≤ dim M · dim N` for subspaces of a commutative algebra. -/
theorem finrank_mul_le {R : Type*} [CommRing R] [Algebra K R] (M N : Submodule K R)
    [FiniteDimensional K M] [FiniteDimensional K N] :
    FiniteDimensional K ↥(M * N) ∧
      Module.finrank K ↥(M * N) ≤ Module.finrank K M * Module.finrank K N := by
  classical
  let bM := Module.finBasis K M
  let bN := Module.finBasis K N
  let S : Finset R := Finset.univ.image fun p : Fin (Module.finrank K M) ×
    Fin (Module.finrank K N) => (bM p.1 : R) * (bN p.2 : R)
  have hspan : ∀ (P : Submodule K R) [FiniteDimensional K P] (b : Module.Basis
      (Fin (Module.finrank K P)) K P), P = Submodule.span K (Set.range fun i => (b i : R)) := by
    intro P _ b
    have h := congrArg (Submodule.map P.subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h
    exact h.symm
  have hle : M * N ≤ Submodule.span K (S : Set R) := by
    rw [hspan M bM, hspan N bN, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  refine (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card S).trans ?_)
  refine Finset.card_image_le.trans ?_
  simp

end LinAlg

section HF

variable {m n : ℕ}

/-- Restriction of polynomials to functions on `Z`. -/
noncomputable def restrictFun (Z : Set (Fin m → Ω)) :
    MvPolynomial (Fin m) Ω →ₗ[Ω] (Z → Ω) :=
  LinearMap.pi fun z : Z => (aeval z.1 : MvPolynomial (Fin m) Ω →ₐ[Ω] Ω).toLinearMap

@[simp] theorem restrictFun_apply (Z : Set (Fin m → Ω)) (p : MvPolynomial (Fin m) Ω) (z : Z) :
    restrictFun Z p z = eval z.1 p := by
  simp [restrictFun, MvPolynomial.coe_aeval_eq_eval]

/-- `F_H(Z)`: the restrictions to `Z` of the polynomials of degree at most `H`. -/
noncomputable def funSpace (Z : Set (Fin m → Ω)) (H : ℕ) : Submodule Ω (Z → Ω) :=
  (restrictTotalDegree (Fin m) Ω H).map (restrictFun Z)

instance (Z : Set (Fin m → Ω)) (H : ℕ) : FiniteDimensional Ω (funSpace Z H) := by
  unfold funSpace; infer_instance

theorem HF_eq_finrank (Z : Set (Fin m → Ω)) (H : ℕ) :
    HF Ω Z H = Module.finrank Ω (funSpace Z H) := by
  unfold HF funSpace
  apply finrank_map_eq_of_ker_eq
  ext p
  simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, mem_vanishingIdeal_iff]
  constructor
  · intro hp
    funext z
    rw [restrictFun_apply, Pi.zero_apply, ← MvPolynomial.coe_aeval_eq_eval]
    exact hp z.1 z.2
  · intro hp x hx
    have := congrFun hp ⟨x, hx⟩
    rw [restrictFun_apply, Pi.zero_apply] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this

theorem mem_funSpace {Z : Set (Fin m → Ω)} {H : ℕ} {p : MvPolynomial (Fin m) Ω}
    (hp : p.totalDegree ≤ H) : restrictFun Z p ∈ funSpace Z H :=
  Submodule.mem_map_of_mem ((mem_restrictTotalDegree _ _ _).mpr hp)

theorem funSpace_mono (Z : Set (Fin m → Ω)) {i j : ℕ} (h : i ≤ j) :
    funSpace Z i ≤ funSpace Z j := by
  rintro _ ⟨p, hp, rfl⟩
  exact mem_funSpace ((((mem_restrictTotalDegree _ _ _).mp hp)).trans h)

variable (C : Set (Fin m → Ω)) (D : Set (Fin n → Ω))

/-- Pull back functions on `C` to functions on `C × D`. -/
noncomputable def liftFst : (C → Ω) →ₗ[Ω] (prodSet C D → Ω) :=
  LinearMap.funLeft Ω Ω (fun z : prodSet C D => (⟨fstPt z.1, z.2.1⟩ : C))

/-- Pull back functions on `D` to functions on `C × D`. -/
noncomputable def liftSnd : (D → Ω) →ₗ[Ω] (prodSet C D → Ω) :=
  LinearMap.funLeft Ω Ω (fun z : prodSet C D => (⟨sndPt z.1, z.2.2⟩ : D))

variable {C D}

theorem restrictFun_rename_castAdd (p : MvPolynomial (Fin m) Ω) :
    restrictFun (prodSet C D) (rename (Fin.castAdd n) p) = liftFst C D (restrictFun C p) := by
  funext z
  simp only [restrictFun_apply, eval_rename, liftFst, LinearMap.funLeft_apply]
  rfl

theorem restrictFun_rename_natAdd (p : MvPolynomial (Fin n) Ω) :
    restrictFun (prodSet C D) (rename (Fin.natAdd m) p) = liftSnd C D (restrictFun D p) := by
  funext z
  simp only [restrictFun_apply, eval_rename, liftSnd, LinearMap.funLeft_apply]
  rfl

theorem append_mem_prodSet (c : C) (d : D) : Fin.append c.1 d.1 ∈ prodSet C D :=
  ⟨by simpa using c.2, by simpa using d.2⟩

theorem liftFst_apply_append (x : C → Ω) (c : C) (d : D) :
    liftFst C D x ⟨Fin.append c.1 d.1, append_mem_prodSet c d⟩ = x c := by
  simp only [liftFst, LinearMap.funLeft_apply]
  congr 1
  exact Subtype.ext (fstPt_append _ _)

theorem liftSnd_apply_append (x : D → Ω) (c : C) (d : D) :
    liftSnd C D x ⟨Fin.append c.1 d.1, append_mem_prodSet c d⟩ = x d := by
  simp only [liftSnd, LinearMap.funLeft_apply]
  congr 1
  exact Subtype.ext (sndPt_append _ _)

/-- The degree `≤ H` part on `C × D` lies in `∑_{i ≤ H} F_i(C) · F_{H-i}(D)`. -/
theorem funSpace_prodSet_le (H : ℕ) :
    funSpace (prodSet C D) H ≤ ⨆ i ∈ Finset.range (H + 1),
      (funSpace C i).map (liftFst C D) * (funSpace D (H - i)).map (liftSnd C D) := by
  classical
  rintro _ ⟨p, hp, rfl⟩
  rw [SetLike.mem_coe, mem_restrictTotalDegree] at hp
  rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsdeg : (s.sum fun _ e => e) ≤ H := (le_totalDegree hs).trans hp
  rw [← mul_one (p.coeff s), ← smul_eq_mul, ← smul_monomial, map_smul]
  refine Submodule.smul_mem _ _ ?_
  let d1 := ∑ i : Fin m, s (Fin.castAdd n i)
  let d2 := ∑ j : Fin n, s (Fin.natAdd m j)
  have hd : d1 + d2 = s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_add]
  let p1 : MvPolynomial (Fin m) Ω := ∏ i : Fin m, MvPolynomial.X i ^ s (Fin.castAdd n i)
  let p2 : MvPolynomial (Fin n) Ω := ∏ j : Fin n, MvPolynomial.X j ^ s (Fin.natAdd m j)
  have hp1 : p1.totalDegree ≤ d1 :=
    (totalDegree_finsetProd _ _).trans (by simp [d1])
  have hp2 : p2.totalDegree ≤ d2 :=
    (totalDegree_finsetProd _ _).trans (by simp [d2])
  have hsplit : restrictFun (prodSet C D) (monomial s 1) =
      liftFst C D (restrictFun C p1) * liftSnd C D (restrictFun D p2) := by
    rw [← restrictFun_rename_castAdd, ← restrictFun_rename_natAdd]
    funext z
    simp only [restrictFun_apply, Pi.mul_apply, map_mul, eval_monomial, one_mul, p1, p2,
      map_prod, map_pow, eval_rename, eval_X]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_add]
    rfl
  rw [hsplit]
  have hmem : liftFst C D (restrictFun C p1) * liftSnd C D (restrictFun D p2) ∈
      (funSpace C d1).map (liftFst C D) * (funSpace D (H - d1)).map (liftSnd C D) :=
    Submodule.mul_mem_mul (Submodule.mem_map_of_mem (mem_funSpace hp1))
      (Submodule.mem_map_of_mem (mem_funSpace (by omega)))
  exact (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (H + 1)) =>
    (funSpace C i).map (liftFst C D) * (funSpace D (H - i)).map (liftSnd C D)) d1
    (Finset.mem_range.mpr (by omega))) hmem

/-- Upper bound for the Hilbert function of a product. -/
theorem HF_prodSet_le (H : ℕ) :
    HF Ω (prodSet C D) H ≤
      ∑ i ∈ Finset.range (H + 1), dfirst (HF Ω C) i * HF Ω D (H - i) := by
  classical
  let M : ℕ → Submodule Ω (prodSet C D → Ω) := fun i => (funSpace C i).map (liftFst C D)
  let N : ℕ → Submodule Ω (prodSet C D → Ω) := fun j => (funSpace D j).map (liftSnd C D)
  let T : ℕ → Submodule Ω (prodSet C D → Ω) := fun k => ⨆ i ∈ Finset.range (k + 1), M i * N (H - i)
  have hMfd : ∀ i, FiniteDimensional Ω (M i) := fun i => by simp only [M]; infer_instance
  have hNfd : ∀ j, FiniteDimensional Ω (N j) := fun j => by simp only [N]; infer_instance
  have hNle : ∀ j, Module.finrank Ω (N j) ≤ HF Ω D j := fun j => by
    rw [HF_eq_finrank]; exact Submodule.finrank_map_le _ _
  have key : ∀ k, FiniteDimensional Ω (T k) ∧ Module.finrank Ω (T k) ≤
      ∑ i ∈ Finset.range (k + 1), dfirst (HF Ω C) i * HF Ω D (H - i) := by
    intro k
    induction k with
    | zero =>
      have hT : T 0 = M 0 * N H := by simp [T]
      obtain ⟨hfd, hle⟩ := finrank_mul_le (M 0) (N H)
      rw [hT]
      refine ⟨hfd, hle.trans ?_⟩
      rw [show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton]
      simp only [dfirst, Nat.sub_zero]
      refine Nat.mul_le_mul ?_ (hNle H)
      rw [HF_eq_finrank]; exact Submodule.finrank_map_le _ _
    | succ k ih =>
      obtain ⟨hTfd, hTle⟩ := ih
      obtain ⟨G, hGsup, hGrank⟩ := exists_sup_eq_finrank (funSpace C k) (funSpace C (k + 1))
        (funSpace_mono C (Nat.le_succ k))
      have hGfd : FiniteDimensional Ω G := by
        have : G ≤ funSpace C (k + 1) := hGsup ▸ le_sup_right
        exact Submodule.finiteDimensional_of_le this
      let G' := G.map (liftFst C D)
      have hT : T (k + 1) = M (k + 1) * N (H - (k + 1)) ⊔ T k := by
        simp only [T]
        rw [Finset.range_add_one (n := k + 1), Finset.iSup_insert]
      have hMk : M (k + 1) = M k ⊔ G' := by
        simp only [M, G']
        rw [← Submodule.map_sup, hGsup]
      have hle : T (k + 1) ≤ T k ⊔ G' * N (H - (k + 1)) := by
        rw [hT, hMk, Submodule.sup_mul]
        refine sup_le (sup_le ?_ le_sup_right) le_sup_left
        refine le_trans ?_ le_sup_left
        refine le_trans ?_ (le_iSup₂ (f := fun i (_ : i ∈ Finset.range (k + 1)) =>
          M i * N (H - i)) k (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        refine Submodule.mul_le.mpr fun x hx y hy => Submodule.mul_mem_mul hx ?_
        simp only [N] at hy ⊢
        exact Submodule.map_mono (funSpace_mono D (by omega)) hy
      obtain ⟨hGNfd, hGNle⟩ := finrank_mul_le G' (N (H - (k + 1)))
      have hsupfd : FiniteDimensional Ω ↥(T k ⊔ G' * N (H - (k + 1))) := inferInstance
      refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
      refine (Submodule.finrank_mono hle).trans ?_
      refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
      rw [Finset.sum_range_succ]
      refine add_le_add hTle (hGNle.trans ?_)
      have hG'le : Module.finrank Ω G' ≤ Module.finrank Ω G := Submodule.finrank_map_le _ _
      have hdf : dfirst (HF Ω C) (k + 1) = Module.finrank Ω G := by
        simp only [dfirst, HF_eq_finrank, hGrank]
      rw [hdf]
      exact Nat.mul_le_mul hG'le (hNle _)
  obtain ⟨hfd, hle⟩ := key H
  rw [HF_eq_finrank]
  exact (Submodule.finrank_mono (funSpace_prodSet_le H)).trans hle

/-- Lower bound for the Hilbert function of a product. -/
theorem HF_prodSet_ge (H : ℕ) :
    HF Ω C H * HF Ω D H ≤ HF Ω (prodSet C D) (2 * H) := by
  classical
  rw [HF_eq_finrank, HF_eq_finrank, HF_eq_finrank]
  let u := Module.finBasis Ω (funSpace C H)
  let v := Module.finBasis Ω (funSpace D H)
  let w : Fin (Module.finrank Ω (funSpace C H)) × Fin (Module.finrank Ω (funSpace D H)) →
      (prodSet C D → Ω) := fun kl => liftFst C D (u kl.1) * liftSnd C D (v kl.2)
  have hmem : ∀ kl, w kl ∈ funSpace (prodSet C D) (2 * H) := by
    intro kl
    obtain ⟨p, hp, hpu⟩ := Submodule.mem_map.mp (u kl.1).2
    obtain ⟨q, hq, hqv⟩ := Submodule.mem_map.mp (v kl.2).2
    rw [mem_restrictTotalDegree] at hp hq
    have hw : w kl = restrictFun (prodSet C D)
        (rename (Fin.castAdd n) p * rename (Fin.natAdd m) q) := by
      show liftFst C D (u kl.1 : C → Ω) * liftSnd C D (v kl.2 : D → Ω) = _
      rw [← hpu, ← hqv, ← restrictFun_rename_castAdd, ← restrictFun_rename_natAdd]
      funext z
      simp only [Pi.mul_apply, restrictFun_apply, map_mul]
    rw [hw]
    refine mem_funSpace ((totalDegree_mul _ _).trans ?_)
    have := totalDegree_rename_le (Fin.castAdd n) p
    have := totalDegree_rename_le (Fin.natAdd m) q
    omega
  have hu : LinearIndependent Ω ((funSpace C H).subtype ∘ u) :=
    u.linearIndependent.map' (funSpace C H).subtype (Submodule.ker_subtype _)
  have hv : LinearIndependent Ω ((funSpace D H).subtype ∘ v) :=
    v.linearIndependent.map' (funSpace D H).subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent Ω w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg kl
    have hpt : ∀ (c : C) (d : D), ∑ l, (∑ k, g (k, l) * (u k : C → Ω) c) * (v l : D → Ω) d = 0 := by
      intro c d
      have := congrFun hg ⟨Fin.append c.1 d.1, append_mem_prodSet c d⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, Pi.mul_apply,
        liftFst_apply_append, liftSnd_apply_append] at this
      rw [← this, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hA : ∀ (c : C) (l : Fin (Module.finrank Ω (funSpace D H))),
        ∑ k, g (k, l) * (u k : C → Ω) c = 0 := by
      intro c
      refine Fintype.linearIndependent_iff.mp hv _ ?_
      funext d
      simpa [Finset.sum_apply] using hpt c d
    have hB : ∀ l k, g (k, l) = 0 := by
      intro l
      refine Fintype.linearIndependent_iff.mp hu _ ?_
      funext c
      simpa [Finset.sum_apply] using hA c l
    exact hB kl.2 kl.1
  let w' : _ → funSpace (prodSet C D) (2 * H) := fun kl => ⟨w kl, hmem kl⟩
  have hli' : LinearIndependent Ω w' :=
    LinearIndependent.of_comp (funSpace (prodSet C D) (2 * H)).subtype hli
  have := hli'.fintype_card_le_finrank
  simpa using this

end HF

/-! #### Asymptotics of the convolution bound -/

section Asymptotics

open PowerSeries

/-- `(k + H).choose k * k! / H^k → 1`. -/
theorem tendsto_choose_mul_factorial_div_pow (k : ℕ) :
    Tendsto (fun H : ℕ => ((k + H).choose k : ℝ) * k.factorial / (H : ℝ) ^ k) atTop
      (nhds 1) := by
  have hz : ∀ᶠ x : ℕ in atTop, ((x : ℝ) ^ k / k.factorial) ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun n hn => div_ne_zero (pow_ne_zero _ (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)) (by exact_mod_cast k.factorial_ne_zero)⟩
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp (isEquivalent_choose k)
  rw [← tendsto_add_atTop_iff_nat k] at h1
  have h2 : Tendsto (fun H : ℕ => ((1 : ℝ) + k / H) ^ k) atTop (nhds 1) := by
    have : Tendsto (fun H : ℕ => (1 : ℝ) + k / H) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    rw [add_zero] at this
    simpa using this.pow k
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with H hH
  have hH0 : (H : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hHk : ((H : ℝ) + k) ≠ 0 := by positivity
  simp only [Pi.div_apply, Nat.cast_add, add_comm k H]
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [show (1 : ℝ) + k / H = (H + k) / H by field_simp, div_pow]
  field_simp

/-- The coefficients of `(1 - X)^{-k}`. -/
noncomputable def gco (k t : ℕ) : ℝ := coeff t ((mk 1 : ℝ⟦X⟧) ^ k)

theorem gco_succ (k t : ℕ) : gco (k + 1) t = ((k + t).choose k : ℝ) := by
  simp [gco, mk_one_pow_eq_mk_choose_add, coeff_mk]

theorem gco_nonneg (k t : ℕ) : 0 ≤ gco k t := by
  rcases k with _ | k
  · simp only [gco, pow_zero, PowerSeries.coeff_one]; split_ifs <;> norm_num
  · rw [gco_succ]; positivity

/-- Coefficientwise monotonicity of multiplication by a series with nonnegative coefficients. -/
theorem coeff_mul_le_coeff_mul {u v w : ℝ⟦X⟧} (huv : ∀ t, coeff t u ≤ coeff t v)
    (hw : ∀ t, 0 ≤ coeff t w) (H : ℕ) : coeff H (u * w) ≤ coeff H (v * w) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (huv p.1) (hw p.2)

/-- The convolution bound `(**)`. -/
theorem conv_le_binom (a b : ℕ → ℕ) (ha : Monotone a) (e f : ℕ) (α β K K' : ℝ)
    (hα : ∀ t, (a t : ℝ) ≤ α * ((e + t).choose e) + K')
    (hβ : ∀ t, (b t : ℝ) ≤ β * ((f + t).choose f) + K) (hβ0 : 0 ≤ β) (H : ℕ) :
    (∑ i ∈ Finset.range (H + 1), (dfirst a i * b (H - i) : ℕ) : ℝ) ≤
      β * (α * ((e + f + H).choose (e + f)) + K' * ((f + H).choose f)) + K * a H := by
  set G : ℝ⟦X⟧ := mk 1
  set DA : ℝ⟦X⟧ := mk fun i => (dfirst a i : ℝ)
  set A : ℝ⟦X⟧ := mk fun i => (a i : ℝ)
  have hDA0 : ∀ t, 0 ≤ coeff t DA := fun t => by simp [DA, coeff_mk]
  have hG0 : ∀ k t, 0 ≤ coeff t (G ^ k) := fun k t => gco_nonneg k t
  have hDAG : DA * G = A := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i DA * coeff j G)]
    simp only [DA, G, A, coeff_mk, Pi.one_apply, mul_one]
    induction n with
    | zero => simp [dfirst]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [dfirst]
      rw [Nat.cast_sub (ha (Nat.le_succ n))]
      ring
  have h1 : (∑ i ∈ Finset.range (H + 1), (dfirst a i * b (H - i) : ℕ) : ℝ) =
      coeff H (DA * mk fun i => (b i : ℝ)) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i DA * coeff j (mk fun i => (b i : ℝ)))]
    simp [DA, coeff_mk]
  have hB : ∀ t, coeff t (mk fun i => (b i : ℝ)) ≤ coeff t (PowerSeries.C β * G ^ (f + 1) + PowerSeries.C K * G) := by
    intro t
    simp only [coeff_mk, map_add, PowerSeries.coeff_C_mul, G]
    have := hβ t
    have h2 : coeff t ((mk 1 : ℝ⟦X⟧) ^ (f + 1)) = ((f + t).choose f : ℝ) := gco_succ f t
    rw [h2]
    simpa using this
  have hA : ∀ t, coeff t A ≤ coeff t (PowerSeries.C α * G ^ (e + 1) + PowerSeries.C K' * G) := by
    intro t
    simp only [A, coeff_mk, map_add, PowerSeries.coeff_C_mul, G]
    have h2 : coeff t ((mk 1 : ℝ⟦X⟧) ^ (e + 1)) = ((e + t).choose e : ℝ) := gco_succ e t
    rw [h2]
    simpa using hα t
  rw [h1]
  have s1 := coeff_mul_le_coeff_mul hB hDA0 H
  rw [mul_comm (mk fun i => (b i : ℝ)), mul_comm _ DA] at s1
  refine s1.trans ?_
  have heq : DA * (PowerSeries.C β * G ^ (f + 1) + PowerSeries.C K * G) = PowerSeries.C β * (A * G ^ f) + PowerSeries.C K * A := by
    rw [← hDAG]; ring
  rw [heq, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  have s2 := coeff_mul_le_coeff_mul hA (hG0 f) H
  have heq2 : (PowerSeries.C α * G ^ (e + 1) + PowerSeries.C K' * G) * G ^ f = PowerSeries.C α * G ^ (e + f + 1) + PowerSeries.C K' * G ^ (f + 1) := by
    ring
  rw [heq2, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at s2
  have h3 : coeff H (G ^ (e + f + 1)) = ((e + f + H).choose (e + f) : ℝ) := gco_succ (e + f) H
  have h4 : coeff H (G ^ (f + 1)) = ((f + H).choose f : ℝ) := gco_succ f H
  rw [h3, h4] at s2
  have h5 : coeff H A = (a H : ℝ) := by simp [A, coeff_mk]
  rw [h5]
  gcongr

/-- From `a(H) e!/H^e → δ` to a binomial bound valid for all `H`. -/
theorem seq_bound (a : ℕ → ℕ) (ha : Monotone a) (e : ℕ) (δ : ℝ)
    (h : Tendsto (fun H : ℕ => (a H : ℝ) * e.factorial / (H : ℝ) ^ e) atTop (nhds δ))
    (ε : ℝ) (hε : 0 < ε) :
    0 ≤ δ ∧ ∃ K : ℝ, 0 ≤ K ∧ (e = 0 → K = 0) ∧
      ∀ t, (a t : ℝ) ≤ (δ + ε) * ((e + t).choose e) + K := by
  have hδ : 0 ≤ δ := ge_of_tendsto' h fun H => by positivity
  refine ⟨hδ, ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine ⟨0, le_rfl, fun _ => rfl, fun t => ?_⟩
    have hmono : Monotone fun t => (a t : ℝ) := fun x y hxy => Nat.cast_le.mpr (ha hxy)
    have h' : Tendsto (fun t => (a t : ℝ)) atTop (nhds δ) := by simpa using h
    have := hmono.ge_of_tendsto h' t
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
    linarith
  · have hratio : Tendsto (fun H : ℕ => (a H : ℝ) / ((e + H).choose e)) atTop (nhds (δ / 1)) := by
      refine (h.div (tendsto_choose_mul_factorial_div_pow e) one_ne_zero).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with H hH
      have hH0 : (H : ℝ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : H ≠ 0))
      have hc : ((e + H).choose e : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have hf : (e.factorial : ℝ) ≠ 0 := by exact_mod_cast e.factorial_ne_zero
      simp only [Pi.div_apply]
      field_simp
    rw [div_one] at hratio
    have hev : ∀ᶠ H in atTop, (a H : ℝ) / ((e + H).choose e) < δ + ε :=
      hratio.eventually (gt_mem_nhds (by linarith))
    obtain ⟨T, hT⟩ := eventually_atTop.mp hev
    refine ⟨a T, by positivity, fun h0 => absurd h0 (by omega), fun t => ?_⟩
    have hc0 : (0 : ℝ) ≤ ((e + t).choose e : ℝ) := by positivity
    rcases le_or_gt T t with htT | htT
    · have h1 := hT t htT
      have hc : (0 : ℝ) < ((e + t).choose e : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      rw [div_lt_iff₀ hc] at h1
      have : (0 : ℝ) ≤ a T := by positivity
      linarith
    · have h1 : (a t : ℝ) ≤ a T := by exact_mod_cast ha htT.le
      have : 0 ≤ (δ + ε) * ((e + t).choose e : ℝ) := by positivity
      linarith

theorem tendsto_inv_pow_zero {e : ℕ} (he : e ≠ 0) :
    Tendsto (fun H : ℕ => 1 / (H : ℝ) ^ e) atTop (nhds 0) := by
  have h := (tendsto_pow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.inv_tendsto_atTop.congr' (Eventually.of_forall fun H => ?_)
  simp [Function.comp_def]

/-- The asymptotic convolution bound behind `degIrr_prodSet_le`. -/
theorem conv_bound (a b c : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b) (e f : ℕ) (δa δb : ℝ)
    (ha' : Tendsto (fun H : ℕ => (a H : ℝ) * e.factorial / (H : ℝ) ^ e) atTop (nhds δa))
    (hb' : Tendsto (fun H : ℕ => (b H : ℝ) * f.factorial / (H : ℝ) ^ f) atTop (nhds δb))
    (hc : ∀ H, c H ≤ ∑ i ∈ Finset.range (H + 1), dfirst a i * b (H - i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop,
      (c H : ℝ) * (e + f).factorial ≤ (δa * δb + ε) * (H : ℝ) ^ (e + f) := by
  intro ε hε
  have hδa : 0 ≤ δa := ge_of_tendsto' ha' fun H => by positivity
  have hδb : 0 ≤ δb := ge_of_tendsto' hb' fun H => by positivity
  set ε' : ℝ := min 1 (ε / (2 * (δa + δb + 1))) with hε'
  have hε'0 : 0 < ε' := lt_min one_pos (by positivity)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'2 : ε' * (δa + δb + 1) ≤ ε / 2 := by
    have := min_le_right 1 (ε / (2 * (δa + δb + 1)))
    rw [← hε'] at this
    calc ε' * (δa + δb + 1) ≤ ε / (2 * (δa + δb + 1)) * (δa + δb + 1) := by gcongr
      _ = ε / 2 := by field_simp
  obtain ⟨-, K', hK'0, hK'e, hK'⟩ := seq_bound a ha e δa ha' ε' hε'0
  obtain ⟨-, K, hK0, hKf, hK⟩ := seq_bound b hb f δb hb' ε' hε'0
  set α := δa + ε'
  set β := δb + ε'
  have hαβ : α * β ≤ δa * δb + ε / 2 := by
    have : α * β = δa * δb + ε' * (δa + δb + ε') := by ring
    rw [this]
    have : ε' * (δa + δb + ε') ≤ ε' * (δa + δb + 1) := by gcongr
    linarith
  -- the normalized bound tends to `α β`
  set k := e + f
  have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  let R : ℕ → ℝ := fun H =>
    (β * (α * ((k + H).choose k) + K' * ((f + H).choose f)) + K * a H) * k.factorial / (H : ℝ) ^ k
  have hT1 : Tendsto (fun H : ℕ => α * β * (((k + H).choose k : ℝ) * k.factorial / (H : ℝ) ^ k))
      atTop (nhds (α * β * 1)) := (tendsto_choose_mul_factorial_div_pow k).const_mul _
  have hT2 : Tendsto (fun H : ℕ => β * K' * k.factorial / f.factorial *
      ((((f + H).choose f : ℝ) * f.factorial / (H : ℝ) ^ f) * (1 / (H : ℝ) ^ e))) atTop
      (nhds 0) := by
    rcases Nat.eq_zero_or_pos e with he | he
    · simp [hK'e he]
    · have := ((tendsto_choose_mul_factorial_div_pow f).mul (tendsto_inv_pow_zero
        (by omega : e ≠ 0))).const_mul (β * K' * k.factorial / f.factorial)
      simpa using this
  have hT3 : Tendsto (fun H : ℕ => K * k.factorial / e.factorial *
      (((a H : ℝ) * e.factorial / (H : ℝ) ^ e) * (1 / (H : ℝ) ^ f))) atTop (nhds 0) := by
    rcases Nat.eq_zero_or_pos f with hf | hf
    · simp [hKf hf]
    · have := (ha'.mul (tendsto_inv_pow_zero (by omega : f ≠ 0))).const_mul
        (K * k.factorial / e.factorial)
      simpa using this
  have hR : Tendsto R atTop (nhds (α * β)) := by
    have := (hT1.add hT2).add hT3
    rw [mul_one, add_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
    have hef : (e.factorial : ℝ) ≠ 0 := by exact_mod_cast e.factorial_ne_zero
    have hff : (f.factorial : ℝ) ≠ 0 := by exact_mod_cast f.factorial_ne_zero
    simp only [R, k, pow_add]
    field_simp
  have hev : ∀ᶠ H in atTop, R H < δa * δb + ε :=
    hR.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with H hH hH1
  have hHk : (0 : ℝ) < (H : ℝ) ^ k := by
    have : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    positivity
  have hcb : (c H : ℝ) ≤ β * (α * ((k + H).choose k) + K' * ((f + H).choose f)) + K * a H := by
    have h1 : (c H : ℝ) ≤ (∑ i ∈ Finset.range (H + 1), (dfirst a i * b (H - i) : ℕ) : ℝ) := by
      exact_mod_cast hc H
    exact h1.trans (conv_le_binom a b ha e f α β K K' hK' hK (by positivity) H)
  have : (c H : ℝ) * k.factorial / (H : ℝ) ^ k ≤ R H := by
    simp only [R]
    gcongr
  rw [div_le_iff₀ hHk] at this
  calc (c H : ℝ) * k.factorial ≤ R H * (H : ℝ) ^ k := this
    _ ≤ (δa * δb + ε) * (H : ℝ) ^ k := by gcongr

end Asymptotics

theorem HF_mono (Z : Set (Fin m → Ω)) : Monotone (HF Ω Z) := fun i j h => by
  rw [HF_eq_finrank, HF_eq_finrank]
  exact Submodule.finrank_mono (funSpace_mono Z h)

/-- A sequence with `u(H)/H^d → L > 0` and `u(H) = O(H^k)` has `d ≤ k`. -/
theorem exponent_le_of_bound (u : ℕ → ℝ) (d k : ℕ) (L : ℝ) (hL : 0 < L)
    (hu : Tendsto (fun H : ℕ => u H / (H : ℝ) ^ d) atTop (nhds L)) (M : ℝ)
    (hM : ∀ᶠ H : ℕ in atTop, u H ≤ M * (H : ℝ) ^ k) : d ≤ k := by
  by_contra hdk
  push Not at hdk
  have h0 : Tendsto (fun H : ℕ => M * (1 / (H : ℝ) ^ (d - k))) atTop (nhds (M * 0)) :=
    (tendsto_inv_pow_zero (by omega)).const_mul M
  rw [mul_zero] at h0
  have hle : ∀ᶠ H in atTop, u H / (H : ℝ) ^ d ≤ M * (1 / (H : ℝ) ^ (d - k)) := by
    filter_upwards [hM, eventually_ge_atTop 1] with H hH hH1
    have hpos : (0 : ℝ) < H := by exact_mod_cast hH1
    have hd : (H : ℝ) ^ d = (H : ℝ) ^ k * (H : ℝ) ^ (d - k) := by
      rw [← pow_add]; congr 1; omega
    rw [div_le_iff₀ (by positivity), hd]
    calc u H ≤ M * (H : ℝ) ^ k := hH
      _ = M * (1 / (H : ℝ) ^ (d - k)) * ((H : ℝ) ^ k * (H : ℝ) ^ (d - k)) := by
        field_simp
  have := le_of_tendsto_of_tendsto hu h0 hle
  linarith

/-- A sequence with `u(H)/H^d` convergent and `u(2H) ≥ c H^k`, `c > 0`, has `k ≤ d`. -/
theorem le_exponent_of_bound (u : ℕ → ℝ) (d k : ℕ) (L : ℝ)
    (hu : Tendsto (fun H : ℕ => u H / (H : ℝ) ^ d) atTop (nhds L)) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ᶠ H : ℕ in atTop, c * (H : ℝ) ^ k ≤ u (2 * H)) : k ≤ d := by
  by_contra hkd
  push Not at hkd
  have h2 : Tendsto (fun H : ℕ => 2 * H) atTop atTop :=
    tendsto_atTop_mono (fun H => show H ≤ 2 * H by omega) tendsto_id
  have hu2 := hu.comp h2
  have hb : ∀ᶠ H in atTop, u (2 * H) / ((2 * H : ℕ) : ℝ) ^ d ≤ L + 1 :=
    hu2.eventually (Iic_mem_nhds (by linarith))
  have hbig : ∀ᶠ H : ℕ in atTop, (L + 1) * 2 ^ d / c < (H : ℝ) ^ (k - d) :=
    ((tendsto_pow_atTop (by omega : k - d ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_gt_atTop _)
  obtain ⟨H, ⟨⟨hH1, hH2⟩, hH3⟩, hH4⟩ :=
    (((hb.and hlow).and hbig).and (eventually_ge_atTop 1)).exists
  have hpos : (0 : ℝ) < H := by exact_mod_cast hH4
  have h2H : ((2 * H : ℕ) : ℝ) ^ d = 2 ^ d * (H : ℝ) ^ d := by push_cast; ring
  rw [h2H, div_le_iff₀ (by positivity)] at hH1
  have hk : (H : ℝ) ^ k = (H : ℝ) ^ (k - d) * (H : ℝ) ^ d := by
    rw [← pow_add]; congr 1; omega
  rw [div_lt_iff₀ hc] at hH3
  have hHd : (0 : ℝ) < (H : ℝ) ^ d := by positivity
  have : (L + 1) * 2 ^ d * (H : ℝ) ^ d < c * (H : ℝ) ^ k := by
    rw [hk]
    calc (L + 1) * 2 ^ d * (H : ℝ) ^ d < (H : ℝ) ^ (k - d) * c * (H : ℝ) ^ d := by gcongr
      _ = c * ((H : ℝ) ^ (k - d) * (H : ℝ) ^ d) := by ring
  nlinarith

theorem one_le_toNat_degIrr {V : Set (Fin m → Ω)} (hV : IsIrredOver Ω Ω V) :
    (1 : ℝ) ≤ ((degIrr V).toNat : ℝ) := by
  obtain ⟨h1, hne⟩ := one_le_degIrr hV
  have : 1 ≤ (degIrr V).toNat := by
    rw [← ENat.natCast_toNat hne] at h1
    exact_mod_cast h1
  exact_mod_cast this

/-- `dim (C × D) = dim C + dim D` for irreducible `C`, `D`. -/
theorem dim_prodSet {C : Set (Fin m → Ω)} {D : Set (Fin n → Ω)}
    (hC : IsIrredOver Ω Ω C) (hD : IsIrredOver Ω Ω D) {e f : ℕ} (he : dim C = e)
    (hf : dim D = f) : dim (prodSet C D) = ((e + f : ℕ) : WithBot ℕ∞) := by
  have hP := isIrredOver_prodSet hC hD
  obtain ⟨d, hd⟩ := exists_dim_eq hP
  obtain ⟨-, hCt⟩ := tendsto_HF_degIrr hC he
  obtain ⟨-, hDt⟩ := tendsto_HF_degIrr hD hf
  obtain ⟨-, hPt⟩ := tendsto_HF_degIrr hP hd
  have hCL := one_le_toNat_degIrr hC
  have hDL := one_le_toNat_degIrr hD
  have hPL := one_le_toNat_degIrr hP
  set δa : ℝ := ((degIrr C).toNat : ℝ)
  set δb : ℝ := ((degIrr D).toNat : ℝ)
  have hdf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hkf : (0 : ℝ) < (e + f).factorial := by exact_mod_cast (e + f).factorial_pos
  have hd1 : d ≤ e + f := by
    have hb := conv_bound (HF Ω C) (HF Ω D) (HF Ω (prodSet C D)) (HF_mono C) (HF_mono D) e f
      δa δb hCt hDt HF_prodSet_le 1 one_pos
    refine exponent_le_of_bound (fun H => (HF Ω (prodSet C D) H : ℝ) * d.factorial) d (e + f)
      _ (by linarith) hPt ((δa * δb + 1) * d.factorial / (e + f).factorial) ?_
    filter_upwards [hb] with H hH
    rw [div_mul_eq_mul_div, le_div_iff₀ hkf]
    calc (HF Ω (prodSet C D) H : ℝ) * d.factorial * (e + f).factorial
        = ((HF Ω (prodSet C D) H : ℝ) * (e + f).factorial) * d.factorial := by ring
      _ ≤ ((δa * δb + 1) * (H : ℝ) ^ (e + f)) * d.factorial := by gcongr
      _ = (δa * δb + 1) * d.factorial * (H : ℝ) ^ (e + f) := by ring
  have hd2 : e + f ≤ d := by
    have hCev : ∀ᶠ H : ℕ in atTop, (1 / 2 : ℝ) < (HF Ω C H : ℝ) * e.factorial / (H : ℝ) ^ e :=
      hCt.eventually (lt_mem_nhds (by linarith))
    have hDev : ∀ᶠ H : ℕ in atTop, (1 / 2 : ℝ) < (HF Ω D H : ℝ) * f.factorial / (H : ℝ) ^ f :=
      hDt.eventually (lt_mem_nhds (by linarith))
    have hef : (0 : ℝ) < e.factorial := by exact_mod_cast e.factorial_pos
    have hff : (0 : ℝ) < f.factorial := by exact_mod_cast f.factorial_pos
    refine le_exponent_of_bound (fun H => (HF Ω (prodSet C D) H : ℝ) * d.factorial) d (e + f)
      _ hPt (d.factorial / (4 * e.factorial * f.factorial)) (by positivity) ?_
    filter_upwards [hCev, hDev, eventually_ge_atTop 1] with H hH1 hH2 hH3
    have hpos : (0 : ℝ) < H := by exact_mod_cast hH3
    rw [lt_div_iff₀ (by positivity)] at hH1 hH2
    have hprod : (HF Ω C H : ℝ) * HF Ω D H ≤ HF Ω (prodSet C D) (2 * H) := by
      have h := HF_prodSet_ge (C := C) (D := D) H
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr h
    have hC0 : (0 : ℝ) ≤ HF Ω C H := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ HF Ω D H := Nat.cast_nonneg _
    have key : (H : ℝ) ^ (e + f) ≤ 4 * e.factorial * f.factorial * ((HF Ω C H : ℝ) * HF Ω D H) := by
      rw [pow_add]
      have hm := mul_le_mul hH1.le hH2.le (by positivity) (by positivity)
      linarith [hm]
    show d.factorial / (4 * e.factorial * f.factorial) * (H : ℝ) ^ (e + f) ≤
      (HF Ω (prodSet C D) (2 * H) : ℝ) * d.factorial
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (d.factorial : ℝ) * (H : ℝ) ^ (e + f)
        ≤ d.factorial * (4 * e.factorial * f.factorial * ((HF Ω C H : ℝ) * HF Ω D H)) := by
          gcongr
      _ ≤ d.factorial * (4 * e.factorial * f.factorial * (HF Ω (prodSet C D) (2 * H) : ℝ)) := by
          gcongr
      _ = _ := by ring
  rw [hd, show d = e + f by omega]

/-- `degIrr (C × D) ≤ degIrr C · degIrr D` for irreducible `C`, `D`. -/
theorem degIrr_prodSet_le {C : Set (Fin m → Ω)} {D : Set (Fin n → Ω)}
    (hC : IsIrredOver Ω Ω C) (hD : IsIrredOver Ω Ω D) :
    degIrr (prodSet C D) ≤ degIrr C * degIrr D := by
  obtain ⟨e, he⟩ := exists_dim_eq hC
  obtain ⟨f, hf⟩ := exists_dim_eq hD
  obtain ⟨hCne, hCt⟩ := tendsto_HF_degIrr hC he
  obtain ⟨hDne, hDt⟩ := tendsto_HF_degIrr hD hf
  have hb := conv_bound (HF Ω C) (HF Ω D) (HF Ω (prodSet C D)) (HF_mono C) (HF_mono D) e f
    _ _ hCt hDt HF_prodSet_le
  have hdim := dim_prodSet hC hD he hf
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, δ = (degIrr C).toNat * (degIrr D).toNat := ⟨_, rfl⟩
  have hδC : degIrr C * degIrr D = (δ : ℕ∞) := by
    rw [hδ, Nat.cast_mul, ENat.natCast_toNat hCne, ENat.natCast_toNat hDne]
  rw [hδC]
  have hδR : ((δ : ℕ) : ℝ) = ((degIrr C).toNat : ℝ) * ((degIrr D).toNat : ℝ) := by
    rw [hδ]; push_cast; rfl
  unfold degIrr
  refine iInf_le_of_le δ (iInf_le_of_le ⟨e + f, hdim, ?_⟩ le_rfl)
  intro ε hε
  rw [hδR]
  exact hb ε hε

/-- `deg (X × Y) ≤ deg X · deg Y` for closed `X`, `Y`. -/
theorem deg_prodSet_le {X : Set (Fin m → Ω)} {Y : Set (Fin n → Ω)}
    (hX : IsClosedOver Ω Ω X) (hY : IsClosedOver Ω Ω Y) :
    deg (prodSet X Y) ≤ deg X * deg Y := by
  classical
  obtain ⟨hXf, hXu⟩ := components_finite hX
  obtain ⟨hYf, hYu⟩ := components_finite hY
  let S := hXf.toFinset ×ˢ hYf.toFinset
  let T := S.image (fun p => prodSet p.1 p.2)
  have hsub : components (prodSet X Y) ⊆ T := by
    intro W hW
    obtain ⟨⟨C, D⟩, hCD, hWsub⟩ := subset_of_subset_biUnion hW.2.1 S
      (fun p => prodSet p.1 p.2)
      (fun p hp => isClosedOver_prodSet
        (hXf.mem_toFinset.mp (Finset.mem_product.mp hp).1).2.1.1
        (hYf.mem_toFinset.mp (Finset.mem_product.mp hp).2).2.1.1)
      (by
        intro z hz
        have h1 : fstPt z ∈ ⋃₀ components X := hXu ▸ (hW.1 hz).1
        have h2 : sndPt z ∈ ⋃₀ components Y := hYu ▸ (hW.1 hz).2
        obtain ⟨C, hC, hzC⟩ := h1
        obtain ⟨D, hD, hzD⟩ := h2
        exact Set.mem_iUnion₂.mpr ⟨(C, D), Finset.mem_product.mpr
          ⟨hXf.mem_toFinset.mpr hC, hYf.mem_toFinset.mpr hD⟩, ⟨hzC, hzD⟩⟩)
    have hC := hXf.mem_toFinset.mp (Finset.mem_product.mp hCD).1
    have hD := hYf.mem_toFinset.mp (Finset.mem_product.mp hCD).2
    have heq : prodSet C D = W := hW.2.2 _ hWsub
      (fun z hz => ⟨hC.1 hz.1, hD.1 hz.2⟩) (isIrredOver_prodSet hC.2.1 hD.2.1)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(C, D), hCD, heq⟩)
  refine (deg_le_sum_of_components_subset (isClosedOver_prodSet hX hY) T hsub).trans ?_
  refine (Finset.sum_image_le_of_nonneg (fun _ _ => zero_le)).trans ?_
  rw [deg_eq_sum hX, deg_eq_sum hY, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum fun p hp => ?_
  exact degIrr_prodSet_le (hXf.mem_toFinset.mp (Finset.mem_product.mp hp).1).2.1
    (hYf.mem_toFinset.mp (Finset.mem_product.mp hp).2).2.1

end Products

/-! ### 3. The Bezout inequalities (B1) to (B3) -/

section Bezout

variable {m n : ℕ}

/-- The projection `Ω^(m+n) → Ω^m` onto the first block. -/
noncomputable def fstL : (Fin (m + n) → Ω) →ₗ[Ω] (Fin m → Ω) :=
  LinearMap.funLeft Ω Ω (Fin.castAdd n)

/-- The projection `Ω^(m+n) → Ω^n` onto the second block. -/
noncomputable def sndL : (Fin (m + n) → Ω) →ₗ[Ω] (Fin n → Ω) :=
  LinearMap.funLeft Ω Ω (Fin.natAdd m)

@[simp] theorem fstL_apply (z : Fin (m + n) → Ω) : (fstL z : Fin m → Ω) = fstPt z := rfl

@[simp] theorem sndL_apply (z : Fin (m + n) → Ω) : (sndL z : Fin n → Ω) = sndPt z := rfl

/-- (B1) Bezout inequality: the components of `X ∩ Y` have total degree at most
`deg X · deg Y` (Fulton, Example 8.4.6; Heintz 1983, Theorem 1). -/
theorem deg_inter_le {X Y : Set (Fin m → Ω)} (hX : IsClosedOver Ω Ω X)
    (hY : IsClosedOver Ω Ω Y) : deg (X ∩ Y) ≤ deg X * deg Y := by
  let P := prodSet X Y
  have hP : IsClosedOver Ω Ω P := isClosedOver_prodSet hX hY
  let Δ : AffineSubspace Ω (Fin (m + m) → Ω) :=
    (LinearMap.ker ((fstL : (Fin (m + m) → Ω) →ₗ[Ω] _) - sndL)).toAffineSubspace
  have hΔ : (Δ : Set (Fin (m + m) → Ω)) = {z | ∀ i : Fin m,
      eval z ((MvPolynomial.X (Fin.castAdd m i) : MvPolynomial (Fin (m + m)) Ω) -
        MvPolynomial.X (Fin.natAdd m i)) = 0} := by
    ext z
    simp only [Δ, Submodule.coe_toAffineSubspace, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.sub_apply, fstL_apply, sndL_apply, Set.mem_setOf_eq, map_sub, eval_X,
      sub_eq_zero]
    exact funext_iff
  have hPΔ : IsClosedOver Ω Ω (P ∩ (Δ : Set (Fin (m + m) → Ω))) :=
    isClosedOver_inter hP (hΔ ▸ isClosedOver_setOf_forall_eval _)
  have himg : (fstL.toAffineMap : (Fin (m + m) → Ω) →ᵃ[Ω] (Fin m → Ω)) ''
      (P ∩ (Δ : Set (Fin (m + m) → Ω))) = X ∩ Y := by
    ext x
    constructor
    · rintro ⟨z, ⟨⟨hzX, hzY⟩, hzΔ⟩, rfl⟩
      have h : fstPt z = sndPt z := by
        have hz : z ∈ (Δ : Set (Fin (m + m) → Ω)) := hzΔ
        rw [hΔ] at hz
        funext i
        have := hz i
        simp only [map_sub, eval_X, sub_eq_zero] at this
        exact this
      refine ⟨hzX, ?_⟩
      change fstPt z ∈ Y
      rw [h]; exact hzY
    · rintro ⟨hxX, hxY⟩
      refine ⟨Fin.append x x, ⟨⟨by simpa [prodSet] using hxX, by simpa using hxY⟩, ?_⟩, ?_⟩
      · simp [Δ, Submodule.mem_toAffineSubspace, LinearMap.mem_ker]
      · simp
  have h1 := deg_closure_image_le hPΔ fstL.toAffineMap
  rw [himg, zeroLocus_vanishingIdeal_of_isClosedOver (isClosedOver_inter hX hY)] at h1
  exact h1.trans ((deg_inter_affineSubspace_le hP Δ).trans (deg_prodSet_le hX hY))

theorem deg_univ : deg (Set.univ : Set (Fin m → Ω)) = 1 := by
  have h := deg_affineSubspace (⊤ : AffineSubspace Ω (Fin m → Ω)) ⟨0, trivial⟩
  simpa using h

/-- (B2) Preimages under polynomial maps: if `f : Ω^m → Ω^n` has coordinates of degree at most
`D ≥ 1`, then `deg f⁻¹(Y) ≤ D^n · deg Y`. -/
theorem deg_preimage_le {Y : Set (Fin n → Ω)} (hY : IsClosedOver Ω Ω Y)
    (g : Fin n → MvPolynomial (Fin m) Ω) {D : ℕ} (hD : 1 ≤ D)
    (hg : ∀ j, (g j).totalDegree ≤ D) :
    deg {x : Fin m → Ω | (fun j => eval x (g j)) ∈ Y} ≤ (D ^ n : ℕ) * deg Y := by
  classical
  let P := prodSet (Set.univ : Set (Fin m → Ω)) Y
  have hP : IsClosedOver Ω Ω P := isClosedOver_prodSet ⟨⊥, by simp⟩ hY
  let F : Fin n → MvPolynomial (Fin (m + n)) Ω := fun j =>
    MvPolynomial.X (Fin.natAdd m j) - rename (Fin.castAdd n) (g j)
  have hFeval : ∀ z j, eval z (F j) = z (Fin.natAdd m j) - eval (fstPt z) (g j) := by
    intro z j
    simp only [F, map_sub, eval_X, eval_rename]
    rfl
  have hF0 : ∀ j, F j ≠ 0 := by
    intro j hj
    have h := hFeval (Fin.append 0 (fun _ => eval 0 (g j) + 1)) j
    rw [hj, map_zero, fstPt_append] at h
    have h2 : (Fin.append (0 : Fin m → Ω) (fun _ => eval 0 (g j) + 1) : Fin (m + n) → Ω)
        (Fin.natAdd m j) = eval 0 (g j) + 1 := Fin.append_right _ _ _
    rw [h2] at h
    simp at h
  have hFdeg : ∀ j, (F j).totalDegree ≤ D := by
    intro j
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; exact hD
    · exact (totalDegree_rename_le _ _).trans (hg j)
  have hS : IsClosedOver Ω Ω (P ∩ {z | ∀ j, eval z (F j) = 0}) :=
    isClosedOver_inter hP (isClosedOver_setOf_forall_eval F)
  have himg : (fstL.toAffineMap : (Fin (m + n) → Ω) →ᵃ[Ω] (Fin m → Ω)) ''
      (P ∩ {z | ∀ j, eval z (F j) = 0}) = {x | (fun j => eval x (g j)) ∈ Y} := by
    ext x
    constructor
    · rintro ⟨z, ⟨⟨-, hzY⟩, hzF⟩, rfl⟩
      have h : (fun j => eval (fstPt z) (g j)) = sndPt z := by
        funext j
        have := hzF j
        rw [hFeval, sub_eq_zero] at this
        exact this.symm
      change (fun j => eval (fstPt z) (g j)) ∈ Y
      rw [h]; exact hzY
    · intro hx
      refine ⟨Fin.append x (fun j => eval x (g j)), ⟨⟨by simp [prodSet], by simpa using hx⟩,
        ?_⟩, by simp⟩
      intro j
      rw [hFeval, fstPt_append, Fin.append_right, sub_self]
  have h1 := deg_closure_image_le hS fstL.toAffineMap
  rw [himg, zeroLocus_vanishingIdeal_of_isClosedOver (isClosedOver_preimage_poly hY g)] at h1
  refine h1.trans ((deg_inter_zeroSet_le hP F hF0).trans ?_)
  have hprod : (∏ j, (F j).totalDegree : ℕ) ≤ D ^ n := by
    have := Finset.prod_le_pow_card Finset.univ (fun j => (F j).totalDegree) D
      (fun j _ => hFdeg j)
    simpa using this
  have hPdeg : deg P ≤ deg Y := by
    have := deg_prodSet_le (⟨⊥, by simp⟩ : IsClosedOver Ω Ω (Set.univ : Set (Fin m → Ω))) hY
    rwa [deg_univ, one_mul] at this
  gcongr

/-- (B3, general form) The closure of the image of `W × H` under an affine map has degree at most
`deg W · deg H`. -/
theorem deg_closure_image_prodSet_le {k : ℕ} {W : Set (Fin m → Ω)} {H : Set (Fin n → Ω)}
    (hW : IsClosedOver Ω Ω W) (hH : IsClosedOver Ω Ω H)
    (A : (Fin (m + n) → Ω) →ᵃ[Ω] (Fin k → Ω)) :
    deg (zeroLocus Ω (vanishingIdeal Ω (A '' prodSet W H))) ≤ deg W * deg H :=
  (deg_closure_image_le (isClosedOver_prodSet hW hH) A).trans (deg_prodSet_le hW hH)

open scoped Pointwise in
/-- (B3) `deg closure (W + H) ≤ deg W · deg H` (Heintz 1983, Lemma 2 with Theorem 1). -/
theorem deg_closure_add_le {W H : Set (Fin m → Ω)} (hW : IsClosedOver Ω Ω W)
    (hH : IsClosedOver Ω Ω H) :
    deg (zeroLocus Ω (vanishingIdeal Ω (W + H))) ≤ deg W * deg H := by
  have himg : ((fstL + sndL : (Fin (m + m) → Ω) →ₗ[Ω] (Fin m → Ω)).toAffineMap) ''
      prodSet W H = W + H := by
    ext x
    constructor
    · rintro ⟨z, ⟨hzW, hzH⟩, rfl⟩
      exact Set.add_mem_add hzW hzH
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨Fin.append a b, ⟨by simpa [prodSet] using ha, by simpa using hb⟩, by simp⟩
  rw [← himg]
  exact deg_closure_image_prodSet_le hW hH _

end Bezout


end ZilberPink.Infra.Bezout
