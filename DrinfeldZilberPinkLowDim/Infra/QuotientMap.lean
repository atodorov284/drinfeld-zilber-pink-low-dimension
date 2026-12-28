module

public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.UltraASReps
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.DimCoset
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Infra.AdditiveFinite

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The quotient map `f_N : G' → ∏_λ ψ_λ^{s_λ}` of a normalized product (task ZL-11, glue)

For a normalized product `G'` and a special subgroup `H_R`, `prop:quotient` (task ZL-4,
`QuotientProof.exists_pivot_package`) gives pivot rows `N`. Here:

* `quotModule G s`: the product `∏_λ ψ_λ^{s_λ}` as a normalized `ProdModule` (only the classes with
  `s_λ > 0` are kept, as `ClassData.cls_surj` requires), with coordinates indexed by
  `Σ λ, Fin (s λ)` through `quotEquiv`.
* `normalized_quotient_map`: `f_N` is `A`-linear and surjective, its kernel is a finite union of
  cosets of `H_R`, and the two dimension inequalities used by `lem:projection`:
  `dim f_N(H') + dim H_R ≤ dim H'` for special `H' ⊇ H_R`, and
  `dim P ≤ dim M + dim H_R` for irreducible `P ⊆ f_N^{-1}(M)`, and `G'_J` inherits maximal orders
  (its modules are among the `ψ_λ`; added by `opus-zpl-w3b` for `cor:MM`).
-/

universe v w

namespace ZilberPinkLowDim

namespace Infra.QuotientMap

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 0. Generic lemmas -/

section Generic

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- A substitution hitting every variable is surjective. -/
theorem aeval_surjective_of_X_mem {σ τ : Type*} (P : τ → MvPolynomial σ Kb)
    (h : ∀ i, X i ∈ Set.range (aeval P : MvPolynomial τ Kb →ₐ[Kb] MvPolynomial σ Kb)) :
    Function.Surjective (aeval P : MvPolynomial τ Kb →ₐ[Kb] MvPolynomial σ Kb) := by
  intro g
  have hle : Algebra.adjoin Kb (Set.range (X : σ → MvPolynomial σ Kb)) ≤
      (aeval P : MvPolynomial τ Kb →ₐ[Kb] MvPolynomial σ Kb).range :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [MvPolynomial.adjoin_range_X] at hle
  exact (AlgHom.mem_range _).1 (hle Algebra.mem_top)

omit [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem polyMap_self {σ τ : Type*} (P : τ → MvPolynomial σ Kb) :
    (fun x => fun i => aeval x (P i) : (σ → Kb) → τ → Kb) = WeakZilberPink.polyMap P := by
  funext x i
  simp [WeakZilberPink.polyMap]

omit [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- **Independent coordinates on a cylinder `M × 𝔸^J`.** -/
theorem indepOn_cyl {n m : ℕ} (g : Fin m → Fin n) (hg : Function.Injective g)
    (J : Finset (Fin n)) (hJ : ∀ i, g i ∉ J) (M : Set (Fin m → Kb)) (sM : Finset (Fin m))
    (hs : Optimal.IndepOn M sM) :
    Optimal.IndepOn {w : Fin n → Kb | (fun i => w (g i)) ∈ M} (sM.map ⟨g, hg⟩ ∪ J) := by
  classical
  set u := sM.map ⟨g, hg⟩ ∪ J with hu
  let φ : sM ⊕ J → u := Sum.elim
    (fun i => ⟨g i.1, Finset.mem_union_left _ (Finset.mem_map_of_mem _ i.2)⟩)
    (fun j => ⟨j.1, Finset.mem_union_right _ j.2⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) h
      · exact congrArg Sum.inl (Subtype.ext (hg (congrArg Subtype.val h)))
      · exact (hJ i.1 (by
          rw [show g i.1 = (j : Fin n) from congrArg Subtype.val h]; exact j.2)).elim
      · exact (hJ j.1 (by
          rw [← show (i : Fin n) = g j.1 from congrArg Subtype.val h]; exact i.2)).elim
      · exact congrArg Sum.inr (Subtype.ext (by simpa [φ] using congrArg Subtype.val h))
    · rintro ⟨k, hk⟩
      rcases Finset.mem_union.1 hk with hk | hk
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk
        exact ⟨Sum.inl ⟨i, hi⟩, rfl⟩
      · exact ⟨Sum.inr ⟨k, hk⟩, rfl⟩
  let e := Equiv.ofBijective φ hφ
  intro p hp
  let p₁ := rename e.symm p
  let p₂ := sumAlgEquiv Kb sM J p₁
  -- the key evaluation
  have hkey : ∀ (z : Fin m → Kb), z ∈ M → ∀ a : J → Kb,
      eval (Sum.elim (fun i : sM => z i) a) p₁ = 0 := by
    intro z hz a
    let w : Fin n → Kb := fun j => if hj : j ∈ J then a ⟨j, hj⟩ else
      if h : ∃ i, g i = j then z h.choose else 0
    have hwg : (fun i => w (g i)) = z := by
      funext i
      have h : ∃ i', g i' = g i := ⟨i, rfl⟩
      simp only [w, dif_neg (hJ i), dif_pos h]
      rw [hg h.choose_spec]
    have hw : w ∈ {w : Fin n → Kb | (fun i => w (g i)) ∈ M} := by
      show (fun i => w (g i)) ∈ M
      rw [hwg]; exact hz
    have h0 := (mem_vanishingIdeal_iff.1 hp) w hw
    rw [aeval_rename] at h0
    rw [eval_rename]
    have : (w ∘ Subtype.val : u → Kb) = Sum.elim (fun i : sM => z i) a ∘ e.symm := by
      funext k
      obtain ⟨x, rfl⟩ := e.surjective k
      rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
      rcases x with i | j
      · show w (g i.1) = z i.1
        exact congrFun hwg i.1
      · show w j.1 = a j
        simp only [w, dif_pos j.2]
    rw [← this]
    exact h0
  have hr : ∀ a : J → Kb, map (eval a) p₂ = 0 := by
    intro a
    apply hs
    rw [mem_vanishingIdeal_iff]
    intro z hz
    rw [aeval_rename]
    show eval (fun i : sM => z i) (map (eval a) (sumAlgEquiv Kb sM J p₁)) = 0
    rw [DimCoset.eval_sumAlgEquiv]
    exact hkey z hz a
  have h2 : p₂ = 0 := by
    refine MvPolynomial.ext _ _ fun mm => ?_
    rw [MvPolynomial.coeff_zero]
    apply MvPolynomial.funext
    intro a
    have := congrArg (fun q : MvPolynomial sM Kb => q.coeff mm) (hr a)
    rw [coeff_map, MvPolynomial.coeff_zero] at this
    rw [this]
    simp
  have h1 : p₁ = 0 := (sumAlgEquiv Kb sM J).injective (by rw [map_zero]; exact h2)
  have : p = rename e p₁ := by
    simp only [p₁, rename_rename]
    simp
  rw [this, h1, map_zero]

end Generic

/-! ## 1. The product `∏_λ ψ_λ^{s_λ}` -/

section Module

variable (G : ProdModule Fq Kb) (s : Fin G.cd.ℓ → ℕ)

/-- The classes with `s_λ > 0`. -/
abbrev PosCls : Type := {lam : Fin G.cd.ℓ // 0 < s lam}

/-- Enumeration of the classes with `s_λ > 0`. -/
def clsEquiv : Fin (Fintype.card (PosCls G s)) ≃ PosCls G s := (Fintype.equivFin _).symm

/-- Enumeration of the coordinates `Σ λ, Fin (s λ)`. -/
def quotEquiv : Fin (Fintype.card (Σ lam, Fin (s lam))) ≃ Σ lam, Fin (s lam) :=
  (Fintype.equivFin _).symm

/-- The class of a coordinate. -/
def quotCls (i : Fin (Fintype.card (Σ lam, Fin (s lam)))) : Fin (Fintype.card (PosCls G s)) :=
  (clsEquiv G s).symm ⟨(quotEquiv G s i).1,
    lt_of_le_of_lt (Nat.zero_le _) (quotEquiv G s i).2.isLt⟩

theorem clsEquiv_quotCls (i : Fin (Fintype.card (Σ lam, Fin (s lam)))) :
    ((clsEquiv G s) (quotCls G s i)).1 = (quotEquiv G s i).1 := by
  simp [quotCls]

/-- `∏_λ ψ_λ^{s_λ}` with trivial normalization data and identity isogenies. -/
def quotModule : ProdModule Fq Kb where
  n := Fintype.card (Σ lam, Fin (s lam))
  φ i := G.cd.ψ ((clsEquiv G s) (quotCls G s i)).1
  s_eq i := G.cd.ψ_s _
  N i := trivNormData _ (G.cd.ψ_s _) (one_eq_finInsepDegree_rep G _)
  cd :=
    { ℓ := Fintype.card (PosCls G s)
      cls := quotCls G s
      cls_surj := fun l => by
        refine ⟨(quotEquiv G s).symm ⟨((clsEquiv G s) l).1, ⟨0, ((clsEquiv G s) l).2⟩⟩, ?_⟩
        apply (clsEquiv G s).injective
        apply Subtype.ext
        rw [clsEquiv_quotCls, Equiv.apply_symm_apply]
      ψ := fun l => G.cd.ψ ((clsEquiv G s) l).1
      ψ_s := fun _ => G.cd.ψ_s _
      iso := fun _ => addIdG
      iso_morph := fun i => (isMorphG_id (G.cd.ψ ((clsEquiv G s) (quotCls G s i)).1)
        (G.cd.ψ_s _)).1
      iso_ne := fun i => (isMorphG_id (G.cd.ψ ((clsEquiv G s) (quotCls G s i)).1)
        (G.cd.ψ_s _)).2
      sep := fun l l' hne b hb => G.cd.sep _ _ (fun h => hne ((clsEquiv G s).injective
        (Subtype.ext h))) b hb }

theorem quotModule_n : (quotModule G s).n = ∑ lam, s lam := by
  simp [quotModule]

theorem quotModule_normalized : IsNormalized (quotModule G s) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem quotModule_φ (i : Fin (quotModule G s).n) :
    (quotModule G s).φ i = G.cd.ψ (quotEquiv G s i).1 := by
  exact congrArg G.cd.ψ (clsEquiv_quotCls G s i)

end Module

/-! ## 2. The quotient map -/

variable (G : ProdModule Fq Kb)

/-- Rows of endomorphisms commute with the action of `A` (normalized `G`). -/
theorem rowMap_Phi (hG : IsNormalized G) {lam : Fin G.cd.ℓ} {b : G.Idx lam → ℕ → Kb}
    (hb : IsRow G lam b) (a : Polynomial Fq) (y : Fin G.n → Kb) :
    rowMap G b (G.Phi Kb a y) =
      evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ lam) a) (rowMap G b y) := by
  have hs := G.cd.ψ_s lam
  have ha := SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) hs a
  unfold rowMap
  have h := map_sum (PointClosureProof.evalAddHom (Fq := Fq) (C := Kb) ha.2.2.1)
    (fun j => evalAdd (Fintype.card Fq) (b j) (y j.1)) Finset.univ
  simp only [PointClosureProof.evalAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hφ : G.φ j.1 = G.cd.ψ lam := by rw [hG.2 j.1, j.2]
  show evalAdd (Fintype.card Fq) (b j) (evalAdd (Fintype.card Fq) (phiAG (G.φ j.1) a) (y j.1)) = _
  rw [hφ]
  exact PointClosureProof.evalAdd_comm_phiAG hs (hb j) a (y j.1)

/-- **The quotient map of a normalized product**, with maximal orders inherited by `G'_J`. -/
theorem normalized_quotient_map_max (hG : IsNormalized G) (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized GJ ∧ GJ.n + R.dim = G.n ∧ IsALinear G GJ Kb f ∧
      Function.Surjective (polyMap f Kb) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb)) ∧
      (∀ R' : G.RelSys, R.specialSet Kb ⊆ R'.specialSet Kb →
        varDim (polyMap f Kb '' R'.specialSet Kb) + (R.dim : WithBot ℕ∞) ≤
          varDim (R'.specialSet Kb)) ∧
      (∀ (M : Set (Fin GJ.n → Kb)) (P : Set (Fin G.n → Kb)), IsIrred P →
        P ⊆ polyMap f Kb ⁻¹' M → varDim P ≤ varDim M + (R.dim : WithBot ℕ∞)) ∧
      (HasMaxOrders G → HasMaxOrders GJ) := by
  classical
  obtain ⟨s, N, pc, hpc, hrow, hc, hinj, hdiag, hoff, hJ, heval, -⟩ :=
    QuotientProof.exists_pivot_package G (C := Kb) hG R
  let e : Fin (quotModule G s).n ≃ (Σ lam, Fin (s lam)) := quotEquiv G s
  let f : Fin (quotModule G s).n → MvPolynomial (Fin G.n) Kb :=
    fun i => rowPoly G (N (e i).1 (e i).2)
  have hfe : ∀ y i, ZilberPinkLowDim.polyMap f Kb y i = rowMap G (N (e i).1 (e i).2) y :=
    fun y i => QuotientProof.aeval_rowPoly G (hrow _ _) y
  have hfe' : ∀ y (q : Σ lam, Fin (s lam)),
      ZilberPinkLowDim.polyMap f Kb y (e.symm q) = rowMap G (N q.1 q.2) y := by
    intro y q
    rw [hfe, e.apply_symm_apply]
  have hHker : ∀ y ∈ R.specialSet Kb, ∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) y = 0 :=
    fun y hy q => QuotientProof.rowMap_eq_zero_of_mem G hG R (hrow q.1 q.2) (hc q.1 q.2) hy
  have hHgrp := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R).1.1
  have hJ' : ∀ j ∈ SpecialGeneric.Jset R, ¬ ∃ q, pc q = j := fun j hj ⟨q, hq⟩ => (hJ j).1 hj q hq
  -- the cardinality
  have hcard : (quotModule G s).n + R.dim = G.n := by
    have hunion : Finset.univ.image pc ∪ SpecialGeneric.Jset R = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ q, pc q = j
      · exact Or.inl h
      · push Not at h
        exact Or.inr ((hJ j).2 h)
    have hdisj : Disjoint (Finset.univ.image pc) (SpecialGeneric.Jset R) := by
      rw [Finset.disjoint_left]
      intro j hj hjJ
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hj
      exact (hJ _).1 hjJ q rfl
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, SpecialGeneric.card_Jset] at h
    rw [h]
    rfl
  -- `A`-linearity
  have hlin : IsALinear G (quotModule G s) Kb f := by
    refine ⟨fun x y => funext fun i => ?_, fun a y => funext fun i => ?_⟩
    · rw [Pi.add_apply, hfe, hfe, hfe, QuotientProof.rowMap_add G (hrow _ _)]
    · rw [hfe, rowMap_Phi G hG (hrow _ _)]
      show _ = evalAdd (Fintype.card Fq) (phiAG ((quotModule G s).φ i) a) _
      rw [quotModule_φ, hfe]
      rfl
  -- surjectivity
  have hroot : ∀ q : Σ lam, Fin (s lam), ∀ z : Kb, ∃ r : Kb,
      evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) r = z := by
    intro q z
    obtain ⟨B, hB⟩ := (hrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
    exact QuotientProof.evalAdd_surjective hB (hdiag q) z
  have hsurj : Function.Surjective (ZilberPinkLowDim.polyMap f Kb) := by
    intro z
    choose r hr using fun q => hroot q (z (e.symm q))
    let y : Fin G.n → Kb := fun j => if h : ∃ q, pc q = j then r h.choose else 0
    have hyJ : ∀ j ∈ SpecialGeneric.Jset R, y j = 0 := fun j hj => by
      simp only [y, dif_neg (hJ' j hj)]
    have hypc : ∀ q, y (pc q) = r q := by
      intro q
      have h : ∃ q', pc q' = pc q := ⟨q, rfl⟩
      simp only [y, dif_pos h]
      rw [hinj h.choose_spec]
    refine ⟨y, funext fun i => ?_⟩
    obtain ⟨q, rfl⟩ := e.symm.surjective i
    rw [hfe', heval y hyJ q, hypc, hr]
  -- the kernel
  have hkerT : ∃ T : Set (Fin G.n → Kb), T.Finite ∧
      {x | ZilberPinkLowDim.polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb) := by
    let T : Set (Fin G.n → Kb) :=
      {t | (∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) t = 0) ∧
        ∀ j ∈ SpecialGeneric.Jset R, t j = 0}
    have hfker : ∀ x, ZilberPinkLowDim.polyMap f Kb x = 0 ↔
        ∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) x = 0 := by
      intro x
      constructor
      · intro h q
        rw [← hfe', h, Pi.zero_apply]
      · intro h
        funext i
        obtain ⟨q, rfl⟩ := e.symm.surjective i
        rw [hfe', h q, Pi.zero_apply]
    have hTfin : T.Finite := by
      have hfin : (Set.pi Set.univ fun q : Σ lam, Fin (s lam) =>
          {x : Kb | evalAdd (Fintype.card Fq) (N q.1 q.2 ⟨pc q, hpc q⟩) x = 0}).Finite := by
        refine Set.Finite.pi fun q => ?_
        obtain ⟨B, hB⟩ := (hrow q.1 q.2 ⟨pc q, hpc q⟩).2.2.1
        exact QuotientProof.finite_evalAdd_eq_zero hB (hdiag q)
      refine Set.Finite.of_finite_image (f := fun t q => t (pc q)) (hfin.subset ?_) ?_
      · rintro _ ⟨t, ⟨htk, htJ⟩, rfl⟩ q _
        simp only [Set.mem_setOf_eq]
        rw [← heval t htJ q]
        exact htk q
      · rintro t ⟨-, htJ⟩ t' ⟨-, htJ'⟩ h
        funext j
        by_cases hj : j ∈ SpecialGeneric.Jset R
        · rw [htJ j hj, htJ' j hj]
        · have : ∃ q, pc q = j := by
            by_contra hq
            push Not at hq
            exact hj ((hJ j).2 hq)
          obtain ⟨q, rfl⟩ := this
          exact congrFun h q
    refine ⟨T, hTfin, ?_⟩
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    rw [hfker]
    constructor
    · intro hy
      obtain ⟨h, hh, hhy⟩ := QuotientProof.exists_specialSet_free G R y
      refine ⟨y - h, ⟨fun q => ?_, fun j hj => by rw [Pi.sub_apply, hhy j hj, sub_self]⟩,
        h, hh, by simp⟩
      rw [sub_eq_add_neg, QuotientProof.rowMap_add G (hrow _ _),
        QuotientProof.rowMap_neg G (hrow _ _), hy q, hHker h hh q, neg_zero, add_zero]
    · rintro ⟨t, ⟨htk, -⟩, h, hh, rfl⟩ q
      rw [QuotientProof.rowMap_add G (hrow _ _), htk q, hHker h hh q, add_zero]
  -- the map `Ψ = (x_J, f_N)`
  let Ψ : Fin G.n → MvPolynomial (Fin G.n) Kb := fun j =>
    if h : ∃ q, pc q = j then rowPoly G (N h.choose.1 h.choose.2) else X j
  have hΨpc : ∀ y q, eval y (Ψ (pc q)) = rowMap G (N q.1 q.2) y := by
    intro y q
    have h : ∃ q', pc q' = pc q := ⟨q, rfl⟩
    have hq : h.choose = q := hinj h.choose_spec
    simp only [Ψ, dif_pos h]
    rw [hq]
    exact QuotientProof.aeval_rowPoly G (hrow _ _) y
  have hΨJ : ∀ y, ∀ j ∈ SpecialGeneric.Jset R, eval y (Ψ j) = y j := by
    intro y j hj
    simp only [Ψ, dif_neg (hJ' j hj), eval_X]
  have hcases : ∀ j, (∃ q, pc q = j) ∨ j ∈ SpecialGeneric.Jset R := by
    intro j
    by_cases h : ∃ q, pc q = j
    · exact Or.inl h
    · push Not at h
      exact Or.inr ((hJ j).2 h)
  have hΨadd : ∀ j (x y : Fin G.n → Kb), eval (x + y) (Ψ j) = eval x (Ψ j) + eval y (Ψ j) := by
    intro j x y
    rcases hcases j with ⟨q, rfl⟩ | hj
    · rw [hΨpc, hΨpc, hΨpc, QuotientProof.rowMap_add G (hrow _ _)]
    · rw [hΨJ _ j hj, hΨJ _ j hj, hΨJ _ j hj, Pi.add_apply]
  -- `Ψ(y + h) = w` for `f(y) = w ∘ pc` and suitable `h ∈ H_R`
  have hΨhit : ∀ (w y : Fin G.n → Kb),
      (∀ q : Σ lam, Fin (s lam), rowMap G (N q.1 q.2) y = w (pc q)) →
      ∃ h ∈ R.specialSet Kb, WeakZilberPink.polyMap Ψ (y + h) = w := by
    intro w y hy
    obtain ⟨h, hh, hhw⟩ := QuotientProof.exists_specialSet_free G R (w - y)
    refine ⟨h, hh, funext fun j => ?_⟩
    show eval (y + h) (Ψ j) = w j
    rcases hcases j with ⟨q, rfl⟩ | hj
    · rw [hΨpc, QuotientProof.rowMap_add G (hrow _ _), hHker h hh q, add_zero, hy]
    · rw [hΨJ _ j hj, Pi.add_apply, hhw j hj, Pi.sub_apply, add_sub_cancel]
  have hΨsurj : Function.Surjective (WeakZilberPink.polyMap Ψ) := by
    intro w
    obtain ⟨y, hy⟩ := hsurj (fun i => w (pc (e i)))
    obtain ⟨h, -, hh⟩ := hΨhit w y fun q => by
      rw [← hfe', hy]
      show w (pc (e (e.symm q))) = w (pc q)
      rw [e.apply_symm_apply]
    exact ⟨y + h, hh⟩
  have hΨint : (aeval Ψ : MvPolynomial (Fin G.n) Kb →ₐ[Kb] MvPolynomial (Fin G.n) Kb
      ).toRingHom.IsIntegral := by
    haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
    let φ : Fq →+* Kb := (algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))
    haveI : CharP Kb (ringChar Fq) := charP_of_injective_ringHom φ.injective (ringChar Fq)
    exact Infra.isIntegral_aeval_of_additive (ringChar Fq) le_rfl Ψ hΨadd hΨsurj
  have hΨdim : ∀ Z : Set (Fin G.n → Kb), varDim (WeakZilberPink.polyMap Ψ '' Z) = varDim Z :=
    Infra.varDim_image_of_isIntegral Ψ hΨint
  refine ⟨quotModule G s, f, quotModule_normalized G s, hcard, hlin, hsurj, hkerT, ?_, ?_,
    fun hmax l => hmax _⟩
  · -- `dim f(H') + dim H_R ≤ dim H'`
    intro R' hRR'
    have hH'c := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R').1
    set H' := R'.specialSet Kb with hH'
    set M := ZilberPinkLowDim.polyMap f Kb '' H' with hM
    have hpm : ZilberPinkLowDim.polyMap f Kb = WeakZilberPink.polyMap f := polyMap_self f
    have hMprime : (vanishingIdeal Kb M).IsPrime := by
      rw [hM, hpm, WeakZilberPink.vanishingIdeal_image_polyMap]
      have := hH'c.2
      exact Ideal.comap_isPrime _ _
    obtain ⟨dM, hdM⟩ := ZilberPink.Infra.varDim_irred_nat (DimCoset.isIrred_closure hMprime)
    rw [varDim_closure] at hdM
    obtain ⟨sM, hsMc, hsM⟩ := Optimal.exists_indepOn (Z := M) (k := dM) hdM.ge
    let g : Fin (quotModule G s).n → Fin G.n := fun i => pc (e i)
    have hg : Function.Injective g := hinj.comp e.injective
    have hgJ : ∀ i, g i ∉ SpecialGeneric.Jset R := fun i hi => hJ' _ hi ⟨e i, rfl⟩
    have hind := indepOn_cyl g hg _ hgJ M sM hsM
    have hcyl : {w : Fin G.n → Kb | (fun i => w (g i)) ∈ M} ⊆
        WeakZilberPink.polyMap Ψ '' H' := by
      intro w hw
      obtain ⟨y, hy, hyw⟩ := hw
      obtain ⟨h, hh, hΨ⟩ := hΨhit w y fun q => by
        rw [← hfe', hyw]
        show w (pc (e (e.symm q))) = w (pc q)
        rw [e.apply_symm_apply]
      exact ⟨y + h, hH'c.1.add_mem _ hy _ (hRR' hh), hΨ⟩
    have hZprime : (vanishingIdeal Kb (WeakZilberPink.polyMap Ψ '' H')).IsPrime := by
      rw [WeakZilberPink.vanishingIdeal_image_polyMap]
      have := hH'c.2
      exact Ideal.comap_isPrime _ _
    have hZirr := DimCoset.isIrred_closure hZprime
    have hind' : Optimal.IndepOn (zeroLocus Kb (vanishingIdeal Kb (WeakZilberPink.polyMap Ψ '' H')))
        (sM.map ⟨g, hg⟩ ∪ SpecialGeneric.Jset R) := by
      intro p hp
      apply hind
      have hvz : vanishingIdeal Kb (zeroLocus Kb (vanishingIdeal Kb
          (WeakZilberPink.polyMap Ψ '' H'))) = vanishingIdeal Kb (WeakZilberPink.polyMap Ψ '' H') :=
        le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _))
          (le_vanishingIdeal_zeroLocus _)
      rw [hvz] at hp
      exact vanishingIdeal_anti_mono hcyl hp
    have hle := Optimal.card_le_varDim_of_indepOn hZirr hind'
    rw [varDim_closure, hΨdim] at hle
    have hdisj : Disjoint (sM.map ⟨g, hg⟩) (SpecialGeneric.Jset R) := by
      rw [Finset.disjoint_left]
      intro j hj hjJ
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      exact hgJ i hjJ
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hsMc, SpecialGeneric.card_Jset] at hle
    rw [hdM]
    exact_mod_cast hle
  · -- `dim P ≤ dim M + dim H_R`
    intro M P hP hPM
    obtain ⟨p0, hp0⟩ := Optimal.irred_nonempty hP
    let sF : Finset (MvPolynomial (Fin G.n) Kb) :=
      (SpecialGeneric.Jset R).image (fun j => X j - C (p0 j))
    have hzl : ∀ y : Fin G.n → Kb,
        y ∈ zeroLocus Kb (Ideal.span (sF : Set (MvPolynomial (Fin G.n) Kb))) ↔
          ∀ j ∈ SpecialGeneric.Jset R, y j = p0 j := by
      intro y
      constructor
      · intro hy j hj
        have := (mem_zeroLocus_iff.1 hy) _
          (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hj)))
        simpa [sub_eq_zero] using this
      · intro hy
        rw [mem_zeroLocus_iff]
        intro g hg
        have hle : Ideal.span (sF : Set (MvPolynomial (Fin G.n) Kb)) ≤ vanishingIdeal Kb {y} := by
          rw [Ideal.span_le]
          intro g' hg'
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg')
          rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
          rintro x rfl
          simp [hy j hj]
        exact (mem_vanishingIdeal_iff.1 (hle hg)) y rfl
    have hZscl : IsZarClosed (P ∩ zeroLocus Kb (Ideal.span (sF : Set (MvPolynomial (Fin G.n) Kb)))) :=
      ZilberPink.Infra.isZarClosed_inter hP.1 ⟨_, rfl⟩
    obtain ⟨W, hW, -⟩ := Optimal.exists_component_superset hZscl (Anomalous.isIrred_singleton p0)
      (Set.singleton_subset_iff.2 ⟨hp0, (hzl p0).2 fun _ _ => rfl⟩)
    have hkrull := DimCoset.varDim_le_component_add_card hP sF hW
    let ιP : Fin G.n → MvPolynomial (Fin (quotModule G s).n) Kb := fun j =>
      if h : ∃ q, pc q = j then X (e.symm h.choose) else C (p0 j)
    have hιsurj : Function.Surjective
        (aeval ιP : MvPolynomial (Fin G.n) Kb →ₐ[Kb] MvPolynomial (Fin (quotModule G s).n) Kb) := by
      refine aeval_surjective_of_X_mem ιP fun i => ⟨X (pc (e i)), ?_⟩
      have h : ∃ q, pc q = pc (e i) := ⟨e i, rfl⟩
      have hq : h.choose = e i := hinj h.choose_spec
      rw [aeval_X]
      simp only [ιP]
      rw [dif_pos h, hq, Equiv.symm_apply_apply]
    have hWsub : WeakZilberPink.polyMap Ψ '' W ⊆ WeakZilberPink.polyMap ιP '' M := by
      rintro _ ⟨y, hy, rfl⟩
      have hyZ := hW.2.1 hy
      have hyJ := (hzl y).1 hyZ.2
      refine ⟨ZilberPinkLowDim.polyMap f Kb y, hPM hyZ.1, funext fun j => ?_⟩
      show eval (ZilberPinkLowDim.polyMap f Kb y) (ιP j) = eval y (Ψ j)
      rcases hcases j with ⟨q, rfl⟩ | hj
      · have h : ∃ q', pc q' = pc q := ⟨q, rfl⟩
        have hq : h.choose = q := hinj h.choose_spec
        simp only [ιP]
        rw [dif_pos h, hq, eval_X, hfe', hΨpc]
      · simp only [ιP]
        rw [dif_neg (hJ' j hj), eval_C, hΨJ y j hj, hyJ j hj]
    have hWM : varDim W ≤ varDim M := by
      rw [← hΨdim W, ← WeakZilberPink.varDim_image_polyMap ιP hιsurj M]
      exact WeakZilberPink.varDim_mono hWsub
    have hcardF : sF.card ≤ R.dim :=
      Finset.card_image_le.trans (SpecialGeneric.card_Jset R).le
    calc varDim P ≤ varDim W + (sF.card : WithBot ℕ∞) := hkrull
      _ ≤ varDim M + (R.dim : WithBot ℕ∞) := add_le_add hWM (by exact_mod_cast hcardF)

/-- **The quotient map of a normalized product.** -/
theorem normalized_quotient_map (hG : IsNormalized G) (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized GJ ∧ GJ.n + R.dim = G.n ∧ IsALinear G GJ Kb f ∧
      Function.Surjective (polyMap f Kb) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb)) ∧
      (∀ R' : G.RelSys, R.specialSet Kb ⊆ R'.specialSet Kb →
        varDim (polyMap f Kb '' R'.specialSet Kb) + (R.dim : WithBot ℕ∞) ≤
          varDim (R'.specialSet Kb)) ∧
      (∀ (M : Set (Fin GJ.n → Kb)) (P : Set (Fin G.n → Kb)), IsIrred P →
        P ⊆ polyMap f Kb ⁻¹' M → varDim P ≤ varDim M + (R.dim : WithBot ℕ∞)) := by
  obtain ⟨GJ, f, h1, h2, h3, h4, h5, h6, h7, -⟩ := normalized_quotient_map_max G hG R
  exact ⟨GJ, f, h1, h2, h3, h4, h5, h6, h7⟩

end

end Infra.QuotientMap

end ZilberPinkLowDim
