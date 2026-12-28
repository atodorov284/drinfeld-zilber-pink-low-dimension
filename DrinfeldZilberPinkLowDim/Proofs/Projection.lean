module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.AtypicalBasic
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.WeakCIT
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.VarDim
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Wire
public import DrinfeldZilberPinkLowDim.Infra.GeomIrred
public import DrinfeldZilberPinkLowDim.Proofs.Optimal
public import DrinfeldZilberPinkLowDim.Infra.QuotientMap
public import DrinfeldZilberPinkLowDim.Proofs.ZL6
public import DrinfeldZilberPinkLowDim.Proofs.ZL3
public import DrinfeldZilberPinkLowDim.Proofs.Admissible
public import DrinfeldZilberPinkLowDim.Infra.GenericFibre

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task ZL-11: `lem:projection` and `lem:points`

Goal document `goals/zilber-pink-low-dim/README.md`, `STATEMENTS.md` §4 (ZL-11). Manuscript
`~/dev/drinfeld-zilber-pink-low-dimension/paper/manuscript/main.tex`, `lem:projection` and
`lem:points` (§4). Statements `ZilberPinkLowDim.projection`, `ZilberPinkLowDim.reduction_to_points`.

## Structure (statement-first split)

* `projection_strong` (proved from two sorried helpers): the statement `projection` plus the
  conjunct `Q`: if some optimal `W` of positive dimension has `J_W = H_R`, then
  `dim ⟨Y_1⟩ < dim ⟨Y⟩` for `Y_1 = closure f(Y)` (manuscript, proof of `lem:points`:
  `⟨Y_1⟩ ⊆ f(⟨Y⟩)` has dimension `t - dim J < t`). The frozen-draft `projection` does not record
  it, so `projection` alone does not imply `reduction_to_points` (reported to claude-formal,
  message 2830). The proof is the manuscript's: `f(W) = {z}`; `W` is a component of its fibre
  (the component `F ⊇ W` lies in `w + J ⊆ ⟨W⟩`, so optimality gives `F = W`, no flatness needed);
  and `z ∈ Opt_0(Y_1)` (for `A_1 ∋ z` with `δ(A_1) ≤ δ(z)`, the `B_1 ⊋ W` of `generic_fibre` has
  `δ(B_1) ≤ δ(W)`).
* `quotient_map` (**proved**, `sorry` only through the ZL-6 helpers of `pi_normalization_proof`;
  `f_N` from `Infra.QuotientMap.normalized_quotient_map`, `f = f_N ∘ π`: `prop:quotient` (ZL-4) for `π(J)`,
  `pi_normalization`, `lem:normalized`(d), `lem:pi`(b)): the structural conjuncts of `projection`,
  images of special subvarieties `t + H_{R'} ⊇ t + J` lie in special subvarieties of dimension
  `≤ dim H_{R'} - dim J`, and irreducible subsets of preimages of special subvarieties of `G_J` lie
  in special subvarieties of dimension `≤ dim H_{R_1} + dim J`.
* `generic_fibre` (**proved**, generic freeness and going down:
  `Infra.GenericFibre.exists_generic_chain`): a dense open `U ⊆ Y_1` over which every fibre component `F` extends to an
  irreducible `B ⊆ Y ∩ f^{-1}(A)` of dimension `≥ dim A + dim F` for every irreducible `A ∋ z`.
* `projection_proof`: the frozen `projection` (which since the freeze includes `Q`), equal to
  `projection_strong`.
* `optimal_weaklyOptimal_loc` (proved: the first half of ZL-9's
  `ZilberPinkLowDim.optimal_weaklyOptimal_proof`, `lem:optweak`).
* `weaklyOptimal_closure_finite` (proved, `thm:W3` for one variety over `k̄`: `Σ(Y)` is finite):
  `WeakZilberPink.optimal_proof` with the trivial family `m = 0`, with the geometric irreducibility
  `ZilberPinkLowDim.Infra.GeomIrred.isIrred_zeroLocus_vanishingIdeal_ext` as its hypothesis `hirr`.
* Proved: heredity of optimality, monotonicity of `specialDim`, irreducibility of the closure of a
  polynomial image, closedness of polynomial preimages, zero-dimensional irreducible sets are
  points, and `reduction_to_points_proof` (induction on `dim Y`, exactly the manuscript's proof).
-/

universe u v w

namespace ZilberPinkLowDim

namespace Proofs.Projection

open MvPolynomial ZilberPink
open WeakZilberPink (IsIrred IsZarClosed varDim IsComponentOf transl ProdModule)

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. General facts -/

section General

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Heredity: an optimal subvariety of `Y` contained in an irreducible `Y'' ⊆ Y` is optimal in
`Y''`. -/
theorem optimal_hered {C : Type u} [Field C] [Algebra Kb C] (G : ProdModule Fq Kb)
    {W Y Y'' : Set (Fin G.n → C)} (hW : W ∈ optimalSet G C Y) (hY'' : IsIrred Y'')
    (hWY'' : W ⊆ Y'') (hY''Y : Y'' ⊆ Y) : W ∈ optimalSet G C Y'' := by
  have _ := hY''
  obtain ⟨h1, -, h3⟩ := hW
  exact ⟨h1, hWY'', fun W' hW' hWW' hW'Y'' hne => h3 W' hW' hWW' (hW'Y''.trans hY''Y) hne⟩

/-- `dim ⟨W⟩` is monotone in `W`. -/
theorem specialDim_mono {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (G : ProdModule Fq Kb) {W W' : Set (Fin G.n → C)} (h : W ⊆ W') :
    specialDim G C W ≤ specialDim G C W' := by
  classical
  have hne : {d | ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = d ∧
      W' ⊆ transl t (R.specialSet C)}.Nonempty := by
    refine ⟨_, 0, ProdModule.RelSys.lieAll, Infra.isTorsion_zero, rfl, ?_⟩
    rw [WeakZilberPink.WeakCIT.specialSet_lieAll G]
    intro x _
    exact ⟨x, Set.mem_univ _, zero_add x⟩
  obtain ⟨t, R, ht, hR, hW'⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨t, R, ht, hR, h.trans hW'⟩

omit [IsAlgClosed Kb] in
/-- Over `Kb` itself, `polyMap` is the evaluation map of `WeakZilberPink.Infra.VarDim`. -/
theorem polyMap_eq {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb) :
    polyMap f Kb = WeakZilberPink.polyMap f := by
  funext x i
  simp [polyMap, WeakZilberPink.polyMap]

/-- The Zariski closure `closure f(Y)` of a polynomial image of an irreducible set is irreducible. -/
theorem isIrred_closure_image {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb)
    {Y : Set (Fin n → Kb)} (hY : IsIrred Y) :
    IsIrred (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y))) := by
  apply WeakZilberPink.DimCoset.isIrred_closure
  rw [polyMap_eq, WeakZilberPink.vanishingIdeal_image_polyMap]
  have := hY.2
  exact Ideal.comap_isPrime _ _

omit [IsAlgClosed Kb] in
/-- Polynomial preimages of closed sets are closed. -/
theorem isZarClosed_preimage {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb)
    {X : Set (Fin m → Kb)} (hX : IsZarClosed X) : IsZarClosed (polyMap f Kb ⁻¹' X) := by
  obtain ⟨I, rfl⟩ := hX
  refine ⟨I.map (aeval f), ?_⟩
  ext x
  simp only [Set.mem_preimage, mem_zeroLocus_iff]
  constructor
  · intro h p hp
    refine Submodule.span_induction (p := fun p _ => aeval x p = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rintro _ ⟨g, hg, rfl⟩
    rw [show aeval x (aeval f g) = aeval (polyMap f Kb x) g from aeval_bind₁ x f g]
    exact h g hg
  · intro h g hg
    have := h _ (Ideal.mem_map_of_mem _ hg)
    rwa [show aeval x (aeval f g) = aeval (polyMap f Kb x) g from aeval_bind₁ x f g] at this

/-- An irreducible set of dimension `< 1` is a point. -/
theorem eq_singleton_of_varDim_lt_one {n : ℕ} {W : Set (Fin n → Kb)} (hW : IsIrred W)
    (h1 : ¬ (1 : WithBot ℕ∞) ≤ varDim W) : ∃ x, W = {x} := by
  obtain ⟨x, hx⟩ := WeakZilberPink.Optimal.irred_nonempty hW
  refine ⟨x, ?_⟩
  by_contra hne
  have hss : ({x} : Set (Fin n → Kb)) ⊂ W :=
    ssubset_of_subset_of_ne (Set.singleton_subset_iff.2 hx) (Ne.symm hne)
  have hlt := Infra.varDim_lt_of_ssubset (WeakZilberPink.Anomalous.isIrred_singleton x) hW hss
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hW
  obtain ⟨k', hk'⟩ := Infra.varDim_irred_nat (WeakZilberPink.Anomalous.isIrred_singleton x)
  rw [hk, hk'] at hlt
  rw [hk] at h1
  have : k' < k := by exact_mod_cast hlt
  exact h1 (by exact_mod_cast (show 1 ≤ k by omega))

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- Finitely many optimal subvarieties give finitely many optimal points. -/
theorem optimalPoints_finite {C : Type u} [Field C] [Algebra Kb C] (G : ProdModule Fq Kb)
    {Y : Set (Fin G.n → C)} (h : (optimalSet G C Y).Finite) : (optimalPoints G C Y).Finite :=
  h.preimage (Set.injOn_of_injective Set.singleton_injective)

end General

/-! ## 2. Statement-first helpers (sorried) -/

section Helpers

variable (G : ProdModule Fq Kb)

omit [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- An irreducible set contained in a finite union of closed sets lies in one of them. -/
theorem irred_subset_of_subset_biUnion' {σ : Type*} {Z : Set (σ → Kb)}
    (hZ : IsIrred Z) {ι : Type*} (s : Finset ι) (Y : ι → Set (σ → Kb))
    (hY : ∀ i ∈ s, IsZarClosed (Y i)) (h : Z ⊆ ⋃ i ∈ s, Y i) : ∃ i ∈ s, Z ⊆ Y i := by
  classical
  by_contra hcon
  push Not at hcon
  have hf : ∀ i ∈ s, ∃ f ∈ vanishingIdeal Kb (Y i), f ∉ vanishingIdeal Kb Z := by
    intro i hi
    obtain ⟨z, hzZ, hzY⟩ := Set.not_subset.1 (hcon i hi)
    obtain ⟨I, hI⟩ := hY i hi
    rw [hI, mem_zeroLocus_iff] at hzY
    push Not at hzY
    obtain ⟨f, hfI, hfz⟩ := hzY
    refine ⟨f, ?_, fun hfZ => hfz ((mem_vanishingIdeal_iff.1 hfZ) z hzZ)⟩
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [hI, mem_zeroLocus_iff] at hy
    exact hy f hfI
  choose! f hfY hfZ using hf
  have hprod : ∏ i ∈ s, f i ∈ vanishingIdeal Kb Z := by
    rw [mem_vanishingIdeal_iff]
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (h hz)
    rw [map_prod]
    exact Finset.prod_eq_zero hi ((mem_vanishingIdeal_iff.1 (hfY i hi)) z hzi)
  obtain ⟨i, hi, hfi⟩ := (hZ.2.prod_mem_iff).1 hprod
  exact hfZ i hi hfi

/-- **The quotient map `f = f_N ∘ π`.** For a special subgroup `J = H_R`, a normalized
product `G_J` of dimension `n - dim J` and an additive polynomial map `f : G → G_J` over `k̄` whose
kernel is a finite union of cosets of `J`, which maps a special subvariety `t + H_{R'}` with
`J ⊆ H_{R'}` into a special subvariety of dimension `≤ dim H_{R'} - dim J`, and such that every
irreducible subset of the preimage of a special subvariety `t₁ + H_{R₁}` of `G_J` lies in a special
subvariety of dimension `≤ dim H_{R₁} + dim J`. Proof: `π` from `pi_normalization_proof`
(admissible), `π(H_R) = H_{R^♮}`, `f_N` from `Infra.QuotientMap.normalized_quotient_map` for
`R^♮`, `lem:normalized`(d) (`normalized_map_proof`) for images and preimage components under
`f_N`, `IsAdmissible.preimage_special` and `AdmissibleProof.varDim_image` under `π`. -/
theorem quotient_map (hP : DenisAxSchanuel.H_Pink.{v} Fq) (hT : DenisAxSchanuel.H_Tate.{v} Fq)
    (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb),
      IsNormalized GJ ∧ GJ.n + R.dim = G.n ∧
      (∀ x y : Fin G.n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb)) ∧
      (∀ (t : Fin G.n → Kb) (R' : G.RelSys), IsTorsion G Kb t →
        R.specialSet Kb ⊆ R'.specialSet Kb →
        ∃ (t₁ : Fin GJ.n → Kb) (R₁ : GJ.RelSys), IsTorsion GJ Kb t₁ ∧ R₁.dim + R.dim ≤ R'.dim ∧
          polyMap f Kb '' transl t (R'.specialSet Kb) ⊆ transl t₁ (R₁.specialSet Kb)) ∧
      (∀ (t₁ : Fin GJ.n → Kb) (R₁ : GJ.RelSys), IsTorsion GJ Kb t₁ →
        ∀ B : Set (Fin G.n → Kb), IsIrred B →
          B ⊆ polyMap f Kb ⁻¹' transl t₁ (R₁.specialSet Kb) →
          ∃ (t : Fin G.n → Kb) (R' : G.RelSys), IsTorsion G Kb t ∧ R'.dim ≤ R₁.dim + R.dim ∧
            B ⊆ transl t (R'.specialSet Kb)) := by
  classical
  obtain ⟨Gn, _hn, π, hnorm, _hφ, _hπp, hC⟩ := ZL6.pi_normalization_proof G hP hT
  obtain ⟨-, hadm, -⟩ := hC Kb
  have hHcl : ∀ {G' : ProdModule Fq Kb} (R' : G'.RelSys) (x : Fin G'.n → Kb),
      IsZarClosed (transl x (R'.specialSet Kb)) :=
    fun R' x => Infra.isZarClosed_transl x ⟨R'.specialIdeal Kb, rfl⟩
  -- images of special subgroups under `π`
  have hspec : ∀ R' : G.RelSys, ∃ S : Gn.RelSys,
      polyMap π Kb '' R'.specialSet Kb = S.specialSet Kb ∧ S.dim = R'.dim := by
    intro R'
    obtain ⟨t, S, -, hS⟩ := hadm.image_special (R'.specialSet Kb)
      ⟨0, R', Infra.isTorsion_zero, (AdmissibleProof.transl_zero _).symm⟩
    have h0 : (0 : Fin Gn.n → Kb) ∈ transl t (S.specialSet Kb) := by
      rw [← hS]
      exact ⟨0, (WeakZilberPink.special_isConnAlgSubgroup_proof G R').1.1.zero_mem,
        AdmissibleProof.map_zero' hadm⟩
    rw [AdmissibleProof.transl_eq_of_zero_mem S t h0] at hS
    refine ⟨S, hS, ?_⟩
    have := AdmissibleProof.varDim_image hadm (R'.specialSet Kb)
    rw [hS, AdmissibleProof.varDim_specialSet', AdmissibleProof.varDim_specialSet'] at this
    exact_mod_cast this
  obtain ⟨Rn, hRn, hRnd⟩ := hspec R
  obtain ⟨GJ, fN, hJnorm, hJdim, hlin, hsurj, ⟨Tn, hTnfin, hker⟩, hd1, hd2⟩ :=
    Infra.QuotientMap.normalized_quotient_map Gn hnorm Rn
  have hNmap := ZilberPinkLowDim.normalized_map_proof hP hT Gn GJ hnorm hJnorm fN hlin hsurj
  let f : Fin GJ.n → MvPolynomial (Fin G.n) Kb := fun i => aeval π (fN i)
  have hf : ∀ x, polyMap f Kb x = polyMap fN Kb (polyMap π Kb x) := by
    intro x
    funext i
    exact aeval_bind₁ x π (fN i)
  have himgf : ∀ X, polyMap f Kb '' X = polyMap fN Kb '' (polyMap π Kb '' X) := by
    intro X
    rw [Set.image_image]
    exact Set.image_congr fun x _ => hf x
  have hadd : ∀ x y : Fin G.n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y := by
    intro x y
    rw [hf, hf, hf, hadm.add, hlin.1]
  have hNsub : ∀ x y, polyMap fN Kb (x - y) = polyMap fN Kb x - polyMap fN Kb y := by
    intro x y
    have := hlin.1 (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hHn := (WeakZilberPink.special_isConnAlgSubgroup_proof Gn (C := Kb) Rn).1.1
  have hH := (WeakZilberPink.special_isConnAlgSubgroup_proof G (C := Kb) R).1.1
  refine ⟨GJ, f, hJnorm, by rw [← hRnd, hJdim, _hn], hadd, ?_, ?_, ?_⟩
  · -- the kernel
    set K := {x : Fin G.n → Kb | polyMap π Kb x = 0} with hK
    let σ := Function.surjInv hadm.surj
    refine ⟨(fun p => σ p.1 + p.2) '' (Tn ×ˢ K), (hTnfin.prod hadm.finite_ker).image _, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      rw [hf] at hx
      have hx' : polyMap π Kb x ∈ {y | polyMap fN Kb y = 0} := hx
      rw [hker] at hx'
      obtain ⟨tn, htn, hn, hhn, hxn⟩ := Set.mem_iUnion₂.1 hx'
      rw [← hRn] at hhn
      obtain ⟨h, hh, rfl⟩ := hhn
      refine ⟨σ tn + (x - σ tn - h), ⟨⟨tn, x - σ tn - h⟩, ⟨htn, ?_⟩, rfl⟩, h, hh, ?_⟩
      · show polyMap π Kb (x - σ tn - h) = 0
        rw [AdmissibleProof.map_sub hadm, AdmissibleProof.map_sub hadm,
          Function.surjInv_eq hadm.surj, ← hxn, add_sub_cancel_left, sub_self]
      · show σ tn + (x - σ tn - h) + h = x
        abel
    · rintro ⟨_, ⟨⟨tn, k⟩, ⟨htn, hk⟩, rfl⟩, h, hh, rfl⟩
      show polyMap f Kb (σ tn + k + h) = 0
      rw [hf, hadm.add, hadm.add, Function.surjInv_eq hadm.surj, show polyMap π Kb k = 0 from hk,
        add_zero]
      have : tn + polyMap π Kb h ∈ {y | polyMap fN Kb y = 0} := by
        rw [hker]
        refine Set.mem_iUnion₂.2 ⟨tn, htn, polyMap π Kb h, ?_, rfl⟩
        rw [← hRn]
        exact ⟨h, hh, rfl⟩
      exact this
  · -- images of special subvarieties
    intro t R' ht hRR'
    obtain ⟨S, hS, hSd⟩ := hspec R'
    have hRS : Rn.specialSet Kb ⊆ S.specialSet Kb := by
      rw [← hRn, ← hS]
      exact Set.image_mono hRR'
    have h1 := hd1 S hRS
    have hπS : IsSpecialVar Gn Kb (polyMap π Kb '' transl t (R'.specialSet Kb)) :=
      hadm.image_special _ ⟨t, R', ht, rfl⟩
    obtain ⟨t₁, R₁, ht₁, hR₁⟩ := hNmap.1 _ hπS
    refine ⟨t₁, R₁, ht₁, ?_, by rw [himgf, hR₁]⟩
    have hdimeq : varDim (polyMap fN Kb '' (polyMap π Kb '' transl t (R'.specialSet Kb))) =
        varDim (polyMap fN Kb '' S.specialSet Kb) := by
      rw [AdmissibleProof.image_transl hadm, hS]
      have : polyMap fN Kb '' transl (polyMap π Kb t) (S.specialSet Kb) =
          transl (polyMap fN Kb (polyMap π Kb t)) (polyMap fN Kb '' S.specialSet Kb) := by
        unfold transl
        rw [Set.image_image, Set.image_image]
        exact Set.image_congr fun x _ => hlin.1 _ x
      rw [this, WeakZilberPink.varDim_transl]
    rw [hR₁, OptimalProofs.varDim_transl_specialSet GJ t₁ R₁] at hdimeq
    rw [← hdimeq, AdmissibleProof.varDim_specialSet', hSd, hRnd] at h1
    exact_mod_cast h1
  · -- preimages of special subvarieties
    intro t₁ R₁ ht₁ B hB hBsub
    set M := transl t₁ (R₁.specialSet Kb) with hM
    have hYcl : IsZarClosed (polyMap fN Kb ⁻¹' M) := isZarClosed_preimage fN (hHcl R₁ t₁)
    have hZ' := isIrred_closure_image π hB
    have hπB : polyMap π Kb '' B ⊆ polyMap fN Kb ⁻¹' M := by
      rintro _ ⟨x, hx, rfl⟩
      have := hBsub hx
      rw [Set.mem_preimage, hf] at this
      exact this
    obtain ⟨Zc, hZc, hZ'Zc⟩ := WeakZilberPink.Optimal.exists_component_superset hYcl hZ'
      (WeakZilberPink.DimCoset.closure_subset hYcl hπB)
    obtain ⟨t', R'', ht', hZcEq⟩ := hNmap.2 M Zc ⟨t₁, R₁, ht₁, rfl⟩ hZc
    have h2 := hd2 M Zc hZc.1 hZc.2.1
    rw [hZcEq, OptimalProofs.varDim_transl_specialSet Gn t' R'',
      OptimalProofs.varDim_transl_specialSet GJ t₁ R₁, hRnd] at h2
    have hBcl : IsZarClosed (polyMap π Kb ⁻¹' Zc) := isZarClosed_preimage π hZc.1.1
    have hBY : B ⊆ polyMap π Kb ⁻¹' Zc := fun x hx =>
      hZ'Zc (zeroLocus_vanishingIdeal_le _ ⟨x, hx, rfl⟩)
    obtain ⟨Bc, hBc, hBBc⟩ := WeakZilberPink.Optimal.exists_component_superset hBcl hB hBY
    obtain ⟨t, R', ht, hBcEq⟩ := hadm.preimage_special Zc Bc ⟨t', R'', ht', hZcEq⟩ hBc
    refine ⟨t, R', ht, ?_, hBcEq ▸ hBBc⟩
    have h3 : varDim Bc ≤ varDim Zc := by
      rw [← AdmissibleProof.varDim_image hadm Bc]
      exact WeakZilberPink.varDim_mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact hBc.2.1 hx)
    rw [hBcEq, hZcEq, OptimalProofs.varDim_transl_specialSet G t R',
      OptimalProofs.varDim_transl_specialSet Gn t' R''] at h3
    have h3' : R'.dim ≤ R''.dim := by exact_mod_cast h3
    have h2' : R''.dim ≤ R₁.dim + R.dim := by exact_mod_cast h2
    omega

/-- **Generic flatness and going down (proved).** For a polynomial map
`f` over `k̄` and irreducible `Y`, with `Y_1 = closure f(Y)`, there is a dense open `U ⊆ Y_1` such
that for `z ∈ U`, every irreducible component `F` of `Y ∩ f^{-1}(z)` and every irreducible
`A ∋ z` in `Y_1`, some irreducible `B` with `F ⊆ B ⊆ Y ∩ f^{-1}(A)` has
`dim B ≥ dim A + dim F`. Proof: `U` with `Y ∩ f^{-1}(U) → U` flat (EGA IV 6.9.1); the base change
to `A ∩ U` is flat, and at the generic point `ξ` of `F` the dimension formula (EGA IV 6.1.2) gives
`dim O_ξ = dim O_{A,z} + 0 = dim A`, so a component `B_0 ⊇ F` of `Y ∩ f^{-1}(A ∩ U)` has
codimension `dim A` over `F`; take `B` its closure.

Available tools (checked 2026-12-26, all built): generic freeness
`Module.freeLocus_mem_nhds_of_mem_minimalPrimes` / `dense_interior_freeLocus_of_finiteType`
(`TauCeti.RingTheory.Spectrum.Prime.GenericFreeness`, applied to `A = k̄[Y_1] → B = k̄[Y]` at the
minimal prime `0` of the domain `A`: some `a ≠ 0` with `B_p` free over `A_p` for `a ∉ p`);
`Algebra.HasGoingDown.of_flat` (Mathlib); the flat local dimension formula
`ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal` (TauCeti
`RingTheory.KrullDimension.Fiber`, needs `HasGoingDown`); `ringKrullDim_eq_toNat_trdeg` and
catenarity (`TauCeti.RingTheory.UniversallyCatenary`, `Catenary`). Algebraic core: for `P` minimal
over `m_z B` and `p = I(A) ⊆ m_z`, take `Q ⊆ P` minimal over `pB` with `ht(P/Q) = dim (B/pB)_P =
dim (A/p)_{m_z} + dim (B/m_z B)_P = dim A + 0`, then `dim B/Q ≥ ht(P/Q) + dim B/P`. The remaining
work is the dictionary between irreducible closed sets of points and primes (Nullstellensatz).

Proof as formalized: `Infra.GenericFibre.exists_generic_chain` (generic freeness of `k̄[Y]` over
`k̄[Y_1]`, flatness of `k̄[Y]_P` for `P = I(F)` over the free locus, and going down along a chain
of length `dim A = ht(m_z / I(A))` from `I(A)` to `m_z`), translated to points; the dimension
formula is not needed, and `F` only needs to be an irreducible subset of the fibre. -/
theorem generic_fibre {m n : ℕ} (f : Fin m → MvPolynomial (Fin n) Kb) (Y : Set (Fin n → Kb))
    (hY : IsIrred Y) :
    ∃ U : Set (Fin m → Kb),
      U ⊆ zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) ∧ U.Nonempty ∧
      IsZarClosed (zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) \ U) ∧
      ∀ z ∈ U, ∀ F : Set (Fin n → Kb), IsComponentOf F (Y ∩ polyMap f Kb ⁻¹' {z}) →
        ∀ A : Set (Fin m → Kb), IsIrred A → z ∈ A →
          A ⊆ zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) →
          ∃ B : Set (Fin n → Kb), IsIrred B ∧ F ⊆ B ∧ B ⊆ Y ∩ polyMap f Kb ⁻¹' A ∧
            varDim A + varDim F ≤ varDim B := by
  classical
  have hYp := hY.2
  set IY := vanishingIdeal Kb Y with hIY
  have hI1 : vanishingIdeal Kb (polyMap f Kb '' Y) = IY.comap (aeval (R := Kb) f) := by
    rw [polyMap_eq]
    exact WeakZilberPink.vanishingIdeal_image_polyMap f Y
  have hI1p : (IY.comap (aeval (R := Kb) f)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨a, ha, H⟩ := Infra.GenericFibre.exists_generic_chain (aeval (R := Kb) f) IY
  set Y₁ := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) with hY₁
  refine ⟨Y₁ ∩ {z | aeval z a ≠ 0}, Set.inter_subset_left, ?_, ?_, ?_⟩
  · by_contra hne
    apply ha
    have hmem : a ∈ vanishingIdeal Kb Y₁ := by
      rw [mem_vanishingIdeal_iff]
      intro z hz
      by_contra h0
      exact hne ⟨z, hz, h0⟩
    rwa [hY₁, hI1, IsPrime.vanishingIdeal_zeroLocus] at hmem
  · have heq : Y₁ \ (Y₁ ∩ {z | aeval z a ≠ 0}) = Y₁ ∩ zeroLocus Kb (Ideal.span {a}) := by
      rw [zeroLocus_span]
      ext z
      simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_singleton_iff,
        forall_eq, not_and, not_not]
      exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩
    rw [heq]
    exact Infra.isZarClosed_inter ⟨_, rfl⟩ ⟨_, rfl⟩
  intro z hzU F hF A hA hzA hAY₁
  obtain ⟨x0, hx0⟩ := WeakZilberPink.Optimal.irred_nonempty hF.1
  have hFp := hF.1.2
  have hAp := hA.2
  have hFsub : F ⊆ Y ∩ polyMap f Kb ⁻¹' {z} := hF.2.1
  have himF : polyMap f Kb '' F = {z} := by
    ext w
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hFsub hx).2
    · rw [Set.mem_singleton_iff.1 hw]
      exact ⟨x0, hx0, (hFsub hx0).2⟩
  have hPq : (vanishingIdeal Kb F).comap (aeval (R := Kb) f) = vanishingIdeal Kb {z} := by
    rw [← himF, polyMap_eq, WeakZilberPink.vanishingIdeal_image_polyMap]
  have hYP : IY ≤ vanishingIdeal Kb F :=
    vanishingIdeal_anti_mono fun x hx => (hFsub hx).1
  have hmax : ((vanishingIdeal Kb F).comap (aeval (R := Kb) f)).IsMaximal := by
    rw [hPq]; infer_instance
  have haP : a ∉ (vanishingIdeal Kb F).comap (aeval (R := Kb) f) := by
    rw [hPq, mem_vanishingIdeal_singleton_iff]
    exact hzU.2
  have hp1 : IY.comap (aeval (R := Kb) f) ≤ vanishingIdeal Kb A := by
    rw [← hI1]
    exact (le_vanishingIdeal_zeroLocus _).trans (vanishingIdeal_anti_mono hAY₁)
  have hpq : vanishingIdeal Kb A ≤ (vanishingIdeal Kb F).comap (aeval (R := Kb) f) := by
    rw [hPq]
    exact vanishingIdeal_anti_mono (Set.singleton_subset_iff.2 hzA)
  obtain ⟨P₀, hP₀, hYP₀, hP₀P, hpP₀, hdim⟩ :=
    H (vanishingIdeal Kb F) hYP hmax haP (vanishingIdeal Kb A) hp1 hpq
  refine ⟨zeroLocus Kb P₀, WeakZilberPink.DimCoset.isIrred_zeroLocus_prime P₀, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_zeroLocus_iff]
    intro g hg
    exact (mem_vanishingIdeal_iff.1 (hP₀P hg)) x hx
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← WeakZilberPink.Intrinsic.zeroLocus_vanishingIdeal_of_closed hY.1]
      exact zeroLocus_anti_mono hYP₀ hx
    · rw [Set.mem_preimage, ← WeakZilberPink.Intrinsic.zeroLocus_vanishingIdeal_of_closed hA.1,
        mem_zeroLocus_iff]
      intro g hg
      rw [show aeval (polyMap f Kb x) g = aeval x (aeval (R := Kb) f g) from (aeval_bind₁ x f g).symm]
      exact (mem_zeroLocus_iff.1 hx) _ (hpP₀ hg)
  · show ringKrullDim (MvPolynomial (Fin m) Kb ⧸ vanishingIdeal Kb A) +
        ringKrullDim (MvPolynomial (Fin n) Kb ⧸ vanishingIdeal Kb F) ≤
      ringKrullDim (MvPolynomial (Fin n) Kb ⧸ vanishingIdeal Kb (zeroLocus Kb P₀))
    rw [IsPrime.vanishingIdeal_zeroLocus, add_comm]
    exact hdim

/-- `J_W ⊆ H_{R'}` whenever `W ⊆ t + H_{R'}`. -/
theorem closure_subset {R R' : G.RelSys} {W : Set (Fin G.n → Kb)} (hR : R.IsClosureOf Kb W)
    {t : Fin G.n → Kb} (hW : W ⊆ transl t (R'.specialSet Kb)) :
    R.specialSet Kb ⊆ R'.specialSet Kb := by
  obtain ⟨⟨w, hw, -⟩, hmin⟩ := hR
  refine hmin R' ⟨w, hw, ?_⟩
  rw [WeakZilberPink.WeakCIT.transl_eq_of_mem
    (WeakZilberPink.special_isConnAlgSubgroup_proof G R').1.1 (hW hw)]
  exact hW

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
theorem transl_zero' {σ : Type*} (X : Set (σ → Kb)) : transl 0 X = X := by
  simp [transl]

/-- **`lem:projection`, strong form.** The statement `ZilberPinkLowDim.projection` with
the additional conjunct `Q` (last line): if some positive-dimensional optimal `W ⊆ Y` has
`J_W = H_R`, then `dim ⟨Y_1⟩ < dim ⟨Y⟩` for `Y_1 = closure f(Y)` (manuscript, proof of
`lem:points`: `⟨Y_1⟩ ⊆ f(⟨Y⟩)` has dimension `t - dim J`, and `dim J ≥ dim W ≥ 1`). Proof
route: `f = f_N ∘ π` with `π` from `pi_normalization` and `f_N` from `quotient` for `π(H_R)`;
`U` from generic flatness (EGA IV 6.9.1) and the dimension formula for flat maps (EGA IV 6.1.2). -/
theorem projection_strong (hP : DenisAxSchanuel.H_Pink.{v} Fq)
    (hT : DenisAxSchanuel.H_Tate.{v} Fq) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y)
    (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb)
      (U : Set (Fin GJ.n → Kb)),
      IsNormalized GJ ∧ GJ.n + R.dim = G.n ∧
      (∀ x y : Fin G.n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb)) ∧
      U ⊆ MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y)) ∧
      U.Nonempty ∧
      IsZarClosed (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y)) \ U) ∧
      (∀ W ∈ optimalSet G Kb Y, R.IsClosureOf Kb W → (1 : WithBot ℕ∞) ≤ varDim W →
        varDim W < varDim Y →
        W ⊆ Y \ (Y ∩ polyMap f Kb ⁻¹' U) ∨
          ∃ z : Fin GJ.n → Kb, polyMap f Kb '' W = {z} ∧
            z ∈ optimalPoints GJ Kb
              (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y))) ∧
            IsComponentOf W (Y ∩ polyMap f Kb ⁻¹' {z})) ∧
      ((∃ W ∈ optimalSet G Kb Y, R.IsClosureOf Kb W ∧ (1 : WithBot ℕ∞) ≤ varDim W) →
        specialDim GJ Kb
          (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y))) <
          specialDim G Kb Y) := by
  classical
  obtain ⟨GJ, f, hnorm, hdim, hadd, ⟨T, hTfin, hker⟩, himg, hpre⟩ := quotient_map G hP hT R
  obtain ⟨U, hUY1, hUne, hUcl, hfib⟩ := generic_fibre f Y hY
  set Y1 := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) with hY1
  set H := R.specialSet Kb with hH
  have hHgrp : WeakZilberPink.IsAlgSubgroup H :=
    (WeakZilberPink.special_isConnAlgSubgroup_proof G R).1.1
  have hHcl : ∀ (R' : G.RelSys) (x : Fin G.n → Kb), IsZarClosed (transl x (R'.specialSet Kb)) :=
    fun R' x => Infra.isZarClosed_transl x ⟨R'.specialIdeal Kb, rfl⟩
  -- `f(0) = 0`, `H ⊆ ker f`, `f` is constant on cosets of `H`
  have hf0 : polyMap f Kb 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    simpa using this
  have hsub : ∀ x y, polyMap f Kb (x - y) = polyMap f Kb x - polyMap f Kb y := by
    intro x y
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hHker : ∀ h ∈ H, polyMap f Kb h = 0 := by
    have h0 : (0 : Fin G.n → Kb) ∈ {x | polyMap f Kb x = 0} := hf0
    rw [hker] at h0
    obtain ⟨t0, ht0, h0t⟩ := Set.mem_iUnion₂.1 h0
    have heq := WeakZilberPink.WeakCIT.transl_eq_of_mem hHgrp h0t
    rw [transl_zero'] at heq
    intro h hh
    have : h ∈ {x | polyMap f Kb x = 0} := by
      rw [hker]
      exact Set.mem_iUnion₂.2 ⟨t0, ht0, heq ▸ hh⟩
    exact this
  have hconst : ∀ w x, x ∈ transl w H → polyMap f Kb x = polyMap f Kb w := by
    intro w x hx
    rw [WeakZilberPink.WeakCIT.mem_transl_iff] at hx
    have := hsub x w
    rw [hHker _ hx] at this
    exact (sub_eq_zero.1 this.symm)
  -- an irreducible subset of a fibre through `w` lies in `w + H`
  have hfibre : ∀ (w : Fin G.n → Kb) (F : Set (Fin G.n → Kb)), IsIrred F → w ∈ F →
      F ⊆ polyMap f Kb ⁻¹' {polyMap f Kb w} → F ⊆ transl w H := by
    intro w F hF hwF hFf
    have hcov : F ⊆ ⋃ t ∈ hTfin.toFinset, transl (w + t) H := by
      intro x hx
      have hx0 : x - w ∈ {x | polyMap f Kb x = 0} := by
        show polyMap f Kb (x - w) = 0
        rw [hsub, hFf hx, sub_self]
      rw [hker] at hx0
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx0
      refine Set.mem_iUnion₂.2 ⟨t, hTfin.mem_toFinset.2 ht, ?_⟩
      rw [WeakZilberPink.WeakCIT.mem_transl_iff] at hxt ⊢
      rwa [sub_add_eq_sub_sub]
    obtain ⟨t, -, hFt⟩ := irred_subset_of_subset_biUnion' hF hTfin.toFinset _
      (fun t _ => hHcl R (w + t)) hcov
    rw [← WeakZilberPink.WeakCIT.transl_eq_of_mem hHgrp (hFt hwF)] at hFt
    exact hFt
  have hdimS := fun (S : Set (Fin G.n → Kb)) => OptimalProofs.specialDim_spec G S
  refine ⟨GJ, f, U, hnorm, hdim, hadd, ⟨T, hTfin, hker⟩, hUY1, hUne, hUcl, ?_, ?_⟩
  · intro W hWopt hWR hW1 hWlt
    obtain ⟨w, hwW, hWw⟩ := hWR.1
    set z := polyMap f Kb w with hz
    have hfW : polyMap f Kb '' W = {z} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hconst w x (hWw hx)
      · rintro rfl
        exact ⟨w, hwW, rfl⟩
    by_cases hmeet : W ⊆ Y \ (Y ∩ polyMap f Kb ⁻¹' U)
    · exact Or.inl hmeet
    right
    obtain ⟨x, hxW, hx⟩ := Set.not_subset.1 hmeet
    have hxY : x ∈ Y := hWopt.2.1 hxW
    have hzU : z ∈ U := by
      by_contra hzU
      refine hx ⟨hxY, fun hx' => hzU ?_⟩
      have : polyMap f Kb x = z := hconst w x (hWw hxW)
      exact this ▸ hx'.2
    -- `⟨W⟩ = t' + H_{R'}`, and `w + H ⊆ ⟨W⟩`
    obtain ⟨t', R', ht', hR', hWS⟩ := hdimS W
    have hHR' : H ⊆ R'.specialSet Kb := closure_subset G hWR hWS
    have hwS : transl w H ⊆ transl t' (R'.specialSet Kb) := by
      rw [← WeakZilberPink.WeakCIT.transl_eq_of_mem
        (WeakZilberPink.special_isConnAlgSubgroup_proof G R').1.1 (hWS hwW)]
      exact Set.image_mono hHR'
    obtain ⟨dW, hdW⟩ := Infra.varDim_irred_nat hWopt.1
    have hcomp : IsComponentOf W (Y ∩ polyMap f Kb ⁻¹' {z}) := by
      refine ⟨hWopt.1, fun y hy => ⟨hWopt.2.1 hy, hconst w y (hWw hy)⟩, fun F hF hWF hFsub => ?_⟩
      have hFw : F ⊆ transl w H := hfibre w F hF (hWF hwW) fun y hy => (hFsub hy).2
      have hsF : specialDim G Kb F ≤ specialDim G Kb W := by
        rw [← hR']
        exact OptimalProofs.specialDim_le G ht' (hFw.trans hwS)
      by_contra hne
      have hopt := hWopt.2.2 F hF hWF (hFsub.trans Set.inter_subset_left) hne
      obtain ⟨dF, hdF⟩ := Infra.varDim_irred_nat hF
      have hmono := WeakZilberPink.varDim_mono hWF
      rw [hdW, hdF] at hopt hmono
      have h1 : specialDim G Kb W + dF < specialDim G Kb F + dW := by exact_mod_cast hopt
      have h2 : dW ≤ dF := by exact_mod_cast hmono
      omega
    refine ⟨z, hfW, ⟨WeakZilberPink.Anomalous.isIrred_singleton z,
      Set.singleton_subset_iff.2 (hUY1 hzU), fun A hA hzA hAY1 hne => ?_⟩, hcomp⟩
    have hzA' : z ∈ A := hzA rfl
    rw [OptimalProofs.varDim_singleton]
    by_contra hcon
    obtain ⟨dA, hdA⟩ := Infra.varDim_irred_nat hA
    have hlt := Infra.varDim_lt_of_ssubset (WeakZilberPink.Anomalous.isIrred_singleton z) hA
      (ssubset_of_subset_of_ne hzA (Ne.symm hne))
    rw [OptimalProofs.varDim_singleton, hdA] at hlt
    have hdA1 : 0 < dA := by exact_mod_cast hlt
    rw [hdA, add_zero] at hcon
    have hcon' : specialDim GJ Kb A ≤ specialDim GJ Kb {z} + dA := by
      have := not_lt.1 hcon
      exact_mod_cast this
    obtain ⟨B, hB, hWB, hBsub, hBdim⟩ := hfib z hzU W hcomp A hA hzA' hAY1
    obtain ⟨dB, hdB⟩ := Infra.varDim_irred_nat hB
    rw [hdA, hdW, hdB] at hBdim
    have hBdim' : dA + dW ≤ dB := by exact_mod_cast hBdim
    -- `dim ⟨B⟩ ≤ dim ⟨A⟩ + dim J`
    obtain ⟨t₁, R₁, ht₁, hR₁, hAS⟩ := OptimalProofs.specialDim_spec GJ A
    obtain ⟨t'', R'', ht'', hR'', hBS⟩ := hpre t₁ R₁ ht₁ B hB
      fun y hy => hAS (hBsub hy).2
    have hsB : specialDim G Kb B ≤ specialDim GJ Kb A + R.dim := by
      rw [← hR₁]
      exact (OptimalProofs.specialDim_le G ht'' hBS).trans hR''
    -- `dim ⟨z⟩ + dim J ≤ dim ⟨W⟩`
    obtain ⟨t₂, R₂, ht₂, hR₂, himgS⟩ := himg t' R' ht' hHR'
    have hsz : specialDim GJ Kb {z} ≤ R₂.dim :=
      OptimalProofs.specialDim_le GJ ht₂
        (Set.singleton_subset_iff.2 (himgS ⟨w, hWS hwW, rfl⟩))
    have hBW : B ≠ W := by
      rintro rfl
      rw [hdW] at hdB
      have : dW = dB := by exact_mod_cast hdB
      omega
    have hopt := hWopt.2.2 B hB hWB (hBsub.trans Set.inter_subset_left) hBW
    rw [hdW, hdB] at hopt
    have hopt' : specialDim G Kb W + dB < specialDim G Kb B + dW := by exact_mod_cast hopt
    omega
  · rintro ⟨W, hWopt, hWR, hW1⟩
    obtain ⟨t', R', ht', hR', hYS⟩ := hdimS Y
    have hHR' : H ⊆ R'.specialSet Kb := closure_subset G hWR (hWopt.2.1.trans hYS)
    obtain ⟨t₁, R₁, ht₁, hR₁, himgS⟩ := himg t' R' ht' hHR'
    have hcl1 : IsZarClosed (transl t₁ (R₁.specialSet Kb)) :=
      Infra.isZarClosed_transl t₁ ⟨R₁.specialIdeal Kb, rfl⟩
    have hY1S : Y1 ⊆ transl t₁ (R₁.specialSet Kb) :=
      (zeroLocus_anti_mono (vanishingIdeal_anti_mono ((Set.image_mono hYS).trans himgS))).trans
        (WeakZilberPink.Intrinsic.zeroLocus_vanishingIdeal_of_closed hcl1).le
    have hs1 : specialDim GJ Kb Y1 ≤ R₁.dim := OptimalProofs.specialDim_le GJ ht₁ hY1S
    -- `dim J ≥ dim W ≥ 1`
    obtain ⟨w, hwW, hWw⟩ := hWR.1
    have hRd := (WeakZilberPink.varDim_mono hWw).trans_eq
      (OptimalProofs.varDim_transl_specialSet G w R)
    have hR1 : 1 ≤ R.dim := by
      have := hW1.trans hRd
      exact_mod_cast this
    change specialDim GJ Kb Y1 < specialDim G Kb Y
    omega

/-- **`lem:optweak`, consequence, first half.** The first conjunct of
`ZilberPinkLowDim.optimal_weaklyOptimal_proof` (task ZL-9). -/
theorem optimal_weaklyOptimal_loc {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (hP : DenisAxSchanuel.H_Pink.{u} Fq) (hT : DenisAxSchanuel.H_Tate.{u} Fq)
    (W V : Set (Fin G.n → C)) (hV : IsIrred V) (hW : IsOptimal G C W V) :
    G.IsWeaklyOptimal C W V :=
  (ZilberPinkLowDim.optimal_weaklyOptimal_proof G hP hT W V hV hW).1

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- The fibre over the unique point of `C^0` of `I` renamed into `C^n × C^0` is the zero set of
`I`. -/
theorem fibre_rename_inl {n : ℕ} {C : Type*} [Field C] [Algebra Kb C]
    (I : Ideal (MvPolynomial (Fin n) Kb)) (p : Fin 0 → C) :
    WeakZilberPink.fibre (I.map (rename (Sum.inl : Fin n → Fin n ⊕ Fin 0))) p = zeroLocus C I := by
  ext y
  simp only [WeakZilberPink.fibre, Set.mem_ofPred_eq, mem_zeroLocus_iff]
  constructor
  · intro h g hg
    have := h _ (Ideal.mem_map_of_mem _ hg)
    rw [aeval_rename] at this
    exact this
  · intro h f hf
    refine Submodule.span_induction (p := fun f _ => aeval (Sum.elim y p) f = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
    rintro _ ⟨g, hg, rfl⟩
    rw [aeval_rename]
    exact h g hg

/-- **`thm:W3` for one variety over `k̄`.** `Σ(Y)` is finite: finitely many `R` cover the special
closures `J_W` of the weakly optimal `W ⊆ Y`. This is `WeakZilberPink.optimal_proof` for the
trivial family (`m = 0`, `IU` the vanishing ideal of `Y`), whose hypothesis `hirr` is
`Infra.GeomIrred.isIrred_zeroLocus_vanishingIdeal_ext`. -/
theorem weaklyOptimal_closure_finite (hP : DenisAxSchanuel.H_Pink.{v} Fq)
    (hT : DenisAxSchanuel.H_Tate.{v} Fq) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ W : Set (Fin G.n → Kb), G.IsWeaklyOptimal Kb W Y → ∃ R ∈ Sig, R.IsClosureOf Kb W := by
  obtain ⟨Sig, hfin, hSig⟩ := WeakZilberPink.optimal_proof G hP hT (m := 0) ⊥
    ((vanishingIdeal Kb Y).map (rename (Sum.inl : Fin G.n → Fin G.n ⊕ Fin 0)))
    (fun C _ _ _ p _ => by
      rw [fibre_rename_inl]
      exact Infra.GeomIrred.isIrred_zeroLocus_vanishingIdeal_ext hY)
  refine ⟨Sig, hfin, fun W hW => ?_⟩
  have hfib : WeakZilberPink.fibre ((vanishingIdeal Kb Y).map
      (rename (Sum.inl : Fin G.n → Fin G.n ⊕ Fin 0))) (Fin.elim0 : Fin 0 → Kb) = Y := by
    rw [fibre_rename_inl]
    exact WeakZilberPink.Intrinsic.zeroLocus_vanishingIdeal_of_closed hY.1
  refine hSig Kb Fin.elim0 ?_ W (hfib.symm ▸ hW)
  rw [mem_zeroLocus_iff]
  intro f hf
  rw [(Submodule.mem_bot _).1 hf, map_zero]

/-- `J_W` for `W ∈ Opt(Y)` ranges over finitely many special subgroups (`lem:optweak` and
`thm:W3`). -/
theorem optimal_closure_finite (hP : DenisAxSchanuel.H_Pink.{v} Fq)
    (hT : DenisAxSchanuel.H_Tate.{v} Fq) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ W ∈ optimalSet G Kb Y, ∃ R ∈ Sig, R.IsClosureOf Kb W := by
  obtain ⟨Sig, hfin, hSig⟩ := weaklyOptimal_closure_finite G hP hT Y hY
  exact ⟨Sig, hfin, fun W hW => hSig W (optimal_weaklyOptimal_loc G hP hT W Y hY hW)⟩

end Helpers

/-! ## 3. `projection` -/

section Main

variable (G : ProdModule Fq Kb)

/-- The frozen `projection` (its last conjunct added at the freeze, msg 2830) is
`projection_strong`. -/
theorem projection_proof (hP : DenisAxSchanuel.H_Pink.{v} Fq)
    (hT : DenisAxSchanuel.H_Tate.{v} Fq) (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y)
    (R : G.RelSys) :
    ∃ (GJ : ProdModule Fq Kb) (f : Fin GJ.n → MvPolynomial (Fin G.n) Kb)
      (U : Set (Fin GJ.n → Kb)),
      IsNormalized GJ ∧ GJ.n + R.dim = G.n ∧
      (∀ x y : Fin G.n → Kb, polyMap f Kb (x + y) = polyMap f Kb x + polyMap f Kb y) ∧
      (∃ T : Set (Fin G.n → Kb), T.Finite ∧
        {x | polyMap f Kb x = 0} = ⋃ t ∈ T, transl t (R.specialSet Kb)) ∧
      U ⊆ MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y)) ∧
      U.Nonempty ∧
      IsZarClosed (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y)) \ U) ∧
      (∀ W ∈ optimalSet G Kb Y, R.IsClosureOf Kb W → (1 : WithBot ℕ∞) ≤ varDim W →
        varDim W < varDim Y →
        W ⊆ Y \ (Y ∩ polyMap f Kb ⁻¹' U) ∨
          ∃ z : Fin GJ.n → Kb, polyMap f Kb '' W = {z} ∧
            z ∈ optimalPoints GJ Kb
              (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y))) ∧
            IsComponentOf W (Y ∩ polyMap f Kb ⁻¹' {z})) ∧
      ((∃ W ∈ optimalSet G Kb Y, R.IsClosureOf Kb W ∧ (1 : WithBot ℕ∞) ≤ varDim W) →
        specialDim GJ Kb
          (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' Y))) <
          specialDim G Kb Y) :=
  projection_strong G hP hT Y hY R

/-! ## 4. `reduction_to_points` -/

/-- The core induction of `lem:points`: for `dim Y ≤ d`, finitely many positive-dimensional
optimal subvarieties. -/
theorem posOptimal_finite (hP : DenisAxSchanuel.H_Pink.{v} Fq)
    (hT : DenisAxSchanuel.H_Tate.{v} Fq) (t : ℕ)
    (hind : ∀ (G' : ProdModule Fq Kb) (Y' : Set (Fin G'.n → Kb)), IsIrred Y' →
      specialDim G' Kb Y' < t → (optimalSet G' Kb Y').Finite) (d : ℕ) :
    ∀ Y : Set (Fin G.n → Kb), IsIrred Y → specialDim G Kb Y = t → varDim Y ≤ d →
      {W ∈ optimalSet G Kb Y | (1 : WithBot ℕ∞) ≤ varDim W}.Finite := by
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro Y hY hYt hYd
  classical
  obtain ⟨Sig, hSigfin, hSig⟩ := optimal_closure_finite G hP hT Y hY
  -- the positive-dimensional optimal `W ≠ Y` with `J_W = H_R`
  let SR : G.RelSys → Set (Set (Fin G.n → Kb)) := fun R =>
    {W | W ∈ optimalSet G Kb Y ∧ R.IsClosureOf Kb W ∧ (1 : WithBot ℕ∞) ≤ varDim W ∧
      varDim W < varDim Y}
  have hcover : {W ∈ optimalSet G Kb Y | (1 : WithBot ℕ∞) ≤ varDim W} ⊆
      {Y} ∪ ⋃ R ∈ Sig, SR R := by
    rintro W ⟨hWopt, hW1⟩
    by_cases hWY : W = Y
    · exact Or.inl hWY
    right
    obtain ⟨R, hR, hRW⟩ := hSig W hWopt
    refine Set.mem_biUnion hR ⟨hWopt, hRW, hW1, ?_⟩
    exact Infra.varDim_lt_of_ssubset hWopt.1 hY (ssubset_of_subset_of_ne hWopt.2.1 hWY)
  refine (Set.Finite.union (Set.finite_singleton Y)
    (hSigfin.biUnion fun R _ => ?_)).subset hcover
  -- finiteness of `SR R`
  by_cases hne : (SR R).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.finite_empty
  obtain ⟨GJ, f, U, -, -, -, -, hU1, hUne, hUcl, hdich, hQ⟩ := projection_strong G hP hT Y hY R
  set Y1 := zeroLocus Kb (vanishingIdeal Kb (polyMap f Kb '' Y)) with hY1
  obtain ⟨W0, hW0opt, hW0R, hW01, -⟩ := hne
  have hY1t : specialDim GJ Kb Y1 < t := hYt ▸ hQ ⟨W0, hW0opt, hW0R, hW01⟩
  have hY1irr : IsIrred Y1 := isIrred_closure_image f hY
  have hOpt0 : (optimalPoints GJ Kb Y1).Finite :=
    optimalPoints_finite GJ (hind GJ Y1 hY1irr hY1t)
  -- the closed set `Y ∖ Y_0`
  set Z := Y \ (Y ∩ polyMap f Kb ⁻¹' U) with hZ
  have hfY : polyMap f Kb '' Y ⊆ Y1 := zeroLocus_vanishingIdeal_le _
  have hZeq : Z = Y ∩ polyMap f Kb ⁻¹' (Y1 \ U) := by
    ext x
    simp only [hZ, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, not_and]
    constructor
    · rintro ⟨hx, hxU⟩
      exact ⟨hx, hfY ⟨x, hx, rfl⟩, hxU hx⟩
    · rintro ⟨hx, -, hxU⟩
      exact ⟨hx, fun _ => hxU⟩
  have hZcl : IsZarClosed Z := by
    rw [hZeq]
    exact Infra.isZarClosed_inter hY.1 (isZarClosed_preimage f hUcl)
  have hZY : Z ⊆ Y := Set.sdiff_subset
  have hYZ : ¬ Y ⊆ Z := by
    intro hsub
    obtain ⟨I, hI⟩ := hUcl
    have himg : polyMap f Kb '' Y ⊆ zeroLocus Kb I := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← hI]
      have := hsub hy
      rw [hZeq] at this
      exact this.2
    have hle : I ≤ vanishingIdeal Kb (polyMap f Kb '' Y) :=
      (le_vanishingIdeal_zeroLocus I).trans (vanishingIdeal_anti_mono himg)
    have hY1sub : Y1 ⊆ Y1 \ U := by
      rw [hI]
      exact zeroLocus_anti_mono hle
    obtain ⟨u, hu⟩ := hUne
    exact (hY1sub (hU1 hu)).2 hu
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hY
  have hkd : k ≤ d := by rw [hk] at hYd; exact_mod_cast hYd
  -- cover of `SR R`
  have hcov2 : SR R ⊆
      (⋃ Y'' ∈ {Y'' | IsComponentOf Y'' Z},
        {W ∈ optimalSet G Kb Y'' | (1 : WithBot ℕ∞) ≤ varDim W}) ∪
      ⋃ z ∈ optimalPoints GJ Kb Y1, {W | IsComponentOf W (Y ∩ polyMap f Kb ⁻¹' {z})} := by
    rintro W ⟨hWopt, hWR, hW1, hWlt⟩
    rcases hdich W hWopt hWR hW1 hWlt with hWZ | ⟨z, -, hz, hcomp⟩
    · left
      obtain ⟨Y'', hY''c, hWY''⟩ :=
        WeakZilberPink.Optimal.exists_component_superset hZcl hWopt.1 hWZ
      refine Set.mem_biUnion (x := Y'') hY''c ⟨?_, hW1⟩
      exact optimal_hered G hWopt hY''c.1 hWY'' (hY''c.2.1.trans hZY)
    · right
      exact Set.mem_biUnion hz hcomp
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hcov2
  · refine (Infra.setOf_isComponentOf_finite hZcl).biUnion fun Y'' hY''c => ?_
    have hY''irr : IsIrred Y'' := hY''c.1
    have hY''Y : Y'' ⊆ Y := hY''c.2.1.trans hZY
    have hY''ne : Y'' ≠ Y := fun h => hYZ (h ▸ hY''c.2.1)
    have hlt := Infra.varDim_lt_of_ssubset hY''irr hY (ssubset_of_subset_of_ne hY''Y hY''ne)
    obtain ⟨k'', hk''⟩ := Infra.varDim_irred_nat hY''irr
    rw [hk, hk''] at hlt
    have hk''k : k'' < k := by exact_mod_cast hlt
    have hsd : specialDim G Kb Y'' ≤ t := hYt ▸ specialDim_mono G hY''Y
    rcases lt_or_eq_of_le hsd with hlt' | heq
    · exact (hind G Y'' hY''irr hlt').subset fun W hW => hW.1
    · exact IH k'' (by omega) Y'' hY''irr heq (by rw [hk''])
  · refine hOpt0.biUnion fun z _ => ?_
    refine Infra.setOf_isComponentOf_finite ?_
    exact Infra.isZarClosed_inter hY.1
      (isZarClosed_preimage f (WeakZilberPink.Anomalous.isIrred_singleton z).1)

theorem reduction_to_points_proof (hP : DenisAxSchanuel.H_Pink.{v} Fq)
    (hT : DenisAxSchanuel.H_Tate.{v} Fq) (t : ℕ) (ht : 1 ≤ t)
    (hind : ∀ (G' : ProdModule Fq Kb) (Y' : Set (Fin G'.n → Kb)), IsIrred Y' →
      specialDim G' Kb Y' < t → (optimalSet G' Kb Y').Finite)
    (Y : Set (Fin G.n → Kb)) (hY : IsIrred Y) (hYt : specialDim G Kb Y = t) :
    {W ∈ optimalSet G Kb Y | (1 : WithBot ℕ∞) ≤ varDim W}.Finite ∧
      ((optimalSet G Kb Y).Finite ↔ (optimalPoints G Kb Y).Finite) := by
  have _ := ht
  obtain ⟨k, hk⟩ := Infra.varDim_irred_nat hY
  have hpos := posOptimal_finite G hP hT t hind k Y hY hYt (le_of_eq hk)
  refine ⟨hpos, fun h => optimalPoints_finite G h, fun h => ?_⟩
  refine ((hpos.union (h.image fun x => ({x} : Set (Fin G.n → Kb))))).subset ?_
  intro W hW
  by_cases h1 : (1 : WithBot ℕ∞) ≤ varDim W
  · exact Or.inl ⟨hW, h1⟩
  · obtain ⟨x, rfl⟩ := eq_singleton_of_varDim_lt_one hW.1 h1
    exact Or.inr ⟨x, hW, rfl⟩

end Main

end

end Proofs.Projection

end ZilberPinkLowDim
