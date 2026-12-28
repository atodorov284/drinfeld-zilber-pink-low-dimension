module

public import DrinfeldZilberPinkLowDim.Proofs.ZL1
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.SpecialTransl

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Task ZL-2: `lem:normalized`(b), second part, and (c)

`normalized_closed_subgroup_proof` and `normalized_inter_proof` have the types of the draft
statements `ZilberPinkLowDim.normalized_closed_subgroup` and `normalized_inter`.

* (b) Let `M` be a closed subgroup with `Φ_T(M) ⊆ M`. Its identity component `M^0`
  (`Infra/AlgGroup.lean`) is a connected algebraic subgroup with `Φ_T(M^0) ⊆ M^0`, hence special
  (`prop:W2`, `submodule_special_proof`). `M` is covered by finitely many cosets `r + M^0`, `r ∈ S`;
  the maps `r ↦ (the coset of Φ_{T^k}(r))` on `S` take finitely many values, so two of them agree for
  `k = i ≠ j`, and `e = T^i - T^j` kills `M/M^0`.
* (c) On a normalized product every special subgroup is `Φ_T`-stable (`submodule_iff_blocks_proof`,
  all `m_i = 1`). If `z ∈ ⋂ (t_j + H_j)`, then `⋂ (t_j + H_j) = z + M` with `M = ⋂ H_j`, so a
  component is `z + M^0` with `M^0` special by (b). With `a` killing every `t_j` and `e` killing
  `M/M^0`, `Φ_{ea}(z) ∈ M^0`, and divisibility of `M^0` (`normalized_divisible_proof`) gives
  `w ∈ M^0` with `Φ_{ea}(w) = Φ_{ea}(z)`, so `z + M^0 = t + M^0` with `t = z - w` torsion.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial
open ZilberPinkLowDim.Infra.AlgGroup

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace ZL2

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem isZarClosed_iInter {σ : Type*} {ι : Sort*} (X : ι → Set (σ → C))
    (h : ∀ j, IsZarClosed (X j)) : IsZarClosed (⋂ j, X j) := by
  choose I hI using h
  refine ⟨⨆ j, I j, ?_⟩
  ext x
  have key : ∀ J : Ideal (MvPolynomial σ C), x ∈ zeroLocus C J ↔
      J ≤ RingHom.ker (MvPolynomial.aeval (R := C) x) := fun J =>
    ⟨fun hx p hp => RingHom.mem_ker.2 (hx p hp), fun hx p hp => RingHom.mem_ker.1 (hx hp)⟩
  simp only [Set.mem_iInter]
  rw [key, iSup_le_iff]
  exact forall_congr' fun j => by rw [hI j, key]

theorem Phi_sub_left (a b : Polynomial Fq) (x : Fin G.n → C) :
    G.Phi C (a - b) x = G.Phi C a x - G.Phi C b x := by
  have h := ZilberPink.Infra.Phi_add_left G C (a - b) b x
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem Phi_X_pow_mem {M : Set (Fin G.n → C)} (hTM : ∀ y ∈ M, G.Phi C Polynomial.X y ∈ M)
    (k : ℕ) : ∀ y ∈ M, G.Phi C (Polynomial.X ^ k) y ∈ M := by
  induction k with
  | zero => intro y hy; rw [pow_zero, ZilberPink.Infra.Phi_one]; exact hy
  | succ k ih =>
    intro y hy
    rw [pow_succ', ZilberPink.Infra.Phi_mul']
    exact hTM _ (ih y hy)

/-- `Φ_T(M^0) ⊆ M^0`. -/
theorem idComp_phiT {M : Set (Fin G.n → C)} (hM : IsAlgSubgroup M)
    (hTM : ∀ y ∈ M, G.Phi C Polynomial.X y ∈ M) :
    ∀ y ∈ idComp M, G.Phi C Polynomial.X y ∈ idComp M := by
  have hc := idComp_isConnAlgSubgroup hM
  have hsub : G.Phi C Polynomial.X '' idComp M ⊆ idComp M := by
    refine subset_idComp hM ?_ ⟨0, hc.1.zero_mem, ZilberPink.Infra.Phi_zero' G C _⟩ ?_
    · rw [ZL1.image_phi_eq_polyMap]
      exact DimCoset.isPrime_image_polyMap _ hc.2
    · rintro _ ⟨y, hy, rfl⟩
      exact hTM _ (idComp_subset M hy)
  exact fun y hy => hsub ⟨y, hy, rfl⟩

/-- `M/M^0` is killed by some `e ≠ 0`. -/
theorem exists_killing {M : Set (Fin G.n → C)} (hM : IsAlgSubgroup M)
    (hTM : ∀ y ∈ M, G.Phi C Polynomial.X y ∈ M) :
    ∃ e : Polynomial Fq, e ≠ 0 ∧ ∀ y ∈ M, G.Phi C e y ∈ idComp M := by
  classical
  have hc := idComp_isConnAlgSubgroup hM
  have hstab := ZL1.phi_mapsTo_of_phiT G (idComp M) hc (idComp_phiT G hM hTM)
  obtain ⟨S, hSM, hcov⟩ := exists_finset_cosets hM
  have hex : ∀ (k : ℕ) (r : S), ∃ r' : S, G.Phi C (Polynomial.X ^ k) r - r' ∈ idComp M := by
    intro k r
    obtain ⟨r', hr', h⟩ := hcov _ (Phi_X_pow_mem G hTM k r (hSM r.2))
    exact ⟨⟨r', hr'⟩, h⟩
  choose g hg using hex
  obtain ⟨i, j, hij, hgij⟩ := Finite.exists_ne_map_eq_of_infinite g
  refine ⟨Polynomial.X ^ i - Polynomial.X ^ j, ?_, ?_⟩
  · intro h
    have := congrArg Polynomial.natDegree (sub_eq_zero.1 h)
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at this
    exact hij this
  · intro y hy
    obtain ⟨r, hr, hyr⟩ := hcov y hy
    have e1 : G.Phi C (Polynomial.X ^ i - Polynomial.X ^ j) y =
        G.Phi C (Polynomial.X ^ i - Polynomial.X ^ j) (y - r) +
          ((G.Phi C (Polynomial.X ^ i) r - g i ⟨r, hr⟩) -
            (G.Phi C (Polynomial.X ^ j) r - g j ⟨r, hr⟩)) := by
      rw [ZilberPink.Infra.Phi_sub', Phi_sub_left G _ _ r, hgij]
      abel
    rw [e1]
    refine hc.1.add_mem _ (hstab _ _ hyr) _ ?_
    have h1 := hg i ⟨r, hr⟩
    have h2 := hg j ⟨r, hr⟩
    have := hc.1.add_mem _ h1 _ (hc.1.neg_mem _ h2)
    rwa [← sub_eq_add_neg] at this

end ZL2

/-- **`lem:normalized`(b), second part**, the draft `normalized_closed_subgroup`. -/
theorem normalized_closed_subgroup_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (hG : IsNormalized G) (M : Set (Fin G.n → C)) (hM : IsAlgSubgroup M)
    (hTM : ∀ y ∈ M, G.Phi C Polynomial.X y ∈ M) :
    (∃ R : G.RelSys, idComp M = R.specialSet C) ∧
      ∃ e : Polynomial Fq, e ≠ 0 ∧ ∀ y ∈ M, G.Phi C e y ∈ idComp M := by
  refine ⟨?_, ZL2.exists_killing G hM hTM⟩
  have hX : 0 < (Polynomial.X : Polynomial Fq).natDegree := by
    rw [Polynomial.natDegree_X]; exact one_pos
  obtain ⟨R, hR⟩ := (submodule_special_proof G hP hT Polynomial.X hX (idComp M)
    (idComp_isConnAlgSubgroup hM) (ZL2.idComp_phiT G hM hTM)).2
  exact ⟨R, hR⟩

namespace ZL2

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- On a normalized product every special subgroup is a sub-`Φ`-module. -/
theorem isSubModule_specialSet (hG : IsNormalized G) (R : G.RelSys) :
    G.IsSubModule C (R.specialSet C) := by
  rw [submodule_iff_blocks_proof]
  intro v hv μ
  by_cases hμ : μ = 1
  · have : (fun i => if G.m i = μ then v i else 0) = v := by
      funext i; simp [hG.1 i, hμ]
    rw [this]; exact hv
  · have : (fun i => if G.m i = μ then v i else 0) = 0 := by
      funext i
      have : G.m i ≠ μ := by rw [hG.1 i]; exact Ne.symm hμ
      simp [this]
    rw [this]; exact Submodule.zero_mem _

end ZL2

/-- **`lem:normalized`(c)**, the draft `normalized_inter`. -/
theorem normalized_inter_proof (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hG : IsNormalized G)
    {ι : Type*} [Finite ι] (S : ι → Set (Fin G.n → C)) (hS : ∀ j, IsSpecialVar G C (S j))
    (Z : Set (Fin G.n → C)) (hZ : IsComponentOf Z (⋂ j, S j)) : IsSpecialVar G C Z := by
  classical
  haveI := Fintype.ofFinite ι
  choose t R ht hSt using hS
  set M : Set (Fin G.n → C) := ⋂ j, (R j).specialSet C with hMdef
  have hsub : ∀ j, G.IsSubModule C ((R j).specialSet C) := fun j =>
    ZL2.isSubModule_specialSet G hG (R j)
  have hM : IsAlgSubgroup M := by
    refine ⟨ZL2.isZarClosed_iInter _ fun j => (hsub j).1.1.closed, ?_, ?_, ?_⟩
    · exact Set.mem_iInter.2 fun j => (hsub j).1.1.zero_mem
    · intro x hx y hy
      rw [Set.mem_iInter] at hx hy ⊢
      exact fun j => (hsub j).1.1.add_mem _ (hx j) _ (hy j)
    · intro x hx
      rw [Set.mem_iInter] at hx ⊢
      exact fun j => (hsub j).1.1.neg_mem _ (hx j)
  have hTM : ∀ y ∈ M, G.Phi C Polynomial.X y ∈ M := by
    intro y hy
    rw [Set.mem_iInter] at hy ⊢
    exact fun j => (hsub j).2 _ (hy j)
  obtain ⟨z, hz⟩ := DimCoset.nonempty_of_irred hZ.1
  have hzS : ∀ j, z ∈ transl (t j) ((R j).specialSet C) := fun j => by
    rw [← hSt j]; exact Set.mem_iInter.1 (hZ.2.1 hz) j
  have hinter : (⋂ j, S j) = transl z M := by
    ext y
    simp only [Set.mem_iInter, hMdef, mem_transl_iff]
    refine forall_congr' fun j => ?_
    rw [hSt j, ← transl_eq_of_mem (hsub j).1.1 (hzS j), mem_transl_iff]
  rw [hinter] at hZ
  have hZeq := component_transl_eq hM hZ hz
  obtain ⟨⟨R', hR'⟩, e, he, hke⟩ := normalized_closed_subgroup_proof G hP hT hG M hM hTM
  -- an annihilator of all `t j`
  have hta : ∀ j, ∃ a : Polynomial Fq, a ≠ 0 ∧ G.Phi C a (t j) = 0 := ht
  choose a ha0 hat using hta
  set A := ∏ j, a j with hA
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha0 j
  have hAt : ∀ j, G.Phi C A (t j) = 0 := by
    intro j
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    rw [hA, hb, mul_comm]
    exact ZilberPink.Infra.Phi_mul_eq_zero G C _ _ (hat j)
  have hAz : G.Phi C A z ∈ M := by
    rw [Set.mem_iInter]
    intro j
    have h1 := hzS j
    rw [mem_transl_iff] at h1
    have h2 := ZL1.phi_mapsTo_of_phiT G _ (hsub j).1 (hsub j).2 A _ h1
    rwa [ZilberPink.Infra.Phi_sub', hAt j, sub_zero] at h2
  have hc := idComp_isConnAlgSubgroup hM
  have hsubM0 : G.IsSubModule C (idComp M) := ⟨hc, ZL2.idComp_phiT G hM hTM⟩
  have heA : e * A ≠ 0 := mul_ne_zero he hA0
  have hmem : G.Phi C (e * A) z ∈ idComp M := by
    rw [ZilberPink.Infra.Phi_mul']; exact hke _ hAz
  rw [← normalized_divisible_proof G hG (idComp M) hsubM0 (e * A) heA] at hmem
  obtain ⟨w, hw, hwz⟩ := hmem
  refine ⟨z - w, R', ⟨e * A, heA, ?_⟩, ?_⟩
  · rw [ZilberPink.Infra.Phi_sub', hwz, sub_self]
  · rw [hZeq, ← hR']
    symm
    apply transl_eq_of_mem hc.1
    rw [mem_transl_iff]
    have := hc.1.neg_mem _ hw
    simpa using this


/-! ## `lem:pi`(c) and the special closure, from the normalization

The frozen companion interface has no normalization `π : G → G^♮`; its existence with the
properties used here is the draft statement `pi_normalization` (task ZL-6, deviation D3). The
general-product results are therefore proved from the hypothesis `PiHyp G C`: a normalized `Gn`
and an admissible `π : G → Gn` (both implied by `pi_normalization`). -/

namespace ZL2

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- The conclusion of `pi_normalization` used for `lem:pi`(c): a normalized product `Gn` and an
admissible map `π : G → Gn`. -/
def PiHyp : Prop :=
  ∃ (Gn : ProdModule Fq Kb) (π : Fin Gn.n → MvPolynomial (Fin G.n) Kb),
    IsNormalized Gn ∧ IsAdmissible G Gn C π

variable {G C}

/-- An irreducible set inside a finite union of closed sets lies in one of them. -/
theorem subset_of_subset_biUnion {σ ι : Type*} {V : Set (σ → C)} (hV : IsIrred V)
    (s : Finset ι) (A : ι → Set (σ → C)) (hA : ∀ i ∈ s, IsZarClosed (A i))
    (h : V ⊆ ⋃ i ∈ s, A i) : ∃ i ∈ s, V ⊆ A i := by
  classical
  by_contra hne
  push Not at hne
  have key : ∀ i ∈ s, ∃ p : MvPolynomial σ C,
      (∀ z ∈ A i, aeval z p = 0) ∧ p ∉ vanishingIdeal C V := by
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
  have : (vanishingIdeal C V).IsPrime := hV.2
  have hprod : ∏ i ∈ s, p i ∈ vanishingIdeal C V := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (h hz)
    rw [map_prod]
    exact Finset.prod_eq_zero hi (hp1 i hi z hzi)
  obtain ⟨i, hi, hmem⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  exact hp2 i hi hmem

theorem isZarClosed_preimage_polyMap {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) C)
    {W : Set (Fin m → C)} (hW : IsZarClosed W) :
    IsZarClosed (WeakZilberPink.polyMap P ⁻¹' W) := by
  obtain ⟨I, rfl⟩ := hW
  refine ⟨Ideal.map (MvPolynomial.aeval (R := C) P) I, ?_⟩
  ext x
  have key : ∀ J : Ideal (MvPolynomial (Fin n) C), x ∈ zeroLocus C J ↔
      J ≤ RingHom.ker (MvPolynomial.aeval (R := C) x) := fun J =>
    ⟨fun hx p hp => RingHom.mem_ker.2 (hx p hp), fun hx p hp => RingHom.mem_ker.1 (hx hp)⟩
  have hev : ∀ f, MvPolynomial.aeval x (MvPolynomial.aeval (R := C) P f) =
      MvPolynomial.aeval (WeakZilberPink.polyMap P x) f := fun f => by
    exact WeakZilberPink.eval_aeval_polyMap P x f
  rw [Set.mem_preimage, key, Ideal.map_le_iff_le_comap]
  constructor
  · intro hx f hf
    rw [Ideal.mem_comap, RingHom.mem_ker, hev]
    exact hx f hf
  · intro hx f hf
    have := hx hf
    rwa [Ideal.mem_comap, RingHom.mem_ker, hev] at this

theorem isZarClosed_of_isSpecialVar {G' : ProdModule Fq Kb} {S : Set (Fin G'.n → C)}
    (hS : IsSpecialVar G' C S) : IsZarClosed S := by
  obtain ⟨t, R, _, rfl⟩ := hS
  exact Optimal.isZarClosed_transl t (SpecialGeneric.specialSet_isZarClosed C R)

/-- **`lem:pi`(c)** from the normalization. -/
theorem special_inter_of_pi (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (hpi : PiHyp G C)
    {ι : Type*} [Finite ι] (S : ι → Set (Fin G.n → C)) (hS : ∀ j, IsSpecialVar G C (S j))
    (Z : Set (Fin G.n → C)) (hZ : IsComponentOf Z (⋂ j, S j)) : IsSpecialVar G C Z := by
  classical
  obtain ⟨Gn, π, hGn, hadm⟩ := hpi
  set Q : Fin Gn.n → MvPolynomial (Fin G.n) C := fun i => MvPolynomial.map (algebraMap Kb C) (π i)
  have hpQ : polyMap π C = WeakZilberPink.polyMap Q := by
    funext x i
    simp only [polyMap, WeakZilberPink.polyMap, Q, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hSn : ∀ j, IsSpecialVar Gn C (polyMap π C '' S j) := fun j => hadm.image_special _ (hS j)
  have hInter : IsZarClosed (⋂ j, polyMap π C '' S j) :=
    isZarClosed_iInter _ fun j => isZarClosed_of_isSpecialVar (hSn j)
  have hZn : polyMap π C '' Z ⊆ ⋂ j, polyMap π C '' S j :=
    Set.subset_iInter fun j => Set.image_mono fun z hz => Set.mem_iInter.1 (hZ.2.1 hz) j
  have hirr : IsIrred (zcl (polyMap π C '' Z)) := by
    refine DimCoset.isIrred_closure ?_
    rw [hpQ]
    exact DimCoset.isPrime_image_polyMap Q hZ.1.2
  obtain ⟨W, hW, hWsub⟩ := DimCoset.exists_component_superset' hirr hInter
    (DimCoset.closure_subset hInter hZn)
  have hWsp : IsSpecialVar Gn C W := normalized_inter_proof Gn hP hT hGn _ hSn W hW
  have hZW : Z ⊆ polyMap π C ⁻¹' W := fun z hz => hWsub (subset_zcl _ ⟨z, hz, rfl⟩)
  have hpre : IsZarClosed (polyMap π C ⁻¹' W) := by
    rw [hpQ]; exact isZarClosed_preimage_polyMap Q (isZarClosed_of_isSpecialVar hWsp)
  obtain ⟨Z', hZ', hZZ'⟩ := DimCoset.exists_component_superset' hZ.1 hpre hZW
  have hZ'sp := hadm.preimage_special W Z' hWsp hZ'
  obtain ⟨z, hz⟩ := DimCoset.nonempty_of_irred hZ.1
  have hZ'S : ∀ j, Z' ⊆ S j := by
    intro j
    obtain ⟨t, R, _, hSt⟩ := hS j
    set K := hadm.finite_ker.toFinset
    have hcov : Z' ⊆ ⋃ κ ∈ K, transl κ (S j) := by
      intro x hx
      have hxW : polyMap π C x ∈ polyMap π C '' S j :=
        Set.mem_iInter.1 (hW.2.1 (hZ'.2.1 hx)) j
      obtain ⟨s, hs, hsx⟩ := hxW
      refine Set.mem_iUnion₂.2 ⟨x - s, ?_, ⟨s, hs, by abel⟩⟩
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      have h := hadm.add (x - s) s
      rw [sub_add_cancel, hsx] at h
      have h2 := congrArg (· - polyMap π C x) h
      simpa using h2.symm
    obtain ⟨κ, _, hsub⟩ := subset_of_subset_biUnion hZ'.1 K _
      (fun κ _ => Optimal.isZarClosed_transl κ (isZarClosed_of_isSpecialVar (hS j))) hcov
    have hz1 : z ∈ transl κ (S j) := hsub (hZZ' hz)
    have hz2 : z ∈ S j := Set.mem_iInter.1 (hZ.2.1 hz) j
    have hH := (special_isConnAlgSubgroup_proof G R (C := C)).1.1
    have heq : transl κ (S j) = S j := by
      rw [hSt, ZilberPink.Infra.transl_transl] at hz1 ⊢
      rw [hSt] at hz2
      rw [← transl_eq_of_mem hH hz1, ← transl_eq_of_mem hH hz2]
    rw [← heq]; exact hsub
  have := hZ.2.2 Z' hZ'.1 hZZ' (Set.subset_iInter hZ'S)
  rw [← this]; exact hZ'sp

/-- **After `lem:pi`**: the special closure `⟨W⟩` exists, given the intersection property
`lem:pi`(c) for two special subvarieties. -/
theorem special_closure_exists_of_inter
    (hinter : ∀ S T Z : Set (Fin G.n → C), IsSpecialVar G C S → IsSpecialVar G C T →
      IsComponentOf Z (S ∩ T) → IsSpecialVar G C Z)
    (W : Set (Fin G.n → C)) (hW : IsIrred W) : ∃ S : Set (Fin G.n → C), IsSpecialClosure G C S W := by
  classical
  have hex : ∃ d, ∃ (t : Fin G.n → C) (R : G.RelSys), IsTorsion G C t ∧ R.dim = d ∧
      W ⊆ transl t (R.specialSet C) := by
    refine ⟨_, 0, RelSys.lieAll, ZilberPink.Infra.isTorsion_zero, rfl, ?_⟩
    rw [transl_zero, SpecialGeneric.specialSet_lieAll C]
    exact Set.subset_univ W
  obtain ⟨t0, R0, ht0, hd0, hW0⟩ := Nat.find_spec hex
  have hmin := fun d (hd : d < Nat.find hex) => Nat.find_min hex hd
  refine ⟨transl t0 (R0.specialSet C), ⟨t0, R0, ht0, rfl⟩, hW0, ?_⟩
  intro S' hS' hWS'
  obtain ⟨Z, hZ, hWZ⟩ := DimCoset.exists_component_superset' hW
    (ZilberPink.Infra.isZarClosed_inter (isZarClosed_of_isSpecialVar ⟨t0, R0, ht0, rfl⟩)
      (isZarClosed_of_isSpecialVar hS')) (Set.subset_inter hW0 hWS')
  obtain ⟨t', R', ht', hZeq⟩ := hinter _ _ Z ⟨t0, R0, ht0, rfl⟩ hS' hZ
  have hH0 := (special_isConnAlgSubgroup_proof G R0 (C := C)).1.1
  have hH' := (special_isConnAlgSubgroup_proof G R' (C := C)).1.1
  -- `Z ⊆ S0` gives `H_{R'} ⊆ H_{R0}`
  have ht'Z : t' ∈ Z := by rw [hZeq]; exact ⟨0, hH'.zero_mem, add_zero t'⟩
  have ht'S0 : t' ∈ transl t0 (R0.specialSet C) := (hZ.2.1 ht'Z).1
  have hS0eq := transl_eq_of_mem hH0 ht'S0
  have hsubH : R'.specialSet C ⊆ R0.specialSet C := by
    intro h hh
    have : t' + h ∈ transl t0 (R0.specialSet C) := (hZ.2.1 (hZeq ▸ ⟨h, hh, rfl⟩)).1
    rw [← hS0eq, mem_transl_iff] at this
    simpa using this
  have hle := (specialSet_subset_iff_proof G R' R0 (C := C)).1 hsubH
  have hdle : R'.dim ≤ R0.dim := Submodule.finrank_mono hle
  have hdge : R0.dim ≤ R'.dim := by
    rw [hd0]
    by_contra hlt
    push Not at hlt
    exact hmin _ hlt ⟨t', R', ht', rfl, hZeq ▸ hWZ⟩
  have hsubeq : R'.subspace Kb = R0.subspace Kb :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hdle hdge)
  have hHeq : R'.specialSet C = R0.specialSet C :=
    Set.Subset.antisymm hsubH ((specialSet_subset_iff_proof G R0 R' (C := C)).2 hsubeq.ge)
  calc transl t0 (R0.specialSet C) = transl t' (R0.specialSet C) := hS0eq.symm
    _ = Z := by rw [hZeq, hHeq]
    _ ⊆ S' := fun x hx => (hZ.2.1 hx).2

end ZL2

/-- **`lem:pi`(c)**, the draft `special_inter`, from the normalization hypothesis `PiHyp`
(implied by `pi_normalization`). -/
theorem special_inter_proof_of_pi (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C]
    [Algebra Kb C] (hpi : ZL2.PiHyp G C) (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {ι : Type*}
    [Finite ι] (S : ι → Set (Fin G.n → C)) (hS : ∀ j, IsSpecialVar G C (S j))
    (Z : Set (Fin G.n → C)) (hZ : IsComponentOf Z (⋂ j, S j)) : IsSpecialVar G C Z :=
  ZL2.special_inter_of_pi hP hT hpi S hS Z hZ

/-- **After `lem:pi`**, the draft `special_closure_exists`, from the normalization hypothesis. -/
theorem special_closure_exists_proof_of_pi (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (hpi : ZL2.PiHyp G C) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    ∃ S : Set (Fin G.n → C), IsSpecialClosure G C S W := by
  refine ZL2.special_closure_exists_of_inter (fun S T Z hS hT' hZ => ?_) W hW
  let F : Bool → Set (Fin G.n → C) := fun b => if b then S else T
  have hF : (⋂ b, F b) = S ∩ T := by
    ext x; simp [F, Bool.forall_bool, and_comm]
  refine ZL2.special_inter_of_pi hP hT hpi F (fun b => ?_) Z (hF ▸ hZ)
  cases b
  · exact hT'
  · exact hS

/-- On a normalized product `π = id` is available, so `special_inter` and `special_closure_exists`
hold unconditionally (in `H_Pink`, `H_Tate`). -/
theorem special_closure_exists_normalized (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (hG : IsNormalized G) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    ∃ S : Set (Fin G.n → C), IsSpecialClosure G C S W := by
  refine ZL2.special_closure_exists_of_inter (fun S T Z hS hT' hZ => ?_) W hW
  let F : Bool → Set (Fin G.n → C) := fun b => if b then S else T
  have hF : (⋂ b, F b) = S ∩ T := by
    ext x; simp [F, Bool.forall_bool, and_comm]
  refine normalized_inter_proof G hP hT hG F (fun b => ?_) Z (hF ▸ hZ)
  cases b
  · exact hT'
  · exact hS

end

end ZilberPinkLowDim
