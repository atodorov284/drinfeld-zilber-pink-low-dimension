module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.Algebra.Field.Fin.Tuple
public import TauCeti.Algebra.Group.Hom.Instances
public import TauCeti.Algebra.Group.Hom.Lift
public import TauCeti.Algebra.MvPolynomial.Fin.Three
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.Algebra.MvPolynomial.Monomial
public import TauCeti.Data.Fin.Sum
public import TauCeti.Data.Finsupp.Fin
public import TauCeti.Data.Finsupp.MonomialOrder.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Initial.Weight
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Order.OrderClosed

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Section 7 infrastructure: renaming the coordinates of analytic sets and germs

The facts of `ZilberPinkLowDim.Infra.RigidFacts` are stated for the index types `Fin m`. Here they
are transported to an arbitrary finite index type `σ` along `σ ≃ Fin (card σ)`:

* `convRename e : convPS K σ ≃+* convPS K τ` (renaming along `e : σ ≃ τ`), `evalPS_renameEquiv`,
  `map_germIdeal_convRename` (germ ideals), `comap_germZar_convRename` (Zariski closures),
  `mem_anSetAt_rename` (analytic sets `V(𝔔)`);
* `exists_germ_component_fintype`, `germDim_le_zar_fintype`,
  `isPrime_vanishingIdeal_anSetAt_fintype`: `Rigid.exists_germ_component`, `Rigid.germDim_le_zar`
  and `Rigid.isIrred_zarClosure_anZeroAt` for any finite index type.
-/

universe u

namespace ZilberPinkLowDim.Rigid

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim MvPowerSeries

noncomputable section

section General

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ τ : Type*}

/-- Quotients by the contraction along a surjection have the same dimension. -/
theorem ringKrullDim_quotient_comap_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (J : Ideal S) :
    ringKrullDim (R ⧸ J.comap f) = ringKrullDim (S ⧸ J) :=
  ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap J f le_rfl)
    ⟨Ideal.quotientMap_injective' le_rfl, Ideal.quotientMap_surjective hf⟩)

/-- Evaluation of a renamed series. -/
theorem evalPS_renameEquiv (e : σ ≃ τ) (f : MvPowerSeries σ K) (a : τ → K) :
    evalPS (renameEquiv K e f) a = evalPS f (a ∘ e) := by
  unfold evalPS
  rw [← (Finsupp.equivCongrLeft e).tsum_eq]
  refine tsum_congr fun t => ?_
  rw [Finsupp.equivCongrLeft_apply, Finsupp.prod_equivMapDomain]
  congr 1
  exact coeff_equivMapDomain_rename e f t

theorem mem_convPS_renameEquiv_iff (e : σ ≃ τ) (f : MvPowerSeries σ K) :
    renameEquiv K e f ∈ convPS K τ ↔ f ∈ convPS K σ := by
  constructor
  · rintro ⟨r, hr, hf⟩
    exact ⟨r, hr, (isRestricted_renameEquiv_iff e (c := fun _ => r)).mp hf⟩
  · rintro ⟨r, hr, hf⟩
    exact ⟨r, hr, (isRestricted_renameEquiv_iff e (c := fun _ => r)).mpr hf⟩

/-- Renaming the variables of convergent power series along `e : σ ≃ τ`. -/
def convRename (e : σ ≃ τ) : convPS K σ ≃+* convPS K τ :=
  (renameEquiv K e).toRingEquiv.restrict (convPS K σ) (convPS K τ)
    (fun f => (mem_convPS_renameEquiv_iff e f).symm)

@[simp]
theorem coe_convRename (e : σ ≃ τ) (f : convPS K σ) :
    ((convRename e f : convPS K τ) : MvPowerSeries τ K) = renameEquiv K e f := rfl

@[simp]
theorem coe_convRename_toRingHom (e : σ ≃ τ) (f : convPS K σ) :
    (((convRename e).toRingHom f : convPS K τ) : MvPowerSeries τ K) = renameEquiv K e f := rfl

@[simp]
theorem coe_convRename_symm (e : σ ≃ τ) (f : convPS K τ) :
    (((convRename e).symm f : convPS K σ) : MvPowerSeries σ K) = renameEquiv K e.symm f := by
  have h : convRename e ((convRename e).symm f) = f := RingEquiv.apply_symm_apply _ _
  have h2 := congrArg (fun g : convPS K τ => renameEquiv K e.symm (g : MvPowerSeries τ K)) h
  simp only [coe_convRename] at h2
  rw [← h2, ← renameEquiv_symm, AlgEquiv.symm_apply_apply]

/-- Germ ideals transported along a renaming of the coordinates. -/
theorem map_germIdeal_convRename (e : σ ≃ τ) (p : σ → K) (S : Set (σ → K)) :
    (germIdeal p S).map (convRename (K := K) e).toRingHom =
      germIdeal (p ∘ e.symm) ((fun y : τ → K => y ∘ e) ⁻¹' S) := by
  unfold germIdeal
  rw [Ideal.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨g0, ⟨r, hr, hres, hv⟩, rfl⟩
    refine ⟨r, hr, ?_, fun x hx hxd => ?_⟩
    · rw [coe_convRename_toRingHom]
      exact (isRestricted_renameEquiv_iff e (c := fun _ => r)).mpr hres
    · rw [coe_convRename_toRingHom, evalPS_renameEquiv]
      have heq : (x - p ∘ e.symm) ∘ e = x ∘ e - p := by
        funext i; simp
      rw [heq]
      exact hv _ hx fun i => by simpa using hxd (e i)
  · rintro ⟨r, hr, hres, hv⟩
    refine ⟨(convRename e).symm g, ⟨r, hr, ?_, fun x hx hxd => ?_⟩, RingEquiv.apply_symm_apply _ _⟩
    · rw [coe_convRename_symm]
      exact (isRestricted_renameEquiv_iff e.symm (c := fun _ => r)).mpr hres
    · rw [coe_convRename_symm, evalPS_renameEquiv]
      have heq : (x - p) ∘ e.symm = x ∘ e.symm - p ∘ e.symm := by
        funext i; simp
      rw [heq]
      refine hv _ (by simpa [Function.comp_def] using hx) fun j => ?_
      simpa using hxd (e.symm j)

/-- `polyGerm` commutes with renaming. -/
theorem convRename_symm_comp_polyGerm (e : σ ≃ τ) (p : σ → K) :
    (convRename (K := K) e).symm.toRingHom.comp (polyGerm (p ∘ e.symm)) =
      (polyGerm p).comp (MvPolynomial.rename e.symm).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · apply Subtype.ext
    simp [polyGerm]
  · apply Subtype.ext
    simp [polyGerm, MvPolynomial.coe_add]

/-- Zariski closures of germs transported along a renaming of the coordinates. -/
theorem comap_germZar_convRename (e : σ ≃ τ) (p : σ → K) (𝔭 : Ideal (convPS K σ)) :
    germZar (p ∘ e.symm) (𝔭.comap (convRename (K := K) e).symm.toRingHom) =
      (germZar p 𝔭).comap (MvPolynomial.rename e.symm).toRingHom := by
  unfold germZar
  rw [Ideal.comap_comap, Ideal.comap_comap, convRename_symm_comp_polyGerm]

theorem rename_symm_surjective (e : σ ≃ τ) :
    Function.Surjective (MvPolynomial.rename (R := K) e.symm).toRingHom := fun Q =>
  ⟨MvPolynomial.rename e Q, by
    change MvPolynomial.rename e.symm (MvPolynomial.rename e Q) = Q
    rw [MvPolynomial.rename_rename]; simp⟩

/-- Analytic sets `V(𝔔)` transported along a renaming of the coordinates. -/
theorem mem_anSetAt_rename (e : σ ≃ τ) {c : σ → K} {ρ : σ → ℝ} {c' : τ → K} {ρ' : τ → ℝ}
    (hc : c' ∘ e = c) (hρ : ρ' ∘ e = ρ) (𝔔 : Ideal (IsRestricted.subring (R := K) ρ))
    (x : τ → K) :
    x ∈ anSetAt c' ρ' ((↑) '' ((𝔔.comap (IsRestricted.renameAlgEquivOfEq (R := K) e ρ' hρ).symm :
      Ideal (IsRestricted.subring (R := K) ρ')) : Set (IsRestricted.subring (R := K) ρ'))) ↔
      x ∘ e ∈ anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := K) ρ))) := by
  subst hc hρ
  set ψ := IsRestricted.renameAlgEquivOfEq (R := K) e ρ' rfl
  have heq : (x - c') ∘ e = x ∘ e - c' ∘ e := by funext i; simp
  simp only [anSetAt, polydisc, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
    Ideal.mem_comap, forall_exists_index, and_imp]
  refine and_congr ⟨fun h i => by simpa using h (e i), fun h j => by simpa using h (e.symm j)⟩ ?_
  constructor
  · rintro h _ f0 hf0 rfl
    have := h _ (ψ f0) (by simpa using hf0) rfl
    rwa [IsRestricted.coe_renameAlgEquivOfEq, evalPS_renameEquiv, heq] at this
  · rintro h _ f hf rfl
    have := h _ (ψ.symm f) hf rfl
    have hf' : f = ψ (ψ.symm f) := (AlgEquiv.apply_symm_apply _ _).symm
    rw [hf', IsRestricted.coe_renameAlgEquivOfEq, evalPS_renameEquiv, heq]
    exact this

end General

section Fintype

variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki]

/-- `Rigid.germDim_le_zar` for any finite index type. -/
theorem germDim_le_zar_fintype [CompleteSpace Ki] (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1)
    {σ : Type*} [Fintype σ] (p : σ → Ki) (𝔭 : Ideal (convPS Ki σ)) (h𝔭 : 𝔭.IsPrime) :
    germDim 𝔭 ≤ ringKrullDim (MvPolynomial σ Ki ⧸ germZar p 𝔭) := by
  classical
  set e := Fintype.equivFin σ
  set 𝔭' := 𝔭.comap (convRename (K := Ki) e).symm.toRingHom
  have h𝔭' : 𝔭'.IsPrime := Ideal.comap_isPrime _ _
  have h := germDim_le_zar hKi (p ∘ e.symm) 𝔭' h𝔭'
  rw [comap_germZar_convRename, ringKrullDim_quotient_comap_of_surjective _
    (rename_symm_surjective e)] at h
  have hd : germDim 𝔭' = germDim 𝔭 :=
    ringKrullDim_quotient_comap_of_surjective _ (convRename e).symm.surjective 𝔭
  rwa [hd] at h

/-- `Rigid.isIrred_zarClosure_anZeroAt` for any finite index type: the vanishing ideal of a
nonempty `V(𝔔)`, `𝔔` prime, is prime. -/
theorem isPrime_vanishingIdeal_anSetAt_fintype [CompleteSpace Ki] [IsAlgClosed Ki]
    {σ : Type*} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    (hρ : IsRadius Ki ρ) (𝔔 : Ideal (IsRestricted.subring (R := Ki) ρ)) (h𝔔 : 𝔔.IsPrime)
    (hne : (anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := Ki) ρ)))).Nonempty) :
    (MvPolynomial.vanishingIdeal Ki
      (anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := Ki) ρ))))).IsPrime := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  have hce : (c ∘ e.symm) ∘ e = c := by funext i; simp
  set Y := anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := Ki) ρ)))
  set 𝔔' : Ideal (polydiscRing Ki (ρ ∘ e.symm)) :=
    𝔔.comap (IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe).symm
  have hY' : ∀ x, x ∈ anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' ↔ x ∘ e ∈ Y := fun x =>
    mem_anSetAt_rename e hce hρe 𝔔 x
  have hρ' : IsRadius Ki (ρ ∘ e.symm) := fun j => hρ (e.symm j)
  obtain ⟨y, hy⟩ := hne
  have hne' : (anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔').Nonempty :=
    ⟨y ∘ e.symm, (hY' _).mpr (by simpa [Function.comp_def] using hy)⟩
  have hirr := isIrred_zarClosure_anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) hρ' 𝔔'
    (Ideal.comap_isPrime _ _) hne'
  have hprime := hirr.2
  set Y' := anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔'
  have hvz : MvPolynomial.vanishingIdeal Ki (MvPolynomial.zeroLocus Ki
      (MvPolynomial.vanishingIdeal Ki Y')) = MvPolynomial.vanishingIdeal Ki Y' := by
    refine le_antisymm (MvPolynomial.vanishingIdeal_anti_mono fun y hy q hq => ?_)
      (MvPolynomial.le_vanishingIdeal_zeroLocus _)
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hq) y hy
  rw [hvz] at hprime
  have hI : MvPolynomial.vanishingIdeal Ki Y =
      (MvPolynomial.vanishingIdeal Ki Y').comap (MvPolynomial.rename (R := Ki) e).toRingHom := by
    ext P
    rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro h x hx
      change MvPolynomial.eval x (MvPolynomial.rename e P) = 0
      rw [MvPolynomial.eval_rename]
      exact h _ ((hY' x).mp hx)
    · intro h y hy
      have := h (y ∘ e.symm) ((hY' _).mpr (by simpa [Function.comp_def] using hy))
      change MvPolynomial.eval (y ∘ e.symm) (MvPolynomial.rename e P) = 0 at this
      rw [MvPolynomial.eval_rename] at this
      simpa [Function.comp_def] using this
  rw [hI]
  exact Ideal.comap_isPrime _ _

/-- `Rigid.exists_germ_component` for any finite index type (still resting on
`Rigid.germDim_of_mem_minimalPrimes_germIdeal`). -/
theorem exists_germ_component_fintype [CompleteSpace Ki] [IsAlgClosed Ki]
    (hKi : ∃ a : Ki, 0 < ‖a‖ ∧ ‖a‖ < 1) {σ : Type*} [Fintype σ] (c : σ → Ki) (ρ : σ → ℝ)
    (hρ : IsRadius Ki ρ) (𝔔 : Ideal (IsRestricted.subring (R := Ki) ρ))
    (h𝔔 : 𝔔.IsPrime) (p : σ → Ki)
    (hp : p ∈ anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := Ki) ρ)))) :
    ∃ 𝔭 : Ideal (convPS Ki σ), 𝔭.IsPrime ∧
      germIdeal p (anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := Ki) ρ)))) ≤ 𝔭 ∧
      germDim 𝔭 = ringKrullDim (IsRestricted.subring (R := Ki) ρ ⧸ 𝔔) := by
  classical
  set e := Fintype.equivFin σ
  have hρe : (ρ ∘ e.symm) ∘ e = ρ := by funext i; simp
  have hce : (c ∘ e.symm) ∘ e = c := by funext i; simp
  set Y := anSetAt c ρ ((↑) '' (𝔔 : Set (IsRestricted.subring (R := Ki) ρ)))
  set ψ := IsRestricted.renameAlgEquivOfEq (R := Ki) e (ρ ∘ e.symm) hρe
  set 𝔔' : Ideal (polydiscRing Ki (ρ ∘ e.symm)) := 𝔔.comap ψ.symm
  have hY' : ∀ x, x ∈ anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' ↔ x ∘ e ∈ Y := fun x =>
    mem_anSetAt_rename e hce hρe 𝔔 x
  have hρ' : IsRadius Ki (ρ ∘ e.symm) := fun j => hρ (e.symm j)
  have hp' : p ∘ e.symm ∈ anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' :=
    (hY' _).mpr (by simpa [Function.comp_def] using hp)
  obtain ⟨𝔭', h𝔭', hle, hdim⟩ := exists_germ_component hKi (c ∘ e.symm) (ρ ∘ e.symm) hρ' 𝔔'
    (Ideal.comap_isPrime _ _) (p ∘ e.symm) hp'
  have hset : anZeroAt (c ∘ e.symm) (ρ ∘ e.symm) 𝔔' = (fun y : Fin _ → Ki => y ∘ e) ⁻¹' Y := by
    ext x; exact hY' x
  refine ⟨𝔭'.comap (convRename (K := Ki) e).toRingHom, Ideal.comap_isPrime _ _,
    ?_, ?_⟩
  · rw [← Ideal.map_le_iff_le_comap, map_germIdeal_convRename, ← hset]
    exact hle
  · change ringKrullDim (convPS Ki σ ⧸ _) = _
    rw [ringKrullDim_quotient_comap_of_surjective (convRename (K := Ki) e).toRingHom
      (convRename e).surjective]
    change germDim 𝔭' = _
    rw [hdim]
    have h := ringKrullDim_quotient_comap_of_surjective
      (ψ.symm : IsRestricted.subring (R := Ki) (ρ ∘ e.symm) →+* IsRestricted.subring (R := Ki) ρ)
      ψ.symm.surjective 𝔔
    rw [Ideal.comap_coe] at h
    exact h

end Fintype

end

end ZilberPinkLowDim.Rigid
