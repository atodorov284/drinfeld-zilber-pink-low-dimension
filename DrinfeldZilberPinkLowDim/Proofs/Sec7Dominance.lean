module

public import DrinfeldZilberPinkLowDim.Infra.RigidFacts
public import DrinfeldZilberPinkLowDim.Infra.RigidSmooth
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:dominance` (Section 7 draft, `dominance`)

Proves `ZilberPinkLowDim.Sec7Draft.dominance` as `dominance_proof`, by the manuscript's argument in
the analytic local rings: the germ of the smooth `S` at `y` is a domain of dimension `s'`
(`isSmoothAt_germ`, from `Rigid.isSmoothAt_germ_of_complete` in `ZilberPinkLowDim.Infra.RigidSmooth`,
which rests on the analytic implicit function theorem `nonempty_quotient_equiv_of_isSmoothAt`
(proved, `ZilberPinkLowDim.Infra.RigidIFT`) and on `le_ringKrullDim_convPS` (via
`Rigid.exists_germ_component`, whose only open input is the sorried
`Rigid.germDim_of_mem_minimalPrimes_germIdeal`); the `CinfField` instance supplies completeness,
algebraic closedness and a nontrivial norm); for a minimal prime `𝔮` of
the germ of `X` at `x` the finite map `K{σ}/I(S) → K{σ ⊕ τ}/𝔮` is injective (Tau Ceti
`RingHom.injective_of_isIntegral_of_ringKrullDim_le`, both sides of dimension `s'`); lying over
gives `Γ'` over `Γ`, and an injective integral extension preserves the Krull dimension (Tau Ceti
`ringKrullDim_eq_of_isIntegral_of_faithfulSMul`).
-/

universe u v w

namespace ZilberPinkLowDim.Sec7Proofs

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

include Fq in
/-- **Smooth germs** (from `Rigid.isSmoothAt_germ_of_complete`; analytic implicit function theorem):
if `S` is smooth of dimension `s'` at `y`, then the germ ideal of `S` at `y` is prime and the
analytic local ring of `S` at `y` has dimension `s'` (it is isomorphic to `K{x_1, …, x_{s'}}`).
A `CinfField` is complete, algebraically closed and nontrivially normed. -/
theorem isSmoothAt_germ {σ : Type} [Fintype σ] (S : Set (σ → Ki)) (y : σ → Ki) (s' : ℕ)
    (hsm : IsSmoothAt S y s') :
    (germIdeal y S).IsPrime ∧ ringKrullDim (convPS Ki σ ⧸ germIdeal y S) = s' := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  have : IsAlgClosed Ki := CinfField.algClosed (Fq := Fq)
  exact isSmoothAt_germ_of_complete (exists_norm_pos_lt_one_of_cinfField Fq Ki) S y s' hsm

include Fq in
/-- **`lem:dominance`** (germ form, deviation E5). -/
theorem dominance_proof {σ τ : Type} [Fintype σ] [Fintype τ] (S : Set (σ → Ki))
    (X : Set (σ ⊕ τ → Ki)) (x : σ ⊕ τ → Ki) (s' : ℕ)
    (hsm : IsSmoothAt S (fun i => x (Sum.inl i)) s') (hx : germIdeal x X ≠ ⊤)
    (hX : ∀ 𝔮 ∈ (germIdeal x X).minimalPrimes, germDim 𝔮 = s' ∧
      ∃ h : germIdeal (fun i => x (Sum.inl i)) S ≤
          𝔮.comap (renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := τ))),
        (Ideal.quotientMap 𝔮 (renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := τ)))
          h).Finite) :
    HasBranches S X x := by
  classical
  set y : σ → Ki := fun i => x (Sum.inl i)
  set I := germIdeal y S
  set J := germIdeal x X
  set ι := renameConv (K := Ki) (Function.Embedding.inl (α := σ) (β := τ))
  obtain ⟨hIp, hIdim⟩ := isSmoothAt_germ (Fq := Fq) S y s' hsm
  intro Γ hΓ hIΓ
  -- a minimal prime `𝔮` of `J`
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hx
  obtain ⟨𝔮, h𝔮min, -⟩ := Ideal.exists_minimalPrimes_le hJ𝔪 (J := 𝔪)
  have h𝔮p : 𝔮.IsPrime := h𝔮min.1.1
  have hJ𝔮 : J ≤ 𝔮 := h𝔮min.1.2
  obtain ⟨h𝔮dim, hI𝔮, hfin⟩ := hX 𝔮 h𝔮min
  set f := Ideal.quotientMap 𝔮 ι hI𝔮
  -- `f` is integral and injective
  have hfint : f.IsIntegral := hfin.to_isIntegral
  have : IsDomain (convPS Ki σ ⧸ I) := Ideal.Quotient.isDomain I
  haveI : FiniteRingKrullDim (convPS Ki σ ⧸ I) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, hIdim]
    refine ⟨WithBot.natCast_ne_bot s', fun h => ?_⟩
    have : ((s' : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := h
    exact ENat.natCast_ne_top s' (WithBot.coe_injective this)
  have hfinj : Function.Injective f := RingHom.injective_of_isIntegral_of_ringKrullDim_le f hfint
    (by rw [hIdim]; exact h𝔮dim.ge)
  -- lying over `Γ / I`
  let Γb := Γ.map (Ideal.Quotient.mk I)
  have hΓbp : Γb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hIΓ)
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral (convPS Ki σ ⧸ I) (convPS Ki (σ ⊕ τ) ⧸ 𝔮) := ⟨hfint⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Γb (⊥ : Ideal (convPS Ki (σ ⊕ τ) ⧸ 𝔮)) (by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have : a = 0 := hfinj (by rw [map_zero]; exact ha)
    rw [this]; exact zero_mem _)
  set Γ' := Q.comap (Ideal.Quotient.mk 𝔮)
  have hΓ'p : Γ'.IsPrime := Ideal.comap_isPrime _ _
  have hcomp : (Ideal.Quotient.mk 𝔮).comp ι = f.comp (Ideal.Quotient.mk I) :=
    (Ideal.quotientMap_comp_mk hI𝔮).symm
  have hΓ'Γ : Γ'.comap ι = Γ := by
    change (Q.comap (Ideal.Quotient.mk 𝔮)).comap ι = Γ
    rw [Ideal.comap_comap, hcomp, ← Ideal.comap_comap]
    have hQ' : Q.comap f = Γb := hQ
    rw [hQ', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr hIΓ
  refine ⟨Γ', hΓ'p, hJ𝔮.trans fun a ha => ?_, hΓ'Γ, ?_⟩
  · change Ideal.Quotient.mk 𝔮 a ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _
  -- dimensions: `K{σ}/Γ → K{σ ⊕ τ}/Γ'` is injective and integral
  set g := Ideal.quotientMap Γ' ι hΓ'Γ.ge
  have hginj : Function.Injective g := Ideal.quotientMap_injective' hΓ'Γ.le
  have hgint : g.IsIntegral := by
    have h1 : (g.comp (Ideal.Quotient.mk Γ)) =
        ((Ideal.Quotient.factor (show 𝔮 ≤ Γ' from fun a ha => by
            change Ideal.Quotient.mk 𝔮 a ∈ Q
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact zero_mem _)).comp f).comp
          (Ideal.Quotient.mk I) := by
      rw [Ideal.quotientMap_comp_mk, RingHom.comp_assoc, ← hcomp, ← RingHom.comp_assoc,
        Ideal.Quotient.factor_comp_mk]
    have h2 : (g.comp (Ideal.Quotient.mk Γ)).IsIntegral := by
      rw [h1]
      exact RingHom.IsIntegral.trans _ _
        (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective)
        (RingHom.IsIntegral.trans _ _ hfint
          (RingHom.isIntegral_of_surjective _ (Ideal.Quotient.factor_surjective _)))
    exact RingHom.IsIntegral.tower_top _ _ h2
  letI := g.toAlgebra
  haveI : Algebra.IsIntegral (convPS Ki σ ⧸ Γ) (convPS Ki (σ ⊕ τ) ⧸ Γ') := ⟨hgint⟩
  haveI : FaithfulSMul (convPS Ki σ ⧸ Γ) (convPS Ki (σ ⊕ τ) ⧸ Γ') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hginj
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul

end

end ZilberPinkLowDim.Sec7Proofs
