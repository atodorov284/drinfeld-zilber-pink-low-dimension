module

public import DrinfeldZilberPinkLowDim.Infra.ConvNoether
public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Infra.RigidEquidim
public import DrinfeldZilberPinkLowDim.Infra.RigidGermNull
public import DrinfeldZilberPinkLowDim.Infra.RigidSmoothLocus
public import DrinfeldZilberPinkLowDim.Infra.RigidGeomComp

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Geometrically integral components over a finite extension of `k_∞` (shared leaf)

`exists_geomComponents_radii` (proved: statement opus-zpl-f7j, proof ext-gemini-a and opus-zpl-leafa,
`Infra/RigidGeomComp.lean` and `Infra/RigidGeomDescent.lean`): the Conrad input for
analytic sets `V(H) ⊆ B(c, ρ)` in a `k`-rational polydisc with radii `ρ_i ∈ |k^×|` (any finite
index type, possibly different radii). It is the common literature input of
`Rigid.exists_geomComponents` (uniform radius, `Infra/RigidStrata.lean`, derived by specialisation)
and of the fibre components of `Proofs/Sec7Strata.lean` (radii `η` on the base and `1` on the
fibre coordinates). Note that `Sec7Proofs.exists_kComponents` needs no such input (it is proved by
Noetherian induction on the `IsKAn` sets).
-/

universe u w

namespace ZilberPinkLowDim.Rigid

open _root_.MvPowerSeries TauCeti.MvPowerSeries DenisAxSchanuel WeakZilberPink ZilberPinkLowDim

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki]

/-- **Geometrically integral components with generators over a finite extension, any radii**
(proved in `Infra/RigidGeomComp.lean` from `Infra/RigidGeomDescent.lean`; literature: Conrad,
*Irreducible components of rigid spaces*, Ann. Inst. Fourier 49 (1999), Lemma 3.3.1(2) and
Theorem 3.4.2). Let
`S = V(H) ⊆ B(c, ρ)`, `c ∈ k^σ`, radii `ρ_i ∈ |k^×|`, be cut out by restricted series with
coefficients in a finite extension `L` of `k_∞`. Then `S = T_1 ∪ ⋯ ∪ T_n`, `T_j = V(G_j)`, `G_j`
finite sets of restricted series over a finite extension of `k_∞`, with the clauses (nonempty,
irredundant, `G_j` generates the vanishing ideal over `Ki`, geometrically irreducible, identity
theorem, equidimensional germs of dimension `d_j`) of `Rigid.exists_geomComponents`, whose
docstring has the proof. The radii play no role in the argument (`Ki⟨(y - c)/ρ⟩` is an affinoid
algebra for `ρ_i ∈ |Ki^×|`, `Rigid.isAffinoidAlgebra_polydiscRing`). -/
theorem exists_geomComponents_radii {σ : Type} [Fintype σ] (c : σ → RatFunc Fq) (ρ : σ → ℝ)
    (hρ : ∀ i, ∃ a : RatFunc Fq, a ≠ 0 ∧ ‖algebraMap (RatFunc Fq) Ki a‖ = ρ i)
    (H : Finset (MvPowerSeries σ Ki)) (hHr : ∀ h ∈ H, IsRestricted ρ h)
    (hHL : IsOverFiniteKinf Fq Ki (coeffSet (H : Set (MvPowerSeries σ Ki)))) :
    ∃ (n : ℕ) (G : Fin n → Finset (MvPowerSeries σ Ki)) (d : Fin n → ℕ),
      anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ (H : Set _) =
        ⋃ j, anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
          (G j : Set (MvPowerSeries σ Ki)) ∧
      ∀ j, (∀ g ∈ G j, IsRestricted ρ g) ∧
        IsOverFiniteKinf Fq Ki (coeffSet (G j : Set (MvPowerSeries σ Ki))) ∧
        (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
          (G j : Set (MvPowerSeries σ Ki))).Nonempty ∧
        (∀ k, k ≠ j → ¬ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
            (G j : Set (MvPowerSeries σ Ki)) ⊆
          anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
            (G k : Set (MvPowerSeries σ Ki))) ∧
        (∀ f : MvPowerSeries σ Ki, IsRestricted ρ f →
          (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)),
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
          ∃ t ∈ Ideal.span {t : IsRestricted.subring (R := Ki) ρ |
              (t : MvPowerSeries σ Ki) ∈ G j}, (t : MvPowerSeries σ Ki) = f) ∧
        (∀ F : Finset (MvPowerSeries σ Ki), (∀ f ∈ F, IsRestricted ρ f) →
          (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)),
            ∃ f ∈ F, evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
          ∃ f ∈ F, ∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)),
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) ∧
        (∀ f : MvPowerSeries σ Ki, IsRestricted ρ f →
          ∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)), ∀ r : ℝ, 0 < r →
          (∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)), z ∈ polydisc y (fun _ => r) →
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) →
          ∀ z ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)),
            evalPS f (z - fun a => algebraMap (RatFunc Fq) Ki (c a)) = 0) ∧
        (∀ y ∈ anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)),
          ∀ 𝔮 ∈ (germIdeal y (anSetAt (fun a => algebraMap (RatFunc Fq) Ki (c a)) ρ
              (G j : Set (MvPowerSeries σ Ki)))).minimalPrimes, germDim 𝔮 = d j) := by
  exact RigidGeomComp.exists_geomComponents_radii_of_unit c ρ hρ H hHr hHL

end

end ZilberPinkLowDim.Rigid
