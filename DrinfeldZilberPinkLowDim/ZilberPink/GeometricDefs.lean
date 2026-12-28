module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.ZilberPink.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Zilber-Pink, geometric half: draft definitions (DRAFT, not frozen)

Goal document: `goals/zilber-pink/README.md`. Moved here from `ZilberPink.Defs` on 2026-12-25
(`goals/full-zilber-pink` README §7.5, decision A13), without any change of type, so that
`ZilberPink.Defs` contains only the frozen full Zilber-Pink interface. This file is **not frozen**:
the proof strategy of Zilber-Pink may still change these notions, **except** for the four
definitions `specialDim`, `IsOptimal`, `optimalSet`, `optimalPoints`, which are **FROZEN in place**
(2026-12-25, owner decision on `goals/zilber-pink-low-dim/AUDIT1.md` §4, issue I-4): the frozen
interface `ZilberPinkLowDim` uses them. Do not change their meaning; a different notion needs a new
name.

Sources (research records, all informal results that passed adversarial review):

* `INV-20261224-zp-map-3c5ae589` §1.1-1.2 (notation, the conjecture and its equivalent forms) and
  §2 (Lemma S, Lemma D, Theorem R), with the fixes F1-F3 of the referee report
  `INV-20261224-zp-rev1-5e12c32e` §2-§4.
* `INV-20261224-zp-frob-e57e0baa` §2 (Theorem P'), reviewed in `INV-20261224-zp-rev1-5e12c32e` §6.2.
* `INV-20261224-zp-mmhom-b3bd3a60` §7 (Theorem MM), with the fixes R1-R5 of the referee report
  `INV-20261224-zp-rev4-d6fa6d05`.

Defined here, on top of `ZilberPink.Defs`:

* the torsion set and the Zariski closure of the torsion points of a set (`torsionClosure`), for
  Manin-Mumford;
* `specialDim G C W = dim ⟨W⟩`, the least dimension of a special subvariety containing `W`
  (by Lemma S the minimum is attained by a smallest one, `ZilberPink.specialVar_closure`);
  the defect is `δ(W) = dim ⟨W⟩ - dim W`;
* **optimal** subvarieties (`δ(W') > δ(W)` for all irreducible `W ⊊ W' ⊆ V`), written without
  truncated subtraction as `IsWeaklyOptimal` is in `WeakZilberPink.Defs`;
* algebraic homomorphisms `G_C → G'_C` (additive polynomial maps), for the quotient maps of
  Theorem R and Theorem MM;
* the weighted homotheties `Ω_c` (`omega`) of zp-frob §1 and the Galois hypothesis `HOM` of
  zp-mmhom Theorem H, the external input of Theorem MM;
* the finiteness statements `OptFinite` (finitely many optimal subvarieties, form (F1)) and
  `OptPointsFinite` (finitely many optimal points, form (F4)).
-/

universe u v w

namespace ZilberPink

open WeakZilberPink WeakZilberPink.ProdModule

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Points

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- The set `G(C)_tors` of torsion points. -/
def torsionSet : Set (Fin G.n → C) := {x | IsTorsion G C x}

/-- The Zariski closure of the torsion points of `Y` (used for Manin-Mumford). -/
def torsionClosure (Y : Set (Fin G.n → C)) : Set (Fin G.n → C) :=
  MvPolynomial.zeroLocus C (MvPolynomial.vanishingIdeal C (Y ∩ torsionSet G C))

/-- `W` is **optimal** in `V` (zp-map §1.1, after Habegger-Pila Def. 2.5): `W ⊆ V` is irreducible
and every irreducible `W'` with `W ⊊ W' ⊆ V` has larger defect, `δ(W') > δ(W)` with
`δ = dim ⟨·⟩ - dim`. Written without subtraction, as `IsWeaklyOptimal`.

FROZEN (2026-12-25, used by the frozen `ZilberPinkLowDim` interface). -/
def IsOptimal (W V : Set (Fin G.n → C)) : Prop :=
  IsIrred W ∧ W ⊆ V ∧ ∀ W' : Set (Fin G.n → C), IsIrred W' → W ⊆ W' → W' ⊆ V → W' ≠ W →
    (specialDim G C W : WithBot ℕ∞) + varDim W' < (specialDim G C W' : WithBot ℕ∞) + varDim W

/-- `Opt(V)`, the set of optimal subvarieties of `V`.

FROZEN (2026-12-25, used by the frozen `ZilberPinkLowDim` interface). -/
def optimalSet (V : Set (Fin G.n → C)) : Set (Set (Fin G.n → C)) := {W | IsOptimal G C W V}

/-- `Opt₀(V)`, the set of optimal points of `V` (points `x` with `{x}` optimal in `V`).

FROZEN (2026-12-25, used by the frozen `ZilberPinkLowDim` interface). -/
def optimalPoints (V : Set (Fin G.n → C)) : Set (Fin G.n → C) := {x | IsOptimal G C {x} V}

end Points

section Maps

variable {C : Type u} [Field C] [Algebra Kb C]

/-- `f : G_C → G'_C` is an **algebraic homomorphism** of the underlying vector groups: additive,
and given coordinatewise by polynomials over `C`. (No compatibility with the `A`-actions is
required: the quotient maps `f = π_{H'} ∘ π` of zp-map Theorem R pass through the normalization
`π`, which is only twisted-linear, see rev1 Fact A.) -/
def IsAlgHom (G G' : ProdModule Fq Kb) (f : (Fin G.n → C) → (Fin G'.n → C)) : Prop :=
  (∃ P : Fin G'.n → MvPolynomial (Fin G.n) C, ∀ x i, f x i = MvPolynomial.eval x (P i)) ∧
    ∀ x y, f (x + y) = f x + f y

end Maps

/-! ### Weighted homotheties and the Galois hypothesis HOM (zp-frob §1, zp-mmhom Theorem H) -/

section Homothety

variable (G : ProdModule Fq Kb)

/-- `M = max_i m_i`. -/
def maxM : ℕ := Finset.univ.sup G.m

/-- `R = M · lcm_λ n_λ`, where `n_λ` is the rank of the representative `ψ_λ` (zp-frob §1,
"Weighted homotheties"). -/
def weightR : ℕ := maxM G * Finset.univ.lcm (fun lam : Fin G.cd.ℓ => (G.cd.ψ lam).r)

/-- The weight `s_i = t_{λ(i)} M / m_i = R / r_i` with `r_i = m_i n_{λ(i)}` (zp-frob §1). -/
def weight (i : Fin G.n) : ℕ := weightR G / (G.m i * (G.cd.ψ (G.cd.cls i)).r)

/-- The weighted homothety `Ω_c = (φ_{i, c^{s_i}})_i` on `G(C)` (zp-frob §1). -/
def omega (C : Type u) [Field C] [Algebra Kb C] (c : Polynomial Fq) (y : Fin G.n → C) :
    Fin G.n → C :=
  fun i => DenisAxSchanuel.evalAdd (Fintype.card Fq) (phiAG (G.φ i) (c ^ weight G i)) (y i)

/-- **HOM for `G`** (zp-mmhom Theorem H, `HOM_N(G, K)`, in the unit form of rev1 F4 and with the
order of choices of rev4 R5), written at finite level. There is a finite extension `K₀` of `k` in
`k̄` such that for every finite `K₁ ⊇ K₀` there are `N ≥ 1` and `𝔣 ≠ 0` with: for all `a ≠ 0` and
all `c ∈ A` prime to `a` with `c ≡ 1 mod 𝔣`, some `σ ∈ Aut(k̄/K₁)` acts on `G[a] = ker Φ_a` as
`Ω_{c^N}`. (The adelic form "the Galois image contains `Ω_{ũ^N}` for all `ũ ∈ U_𝔣`" implies this
by taking `ũ ≡ c mod a`, `ũ ≡ 1` at the other primes; conversely the finite-level form for all `a`
gives the adelic one by compactness.) In the records this is a theorem deduced from Pink-Rütsche
Thm. 0.2 and Duan-Fang Thms. 1.2, 6.3 and Prop. 4.5; neither is formalized, so a Lean proof of
Theorem MM would take it as a hypothesis, like `H_Pink`. -/
def HOM : Prop :=
  ∃ K₀ : IntermediateField (RatFunc Fq) Kb, FiniteDimensional (RatFunc Fq) K₀ ∧
    ∀ K₁ : IntermediateField (RatFunc Fq) Kb, K₀ ≤ K₁ → FiniteDimensional (RatFunc Fq) K₁ →
      ∃ (N : ℕ) (f : Polynomial Fq), 0 < N ∧ f ≠ 0 ∧
        ∀ a c : Polynomial Fq, a ≠ 0 → IsCoprime c a → f ∣ c - 1 →
          ∃ σ : Kb ≃ₐ[K₁] Kb, ∀ x : Fin G.n → Kb, G.Phi Kb a x = 0 →
            (fun i => σ (x i)) = omega G Kb (c ^ N) x

end Homothety

/-! ### Finiteness forms

`Prop`s quantified over all algebraically closed `C ⊇ k̄` in a fixed universe `u`. -/

/-- **Form (F1)** (zp-map §1.2): every irreducible `V ⊆ G_C` has finitely many optimal
subvarieties. -/
def OptFinite (G : ProdModule Fq Kb) : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (V : Set (Fin G.n → C)),
    IsIrred V → (optimalSet G C V).Finite

/-- **Optimal points (OP)** for `G` (zp-map §1.2 form (F4), hypothesis of Theorem R): every
irreducible `V ⊆ G_C` has finitely many optimal points. -/
def OptPointsFinite (G : ProdModule Fq Kb) : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (V : Set (Fin G.n → C)),
    IsIrred V → (optimalPoints G C V).Finite

end

end ZilberPink
