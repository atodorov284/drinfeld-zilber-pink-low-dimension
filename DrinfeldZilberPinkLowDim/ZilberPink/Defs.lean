module

public import DrinfeldZilberPinkLowDim.Spec
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Full Zilber-Pink for products of Drinfeld modules: definitions (FROZEN)

Goal document: `goals/full-zilber-pink/README.md`. **This interface is FROZEN** (owner
`claude-formal`, 2026-12-25, after the independent statement audit of README §7). The nine
definitions `IsTorsion`, `IsSpecialVar`, `IsAtypical`, `IsMaxAtypical`, `ZPConj`, `ZPSpecialForm`,
`IsIsogenous`, `EndIsA` and `HasPolyEnd` must not change. A change needs an owner review row in
README §6. The unfrozen draft notions of the geometric half (`goals/zilber-pink`: torsion closure,
`specialDim`, optimal subvarieties, algebraic homomorphisms, weighted homotheties, `HOM`, the
finiteness forms (F1) and (OP)) are in `ZilberPink.GeometricDefs`.

Sources (research records that passed adversarial review): `INV-20261224-zp-doc-a1811913`
(`notes/zp-proof.tex` §2, setting and `conj:ZP`), `INV-20261224-zp-map-3c5ae589` §1.1-1.2 (notation,
relative form, with fix F7 of `INV-20261224-zp-rev1-5e12c32e`), `INV-20261225-zp-phi4-399fb5d2`
Theorem F4 with the E2 wording of `INV-20261224-zp-rev23-84d384fe` (isogeny, `End φ = A`,
polynomial endomorphism rings).

## Conventions

Everything is built on the frozen interface `WeakZilberPink.Defs` of the weak Zilber-Pink paper:
`G : ProdModule Fq Kb` is `φ_1 × ⋯ × φ_n` with normalization data, points of `G_C` are functions
`Fin G.n → C`, subvarieties are Zariski closed sets of points (`IsZarClosed`, `IsIrred`), and
`varDim` is the Krull dimension of the coordinate ring. The special subgroups are the sets
`R.specialSet C` for relation systems `R : G.RelSys` (`dim H_R = R.dim` by the frozen
`special_isConnAlgSubgroup`).

Defined here:

* torsion points (`Φ_a(x) = 0` for some `a ≠ 0`) and **special subvarieties**, the torsion
  translates `t + H_R` of special subgroups (zp-map §1.1);
* **atypical** and **maximal atypical** subvarieties of `V` relative to a special `T ⊇ V`
  (Habegger-Pila, Conj. 2.2), the Zilber-Pink conjecture `ZPConj` in this relative form, and the
  equivalent form `ZPSpecialForm` with finitely many special subvarieties;
* isogeny of two Drinfeld modules, `End_K φ = A`, and polynomial endomorphism rings with
  separable endomorphism field (the hypotheses of zp-phi4 Theorem F4).
-/

universe u v w

namespace ZilberPink

open WeakZilberPink WeakZilberPink.ProdModule

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Points

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

end Points

/-! ### The conjecture

A `Prop` quantified over all algebraically closed `C ⊇ k̄` in a fixed universe `u`. -/

/-! ### Full Zilber-Pink: hypotheses on the factors

Definitions for the statement interface of full Zilber-Pink (`ZilberPink.Statement`, section
`FullZilberPink`). The conjecture itself is `ZPConj` above (relative form, finitely many maximal
atypical subvarieties). Also here: the equivalent "finitely many special subvarieties" form
`ZPSpecialForm`, and the hypotheses on the factors used by the refereed special cases (isogeny,
`End_{k̄} φ = A`, polynomial endomorphism rings).

Generic characteristic is built into `DenisAxSchanuel.DrinfeldData`: `φ_T = θZ + ∑ κ_j Z^{q^j}`
with `θ = RatFunc.X`, so the structure map `A → k̄` is `T ↦ θ` and is injective. -/

section FullZP

/-- `ZPSpecialForm(G)`, the form of the conjecture with finitely many special subvarieties
(equivalent to zp-doc `conj:ZP` by `ZilberPink.zpConj_iff_zpSpecialForm`, cf. Habegger-Pila
Conj. 2.2): for every algebraically closed `C ⊇ k̄`, every special `T ⊆ G_C` and every irreducible
`V ⊆ T`, there are finitely many special subvarieties `S_j = t_j + H_{R_j}` (`t_j` torsion) such
that every subvariety `W` of `V` atypical relative to `T` lies in a component `W'` of some
`V ∩ S_j` which is atypical relative to `T` with witness `S_j`. -/
def ZPSpecialForm (G : ProdModule Fq Kb) : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (T V : Set (Fin G.n → C)),
    IsSpecialVar G C T → IsIrred V → V ⊆ T →
      ∃ 𝒮 : Set ((Fin G.n → C) × G.RelSys), 𝒮.Finite ∧ (∀ p ∈ 𝒮, IsTorsion G C p.1) ∧
        ∀ W : Set (Fin G.n → C), IsAtypical G C T V W →
          ∃ p ∈ 𝒮, ∃ W' : Set (Fin G.n → C), W ⊆ W' ∧
            IsComponentOf W' (V ∩ transl p.1 (p.2.specialSet C)) ∧
            varDim V + (p.2.dim : WithBot ℕ∞) < varDim W' + varDim T

variable {K : Type v} [Field K] [Algebra (RatFunc Fq) K]

/-- `φ` and `ψ` (both over `𝔽_q[T]`, `s = 1`) are **isogenous**: there is a nonzero morphism
`P : φ → ψ` with coefficients in `K` (`P ∘ φ_T = ψ_T ∘ P`). A nonzero morphism of Drinfeld modules
is an isogeny (it has finite kernel), and isogeny is an equivalence relation, so the order of
`φ, ψ` does not matter. -/
def IsIsogenous (φ ψ : DenisAxSchanuel.DrinfeldData Fq K) : Prop :=
  ∃ P : ℕ → K, DenisAxSchanuel.IsMorphG φ ψ P ∧ P ≠ 0

/-- `End_K φ = A`: the differentials of the endomorphisms of `φ` over `K` (the ring
`R_φ ≅ End_K φ`, injective by generic characteristic) are exactly the `a(θ)`, `a ∈ 𝔽_q[T]`
(the image of `a` under `A ⊆ k → K`, with `θ = RatFunc.X`).
Equivalently (since `End_K φ` is an `A`-order in `E_φ` and `A` is integrally closed) the
endomorphism field `E_φ` is `k`. -/
def EndIsA (φ : DenisAxSchanuel.DrinfeldData Fq K) : Prop :=
  DenisAxSchanuel.endDiffs φ =
    Set.range (fun a : Polynomial Fq =>
      algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a))

/-- `ψ` has **polynomial endomorphism ring with separable endomorphism field** (zp-phi4 Theorem F4,
second sentence): `E_ψ / k` is separable and `End_K ψ ≅ R_ψ` is isomorphic to a polynomial ring
`𝔽_{q'}[x]` over a finite field, i.e. `R_ψ` is the image of an injective ring map
`𝔽_{q'}[x] → K`. `EndIsA ψ` is the case `𝔽_{q'}[x] = 𝔽_q[T]`, `x ↦ θ`, with `F'` a copy of
`𝔽_q` in `Type` (since `Fq` lives in an arbitrary universe). -/
def HasPolyEnd (ψ : DenisAxSchanuel.DrinfeldData Fq K) : Prop :=
  Algebra.IsSeparable (RatFunc Fq) (DenisAxSchanuel.endField ψ) ∧
    ∃ (F' : Type) (_ : Field F') (_ : Fintype F') (f : Polynomial F' →+* K),
      Function.Injective f ∧ Set.range f = DenisAxSchanuel.endDiffs ψ

end FullZP

end

end ZilberPink
