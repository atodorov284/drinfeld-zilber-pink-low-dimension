module

public import DrinfeldZilberPinkLowDim.ZilberPink.Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Anomalous

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Elementary dimension theory of atypical subvarieties

Goal document: `goals/full-zilber-pink/README.md`, infrastructure list
`goals/full-zilber-pink/INFRA.md`, gap item H8(a to c), task T13. Strategy-independent: these
facts use only the definitions of `ZilberPink.Defs` and dimension theory of affine varieties.

Contents, for `C` algebraically closed and `σ` finite:

* (a) `varDim_lt_of_ssubset`: a strict inclusion `W ⊊ W'` of irreducible closed subsets of `C^σ`
  raises the dimension; `varDim_le_card`: `varDim X ≤ |σ|`; `varDim_irred_nat`: an irreducible
  closed set has a natural number as dimension.
* `exists_maximal_superset`: if a property of sets only holds for irreducible closed sets, then
  every set with the property lies in a maximal one (dimensions are bounded and strictly increase
  along strict inclusions).
* (b) `exists_maxAtypical`: every atypical subvariety lies in a maximal atypical one.
* (c) `setOf_isComponentOf_finite`: a closed set has finitely many irreducible components, and
  `isZarClosed_inter_transl_specialSet`: `V ∩ (t + H_R)` is closed for closed `V`.

The dimension inequality (a) and the bound `varDim ≤ |σ|` are the proved lemmas
`WeakZilberPink.Anomalous.varDim_lt_of_ssubset` and `WeakZilberPink.UAS.varDim_le_card` of the weak
Zilber-Pink formalization, restated here under `[Finite σ]`.
-/

universe u v w

namespace ZilberPink

namespace Infra

open MvPolynomial WeakZilberPink WeakZilberPink.ProdModule

section Dimension

variable {σ : Type*} {C : Type*} [Field C]

/-- `dim X ≤ |σ|` for every `X ⊆ C^σ`. -/
theorem varDim_le_card [Finite σ] (X : Set (σ → C)) : varDim X ≤ (Nat.card σ : WithBot ℕ∞) :=
  UAS.varDim_le_card X

/-- An irreducible closed subset of `C^σ` has a natural number as dimension. -/
theorem varDim_irred_nat [Finite σ] {X : Set (σ → C)} (hX : IsIrred X) :
    ∃ k : ℕ, varDim X = k :=
  Optimal.varDim_irred_nat hX

/-- An irreducible closed subset of `C^σ` has dimension a natural number at most `|σ|`. -/
theorem varDim_irred_nat_le [Finite σ] {X : Set (σ → C)} (hX : IsIrred X) :
    ∃ k : ℕ, k ≤ Nat.card σ ∧ varDim X = k := by
  obtain ⟨k, hk⟩ := varDim_irred_nat hX
  refine ⟨k, ?_, hk⟩
  have h := varDim_le_card (C := C) X
  rw [hk] at h
  exact_mod_cast h

/-- **H8(a). Strict inclusions of irreducible closed sets raise the dimension.** -/
theorem varDim_lt_of_ssubset [Finite σ] [IsAlgClosed C] {W W' : Set (σ → C)} (hW : IsIrred W)
    (hW' : IsIrred W') (h : W ⊂ W') : varDim W < varDim W' := by
  have := Fintype.ofFinite σ
  exact Anomalous.varDim_lt_of_ssubset hW hW' h.subset (ne_of_ssubset h)

/-- **Maximal elements exist.** Let `P` be a property of subsets of `C^σ` that only holds for
irreducible closed sets. Then every `W₀` with `P W₀` lies in some `W` with `P W` which is maximal:
every `W' ⊇ W` with `P W'` equals `W`. (Take `W` of largest dimension among the `W ⊇ W₀` with
`P W`; dimensions are bounded by `|σ|` and strictly increase along strict inclusions.) -/
theorem exists_maximal_superset [Finite σ] [IsAlgClosed C] (P : Set (σ → C) → Prop)
    (hP : ∀ W, P W → IsIrred W) {W₀ : Set (σ → C)} (h₀ : P W₀) :
    ∃ W, W₀ ⊆ W ∧ P W ∧ ∀ W', P W' → W ⊆ W' → W' = W := by
  classical
  let D : Set ℕ := {k | ∃ W, W₀ ⊆ W ∧ P W ∧ varDim W = k}
  have hD : BddAbove D := by
    refine ⟨Nat.card σ, ?_⟩
    rintro k ⟨W, -, hW, hk⟩
    obtain ⟨k', hk'le, hk'⟩ := varDim_irred_nat_le (hP W hW)
    rw [hk] at hk'
    have : k = k' := by exact_mod_cast hk'
    omega
  have hDne : D.Nonempty := by
    obtain ⟨k, hk⟩ := varDim_irred_nat (hP W₀ h₀)
    exact ⟨k, W₀, subset_rfl, h₀, hk⟩
  obtain ⟨W, hW₀, hW, hWk⟩ := Nat.sSup_mem hDne hD
  refine ⟨W, hW₀, hW, fun W' hW' hWW' => ?_⟩
  by_contra hne
  have hlt := varDim_lt_of_ssubset (hP W hW) (hP W' hW') (ssubset_of_subset_of_ne hWW' (Ne.symm hne))
  obtain ⟨k', hk'⟩ := varDim_irred_nat (hP W' hW')
  have hk'D : k' ∈ D := ⟨W', hW₀.trans hWW', hW', hk'⟩
  have hle : k' ≤ sSup D := le_csSup hD hk'D
  rw [hWk, hk'] at hlt
  have : sSup D < k' := by exact_mod_cast hlt
  omega

/-- A closed subset of `C^σ` has only finitely many irreducible components: the vanishing ideal
of a component is a minimal prime over the vanishing ideal of `Y` (Nullstellensatz), and there are
finitely many of these. -/
theorem setOf_isComponentOf_finite [Finite σ] [IsAlgClosed C] {Y : Set (σ → C)}
    (hY : IsZarClosed Y) : {W | IsComponentOf W Y}.Finite := by
  classical
  have hfin : (vanishingIdeal C Y).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  refine (hfin.image (fun p => zeroLocus C p)).subset ?_
  rintro W ⟨hWirr, hWY, hWmax⟩
  have := hWirr.2
  refine ⟨vanishingIdeal C W, ⟨⟨hWirr.2, vanishingIdeal_anti_mono hWY⟩, ?_⟩,
    Intrinsic.zeroLocus_vanishingIdeal_of_closed hWirr.1⟩
  rintro q ⟨hq, hYq⟩ hqW
  have := hq
  have hVq : vanishingIdeal C (zeroLocus C q) = q := IsPrime.vanishingIdeal_zeroLocus q
  have hWq : W ⊆ zeroLocus C q := by
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hWirr.1]
    exact zeroLocus_anti_mono hqW
  have hqY : zeroLocus C q ⊆ Y := by
    rw [← Intrinsic.zeroLocus_vanishingIdeal_of_closed hY]
    exact zeroLocus_anti_mono hYq
  have heq := hWmax (zeroLocus C q) ⟨⟨q, rfl⟩, by rw [hVq]; exact hq⟩ hWq hqY
  rw [← heq, hVq]

/-- The intersection of two closed sets is closed. -/
theorem isZarClosed_inter {X Y : Set (σ → C)} (hX : IsZarClosed X) (hY : IsZarClosed Y) :
    IsZarClosed (X ∩ Y) :=
  Optimal.isZarClosed_inter hX hY

/-- A translate of a closed set is closed. -/
theorem isZarClosed_transl (γ : σ → C) {X : Set (σ → C)} (hX : IsZarClosed X) :
    IsZarClosed (transl γ X) :=
  Optimal.isZarClosed_transl γ hX

end Dimension

section Atypical

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- `V ∩ (t + H_R)` is closed for closed `V`. -/
theorem isZarClosed_inter_transl_specialSet {V : Set (Fin G.n → C)} (hV : IsZarClosed V)
    (t : Fin G.n → C) (R : G.RelSys) : IsZarClosed (V ∩ transl t (R.specialSet C)) :=
  isZarClosed_inter hV (isZarClosed_transl t ⟨R.specialIdeal C, rfl⟩)

variable {G C}

/-- An atypical subvariety is irreducible. -/
theorem IsAtypical.isIrred {T V W : Set (Fin G.n → C)} (h : IsAtypical G C T V W) : IsIrred W := by
  obtain ⟨_, _, _, hc, _⟩ := h
  exact hc.1

/-- An atypical subvariety of `V` lies in `V`. -/
theorem IsAtypical.subset {T V W : Set (Fin G.n → C)} (h : IsAtypical G C T V W) : W ⊆ V := by
  obtain ⟨_, _, _, hc, _⟩ := h
  exact hc.2.1.trans Set.inter_subset_left

/-- A component `W'` of `V ∩ (t + H_R)` (`t` torsion) with
`dim V + dim H_R < dim W' + dim T` is atypical. -/
theorem isAtypical_of_component {T V W' : Set (Fin G.n → C)} {t : Fin G.n → C} {R : G.RelSys}
    (ht : IsTorsion G C t) (hc : IsComponentOf W' (V ∩ transl t (R.specialSet C)))
    (hd : varDim V + (R.dim : WithBot ℕ∞) < varDim W' + varDim T) : IsAtypical G C T V W' :=
  ⟨t, R, ht, hc, hd⟩

variable [IsAlgClosed C]

/-- **H8(b). Every atypical subvariety lies in a maximal atypical one.** -/
theorem exists_maxAtypical {T V W : Set (Fin G.n → C)} (h : IsAtypical G C T V W) :
    ∃ W', W ⊆ W' ∧ IsMaxAtypical G C T V W' := by
  obtain ⟨W', hWW', hW', hmax⟩ :=
    exists_maximal_superset (IsAtypical G C T V) (fun _ hW => IsAtypical.isIrred hW) h
  exact ⟨W', hWW', hW', hmax⟩

/-- **H8(c).** For closed `V`, `V ∩ (t + H_R)` has finitely many irreducible components. -/
theorem setOf_isComponentOf_inter_finite {V : Set (Fin G.n → C)} (hV : IsZarClosed V)
    (t : Fin G.n → C) (R : G.RelSys) :
    {W | IsComponentOf W (V ∩ transl t (R.specialSet C))}.Finite :=
  setOf_isComponentOf_finite (isZarClosed_inter_transl_specialSet G C hV t R)

end Atypical

end Infra

end ZilberPink
