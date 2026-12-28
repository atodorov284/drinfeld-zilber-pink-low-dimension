module

public import DrinfeldZilberPinkLowDim.Infra.RigidGermNull
public import DrinfeldZilberPinkLowDim.Infra.MixedTateImage
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Tate algebras over finite extensions of `k_∞` inside `Ki`

Helpers (ext-gemini-1, extracted from its `RigidConrad.lean` by opus-zpl-leafa): the inclusion
`subfieldTateIncl L : L⟨X⟩ → Ki⟨X⟩` for a subfield `L ⊆ Ki`, the predicate `IsFiniteKinfSubfield`
(`L` is generated over `k_∞` by finitely many algebraic elements and contains `k`), composita,
completeness of finite extensions of `k_∞`, lifting finite sets of restricted series with
coefficients in `L` to `L⟨X⟩`, and finite generating sets of extended ideals.
-/

universe u w

namespace ZilberPinkLowDim.Rigid

open _root_.MvPowerSeries TauCeti TauCeti.MvPowerSeries DenisAxSchanuel WeakZilberPink
  ZilberPinkLowDim

noncomputable section


section Helper

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki]

/-- The inclusion of Tate algebras induced by a subfield `L : Subfield Ki`. -/
def subfieldTateIncl (L : Subfield Ki) {m : ℕ} :
    IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ)) →+*
      polydiscRing Ki (fun _ : Fin m => (1 : ℝ)) where
  toFun f := ⟨MvPowerSeries.map L.subtype (f : MvPowerSeries (Fin m) L), by
    refine f.2.congr fun d => ?_
    change ‖(f.1.coeff d : L)‖ * d.prod (fun _ k => (1 : ℝ) ^ k) =
      ‖(MvPowerSeries.coeff d (MvPowerSeries.map L.subtype f.1))‖ *
        d.prod (fun _ k => (1 : ℝ) ^ k)
    rw [MvPowerSeries.coeff_map]
    rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' f g := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ _ _)

@[simp]
theorem coe_subfieldTateIncl (L : Subfield Ki) {m : ℕ}
    (f : IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ))) :
    ((subfieldTateIncl L f : polydiscRing Ki (fun _ : Fin m => (1 : ℝ))) :
      MvPowerSeries (Fin m) Ki) = MvPowerSeries.map L.subtype (f : MvPowerSeries (Fin m) L) := rfl

theorem coeff_subfieldTateIncl (L : Subfield Ki) {m : ℕ}
    (f : IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ))) (d : Fin m →₀ ℕ) :
    MvPowerSeries.coeff d (subfieldTateIncl L f : MvPowerSeries (Fin m) Ki) =
      ((MvPowerSeries.coeff d (f : MvPowerSeries (Fin m) L) : L) : Ki) := by
  rw [coe_subfieldTateIncl, MvPowerSeries.coeff_map]; rfl

/-- A subfield `L ⊆ Ki` is a finite extension of `k_∞` containing `k`. -/
def IsFiniteKinfSubfield (Fq : Type w) [Field Fq] [Fintype Fq]
    (Ki : Type u) [NormedField Ki] [Algebra (RatFunc Fq) Ki] (L : Subfield Ki) : Prop :=
  (∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ L) ∧
  (∃ s : Finset Ki, (∀ x ∈ s, IsAlgebraic (kinf Fq Ki) x) ∧
    L = Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (s : Set Ki)))

theorem isOverFiniteKinf_of_subset_subfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) {S : Set Ki} (hS : S ⊆ L) :
    IsOverFiniteKinf Fq Ki S := by
  obtain ⟨-, s, hs, rfl⟩ := hL
  exact ⟨s, hs, hS⟩

theorem exists_finiteKinfSubfield_of_isOver {S : Set Ki}
    (hS : IsOverFiniteKinf Fq Ki S) :
    ∃ L : Subfield Ki, IsFiniteKinfSubfield Fq Ki L ∧ S ⊆ L := by
  obtain ⟨s, hs, hsub⟩ := hS
  refine ⟨Subfield.closure ((kinf Fq Ki : Set Ki) ∪ (s : Set Ki)), ⟨?_, s, hs, rfl⟩, hsub⟩
  intro f
  exact Subfield.subset_closure (Or.inl (Subfield.le_topologicalClosure _ ⟨f, rfl⟩))

theorem isFiniteKinfSubfield_sup {L₁ L₂ : Subfield Ki}
    (h₁ : IsFiniteKinfSubfield Fq Ki L₁) (h₂ : IsFiniteKinfSubfield Fq Ki L₂) :
    ∃ L : Subfield Ki, IsFiniteKinfSubfield Fq Ki L ∧ L₁ ≤ L ∧ L₂ ≤ L := by
  classical
  obtain ⟨hk, s₁, hs₁, rfl⟩ := h₁
  obtain ⟨-, s₂, hs₂, rfl⟩ := h₂
  refine ⟨Subfield.closure ((kinf Fq Ki : Set Ki) ∪ ((s₁ ∪ s₂ : Finset Ki) : Set Ki)),
    ⟨?_, s₁ ∪ s₂, ?_, rfl⟩, ?_, ?_⟩
  · intro f; exact Subfield.subset_closure (Or.inl (Subfield.le_topologicalClosure _ ⟨f, rfl⟩))
  · intro x hx
    rw [Finset.mem_union] at hx
    exact hx.elim (hs₁ x) (hs₂ x)
  · exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))
  · exact Subfield.closure_mono (Set.union_subset_union_right _ (by simp))

/-- Every finite extension `L` of `k_∞` is complete (finite-dimensional over the locally compact
`k_∞`). -/
theorem completeSpace_of_isFiniteKinfSubfield {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) : CompleteSpace L := by
  have : CompleteSpace Ki := CinfField.complete (Fq := Fq)
  obtain ⟨-, s, hs, rfl⟩ := hL
  set K0 := kinf Fq Ki with hK0
  have : CompleteSpace K0 := by
    have hcl : IsClosed (K0 : Set Ki) := Subfield.isClosed_topologicalClosure _
    exact hcl.completeSpace_coe
  let L' : IntermediateField K0 Ki := IntermediateField.adjoin K0 (s : Set Ki)
  have : FiniteDimensional K0 L' :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hs x hx).isIntegral
  have hLeq : (L'.toSubfield : Set Ki) =
      (Subfield.closure ((K0 : Set Ki) ∪ (s : Set Ki)) : Set Ki) := by
    rw [IntermediateField.adjoin_toSubfield]
    congr 2
    ext x
    constructor
    · rintro (⟨y, hy⟩ | hx)
      · exact Or.inl (hy ▸ y.2)
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
      · exact Or.inr hx
  have hcl : IsClosed (L'.toSubfield : Set Ki) := by
    have hq : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
    have hθ : ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ = Fintype.card Fq :=
      CinfField.norm_theta (Fq := Fq) (K := Ki)
    have hkK0 : ∀ f : RatFunc Fq, algebraMap (RatFunc Fq) Ki f ∈ K0 := fun f =>
      Subfield.le_topologicalClosure _ ⟨f, rfl⟩
    letI : NontriviallyNormedField K0 := NontriviallyNormedField.ofNormNeOne
      ⟨⟨_, hkK0 RatFunc.X⟩, fun h => by
        have := congrArg (fun x : K0 => ‖(x : Ki)‖) h
        simp only [ZeroMemClass.coe_zero, norm_zero] at this
        rw [hθ] at this; linarith,
      by change ‖algebraMap (RatFunc Fq) Ki RatFunc.X‖ ≠ 1; rw [hθ]; exact hq.ne'⟩
    have : CompleteSpace K0 := by
      have hcl0 : IsClosed (K0 : Set Ki) := Subfield.isClosed_topologicalClosure _
      exact hcl0.completeSpace_coe
    exact L'.toSubmodule.isClosed_of_finiteDimensional
  exact (hLeq ▸ hcl).completeSpace_coe

/-- Lift a finite set of series in `Ki⟨X⟩` with coefficients in `L` to `L⟨X⟩`. -/
theorem exists_lift_finset_to_subfield (L : Subfield Ki) {m : ℕ}
    (H : Finset (MvPowerSeries (Fin m) Ki))
    (hHr : ∀ h ∈ H, IsRestricted (fun _ => (1 : ℝ)) h)
    (hHL : coeffSet (H : Set (MvPowerSeries (Fin m) Ki)) ⊆ L) :
    ∃ H_L : Finset (IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ))),
      (Ideal.span (H_L : Set _)).map (subfieldTateIncl L) =
        Ideal.span {t : polydiscRing Ki (fun _ : Fin m => (1 : ℝ)) |
          (t : MvPowerSeries (Fin m) Ki) ∈ H} := by
  classical
  have hlift : ∀ h : MvPowerSeries (Fin m) Ki, h ∈ H →
      ∃ t : IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ)),
        (subfieldTateIncl L t : MvPowerSeries (Fin m) Ki) = h := by
    intro h hh
    let g : MvPowerSeries (Fin m) L := fun d => ⟨MvPowerSeries.coeff d h, hHL ⟨h, hh, d, rfl⟩⟩
    have hg : IsRestricted (fun _ : Fin m => (1 : ℝ)) g := by
      refine (hHr h hh).congr fun d => ?_
      change ‖MvPowerSeries.coeff d h‖ * d.prod (fun _ k => (1 : ℝ) ^ k) =
        ‖(⟨MvPowerSeries.coeff d h, _⟩ : L)‖ * d.prod (fun _ k => (1 : ℝ) ^ k)
      rfl
    refine ⟨⟨g, hg⟩, ?_⟩
    ext d
    exact coeff_subfieldTateIncl L ⟨g, hg⟩ d
  choose lf hlf using fun x : H => hlift x.1 x.2
  refine ⟨H.attach.image lf, ?_⟩
  rw [Ideal.map_span]
  congr 1
  ext t
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [hlf x]
    exact x.2
  · intro ht
    refine ⟨lf ⟨t.1, ht⟩, ⟨⟨t.1, ht⟩, rfl⟩, Subtype.ext (hlf ⟨t.1, ht⟩)⟩

/-- Given a finite extension `L` of `k_∞` and an ideal `Q` of `L⟨X⟩`, `Q.map (subfieldTateIncl L)`
is generated by a finite set of restricted series with coefficients in `L`. -/
theorem exists_finset_gen_of_subfield_ideal {L : Subfield Ki}
    (hL : IsFiniteKinfSubfield Fq Ki L) {m : ℕ}
    (Q : Ideal (IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ)))) :
    ∃ G : Finset (MvPowerSeries (Fin m) Ki),
      (∀ g ∈ G, IsRestricted (fun _ => (1 : ℝ)) g) ∧
      IsOverFiniteKinf Fq Ki (coeffSet (G : Set (MvPowerSeries (Fin m) Ki))) ∧
      Ideal.span {t : polydiscRing Ki (fun _ : Fin m => (1 : ℝ)) |
        (t : MvPowerSeries (Fin m) Ki) ∈ G} = Q.map (subfieldTateIncl L) := by
  classical
  have : CompleteSpace L := completeSpace_of_isFiniteKinfSubfield hL
  have : ∀ _ : Fin m, Fact (0 < (1 : ℝ)) := fun _ => ⟨one_pos⟩
  have : IsNoetherianRing (IsRestricted.subring (R := L) (fun _ : Fin m => (1 : ℝ))) :=
    TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian Q
  let G : Finset (MvPowerSeries (Fin m) Ki) :=
    S.image fun q => (subfieldTateIncl L q : MvPowerSeries (Fin m) Ki)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hg
    exact (subfieldTateIncl L q).2
  · refine isOverFiniteKinf_of_subset_subfield hL ?_
    rintro _ ⟨g, hg, d, rfl⟩
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hg
    rw [coeff_subfieldTateIncl]
    exact (MvPowerSeries.coeff d (q : MvPowerSeries (Fin m) L)).2
  · rw [← hS, Ideal.map_span]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, G, Finset.mem_coe, Finset.mem_image, Set.mem_image]
    constructor
    · rintro ⟨q, hq, hqt⟩
      exact ⟨q, hq, Subtype.ext hqt⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩


end Helper

end

end ZilberPinkLowDim.Rigid
