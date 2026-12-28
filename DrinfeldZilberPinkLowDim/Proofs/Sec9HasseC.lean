module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.Hasse
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Iterative
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:hasse`(c) (`Sec9Draft.hasse_c`)

"If `w_1, …, w_l ∈ K^sep` are linearly independent over `κ`, the columns `(D^{(ν)} w_j)_{ν ≥ 0}` are
linearly independent over `K^sep`."

* `hasse_c_of_iterative` (proved): for any iterative rank-one Hasse-Schmidt structure on a field
  `L`, the columns of elements linearly independent over the constants are linearly independent
  over `L`. Proof: the space `W` of relations `a` (`∑_j a_j D^{(ν)} w_j = 0` for all `ν`) is stable
  under coordinatewise `D^{(μ)}` (Leibniz and iterativity, strong induction on `μ`); a nonzero
  relation of minimal support normalized at one coordinate is then killed by every `D^{(μ)}`,
  `μ > 0`, so it has constant coordinates, and `ν = 0` gives a relation over `κ`.
* `isIterative_of_taylor` (proved in `Sec9Iterative.lean`): the Taylor structure `D(t_0) = t_0 + U` on `K^sep`
  is iterative. (Proof sketch: `w ↦ ∑_{μ,ν} D^{(μ)}D^{(ν)}(w) V^μ U^ν` and `w ↦ D(w)(U + V)` are ring
  maps `K^sep → K^sep⟦U, V⟧` which agree on `𝔽_q(t_0)` and reduce to the identity mod `(U, V)`;
  they agree on the separable algebraic extension `K^sep` by the Hensel argument of
  `HasseStr.mem_constField_of_root` in the domain `K^sep⟦U, V⟧`.)

Author: `opus-zpl-s9a` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open DenisAxSchanuel WeakZilberPink ZilberPink

noncomputable section

section General

variable {k₀ L : Type*} [CommRing k₀] [Field L] [Algebra k₀ L] (D : HasseStr k₀ L)

theorem HasseStr.hasse_sum {ι : Type*} (s : Finset ι) (f : ι → L) (ν : ℕ) :
    D.hasse ν (∑ i ∈ s, f i) = ∑ i ∈ s, D.hasse ν (f i) := by
  simp only [HasseStr.hasse, map_sum]

theorem HasseStr.hasse_zero_apply (ν : ℕ) : D.hasse ν 0 = 0 := by
  simp [HasseStr.hasse]

theorem HasseStr.hasse_one_pos {ν : ℕ} (hν : 0 < ν) : D.hasse ν 1 = 0 :=
  (HasseStr.mem_constField_iff D 1).1 D.constField.one_mem ν hν

variable {l : ℕ} (wv : Fin l → L)

/-- `a` is a relation between the columns of `wv`. -/
def IsRel (a : Fin l → L) : Prop := ∀ ν : ℕ, ∑ j, a j * D.hasse ν (wv j) = 0

theorem isRel_hasse (hD : D.IsIterative) {a : Fin l → L} (ha : IsRel D wv a) (μ : ℕ) :
    IsRel D wv (fun j => D.hasse μ (a j)) := by
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
  intro ν
  have h0 : D.hasse μ (∑ j, a j * D.hasse ν (wv j)) = 0 := by rw [ha ν, HasseStr.hasse_zero_apply]
  rw [HasseStr.hasse_sum] at h0
  simp only [HasseStr.hasse_mul] at h0
  rw [Finset.sum_comm] at h0
  rw [Finset.sum_eq_single_of_mem ((μ, 0) : ℕ × ℕ) (by simp)] at h0
  · simpa [hD 0 ν, Nat.choose_zero_right] using h0
  · rintro ⟨i, k⟩ hik hne
    replace hik : i + k = μ := by simpa using hik
    show ∑ x, D.hasse i (a x) * D.hasse k (D.hasse ν (wv x)) = 0
    have hi : i < μ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact absurd (by simp at hik; simp [hik]) hne
      · omega
    have : ∑ j, D.hasse i (a j) * D.hasse k (D.hasse ν (wv j)) =
        ((k + ν).choose k : L) * ∑ j, D.hasse i (a j) * D.hasse (k + ν) (wv j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hD k ν]; ring
    rw [this, ih i hi (k + ν), mul_zero]

/-- **`lem:hasse`(c) for iterative structures.** -/
theorem hasse_c_of_iterative (hD : D.IsIterative) (hw : LinearIndependent D.constField wv) :
    LinearIndependent L (fun j : Fin l => fun ν : ℕ => D.hasse ν (wv j)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hgrel : IsRel D wv g := by
    intro ν
    have := congrFun hg ν
    simpa using this
  by_contra hne
  push Not at hne
  have hex : ∃ n, ∃ a : Fin l → L, IsRel D wv a ∧ a ≠ 0 ∧
      (Finset.univ.filter fun j => a j ≠ 0).card = n := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨_, g, hgrel, fun h => hi (by simp [h]), rfl⟩
  obtain ⟨a, ha, ha0, hcard⟩ := Nat.find_spec hex
  obtain ⟨j0, hj0⟩ : ∃ j, a j ≠ 0 := by
    by_contra h; push Not at h; exact ha0 (funext h)
  set a' : Fin l → L := fun j => (a j0)⁻¹ * a j with ha'
  have ha'rel : IsRel D wv a' := by
    intro ν
    simp only [ha', mul_assoc, ← Finset.mul_sum, ha ν, mul_zero]
  have hsupp : ∀ j, a' j ≠ 0 ↔ a j ≠ 0 := fun j => by simp [ha', hj0]
  have ha'j0 : a' j0 = 1 := by simp [ha', hj0]
  -- every `D^{(μ)}`, `μ > 0`, kills `a'`
  have hkill : ∀ μ, 0 < μ → ∀ j, D.hasse μ (a' j) = 0 := by
    intro μ hμ
    by_contra hb
    push Not at hb
    set b : Fin l → L := fun j => D.hasse μ (a' j)
    have hbrel : IsRel D wv b := isRel_hasse D wv hD ha'rel μ
    have hb0 : b ≠ 0 := by
      obtain ⟨j, hj⟩ := hb
      exact fun h => hj (congrFun h j)
    have hlt : (Finset.univ.filter fun j => b j ≠ 0).card < Nat.find hex := by
      rw [← hcard]
      apply Finset.card_lt_card
      refine ⟨fun j hj => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [← hsupp]
        intro h0
        exact hj (by simp [b, h0, HasseStr.hasse_zero_apply])
      · have := h (show j0 ∈ Finset.univ.filter fun j => a j ≠ 0 by simp [hj0])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this (by simp [b, ha'j0, HasseStr.hasse_one_pos D hμ])
    exact Nat.find_min hex hlt ⟨b, hbrel, hb0, rfl⟩
  have hconst : ∀ j, a' j ∈ D.constField := fun j =>
    (HasseStr.mem_constField_iff D _).2 fun μ hμ => hkill μ hμ j
  have := (Fintype.linearIndependent_iff.1 hw) (fun j => ⟨a' j, hconst j⟩) (by
    have h0 := ha'rel 0
    simp only [HasseStr.hasse_zero] at h0
    simpa [Subfield.smul_def] using h0)
  have := congrArg Subtype.val (this j0)
  simp [ha'j0] at this

end General

/-! ### The setting of `lem:hasse` -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
variable (K : IntermediateField (RatFunc Fq) Kb)

/-- The Taylor structure of a separating `t_0` on `K^sep` is iterative (see the
module docstring for the proof). -/
theorem isIterative_of_taylor (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) :
    D.IsIterative :=
  isIterative_of_taylor_proof K t₀ ht₀ D hD

/-- **`lem:hasse`(c)** (exact statement `Sec9Draft.hasse_c`, `Ksep`, `IsSeparating` unfolded),
modulo `isIterative_of_taylor`. -/
theorem hasse_c_proof_gen (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) {l : ℕ}
    (wv : Fin l → separableClosure K Kb) (hw : LinearIndependent D.constField wv) :
    LinearIndependent (separableClosure K Kb)
      (fun j : Fin l => fun ν : ℕ => D.hasse ν (wv j)) :=
  hasse_c_of_iterative D wv (isIterative_of_taylor K t₀ ht₀ D hD) hw

end

/-- **`lem:hasse`(c)** with the frozen binders (`Sec9Draft.hasse_c`, second freeze). -/
theorem hasse_c_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (K : IntermediateField (RatFunc Fq) Kb)
    (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩)) {l : ℕ}
    (wv : Fin l → separableClosure K Kb) (hw : LinearIndependent D.constField wv) :
    LinearIndependent (separableClosure K Kb)
      (fun j : Fin l => fun ν : ℕ => D.hasse ν (wv j)) :=
  hasse_c_proof_gen K t₀ ht₀ D hD wv hw

end ZilberPinkLowDim.Sec9Proofs
