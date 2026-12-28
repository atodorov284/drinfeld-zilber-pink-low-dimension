module

public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Torsion translates of special subvarieties

Goal document: `goals/full-zilber-pink/INFRA.md`, gap item H6(a), task T10. Strategy-independent
infrastructure, no frozen statement is touched. Proved: stability of special subvarieties under
torsion translation. Split off from `SpecialTorsion.lean` on 2026-12-28 (same namespace and
names) so that proofs can use it without importing the sorried items kept there.
-/

universe u v w

namespace ZilberPink.Infra

open WeakZilberPink WeakZilberPink.ProdModule

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

section Transl

variable {σ : Type*} {C : Type*} [Field C]

theorem transl_transl (s t : σ → C) (X : Set (σ → C)) :
    transl s (transl t X) = transl (s + t) X := by
  ext x
  simp only [transl, Set.mem_image, exists_exists_and_eq_and]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, by abel⟩

end Transl

variable (G : ProdModule Fq Kb) (C : Type u) [Field C] [Algebra Kb C]

/-- A torsion translate of a special subvariety is special. -/
theorem isSpecialVar_transl {S : Set (Fin G.n → C)} {t : Fin G.n → C}
    (hS : IsSpecialVar G C S) (ht : IsTorsion G C t) : IsSpecialVar G C (transl t S) := by
  obtain ⟨t', R, ht', rfl⟩ := hS
  exact ⟨t + t', R, isTorsion_add ht ht', transl_transl t t' _⟩

/-- `t + H_R` is special for torsion `t`. -/
theorem isSpecialVar_transl_specialSet (R : G.RelSys) {t : Fin G.n → C} (ht : IsTorsion G C t) :
    IsSpecialVar G C (transl t (R.specialSet C)) :=
  ⟨t, R, ht, rfl⟩

/-- Special subgroups are special subvarieties. -/
theorem isSpecialVar_specialSet (R : G.RelSys) : IsSpecialVar G C (R.specialSet C) := by
  refine ⟨0, R, isTorsion_zero, ?_⟩
  ext x
  simp [transl]

end

end ZilberPink.Infra
