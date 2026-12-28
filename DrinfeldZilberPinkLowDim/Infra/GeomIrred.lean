module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.Defs
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.Optimal

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Irreducible varieties over an algebraically closed field stay irreducible

Infrastructure for `ZilberPinkLowDim` tasks ZL-11/ZL-12 (`goals/zilber-pink-low-dim`). If `K` is
algebraically closed and `Y ⊆ K^σ` is irreducible, then for every field `C ⊇ K` the zero set
`Y_C ⊆ C^σ` of the polynomials over `K` vanishing on `Y` is irreducible
(`isIrred_zeroLocus_vanishingIdeal_ext`).

Proof (elementary, no tensor products). Write `F ∈ C[x]` as `F = ∑ b_i f_i` with `f_i ∈ K[x]` and
`b_i ∈ C` linearly independent over `K` (`exists_decomp`, a basis of the span of the coefficients).
For `y ∈ Y ⊆ K^σ`, `F(y) = ∑ b_i f_i(y)` with `f_i(y) ∈ K`, so `F(y) = 0` iff all `f_i(y) = 0`.
If `FG` vanishes on `Y_C`, then `Y ⊆ V(f_•) ∪ V(g_•)`, primality of `I(Y)` gives (say) all
`f_i ∈ I(Y)`, and then `F = ∑ b_i f_i` vanishes on `Y_C`.
-/

namespace ZilberPinkLowDim.Infra.GeomIrred

open MvPolynomial WeakZilberPink

variable {σ : Type*} {K : Type*} [Field K] {C : Type*} [Field C] [Algebra K C]

/-- Every `F ∈ C[σ]` is `∑ b_i f_i` with `f_i ∈ K[σ]` and `(b_i)` linearly independent over `K`,
as functions on `C^σ`. -/
theorem exists_decomp (F : MvPolynomial σ C) :
    ∃ (k : ℕ) (b : Fin k → C) (f : Fin k → MvPolynomial σ K), LinearIndependent K b ∧
      ∀ z : σ → C, aeval z F = ∑ i, b i * aeval z (f i) := by
  classical
  let W : Submodule K C := Submodule.span K (Set.range fun m => F.coeff m)
  have hfin : (Set.range fun m => F.coeff m).Finite := by
    refine ((F.support.finite_toSet.image (fun m => F.coeff m)).union
      (Set.finite_singleton (0 : C))).subset ?_
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ∈ F.support
    · exact Or.inl ⟨m, hm, rfl⟩
    · exact Or.inr (by simpa using hm)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K hfin
  let b := Module.finBasis K W
  have hmem : ∀ m, F.coeff m ∈ W := fun m => Submodule.subset_span ⟨m, rfl⟩
  let r : (σ →₀ ℕ) → Fin (Module.finrank K W) → K := fun m i => b.repr ⟨F.coeff m, hmem m⟩ i
  have hr : ∀ m, F.coeff m = ∑ i, algebraMap K C (r m i) * (b i : C) := by
    intro m
    have := congrArg W.subtype (b.sum_repr ⟨F.coeff m, hmem m⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
  refine ⟨Module.finrank K W, fun i => (b i : C),
    fun i => ∑ m ∈ F.support, monomial m (r m i), ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · intro z
    conv_lhs => rw [F.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hr m, Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- The base change `Y_C`: the zeros in `C^σ` of the polynomials over `K` vanishing on `Y`. -/
theorem mem_zeroLocus_vanishingIdeal_iff {Y : Set (σ → K)} (z : σ → C) :
    z ∈ zeroLocus C (vanishingIdeal K Y) ↔ ∀ g ∈ vanishingIdeal K Y, aeval z g = 0 := by
  rw [mem_zeroLocus_iff]

/-- `Y_C` is closed over `C`. -/
theorem isZarClosed_zeroLocus_vanishingIdeal_ext (Y : Set (σ → K)) :
    IsZarClosed (zeroLocus C (vanishingIdeal K Y) : Set (σ → C)) := by
  refine ⟨(vanishingIdeal K Y).map (MvPolynomial.map (algebraMap K C)), ?_⟩
  ext z
  rw [mem_zeroLocus_vanishingIdeal_iff, mem_zeroLocus_iff]
  constructor
  · intro h p hp
    refine Submodule.span_induction (p := fun p _ => eval₂ (algebraMap C C) z p = 0) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [eval₂_add, ha, hb, add_zero])
      (fun a b _ hb => by rw [smul_eq_mul, eval₂_mul, hb, mul_zero]) hp
    rintro _ ⟨g, hg, rfl⟩
    have := h g hg
    rw [← aeval_map_algebraMap C z g] at this
    exact this
  · intro h g hg
    have := h _ (Ideal.mem_map_of_mem _ hg)
    rw [← aeval_map_algebraMap C z g]
    exact this

variable [Finite σ] [IsAlgClosed K]

/-- **Irreducibility is preserved by extension of an algebraically closed base field.** -/
theorem isIrred_zeroLocus_vanishingIdeal_ext {Y : Set (σ → K)} (hY : IsIrred Y) :
    IsIrred (zeroLocus C (vanishingIdeal K Y) : Set (σ → C)) := by
  classical
  have hYp := hY.2
  have hYcl : zeroLocus K (vanishingIdeal K Y) = Y :=
    Intrinsic.zeroLocus_vanishingIdeal_of_closed hY.1
  -- `K`-points of `Y` are points of `Y_C`
  have hpt : ∀ y ∈ Y, (algebraMap K C ∘ y) ∈ zeroLocus C (vanishingIdeal K Y) := by
    intro y hy
    rw [mem_zeroLocus_vanishingIdeal_iff]
    intro g hg
    rw [aeval_algebraMap_apply, (mem_vanishingIdeal_iff.1 hg) y hy, map_zero]
  -- a polynomial over `K` in `I(Y)` vanishes on `Y_C`
  have hvan : ∀ g ∈ vanishingIdeal K Y, ∀ z ∈ (zeroLocus C (vanishingIdeal K Y) : Set (σ → C)),
      aeval z g = 0 := fun g hg z hz => (mem_zeroLocus_vanishingIdeal_iff z).1 hz g hg
  refine ⟨isZarClosed_zeroLocus_vanishingIdeal_ext Y, ⟨?_, ?_⟩⟩
  · intro htop
    obtain ⟨y, hy⟩ := Optimal.irred_nonempty hY
    have := (mem_vanishingIdeal_iff.1 (htop ▸ Submodule.mem_top : (1 : MvPolynomial σ C) ∈ _))
      _ (hpt y hy)
    simp at this
  · intro F G hFG
    obtain ⟨k, b, f, hb, hF⟩ := exists_decomp (K := K) F
    obtain ⟨l, d, g, hd, hG⟩ := exists_decomp (K := K) G
    -- for `y ∈ K^σ`: `F(y) = 0` iff all `f_i(y) = 0`
    have key : ∀ {k : ℕ} (b : Fin k → C) (f : Fin k → MvPolynomial σ K), LinearIndependent K b →
        ∀ y : σ → K, ∑ i, b i * aeval (algebraMap K C ∘ y) (f i) = 0 → ∀ i, aeval y (f i) = 0 := by
      intro k b f hb y h i
      refine Fintype.linearIndependent_iff.1 hb (fun i => aeval y (f i)) ?_ i
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aeval_algebraMap_apply, Algebra.smul_def, mul_comm]
    by_contra hne
    push Not at hne
    obtain ⟨hFn, hGn⟩ := hne
    -- some `f_i` and some `g_j` are not in `I(Y)`
    have hf : ∃ i, f i ∉ vanishingIdeal K Y := by
      by_contra hall
      push Not at hall
      refine hFn (mem_vanishingIdeal_iff.2 fun z hz => ?_)
      rw [hF z]
      exact Finset.sum_eq_zero fun i _ => by rw [hvan _ (hall i) z hz, mul_zero]
    have hg : ∃ j, g j ∉ vanishingIdeal K Y := by
      by_contra hall
      push Not at hall
      refine hGn (mem_vanishingIdeal_iff.2 fun z hz => ?_)
      rw [hG z]
      exact Finset.sum_eq_zero fun j _ => by rw [hvan _ (hall j) z hz, mul_zero]
    obtain ⟨i, hi⟩ := hf
    obtain ⟨j, hj⟩ := hg
    have hprod : f i * g j ∉ vanishingIdeal K Y := fun h => (hYp.mem_or_mem h).elim hi hj
    apply hprod
    refine mem_vanishingIdeal_iff.2 fun y hy => ?_
    have h0 := (mem_vanishingIdeal_iff.1 hFG) _ (hpt y hy)
    rw [map_mul, mul_eq_zero] at h0
    rw [map_mul, mul_eq_zero]
    rcases h0 with h0 | h0
    · rw [hF] at h0
      exact Or.inl (key b f hb y h0 i)
    · rw [hG] at h0
      exact Or.inr (key d g hd y h0 j)

end ZilberPinkLowDim.Infra.GeomIrred
