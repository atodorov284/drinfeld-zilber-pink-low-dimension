module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Unified.CarlitzAxSchanuel.Core.Skeleton

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Conductors of orders in finite extensions of `𝔽_q(T)`

Let `E` be a finite extension of `k = 𝔽_q(T)` inside a field `Kb` (separable or not) and let
`R ⊆ Kb` be closed under `+` and `·`, contain the image of `A = 𝔽_q[T]` and satisfy
`E ⊆ R / A` (every `e ∈ E` has `e c ∈ R` for some nonzero `c ∈ A`). Then some nonzero `a ∈ A`
has `a 𝒪' ⊆ R`, where `𝒪'` is the integral closure of `A` in `E`.

The proof uses the finiteness of `𝒪'` over `A` in the possibly inseparable case
(`CarlitzAxSchanuel.Core.finite_integralClosure_mvPolynomial`, Noether finiteness over a
polynomial ring in one variable over the perfect field `𝔽_q`), transported from
`MvPolynomial (Fin 1) 𝔽_q` to `𝔽_q[T]`: `a` is the product of denominators of a finite set of
generators.
-/

universe v w

namespace ZilberPinkLowDim

noncomputable section

namespace Conductor

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- **Conductor lemma.** -/
theorem exists_conductor_of_div (E : IntermediateField (RatFunc Fq) Kb)
    [FiniteDimensional (RatFunc Fq) E] (R : Set Kb)
    (hadd : ∀ x y, x ∈ R → y ∈ R → x + y ∈ R) (hmul : ∀ x y, x ∈ R → y ∈ R → x * y ∈ R)
    (hpoly : ∀ c : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) c ∈ R)
    (hdiv : ∀ e ∈ E, ∃ c : Polynomial Fq, c ≠ 0 ∧ e * polyToK (Fq := Fq) (Kb := Kb) c ∈ R) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ x ∈ E,
      (polyToK (Fq := Fq) (Kb := Kb)).IsIntegralElem x → polyToK a * x ∈ R := by
  classical
  let A := MvPolynomial (Fin 1) Fq
  let e : A ≃ₐ[Fq] Polynomial Fq := MvPolynomial.uniqueAlgEquiv Fq (Fin 1)
  let g : Polynomial Fq →+* E :=
    (algebraMap (RatFunc Fq) E).comp (algebraMap (Polynomial Fq) (RatFunc Fq))
  let _ : Algebra A E := (g.comp e.toRingEquiv.toRingHom).toAlgebra
  have hAE : ∀ y : A, algebraMap A E y = g (e y) := fun _ => rfl
  let K0 := FractionRing A
  let eK : K0 ≃+* RatFunc Fq := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  let _ : Algebra K0 E := ((algebraMap (RatFunc Fq) E).comp eK.toRingHom).toAlgebra
  have hK0E : ∀ y : K0, algebraMap K0 E y = algebraMap (RatFunc Fq) E (eK y) := fun _ => rfl
  have : IsScalarTower A K0 E := IsScalarTower.of_algebraMap_eq fun y => by
    rw [hK0E, hAE]
    simp only [eK, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  have : FiniteDimensional K0 E :=
    Module.Finite.of_equiv_equiv (A₁ := RatFunc Fq) (B₁ := E) eK.symm (RingEquiv.refl E)
      (RingHom.ext fun r => by
        simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.refl_apply]
        rw [hK0E, RingEquiv.apply_symm_apply])
  have hfin : Module.Finite A (integralClosure A E) :=
    CarlitzAxSchanuel.Core.finite_integralClosure_mvPolynomial (C := Fq) (n := 1) E
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := integralClosure A E)
  have hden : ∀ s : integralClosure A E, ∃ c : Polynomial Fq,
      c ≠ 0 ∧ ((s : E) : Kb) * polyToK (Fq := Fq) (Kb := Kb) c ∈ R :=
    fun s => hdiv _ (s : E).2
  choose c hc0 hcR using hden
  refine ⟨∏ s ∈ S, c s, Finset.prod_ne_zero_iff.2 fun s _ => hc0 s, fun x hxE hxi => ?_⟩
  -- `x` is integral over `A`
  set xE : E := ⟨x, hxE⟩
  have hcoe : ((algebraMap E Kb).comp (algebraMap A E)).comp e.symm.toRingEquiv.toRingHom =
      polyToK (Fq := Fq) (Kb := Kb) := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, hAE]
    show algebraMap E Kb (g (e (e.symm q))) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hint : IsIntegral A xE := by
    obtain ⟨p, hpm, hp⟩ := hxi
    refine ⟨p.map e.symm.toRingEquiv.toRingHom, hpm.map _, ?_⟩
    apply (algebraMap E Kb).injective
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hcoe]
    exact hp
  have hmemS : (⟨xE, hint⟩ : integralClosure A E) ∈ Submodule.span A (S : Set _) := by
    rw [hS]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hmemS
  have hx : x = ∑ s ∈ S, algebraMap E Kb (algebraMap A E (f s)) * ((s : E) : Kb) := by
    have h1 : (((∑ s ∈ S, f s • s : integralClosure A E) : E) : Kb) = x :=
      congrArg (fun w : integralClosure A E => ((w : E) : Kb)) hf
    rw [← h1]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Algebra.smul_def]
    rfl
  have h0 : (0 : Kb) ∈ R := by simpa using hpoly 0
  rw [hx, Finset.mul_sum]
  refine Finset.sum_induction _ (· ∈ R) hadd h0 fun s hs => ?_
  have hfs : algebraMap E Kb (algebraMap A E (f s)) = polyToK (Fq := Fq) (Kb := Kb) (e (f s)) := by
    rw [hAE]; rfl
  rw [hfs, ← Finset.mul_prod_erase S c hs, map_mul]
  have : polyToK (Fq := Fq) (Kb := Kb) (c s) * polyToK (Fq := Fq) (Kb := Kb) (∏ t ∈ S.erase s, c t) *
      (polyToK (Fq := Fq) (Kb := Kb) (e (f s)) * ((s : E) : Kb)) =
      polyToK (Fq := Fq) (Kb := Kb) (e (f s)) * polyToK (Fq := Fq) (Kb := Kb) (∏ t ∈ S.erase s, c t) *
        (((s : E) : Kb) * polyToK (Fq := Fq) (Kb := Kb) (c s)) := by ring
  rw [this]
  exact hmul _ _ (hmul _ _ (hpoly _) (hpoly _)) (hcR s)

end Conductor

end

end ZilberPinkLowDim
