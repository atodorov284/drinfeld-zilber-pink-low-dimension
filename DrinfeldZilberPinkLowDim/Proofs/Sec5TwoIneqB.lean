module

public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.Infra.Sec5Hahn
public import Mathlib.FieldTheory.Relrank

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Section 5: `lem:twoineq`(b) (`opus-zpl-s5n`)

`δ_X(Ψ' B) = deg(f_B|_X) δ_{X_B}(Ψ')` for a blockwise integral `B` with `f_B|_X` generically
finite onto `X_B = closure f_B(X)`.

1. *Tower law* (`genDeg_aeval_comp`): for polynomials `f` and `h`,
   `[k̄(X) : k̄(h ∘ f)] = [k̄(X) : k̄(f)] · [k̄(X_B) : k̄(h)]`, via the embedding
   `k̄(X_B) → k̄(X)`, `z ↦ f` (`funFieldMap`), whose image is `k̄(f)`.
2. *Composition* (`toFun_rowPolyB_mulB`): `f_{c B} = f_c ∘ f_B` in `k̄(X)` for integral rows
   (`ψ_{xy} = ψ_x ∘ ψ_y`, `ψ_{x + y} = ψ_x + ψ_y`).
3. *Rational case* (`deltaE_mulB`): `δ_X(m' B) = deg(f_B|_X) δ_{X_B}(m')` for rows over the `E_λ`,
   with a common clearing.
4. *Limit* (`twoineq_b_proof`): `δ_X(Ψ' B)` is continuous in `Ψ'` (`continuity_gen` on `X`), so
   `δ_{X_B}` on rows over the `E_λ` is the restriction of a continuous function, and `deltaExt`
   is its value.

Depends on `continuity_gen` (hence on `continuity_ineq_gen`, open, task of `opus-zpl-s5m`).
-/

universe v w

namespace ZilberPinkLowDim.Sec5.TwoIneqB

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5
open Filter Topology

noncomputable section

/-! ## 1. The tower law -/

section Tower

variable {Kb : Type v} [Field Kb]

theorem vanishingIdeal_zeroLocus_vanishingIdeal {N : ℕ} (S : Set (Fin N → Kb)) :
    MvPolynomial.vanishingIdeal Kb
        (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb S)) =
      MvPolynomial.vanishingIdeal Kb S := by
  apply le_antisymm
  · exact MvPolynomial.vanishingIdeal_anti_mono (MvPolynomial.zeroLocus_vanishingIdeal_le S)
  · exact MvPolynomial.le_vanishingIdeal_zeroLocus _

theorem vanishingIdeal_image {N N' : ℕ} (X : Set (Fin N → Kb))
    (f : Fin N' → MvPolynomial (Fin N) Kb) :
    MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' X) =
      (MvPolynomial.vanishingIdeal Kb X).comap (MvPolynomial.aeval f) := by
  ext p
  simp only [MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_comap, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun x _ => ?_
  change MvPolynomial.aeval (fun i => MvPolynomial.aeval x (f i)) p = 0 ↔
    MvPolynomial.aeval x (MvPolynomial.aeval f p) = 0
  rw [MvPolynomial.comp_aeval_apply]

variable {N N' : ℕ} (X : Set (Fin N → Kb)) (f : Fin N' → MvPolynomial (Fin N) Kb)

/-- `X_B = closure f(X)`. -/
abbrev imgVar : Set (Fin N' → Kb) :=
  MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb (polyMap f Kb '' X))

theorem vanishingIdeal_imgVar :
    MvPolynomial.vanishingIdeal Kb (imgVar X f) =
      (MvPolynomial.vanishingIdeal Kb X).comap (MvPolynomial.aeval f) := by
  rw [imgVar, vanishingIdeal_zeroLocus_vanishingIdeal, vanishingIdeal_image]

theorem isPrime_imgVar [hX : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] :
    (MvPolynomial.vanishingIdeal Kb (imgVar X f)).IsPrime := by
  rw [vanishingIdeal_imgVar]
  have := hX.out
  exact Ideal.comap_isPrime _ _

/-- `k̄[X_B] → k̄[X]`, `z ↦ f`. -/
def coordMap : coordRing (imgVar X f) →ₐ[Kb] coordRing X :=
  Ideal.quotientMapₐ _ (MvPolynomial.aeval f) (by rw [vanishingIdeal_imgVar])

theorem coordMap_mk (p : MvPolynomial (Fin N') Kb) :
    coordMap X f (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (MvPolynomial.aeval f p) := rfl

theorem coordMap_injective : Function.Injective (coordMap X f) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [coordMap_mk, coordMap_mk, Ideal.Quotient.eq, ← map_sub] at hab
  rw [Ideal.Quotient.eq]
  change a - b ∈ MvPolynomial.vanishingIdeal Kb (imgVar X f)
  rw [vanishingIdeal_imgVar]
  exact hab

variable [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime]

instance factImg : Fact (MvPolynomial.vanishingIdeal Kb (imgVar X f)).IsPrime :=
  ⟨isPrime_imgVar X f⟩

theorem algMap_comp_injective :
    Function.Injective ((IsScalarTower.toAlgHom Kb (coordRing X) (funField X)).comp
      (coordMap X f)) :=
  (IsFractionRing.injective (coordRing X) (funField X)).comp (coordMap_injective X f)

/-- The embedding `k̄(X_B) → k̄(X)`, `z ↦ f`. -/
def funFieldMap : funField (imgVar X f) →ₐ[Kb] funField X :=
  IsFractionRing.liftAlgHom (algMap_comp_injective X f)

theorem funFieldMap_algebraMap (a : coordRing (imgVar X f)) :
    funFieldMap X f (algebraMap _ _ a) = algebraMap _ (funField X) (coordMap X f a) := by
  rw [funFieldMap, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem funFieldMap_toFun (p : MvPolynomial (Fin N') Kb) :
    funFieldMap X f (toFun (imgVar X f) p) = toFun X (MvPolynomial.aeval f p) := by
  rw [toFun, funFieldMap_algebraMap, coordMap_mk]
  rfl

omit [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] in
/-- `toFun` as a `k̄`-algebra map. -/
def toFunAlg : MvPolynomial (Fin N) Kb →ₐ[Kb] funField X :=
  (IsScalarTower.toAlgHom Kb (coordRing X) (funField X)).comp (Ideal.Quotient.mkₐ Kb _)

omit [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] in
theorem toFunAlg_apply (p : MvPolynomial (Fin N) Kb) : toFunAlg X p = toFun X p := rfl

theorem toFun_aeval_mem (p : MvPolynomial (Fin N') Kb) :
    toFun X (MvPolynomial.aeval f p) ∈
      IntermediateField.adjoin Kb (Set.range fun i => toFun X (f i)) := by
  rw [← toFunAlg_apply, MvPolynomial.comp_aeval_apply]
  apply IntermediateField.algebra_adjoin_le_adjoin
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem fieldRange_funFieldMap :
    (funFieldMap X f).fieldRange =
      IntermediateField.adjoin Kb (Set.range fun i => toFun X (f i)) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (coordRing (imgVar X f))) z
    change funFieldMap X f (IsLocalization.mk' _ a b) ∈ _
    rw [IsFractionRing.mk'_eq_div, map_div₀]
    have key : ∀ c : coordRing (imgVar X f), funFieldMap X f (algebraMap _ _ c) ∈
        IntermediateField.adjoin Kb (Set.range fun i => toFun X (f i)) := by
      intro c
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
      have : funFieldMap X f (algebraMap _ _ (Ideal.Quotient.mk _ p)) =
          funFieldMap X f (toFun (imgVar X f) p) := rfl
      rw [this, funFieldMap_toFun]
      exact toFun_aeval_mem X f p
    exact div_mem (key a) (key b)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨toFun (imgVar X f) (MvPolynomial.X i),
      (funFieldMap_toFun X f _).trans (by rw [MvPolynomial.aeval_X])⟩

/-- **The tower law** `[k̄(X) : k̄(h ∘ f)] = [k̄(X_B) : k̄(h)] [k̄(X) : k̄(f)]`. -/
theorem genDeg_aeval_comp {ι : Type*} (h : ι → MvPolynomial (Fin N') Kb) :
    genDeg X (fun j => MvPolynomial.aeval f (h j)) = genDeg (imgVar X f) h * genDeg X f := by
  classical
  unfold genDeg
  rw [dif_pos (Fact.out : (MvPolynomial.vanishingIdeal Kb X).IsPrime),
    dif_pos (isPrime_imgVar X f)]
  set φ := funFieldMap X f with hφ
  set H1 := IntermediateField.adjoin Kb (Set.range fun j => toFun (imgVar X f) (h j)) with hH1
  have hmap : H1.map φ =
      IntermediateField.adjoin Kb (Set.range fun j => toFun X (MvPolynomial.aeval f (h j))) := by
    rw [hH1, IntermediateField.adjoin_map, ← Set.range_comp]
    congr 2
    funext j
    exact funFieldMap_toFun X f (h j)
  have h1 : Module.finrank H1 (funField (imgVar X f)) = IntermediateField.relfinrank (H1.map φ)
      φ.fieldRange := by
    rw [← IntermediateField.relfinrank_top_right, AlgHom.fieldRange_eq_map,
      IntermediateField.relfinrank_map_map]
  have hle : H1.map φ ≤ φ.fieldRange := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  rw [h1, ← hmap, ← IntermediateField.relfinrank_mul_finrank_top hle, hφ,
    fieldRange_funFieldMap, dif_pos (Fact.out : (MvPolynomial.vanishingIdeal Kb X).IsPrime)]

end Tower

/-! ## 2. Composition of rows -/

section Compose

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem zero_mem_endDiffs (lam : Fin G.cd.ℓ) :
    (0 : Kb) ∈ endDiffs (G.cd.ψ lam) ∧ endoOf G lam 0 = 0 := by
  have hz : IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (0 : ℕ → Kb) := by
    refine ⟨G.cd.ψ_s lam, G.cd.ψ_s lam, ⟨0, fun _ _ => rfl⟩, ?_⟩
    funext n
    simp only [addCompG, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
  have hmem : (0 : Kb) ∈ endDiffs (G.cd.ψ lam) := ⟨0, hz, rfl⟩
  exact ⟨hmem, Sec5PolarProof.endo_eq_of_diff' (Sec5PolarProof.endoOf_spec G lam hmem).1 hz
    (by rw [(Sec5PolarProof.endoOf_spec G lam hmem).2]; rfl)⟩

theorem add_mem_endDiffs (lam : Fin G.cd.ℓ) {x y : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (hy : y ∈ endDiffs (G.cd.ψ lam)) : x + y ∈ endDiffs (G.cd.ψ lam) :=
  ⟨_, isMorphG_add (Sec5PolarProof.endoOf_spec G lam hx).1 (Sec5PolarProof.endoOf_spec G lam hy).1,
    by simp [(Sec5PolarProof.endoOf_spec G lam hx).2, (Sec5PolarProof.endoOf_spec G lam hy).2]⟩

/-- `ψ_{∑ x_k} = ∑ ψ_{x_k}`. -/
theorem endoOf_sum (lam : Fin G.cd.ℓ) {κ : Type*} (s : Finset κ) (x : κ → Kb)
    (hx : ∀ k ∈ s, x k ∈ endDiffs (G.cd.ψ lam)) :
    (∑ k ∈ s, x k) ∈ endDiffs (G.cd.ψ lam) ∧ endoOf G lam (∑ k ∈ s, x k) = ∑ k ∈ s, endoOf G lam (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_endDiffs G lam
  | insert k s hk ih =>
    have ih' := ih fun k' hk' => hx k' (Finset.mem_insert_of_mem hk')
    have hk' := hx k (Finset.mem_insert_self k s)
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact ⟨add_mem_endDiffs G lam hk' ih'.1, by
      rw [Sec5PolarProof.endoOf_add G lam hk' ih'.1, ih'.2]⟩

/-- `evalAdd` is additive in the coefficients (common support bound). -/
theorem evalAdd_sum_coeff {Ω : Type*} [Field Ω] [Algebra Kb Ω] {κ : Type*} (s : Finset κ)
    (a : κ → ℕ → Kb) (A : ℕ) (hA : ∀ k ∈ s, ∀ i, A < i → a k i = 0) (x : Ω) :
    evalAdd (Fintype.card Fq) (∑ k ∈ s, a k) x = ∑ k ∈ s, evalAdd (Fintype.card Fq) (a k) x := by
  have hsum : ∀ i, A < i → (∑ k ∈ s, a k) i = 0 := by
    intro i hi
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk => hA k hk i hi
  rw [DenisAxSchanuel.evalAdd_eq_sum (Fq := Fq) hsum]
  rw [Finset.sum_congr rfl fun k hk => DenisAxSchanuel.evalAdd_eq_sum (Fq := Fq) (hA k hk) x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply, map_sum, Finset.sum_mul]

theorem endoOf_bound (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    ∃ A, ∀ e, A < e → endoOf G lam x e = 0 := by
  obtain ⟨-, -, ⟨M, hM⟩, -⟩ := (Sec5PolarProof.endoOf_spec G lam hx).1
  exact ⟨M, hM⟩

/-- An endomorphism is additive on any field over `k̄`. -/
theorem evalAdd_endo_sum {Ω : Type*} [Field Ω] [Algebra Kb Ω] (lam : Fin G.cd.ℓ) {x : Kb}
    (hx : x ∈ endDiffs (G.cd.ψ lam)) {κ : Type*} (s : Finset κ) (y : κ → Ω) :
    evalAdd (Fintype.card Fq) (endoOf G lam x) (∑ k ∈ s, y k) =
      ∑ k ∈ s, evalAdd (Fintype.card Fq) (endoOf G lam x) (y k) := by
  have : CharP Ω (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Ω
  obtain ⟨A, hA⟩ := endoOf_bound G lam hx
  let F : Ω →+ Ω :=
    { toFun := evalAdd (Fintype.card Fq) (endoOf G lam x)
      map_zero' := by
        rw [DenisAxSchanuel.evalAdd_eq_sum (Fq := Fq) hA]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [zero_pow (pow_ne_zero _ Fintype.card_ne_zero), mul_zero]
      map_add' := ZilberPink.Infra.evalAdd_add_of_supp (Fq := Fq) Ω hA }
  exact map_sum F y s

/-- The image of `f_b` under any `k̄`-algebra map. -/
theorem algHom_rowPolyB {Ω : Type*} [Field Ω] [Algebra Kb Ω] {N : ℕ} (β : Fin N → Fin G.cd.ℓ)
    {lam : Fin G.cd.ℓ} (b : BIdx G β lam → Kb) (hb : ∀ i, b i ∈ endDiffs (G.cd.ψ lam))
    (T : MvPolynomial (Fin N) Kb →ₐ[Kb] Ω) :
    T (rowPolyB G β b) =
      ∑ i, evalAdd (Fintype.card Fq) (endoOf G lam (b i)) (T (MvPolynomial.X i.1)) := by
  unfold rowPolyB
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨A, hA⟩ := endoOf_bound G lam (hb i)
  rw [DenisAxSchanuel.evalAdd_eq_sum (Fq := Fq) hA]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (A + 1)) _ (fun e he => by
    simp only [Function.mem_support] at he
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact he (by rw [hA e (by omega)]; simp))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem exists_common_bound {κ : Type*} [Fintype κ] (a : κ → ℕ → Kb)
    (h : ∀ k, ∃ A, ∀ e, A < e → a k e = 0) :
    ∃ A, ∀ k ∈ (Finset.univ : Finset κ), ∀ e, A < e → a k e = 0 := by
  classical
  choose A hA using h
  refine ⟨∑ k, A k, fun k _ e he => hA k e ?_⟩
  exact lt_of_le_of_lt (Finset.single_le_sum (fun k _ => Nat.zero_le (A k))
    (Finset.mem_univ k)) he

section Rows

variable {N N' : ℕ} {β : Fin N → Fin G.cd.ℓ} {β' : Fin N' → Fin G.cd.ℓ}
  (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i'))

/-- The entry `B_{i' i} ∈ E_λ` for `i'` and `i` of block `λ`. -/
def bEntryE : ∀ {lam : Fin G.cd.ℓ}, BIdx G β' lam → BIdx G β lam → G.E lam
  | _, ⟨i', rfl⟩, i => B i' i

theorem coeE_bEntryE {lam : Fin G.cd.ℓ} (i' : BIdx G β' lam) (i : BIdx G β lam) :
    coeE G (bEntryE G B i' i) = bEntry G B i' i := by
  obtain ⟨i', rfl⟩ := i'
  rfl

theorem bEntryE_mem (hB : ∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i')))
    {lam : Fin G.cd.ℓ} (i' : BIdx G β' lam) (i : BIdx G β lam) :
    (bEntryE G B i' i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  obtain ⟨i', rfl⟩ := i'
  exact hB i' i

/-- The polynomial map `f_B`. -/
abbrev fB : Fin N' → MvPolynomial (Fin N) Kb := fun i' => rowPolyB G β (fun i => (B i' i : Kb))

theorem algHom_fB {Ω : Type*} [Field Ω] [Algebra Kb Ω]
    (hB : ∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i'))) {lam : Fin G.cd.ℓ}
    (i' : BIdx G β' lam) (T : MvPolynomial (Fin N) Kb →ₐ[Kb] Ω) :
    T (fB G B i'.1) = ∑ i : BIdx G β lam,
      evalAdd (Fintype.card Fq) (endoOf G lam (bEntryE G B i' i)) (T (MvPolynomial.X i.1)) := by
  obtain ⟨i', rfl⟩ := i'
  exact algHom_rowPolyB G β _ (hB i') T

/-- **Composition**: `f_{c B} = f_c ∘ f_B` under any `k̄`-algebra map, for integral `c`, `B`. -/
theorem algHom_rowPolyB_mulB {Ω : Type*} [Field Ω] [Algebra Kb Ω]
    (hB : ∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i'))) {lam : Fin G.cd.ℓ}
    (c : BIdx G β' lam → Kb) (hc : ∀ i', c i' ∈ endDiffs (G.cd.ψ lam))
    (T : MvPolynomial (Fin N) Kb →ₐ[Kb] Ω) :
    T (rowPolyB G β (fun i => ∑ i', c i' * (bEntryE G B i' i : Kb))) =
      T (MvPolynomial.aeval (fB G B) (rowPolyB G β' c)) := by
  have hcb := fun i' i => endoOf_mul G lam (hc i') (bEntryE_mem G B hB i' i)
  rw [algHom_rowPolyB G β _ (fun i => (endoOf_sum G lam _ _ (fun i' _ => (hcb i' i).1)).1) T]
  have hT : T (MvPolynomial.aeval (fB G B) (rowPolyB G β' c)) =
      (T.comp (MvPolynomial.aeval (fB G B))) (rowPolyB G β' c) := rfl
  rw [hT, algHom_rowPolyB G β' c hc]
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
  symm
  rw [Finset.sum_congr rfl fun i' _ => by rw [algHom_fB G B hB i' T,
    evalAdd_endo_sum G lam (hc i')]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(endoOf_sum G lam _ _ (fun i' _ => (hcb i' i).1)).2]
  obtain ⟨A, hA⟩ := exists_common_bound (fun i' => endoOf G lam (c i' * (bEntryE G B i' i : Kb)))
    (fun i' => endoOf_bound G lam (hcb i' i).1)
  rw [evalAdd_sum_coeff Finset.univ _ A hA]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [(hcb i' i).2, PointClosureProof.evalAdd_addCompG' (endoOf_bound G lam (hc i'))
    (endoOf_bound G lam (bEntryE_mem G B hB i' i))]

end Rows

end Compose

/-! ## 3. The rational case and the limit -/

section Main

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem genDeg_congr {N : ℕ} (X : Set (Fin N → Kb)) {ι : Type*}
    (g g' : ι → MvPolynomial (Fin N) Kb) (h : ∀ j, toFun X (g j) = toFun X (g' j)) :
    genDeg X g = genDeg X g' := by
  have hr : (Set.range fun j => toFun X (g j)) = Set.range fun j => toFun X (g' j) := by
    simp_rw [h]
  unfold genDeg
  split_ifs with hp
  · rw [hr]
  · rfl

variable {N N' : ℕ} {β : Fin N → Fin G.cd.ℓ} {β' : Fin N' → Fin G.cd.ℓ}
  (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')) {ι : Type} [Fintype ι]
  {blk : ι → Fin G.cd.ℓ}

/-- The rows `m' B` over the `E_λ`. -/
def mulB (m' : ∀ j, BIdx G β' (blk j) → G.E (blk j)) : ∀ j, BIdx G β (blk j) → G.E (blk j) :=
  fun j i => ∑ i', m' j i' * bEntryE G B i' i

theorem composeRows_coeRows (m' : ∀ j, BIdx G β' (blk j) → G.E (blk j)) :
    composeRows G B (coeRows G β' blk m') = coeRows G β blk (mulB G B m') := by
  funext j i
  simp only [composeRows, coeRows, mulB]
  change _ = coeEHom G (blk j) _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [map_mul, ← coeE_bEntryE]
  rfl

theorem continuous_composeRows :
    Continuous fun Ψ' : (∀ j, BIdx G β' (blk j) → Einf G (blk j)) => composeRows G B Ψ' := by
  refine continuous_pi fun j => continuous_pi fun i => continuous_finsetSum _ fun i' _ => ?_
  have h1 : Continuous fun Ψ' : (∀ j, BIdx G β' (blk j) → Einf G (blk j)) => Ψ' j :=
    continuous_apply j
  have h2 : Continuous fun Ψ' : (∀ j, BIdx G β' (blk j) → Einf G (blk j)) => Ψ' j i' :=
    (continuous_apply i').comp h1
  exact (continuous_mul_const (bEntry G B i' i)).comp h2

/-- **The rational case** `δ_X(m' B) = deg(f_B|_X) δ_{X_B}(m')`. -/
theorem deltaE_mulB (hmax : HasMaxOrders G) (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (hι : Fintype.card ι = vdim X)
    (hB : ∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i')))
    (m' : ∀ j, BIdx G β' (blk j) → G.E (blk j)) :
    deltaE G β X blk (mulB G B m') =
      (genDeg X (fB G B) : ℝ) * deltaE G β' (imgVar X (fB G B)) blk m' := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  have hex := exists_clearing G hmax β' blk m'
  have ha := Classical.epsilon_spec hex
  set a := Classical.epsilon (IsClearing G β' blk m') with hadef
  have hrow : ∀ j, (fun i => polyToK (a j) * ((mulB G B m' j i : G.E (blk j)) : Kb)) =
      fun i => ∑ i', polyToK (a j) * (m' j i' : Kb) * (bEntryE G B i' i : Kb) := by
    intro j
    funext i
    simp only [mulB, IntermediateField.coe_sum, IntermediateField.coe_mul, Finset.mul_sum,
      mul_assoc]
  have ha' : IsClearing G β blk (mulB G B m') a := by
    intro j
    refine ⟨(ha j).1, fun i => ?_⟩
    rw [congrFun (hrow j) i]
    exact (endoOf_sum G (blk j) _ _ fun i' _ =>
      (endoOf_mul G (blk j) ((ha j).2 i') (bEntryE_mem G B hB i' i)).1).1
  rw [deltaE_eq_of_clearing G β X hX hι blk _ a ha']
  show _ = _ * ((normDeg G β' (imgVar X (fB G B)) blk
    (fun j i => polyToK (a j) * (m' j i : Kb)) : ℝ) / ∏ j, absApow G (blk j) (a j))
  rw [mul_div_assoc']
  congr 1
  have hcomp : normDeg G β X blk (fun j i => polyToK (a j) * ((mulB G B m' j i : G.E (blk j)) : Kb)) =
      genDeg X (fun j => MvPolynomial.aeval (fB G B)
        (rowPolyB G β' (fun i' => polyToK (a j) * (m' j i' : Kb)))) := by
    unfold normDeg
    refine genDeg_congr X _ _ fun j => ?_
    beta_reduce
    rw [hrow j, ← toFunAlg_apply, ← toFunAlg_apply]
    exact algHom_rowPolyB_mulB G B hB _ (fun i' => (ha j).2 i') (toFunAlg X)
  rw [hcomp, genDeg_aeval_comp]
  unfold normDeg
  push_cast
  ring

/-- **`lem:twoineq`(b)**, modulo `continuity_gen` (whose part (1), `continuity_ineq_gen`, is
open). -/
theorem twoineq_b_proof (hG : IsNormalized G) (hmax : HasMaxOrders G) {N : ℕ}
    (β : Fin N → Fin G.cd.ℓ) (X : Set (Fin N → Kb)) (hX : IsIrred X) (hd : 1 ≤ vdim X) :
    ∀ {N' : ℕ} (β' : Fin N' → Fin G.cd.ℓ) (B : ∀ i' : Fin N', BIdx G β (β' i') → G.E (β' i')),
      (∀ i' i, (B i' i : Kb) ∈ endDiffs (G.cd.ψ (β' i'))) →
      0 < genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) →
      ∀ {ι : Type} [Fintype ι], Fintype.card ι = vdim X → ∀ (blk : ι → Fin G.cd.ℓ)
        (Ψ' : ∀ j, BIdx G β' (blk j) → Einf G (blk j)),
        deltaExt G β X blk (composeRows G B Ψ') =
          (genDeg X (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) : ℝ) *
            deltaExt G β' (MvPolynomial.zeroLocus Kb (MvPolynomial.vanishingIdeal Kb
              (polyMap (fun i' => rowPolyB G β (fun i => (B i' i : Kb))) Kb '' X))) blk Ψ' := by
  intro N' β' B hB hpos ι _ hι blk Ψ'
  have hcont := continuity_gen G hG hmax β X hX hd hι blk
  set D : ℝ := (genDeg X (fB G B) : ℝ) with hD
  have hD0 : D ≠ 0 := by rw [hD]; exact_mod_cast hpos.ne'
  let F : (∀ j, BIdx G β' (blk j) → Einf G (blk j)) → ℝ :=
    fun Ψ => deltaExt G β X blk (composeRows G B Ψ) / D
  have hFc : Continuous F := (hcont.2.1.comp (continuous_composeRows G B)).div_const _
  have hFr : ∀ m', F (coeRows G β' blk m') = deltaE G β' (imgVar X (fB G B)) blk m' := by
    intro m'
    simp only [F]
    rw [composeRows_coeRows, hcont.2.2.1, deltaE_mulB G B hmax X hX hι hB m', ← hD]
    field_simp
  have hlim : deltaExt G β' (imgVar X (fB G B)) blk Ψ' = F Ψ' := by
    unfold deltaExt
    have : (comap (coeRows G β' blk) (𝓝 Ψ')).NeBot := by
      let _ : TopologicalSpace (∀ j, BIdx G β' (blk j) → G.E (blk j)) :=
        TopologicalSpace.induced (coeRows G β' blk) inferInstance
      exact (isDenseInducing_coeRowsB G β' blk).comap_nhds_neBot Ψ'
    apply Tendsto.limUnder_eq
    have : deltaE G β' (imgVar X (fB G B)) blk = F ∘ coeRows G β' blk :=
      funext fun m => (hFr m).symm
    rw [this]
    exact (hFc.tendsto Ψ').comp tendsto_comap
  change _ = D * deltaExt G β' (imgVar X (fB G B)) blk Ψ'
  rw [hlim]
  simp only [F]
  field_simp

end Main

end

end ZilberPinkLowDim.Sec5.TwoIneqB
