module

public import DrinfeldZilberPinkLowDim.Infra.PolarScaling
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.LinearDisjoint

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Fibre degree of a hypersurface along an additive line (`lem:hahn`(a), `opus-zpl-f5e`)

Pure field theory behind the geometric core `HahnA.normDeg_kmat` of manuscript `lem:hahn`(a),
proved without Fitting ideals, torsion of Drinfeld modules or lengths of fibres.

## Setting

`X = V(F) ⊆ 𝔸^N` irreducible (`I = (F)` prime), `K = k(X)` with coordinates `x_i`, additive
polynomials `u_i` (the line `y ↦ u(y)`, `U = u_{i₀}`), and rows
`c_i = W_i(x_i) - V_i(x_{i₀})` (`i ≠ i₀`) with additive `W_i, V_i` and `W_i ∘ u_i = V_i ∘ U`, so
that `c(u(y)) = 0`. Put `Δ = [K : k(c)]` (`0` if infinite) and `E = deg_Y F(p + u(Y))` over
`κ = k(p_1, …, p_N)`.

**Theorem** (`finrank_mul_natDegree`): `Δ · deg U = (∏_{i ≠ i₀} deg W_i) · E`.

For `lem:hahn`(a) with the kernel matrix `kmat g`: `U = ψ_{g_{i₀}}`, `W_t = ψ_{g_{i₀}}`, `V_t = ψ_{g_t}`
in block `λ₀`, `W_s = y`, `V_s = 0` elsewhere, so `Δ = |g_{i₀}|^{r(n''-2)} E`.

## Proof (in `L = K(y)`, `y` transcendental)

Put `p' = x - u(y) ∈ L^N` (the generic point of the pulled back hypersurface
`{(p, y) : F(p + u(y)) = 0} ≅ X × 𝔸^1`, `L = k(p', y)`), `z = p'_{i₀}`.

1. (`natDegree_eq_finrank`, via the kernel lemma `evp_eq_zero_iff`) `E = [L : k(p')]`. If `p'` is algebraically independent, `k(p') ≅ κ`
   and the kernel of `κ[Y] → L`, `Y ↦ y`, is `(F(p + u(Y)))` (substitute `x = p + u(Y)` in a
   relation, `I = (F)`). Otherwise a relation `Q(p') = 0` gives `Q(p) ∈ F(p + u(Y)) κ[Y]`, so
   `E = 0`, and `L / k(p')` is infinite.
2. (`finrank_adjoin_rows_sub`) `[L : k(c, z)] = deg U · Δ`: `[L : K(z)] = deg U` since
   `z = x_{i₀} - U(y)`, and `[K(z) : k(c)(z)] = [K : k(c)]` since `z` is transcendental over `K`.
3. (`adjoin_rows_eq`, `relfinrank_rows`) `c_i = W_i(p'_i) - V_i(z)` in `L` (additivity and
   `W_i ∘ u_i = V_i ∘ U`), so `k(c, z) = k(W_i(p'_i), z) ⊆ k(p')`, of degree `∏ deg W_i`
   (`PolarScaling.relfinrank_adjoin_range_aeval`) when `p'` is algebraically independent.
4. Tower law.
-/

universe v

namespace ZilberPinkLowDim.HahnFibre

open Polynomial IntermediateField

noncomputable section

/-! ### General field theory: base change by a transcendental element -/

section General

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- `A` and `F(z)` are linearly disjoint over `F` if `z` is transcendental over `A`. -/
theorem linearDisjoint_adjoin_of_transcendental (A : IntermediateField F E) (z : E)
    (hz : Transcendental A z) : A.LinearDisjoint F⟮z⟯ := by
  classical
  open algebraAdjoinAdjoin in
  apply LinearDisjoint.of_basis_left (Module.Basis.ofVectorSpace F A)
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin F {z}) F⟮z⟯]
  set b := Module.Basis.ofVectorSpace F A
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hp : ∀ j, ∃ p : F[X], aeval z p = (g j : E) := fun j => by
    have : (g j : E) ∈ (aeval z : F[X] →ₐ[F] E).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (g j).2
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  choose p hp using hp
  set P : A[X] := ∑ j ∈ s, (p j).map (algebraMap F A) * C (b j) with hP
  have hPz : aeval z P = 0 := by
    rw [← hg, hP, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, hp]
    simp [Algebra.smul_def]
  have hP0 : P = 0 := by
    by_contra h
    exact hz ⟨P, h, hPz⟩
  have hcoef : ∀ m, ∀ j ∈ s, (p j).coeff m = 0 := by
    intro m
    have h1 : ∑ j ∈ s, (p j).coeff m • b j = 0 := by
      have := congrArg (fun Q : A[X] => Q.coeff m) hP0
      simp only [hP, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
    exact linearIndependent_iff'.mp b.linearIndependent s (fun j => (p j).coeff m) h1
  have hpi : p i = 0 := by ext m; simpa using hcoef m i hi
  apply Subtype.ext
  rw [← hp i, hpi, map_zero]
  rfl

/-- **Base change by a transcendental**: `[A(z) : F(z)] = [A : F]` (`0` if infinite). -/
theorem relfinrank_adjoin_of_transcendental (A : IntermediateField F E) (z : E)
    (hz : Transcendental A z) : relfinrank F⟮z⟯ (A ⊔ F⟮z⟯) = Module.finrank F A := by
  have H := linearDisjoint_adjoin_of_transcendental A z hz
  have hle : F⟮z⟯ ≤ A ⊔ F⟮z⟯ := le_sup_right
  have hext : extendScalars hle = adjoin F⟮z⟯ (A : Set E) := by
    apply restrictScalars_injective F
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, adjoin_self, sup_comm]
  rw [relfinrank_eq_finrank_of_le hle, hext]
  by_cases hfin : FiniteDimensional F A
  · have h := H.adjoin_rank_eq_rank_left_of_isAlgebraic (.inl inferInstance)
    exact congrArg Cardinal.toNat h
  · rw [Module.finrank_of_not_finite hfin]
    have : Module.Free F⟮z⟯ (adjoin F⟮z⟯ (A : Set E)) := Module.Free.of_divisionRing _ _
    apply Module.finrank_of_not_finite
    intro hfin'
    set b := Module.Basis.ofVectorSpace F A
    have hli := H.linearIndependent_left b.linearIndependent
    have hmem : ∀ i, (A.val ∘ b) i ∈ adjoin F⟮z⟯ (A : Set E) := fun i =>
      subset_adjoin _ _ (b i).2
    have hli' : LinearIndependent F⟮z⟯
        (fun i => (⟨(A.val ∘ b) i, hmem i⟩ : adjoin F⟮z⟯ (A : Set E))) :=
      LinearIndependent.of_comp (adjoin F⟮z⟯ (A : Set E)).val.toLinearMap hli
    have := hli'.finite_of_isNoetherian
    exact hfin (Module.Finite.of_basis b)

section RatFuncBC

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K]

/-- `[K(y) : k(c)(a - U(y))] = deg U · [K : k(c)]` for `y` transcendental over any `k`-field `K`. -/
theorem finrank_adjoin_sub_aeval {ι : Type*} (c : ι → K) (a : K) (U : k[X])
    (hU : 0 < U.natDegree) :
    Module.finrank (adjoin k (Set.range (fun i => algebraMap K (RatFunc K) (c i)) ∪
        {(algebraMap K (RatFunc K) a - aeval (RatFunc.X : RatFunc K) U)})) (RatFunc K) =
      U.natDegree * Module.finrank (adjoin k (Set.range c)) K := by
  classical
  set ιa : K →ₐ[k] RatFunc K := IsScalarTower.toAlgHom k K (RatFunc K) with hιa
  set p : K[X] := Polynomial.C a - U.map (algebraMap k K) with hp
  have hpdeg : p.natDegree = U.natDegree := by
    rw [hp, natDegree_sub_eq_right_of_natDegree_lt] <;>
      rw [natDegree_map_eq_of_injective (algebraMap k K).injective]
    simpa using hU
  set z := algebraMap K (RatFunc K) a - aeval (RatFunc.X : RatFunc K) U with hzdef
  have hz : z = algebraMap K[X] (RatFunc K) p := by
    rw [hzdef, hp, map_sub, RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← aeval_X_left_apply
      (U.map (algebraMap k K)), ← aeval_algebraMap_apply, RatFunc.algebraMap_X,
      aeval_map_algebraMap]
    rfl
  have hdeg : Module.finrank K⟮z⟯ (RatFunc K) = U.natDegree := by
    rw [RatFunc.finrank_eq_max_natDegree, hz, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      natDegree_one, hpdeg, max_eq_left (Nat.zero_le _)]
  have htrK : Transcendental K z := by
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨w, hw⟩
    rw [hz, ← RatFunc.algebraMap_C] at hw
    have := congrArg natDegree (RatFunc.algebraMap_injective K hw)
    rw [hpdeg, natDegree_C] at this
    omega
  set Kt := ιa.fieldRange with hKt
  set Ct := (adjoin k (Set.range c)).map ιa with hCt
  have hCK : Ct ≤ Kt := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  set A : IntermediateField Ct (RatFunc K) := extendScalars hCK with hA
  set Zc : IntermediateField Ct (RatFunc K) := adjoin Ct {z} with hZc
  -- `z` is transcendental over `A ≅ K`
  have htrKt : Transcendental Kt z := by
    let e := AlgEquiv.ofInjectiveField ιa
    let g : Kt →+* ιa.range :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine Transcendental.of_ringHom_of_comp_eq (S := K) (B := RatFunc K)
      ((e.symm : ιa.range →+* K).comp g) (RingHom.id (RatFunc K)) htrK
      (e.symm.injective.comp (fun x y h => Subtype.ext (congrArg Subtype.val h))) ?_
    ext x
    have h1 : ((e (e.symm (g x)) : ιa.range) : RatFunc K) = (x : RatFunc K) := by
      rw [e.apply_symm_apply]; rfl
    exact h1
  have htrA : Transcendental A z := by
    let f : A →+* Kt :=
      { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine Transcendental.of_ringHom_of_comp_eq (S := Kt) (B := RatFunc K) f
      (RingHom.id (RatFunc K)) htrKt (fun x y h => Subtype.ext (congrArg Subtype.val h)) ?_
    ext x
    rfl
  have h1 := relfinrank_adjoin_of_transcendental A z htrA
  have h2 : Module.finrank Ct A = Module.finrank (adjoin k (Set.range c)) K := by
    rw [hA, ← relfinrank_eq_finrank_of_le hCK, hKt, AlgHom.fieldRange_eq_map, hCt,
      relfinrank_map_map, relfinrank_top_right]
  have h3 : Module.finrank ↥(A ⊔ Zc) (RatFunc K) = U.natDegree := by
    rw [← relfinrank_top_right, ← hdeg, ← relfinrank_top_right]
    have hsub : (A ⊔ Zc).toSubfield = (K⟮z⟯).toSubfield := by
      apply le_antisymm
      · have hB : Ct ≤ (K⟮z⟯).restrictScalars k := by
          rintro _ ⟨x, _, rfl⟩
          exact IntermediateField.algebraMap_mem (K⟮z⟯) x
        have hle : A ⊔ Zc ≤ extendScalars hB := by
          refine sup_le ?_ ?_
          · rintro _ ⟨w, rfl⟩
            exact IntermediateField.algebraMap_mem (K⟮z⟯) w
          · exact adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K z)
        intro x hx
        exact hle hx
      · let T : IntermediateField K (RatFunc K) :=
          Subfield.toIntermediateField (A ⊔ Zc).toSubfield fun w =>
            (le_sup_left : A ≤ A ⊔ Zc) (show algebraMap K (RatFunc K) w ∈ Kt from ⟨w, rfl⟩)
        have hle : K⟮z⟯ ≤ T := adjoin_simple_le_iff.mpr
          ((le_sup_right : Zc ≤ A ⊔ Zc) (mem_adjoin_simple_self Ct z))
        intro x hx
        exact hle hx
    unfold relfinrank
    rw [hsub]
    rfl
  have hM : Module.finrank (adjoin k (Set.range (fun i => algebraMap K (RatFunc K) (c i)) ∪
      {z})) (RatFunc K) = Module.finrank Zc (RatFunc K) := by
    rw [← relfinrank_top_right, ← relfinrank_top_right (A := Zc)]
    have hsub : (adjoin k (Set.range (fun i => algebraMap K (RatFunc K) (c i)) ∪
        {z})).toSubfield = Zc.toSubfield := by
      have : Zc.restrictScalars k = adjoin k (Set.range (fun i => algebraMap K (RatFunc K) (c i)) ∪
          {z}) := by
        rw [hZc, restrictScalars_adjoin, hCt, adjoin_map, adjoin_union, adjoin_union, adjoin_self,
          ← Set.range_comp]
        rfl
      rw [← this]
      rfl
    unfold relfinrank
    rw [hsub]
    rfl
  rw [hM, ← relfinrank_mul_finrank_top (le_sup_right : Zc ≤ A ⊔ Zc), hZc, h1, h2, h3, mul_comm]

end RatFuncBC

end General

variable {k : Type v} [Field k]

/-- An additive polynomial: `P(a + b) = P(a) + P(b)` in every field over `k`. -/
def IsAddPoly (P : k[X]) : Prop :=
  ∀ (Ω : Type v) [Field Ω] [Algebra k Ω] (a b : Ω), aeval (a + b) P = aeval a P + aeval b P

/-- `κ = k(p_1, …, p_N)`. -/
abbrev Kap (N : ℕ) (k : Type v) [Field k] : Type v := FractionRing (MvPolynomial (Fin N) k)

/-- **`F(p + u(Y)) ∈ κ[Y]`.** -/
def shiftPoly {N : ℕ} (F : MvPolynomial (Fin N) k) (u : Fin N → k[X]) : (Kap N k)[X] :=
  MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap k (Kap N k)))
    (fun i => Polynomial.C (algebraMap (MvPolynomial (Fin N) k) (Kap N k) (MvPolynomial.X i)) +
      (u i).map (algebraMap k (Kap N k))) F

section Setting

variable {N : ℕ} (I : Ideal (MvPolynomial (Fin N) k)) [hI : I.IsPrime]

/-- `K = k(X)`. -/
abbrev FF : Type v := FractionRing (MvPolynomial (Fin N) k ⧸ I)

/-- The coordinates `x_i ∈ k(X)`. -/
def xc (i : Fin N) : FF I := algebraMap _ _ (Ideal.Quotient.mk I (MvPolynomial.X i))

/-- `L = k(X)(y)`. -/
abbrev LL : Type v := RatFunc (FF I)

/-- `K → L`. -/
abbrev ιL : FF I →+* LL I := algebraMap (FF I) (LL I)

/-- `p' = x - u(y) ∈ L^N`. -/
def pp (u : Fin N → k[X]) (i : Fin N) : LL I :=
  ιL I (xc I i) - aeval (RatFunc.X : LL I) (u i)

/-- The rows `c_i = W_i(x_i) - V_i(x_{i₀}) ∈ k(X)`. -/
def rows (i0 : Fin N) (W V : Fin N → k[X]) (i : {i // i ≠ i0}) : FF I :=
  aeval (xc I i.1) (W i.1) - aeval (xc I i0) (V i.1)

/-! ### Step 1: `E = [L : k(p')]` -/

/-- The shift `G(p, Y) ↦ G(p + v(Y), Y)` of `k[p][Y]`. -/
def shiftR (v : Fin N → k[X]) : (MvPolynomial (Fin N) k)[X] →+* (MvPolynomial (Fin N) k)[X] :=
  eval₂RingHom (MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
    (v i).map (algebraMap k (MvPolynomial (Fin N) k)))).toRingHom X

omit hI in
theorem shiftR_C (v : Fin N → k[X]) (a : MvPolynomial (Fin N) k) :
    shiftR v (Polynomial.C a) = MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
      (v i).map (algebraMap k (MvPolynomial (Fin N) k))) a := by
  simp [shiftR]

omit hI in
theorem shiftR_X (v : Fin N → k[X]) : shiftR v X = X := by
  simp [shiftR]

omit hI in
theorem shiftR_map (v : Fin N → k[X]) (q : k[X]) :
    shiftR v (q.map (algebraMap k (MvPolynomial (Fin N) k))) =
      q.map (algebraMap k (MvPolynomial (Fin N) k)) := by
  rw [shiftR, coe_eval₂RingHom, eval₂_map]
  conv_rhs => rw [← eval₂_C_X (p := q.map (algebraMap k (MvPolynomial (Fin N) k))), eval₂_map]
  congr 1
  ext r
  simp [MvPolynomial.algebraMap_eq]

omit hI in
theorem shiftR_shiftR (v w : Fin N → k[X]) (G : (MvPolynomial (Fin N) k)[X]) :
    shiftR v (shiftR w G) = shiftR (v + w) G := by
  have : (shiftR v).comp (shiftR w) = shiftR (v + w) := by
    refine Polynomial.ringHom_ext (fun a => ?_) (by simp [shiftR_X])
    simp only [RingHom.coe_comp, Function.comp_apply, shiftR_C]
    have h := congrArg (fun φ => φ a) (MvPolynomial.ringHom_ext (A := (MvPolynomial (Fin N) k)[X])
      (f := (shiftR v).comp (MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
        (w i).map (algebraMap k (MvPolynomial (Fin N) k)))).toRingHom)
      (g := (MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
        ((v + w) i).map (algebraMap k (MvPolynomial (Fin N) k)))).toRingHom)
      (fun r => by simp [shiftR, MvPolynomial.algebraMap_eq])
      (fun i => by
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, map_add, shiftR_C, shiftR_map, Pi.add_apply,
          Polynomial.map_add]
        ring))
    simpa using h
  exact congrArg (fun φ => φ G) this

omit hI in
theorem shiftR_zero (G : (MvPolynomial (Fin N) k)[X]) : shiftR 0 G = G := by
  have : shiftR (0 : Fin N → k[X]) = RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun a => ?_) (by simp [shiftR_X])
    rw [shiftR_C]
    have h := congrArg (fun φ => φ a) (MvPolynomial.ringHom_ext (A := (MvPolynomial (Fin N) k)[X])
      (f := (MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
        ((0 : Fin N → k[X]) i).map (algebraMap k (MvPolynomial (Fin N) k)))).toRingHom)
      (g := Polynomial.C) (fun r => by simp [MvPolynomial.algebraMap_eq]) (fun i => by simp))
    simpa using h
  rw [this, RingHom.id_apply]

/-- `G ↦ G(x, y) ∈ L`. -/
def ev0 : (MvPolynomial (Fin N) k)[X] →+* LL I :=
  eval₂RingHom (MvPolynomial.aeval (fun i => ιL I (xc I i))).toRingHom RatFunc.X

/-- `G ↦ G(p', y) ∈ L`. -/
def evp (u : Fin N → k[X]) : (MvPolynomial (Fin N) k)[X] →+* LL I :=
  eval₂RingHom (MvPolynomial.aeval (pp I u)).toRingHom RatFunc.X

theorem evp_eq (u : Fin N → k[X]) (G : (MvPolynomial (Fin N) k)[X]) :
    evp I u G = ev0 I (shiftR (-u) G) := by
  have : evp I u = (ev0 I).comp (shiftR (-u)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) (by simp [evp, ev0, shiftR_X])
    simp only [RingHom.coe_comp, Function.comp_apply, shiftR_C]
    have h := congrArg (fun φ => φ a) (MvPolynomial.ringHom_ext (A := LL I)
      (f := (MvPolynomial.aeval (pp I u)).toRingHom)
      (g := (ev0 I).comp (MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
        ((-u) i).map (algebraMap k (MvPolynomial (Fin N) k)))).toRingHom)
      (fun r => by simp [ev0, MvPolynomial.algebraMap_eq])
      (fun i => by
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, ev0, coe_eval₂RingHom, Pi.neg_apply,
          Polynomial.map_neg, pp]
        rw [eval₂_add, eval₂_C, eval₂_neg, eval₂_map, AlgHom.comp_algebraMap, sub_eq_add_neg,
          aeval_def]
        exact congrArg (· + _) (MvPolynomial.aeval_X (fun i => ιL I (xc I i)) i).symm))
    simpa [evp] using h
  exact congrArg (fun φ => φ G) this

theorem aeval_xc (a : MvPolynomial (Fin N) k) :
    MvPolynomial.aeval (fun i => ιL I (xc I i)) a =
      ιL I (algebraMap _ (FF I) (Ideal.Quotient.mk I a)) := by
  have : (MvPolynomial.aeval (fun i => ιL I (xc I i)) : MvPolynomial (Fin N) k →ₐ[k] LL I) =
      (IsScalarTower.toAlgHom k (FF I) (LL I)).comp
        ((IsScalarTower.toAlgHom k (MvPolynomial (Fin N) k ⧸ I) (FF I)).comp
          (Ideal.Quotient.mkₐ k I)) :=
    MvPolynomial.algHom_ext fun i => by simp [xc]
  rw [this]
  rfl

theorem algebraMap_ratFunc_eq {K : Type*} [Field K] (q : K[X]) :
    algebraMap K[X] (RatFunc K) q = eval₂ (algebraMap K (RatFunc K)) RatFunc.X q := by
  conv_lhs => rw [← eval₂_C_X (p := q)]
  rw [hom_eval₂ q Polynomial.C (algebraMap K[X] (RatFunc K)) X, RatFunc.algebraMap_X]
  congr 1

theorem ev0_eq_zero_iff (F : MvPolynomial (Fin N) k) (hIF : I = Ideal.span {F})
    (G : (MvPolynomial (Fin N) k)[X]) : ev0 I G = 0 ↔ Polynomial.C F ∣ G := by
  set π : MvPolynomial (Fin N) k →+* FF I :=
    (algebraMap (MvPolynomial (Fin N) k ⧸ I) (FF I)).comp (Ideal.Quotient.mk I) with hπ
  have h : ev0 I G = algebraMap (FF I)[X] (LL I) (G.map π) := by
    rw [algebraMap_ratFunc_eq, eval₂_map, ev0, coe_eval₂RingHom]
    congr 1
    ext a
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp,
        Function.comp_apply]
      rw [aeval_xc]
      rfl
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.coe_comp,
        Function.comp_apply]
      rw [aeval_xc]
      rfl
  have hπ0 : ∀ a, π a = 0 ↔ F ∣ a := by
    intro a
    rw [hπ, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ (FF I)),
      Ideal.Quotient.eq_zero_iff_mem, hIF, Ideal.mem_span_singleton]
  rw [h, map_eq_zero_iff _ (RatFunc.algebraMap_injective (FF I)), Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h0 n
    rw [← hπ0, ← coeff_map, h0, coeff_zero]
  · intro h0
    ext n
    rw [coeff_map, coeff_zero, hπ0]
    exact h0 n

theorem evp_eq_zero_iff (F : MvPolynomial (Fin N) k) (hIF : I = Ideal.span {F})
    (u : Fin N → k[X]) (G : (MvPolynomial (Fin N) k)[X]) :
    evp I u G = 0 ↔ shiftR u (Polynomial.C F) ∣ G := by
  rw [evp_eq, ev0_eq_zero_iff I F hIF]
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨shiftR u H, ?_⟩
    have := congrArg (shiftR u) hH
    rwa [shiftR_shiftR, add_neg_cancel, shiftR_zero, map_mul] at this
  · rintro ⟨H, rfl⟩
    refine ⟨shiftR (-u) H, ?_⟩
    rw [map_mul, shiftR_shiftR, neg_add_cancel, shiftR_zero]

omit hI in
theorem shiftPoly_eq (F : MvPolynomial (Fin N) k) (u : Fin N → k[X]) :
    shiftPoly F u = (shiftR u (Polynomial.C F)).map (algebraMap _ (Kap N k)) := by
  rw [shiftR_C, shiftPoly, MvPolynomial.aeval_def]
  change _ = mapRingHom (algebraMap _ (Kap N k)) _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, Polynomial.algebraMap_apply,
      Polynomial.map_C]
    rw [← IsScalarTower.algebraMap_apply]
  · funext i
    simp only [Function.comp_apply, coe_mapRingHom, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- **A relation among the `p'_i` forces `E = 0`**: `Q(p') = 0` gives
`Q(p) ∈ F(p + u(Y)) κ[Y]`. -/
theorem natDegree_eq_zero_of_not_indep (F : MvPolynomial (Fin N) k) (hIF : I = Ideal.span {F})
    (u : Fin N → k[X]) (hadd : ∀ i, IsAddPoly (u i))
    (hind : ¬ AlgebraicIndependent k (pp I u)) : (shiftPoly F u).natDegree = 0 := by
  have hS : (shiftR u (Polynomial.C F)).natDegree = 0 := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hind
    push Not at hind
    obtain ⟨Q, hQ, hQ0⟩ := hind
    have hdvd : shiftR u (Polynomial.C F) ∣ Polynomial.C Q := by
      rw [← evp_eq_zero_iff I F hIF u]
      simpa [evp] using hQ
    have := natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hQ0)
    rw [natDegree_C] at this
    omega
  rw [shiftPoly_eq, natDegree_map_eq_of_injective (IsFractionRing.injective _ (Kap N k)), hS]

/-- `L = k(p')(y)`. -/
theorem adjoin_pp_X_eq_top (u : Fin N → k[X]) :
    (adjoin k (Set.range (pp I u)))⟮(RatFunc.X : LL I)⟯ = ⊤ := by
  set Kp := adjoin k (Set.range (pp I u))
  set T := Kp⟮(RatFunc.X : LL I)⟯
  have hxT : ∀ a : MvPolynomial (Fin N) k,
      MvPolynomial.aeval (fun i => ιL I (xc I i)) a ∈ T := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k Kp (LL I)]
      exact IntermediateField.algebraMap_mem T _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem hp ?_
      have h1 : pp I u i ∈ T := by
        have : pp I u i = algebraMap Kp (LL I) ⟨pp I u i, subset_adjoin _ _ ⟨i, rfl⟩⟩ := rfl
        rw [this]
        exact IntermediateField.algebraMap_mem T _
      have h2 : aeval (RatFunc.X : LL I) (u i) ∈ T :=
        PolarScaling.aeval_mem_of_mem (T.restrictScalars k) (mem_adjoin_simple_self Kp _) (u i)
      have h3 : ιL I (xc I i) = pp I u i + aeval (RatFunc.X : LL I) (u i) := by
        rw [pp, sub_add_cancel]
      rw [h3]
      exact add_mem h1 h2
  let T' : IntermediateField (FF I) (LL I) := Subfield.toIntermediateField T.toSubfield (fun w => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin N) k ⧸ I) w
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [map_div₀]
    have ha := hxT a
    have hb := hxT b
    rw [aeval_xc] at ha hb
    exact div_mem ha hb)
  have hT' : T' = ⊤ := by
    rw [eq_top_iff, ← RatFunc.adjoin_X, adjoin_simple_le_iff]
    exact mem_adjoin_simple_self Kp (RatFunc.X : LL I)
  rw [eq_top_iff]
  intro x _
  have : x ∈ T' := hT' ▸ IntermediateField.mem_top
  exact this

omit [Field k] in
theorem map_C_mul_eq_zero {R R' : Type*} [CommRing R] [CommRing R'] (σ : R →+* R') (s : R)
    (hs : σ s = 0) (H : R[X]) : (Polynomial.C s * H).map σ = 0 := by
  rw [Polynomial.map_mul, Polynomial.map_C, hs, map_zero, zero_mul]

/-- **`E = [L : k(p')]`** (`0` if infinite) for `I = (F)` prime. -/
theorem natDegree_eq_finrank (F : MvPolynomial (Fin N) k) (hIF : I = Ideal.span {F})
    (u : Fin N → k[X]) (hadd : ∀ i, IsAddPoly (u i)) :
    (shiftPoly F u).natDegree = Module.finrank (adjoin k (Set.range (pp I u))) (LL I) := by
  classical
  set Kp := adjoin k (Set.range (pp I u)) with hKp
  set S' := shiftR u (Polynomial.C F) with hS'
  have hS'ev : evp I u S' = 0 := (evp_eq_zero_iff I F hIF u S').mpr dvd_rfl
  by_cases hind : AlgebraicIndependent k (pp I u)
  · set e := hind.aevalEquivField
    have hcomp : (algebraMap Kp (LL I)).comp ((e : Kap N k →+* Kp).comp
        (algebraMap _ (Kap N k))) = (MvPolynomial.aeval (pp I u)).toRingHom :=
      RingHom.ext hind.aevalEquivField_algebraMap_apply_coe
    set T : Kp[X] := (shiftPoly F u).map (e : Kap N k →+* Kp) with hTdef
    have hTdeg : T.natDegree = (shiftPoly F u).natDegree :=
      natDegree_map_eq_of_injective e.injective _
    have hT : aeval (RatFunc.X : LL I) T = 0 := by
      rw [hTdef, shiftPoly_eq, aeval_def, Polynomial.map_map, eval₂_map, hcomp]
      exact hS'ev
    have hdvd : ∀ G : Kp[X], aeval (RatFunc.X : LL I) G = 0 → T ∣ G := by
      intro G hG
      set G' := G.map (e.symm : Kp →+* Kap N k) with hG'
      have hGG : G'.map (e : Kap N k →+* Kp) = G := by
        rw [hG', Polynomial.map_map]
        convert Polynomial.map_id
        ext x
        simp
      obtain ⟨b, hb, hbH⟩ := IsLocalization.integerNormalization_spec
        (nonZeroDivisors (MvPolynomial (Fin N) k)) G'
      have hH : evp I u (IsLocalization.integerNormalization
          (nonZeroDivisors (MvPolynomial (Fin N) k)) G') = 0 := by
        have := IsLocalization.integerNormalization_eval₂_eq_zero
          (nonZeroDivisors (MvPolynomial (Fin N) k))
          ((algebraMap Kp (LL I)).comp (e : Kap N k →+* Kp)) G' (x := RatFunc.X)
          (by rw [← eval₂_map, hGG, ← aeval_def, hG])
        rw [RingHom.comp_assoc, hcomp] at this
        exact this
      have h1 := (evp_eq_zero_iff I F hIF u _).mp hH
      have h2 : shiftPoly F u ∣ b • G' := by
        rw [shiftPoly_eq, ← hbH]
        exact Polynomial.map_dvd _ h1
      have hb0 : algebraMap _ (Kap N k) b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero hb)
      rw [← algebraMap_smul (Kap N k) b G', Polynomial.smul_eq_C_mul] at h2
      have h3 : shiftPoly F u ∣ G' :=
        (IsUnit.dvd_mul_left (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hb0))).mp h2
      rw [← hGG]
      exact Polynomial.map_dvd _ h3
    rw [← hTdeg]
    by_cases hT0 : T = 0
    · rw [hT0, natDegree_zero]
      symm
      apply Module.finrank_of_not_finite
      intro hfin
      obtain ⟨G, hG0, hGy⟩ := (IsIntegral.of_finite Kp (RatFunc.X : LL I)).isAlgebraic
      have := hdvd G hGy
      rw [hT0, zero_dvd_iff] at this
      exact hG0 this
    · have hint : IsIntegral Kp (RatFunc.X : LL I) :=
        (show IsAlgebraic Kp (RatFunc.X : LL I) from ⟨T, hT0, hT⟩).isIntegral
      have hfr : Module.finrank Kp (Kp⟮(RatFunc.X : LL I)⟯) = Module.finrank Kp (LL I) :=
        ((IntermediateField.equivOfEq (adjoin_pp_X_eq_top I u)).trans
          IntermediateField.topEquiv).toLinearEquiv.finrank_eq
      rw [← hfr, adjoin.finrank hint]
      have hm0 : minpoly Kp (RatFunc.X : LL I) ≠ 0 := minpoly.ne_zero hint
      have hd1 : minpoly Kp (RatFunc.X : LL I) ∣ T := minpoly.dvd Kp (RatFunc.X : LL I) hT
      have hd2 : T ∣ minpoly Kp (RatFunc.X : LL I) :=
        hdvd _ (minpoly.aeval Kp (RatFunc.X : LL I))
      exact le_antisymm (natDegree_le_of_dvd hd2 hm0) (natDegree_le_of_dvd hd1 hT0)
  · rw [natDegree_eq_zero_of_not_indep I F hIF u hadd hind]
    symm
    apply Module.finrank_of_not_finite
    intro hfin
    have halg : IsAlgebraic Kp (RatFunc.X : LL I) := (IsIntegral.of_finite Kp _).isAlgebraic
    open algebraAdjoinAdjoin in
    have halgR : IsAlgebraic (Algebra.adjoin k (Set.range (pp I u))) (RatFunc.X : LL I) :=
      (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k (Set.range (pp I u))) Kp (LL I)).mpr halg
    obtain ⟨G, hG0, hGy⟩ := halgR
    let σ : MvPolynomial (Fin N) k →+* Algebra.adjoin k (Set.range (pp I u)) :=
      ((MvPolynomial.aeval (pp I u)).codRestrict (Algebra.adjoin k (Set.range (pp I u)))
        (fun a => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩)).toRingHom
    have hσ : Function.Surjective σ := by
      rintro ⟨r, hr⟩
      rw [Algebra.adjoin_range_eq_range_aeval] at hr
      obtain ⟨a, rfl⟩ := hr
      exact ⟨a, rfl⟩
    obtain ⟨G₀, rfl⟩ := Polynomial.map_surjective σ hσ G
    have hev : evp I u G₀ = 0 := by
      rw [← hGy, aeval_def, eval₂_map, evp, coe_eval₂RingHom]
      congr 1
    have h1 := (evp_eq_zero_iff I F hIF u G₀).mp hev
    have hS0 : S'.natDegree = 0 := by
      have := natDegree_eq_zero_of_not_indep I F hIF u hadd hind
      rwa [shiftPoly_eq, natDegree_map_eq_of_injective
        (IsFractionRing.injective _ (Kap N k))] at this
    have hSC := eq_C_of_natDegree_eq_zero hS0
    have hs0 : σ (S'.coeff 0) = 0 := by
      apply Subtype.ext
      have := hS'ev
      rw [hSC] at this
      simp only [evp, coe_eval₂RingHom, eval₂_C] at this
      exact this
    have h1' : Polynomial.C (S'.coeff 0) ∣ G₀ := by rw [← hSC]; exact h1
    obtain ⟨H, hH⟩ := h1'
    apply hG0
    rw [hH]
    exact map_C_mul_eq_zero σ _ hs0 H

/-! ### Step 2: `[L : k(c, z)] = deg U · Δ` -/

/-- **`[K(y) : k(c)(x_{i₀} - U(y))] = deg U · [K : k(c)]`** for any `c` in `K`. -/
theorem finrank_adjoin_rows_sub {ι : Type*} (c : ι → FF I) (a : FF I) (U : k[X])
    (hU : 0 < U.natDegree) :
    Module.finrank (adjoin k (Set.range (fun i => ιL I (c i)) ∪
        {(ιL I a - aeval (RatFunc.X : LL I) U)})) (LL I) =
      U.natDegree * Module.finrank (adjoin k (Set.range c)) (FF I) :=
  finrank_adjoin_sub_aeval c a U hU

/-! ### Step 3: `k(c, z) = k(W_i(p'_i), z) ⊆ k(p')` -/

theorem aeval_pp_add (u : Fin N → k[X]) (i : Fin N) (P : k[X]) (hP : IsAddPoly P) :
    aeval (ιL I (xc I i)) P = aeval (pp I u i) P + aeval (aeval (RatFunc.X : LL I) (u i)) P := by
  rw [← hP, pp, sub_add_cancel]

theorem rows_eq (i0 : Fin N) (u W V : Fin N → k[X]) (haddW : ∀ i, IsAddPoly (W i))
    (haddV : ∀ i, IsAddPoly (V i)) (hcomp : ∀ i, i ≠ i0 → (W i).comp (u i) = (V i).comp (u i0))
    (i : {i // i ≠ i0}) :
    ιL I (rows I i0 W V i) = aeval (pp I u i.1) (W i.1) - aeval (pp I u i0) (V i.1) := by
  have h1 := aeval_pp_add I u i.1 (W i.1) (haddW i.1)
  have h2 := aeval_pp_add I u i0 (V i.1) (haddV i.1)
  have hc : aeval (aeval (RatFunc.X : LL I) (u i.1)) (W i.1) =
      aeval (aeval (RatFunc.X : LL I) (u i0)) (V i.1) := by
    rw [← Polynomial.aeval_comp, ← Polynomial.aeval_comp, hcomp i.1 i.2]
  have hW : ιL I (aeval (xc I i.1) (W i.1)) = aeval (ιL I (xc I i.1)) (W i.1) :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k (FF I) (LL I)) _ _).symm
  have hV : ιL I (aeval (xc I i0) (V i.1)) = aeval (ιL I (xc I i0)) (V i.1) :=
    (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k (FF I) (LL I)) _ _).symm
  rw [rows, map_sub, hW, hV, h1, h2, hc]
  ring

/-- The generators `W_i(p'_i)` (`i ≠ i₀`) and `p'_{i₀}`. -/
def gens (i0 : Fin N) (u W : Fin N → k[X]) (j : Fin N) : LL I :=
  aeval (pp I u j) (if j = i0 then X else W j)

theorem adjoin_rows_eq (i0 : Fin N) (u W V : Fin N → k[X]) (haddW : ∀ i, IsAddPoly (W i))
    (haddV : ∀ i, IsAddPoly (V i)) (hcomp : ∀ i, i ≠ i0 → (W i).comp (u i) = (V i).comp (u i0)) :
    adjoin k (Set.range (fun i => ιL I (rows I i0 W V i)) ∪ {(ιL I (xc I i0) -
        aeval (RatFunc.X : LL I) (u i0))}) = adjoin k (Set.range (gens I i0 u W)) := by
  have hz : ιL I (xc I i0) - aeval (RatFunc.X : LL I) (u i0) = pp I u i0 := rfl
  rw [hz]
  have hg0 : gens I i0 u W i0 = pp I u i0 := by simp [gens]
  have hgi : ∀ i : {i // i ≠ i0}, gens I i0 u W i.1 = aeval (pp I u i.1) (W i.1) := fun i => by
    simp [gens, i.2]
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | h)
    · show ιL I (rows I i0 W V i) ∈ _
      rw [rows_eq I i0 u W V haddW haddV hcomp i]
      refine sub_mem (subset_adjoin k (Set.range (gens I i0 u W)) ⟨i.1, hgi i⟩) ?_
      exact PolarScaling.aeval_mem_of_mem _
        (subset_adjoin k (Set.range (gens I i0 u W)) ⟨i0, hg0⟩) _
    · rw [Set.mem_singleton_iff.mp h]
      exact subset_adjoin k (Set.range (gens I i0 u W)) ⟨i0, hg0⟩
  · rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i0
    · subst hj
      rw [hg0]
      exact subset_adjoin _ _ (Or.inr rfl)
    · have hmem := subset_adjoin k (Set.range (fun i => ιL I (rows I i0 W V i)) ∪
        {pp I u i0}) (Or.inl ⟨⟨j, hj⟩, rfl⟩)
      change ιL I (rows I i0 W V ⟨j, hj⟩) ∈ _ at hmem
      have hz' : pp I u i0 ∈ adjoin k (Set.range (fun i => ιL I (rows I i0 W V i)) ∪
          {pp I u i0}) := subset_adjoin _ _ (Or.inr rfl)
      rw [hgi ⟨j, hj⟩]
      rw [rows_eq I i0 u W V haddW haddV hcomp ⟨j, hj⟩] at hmem
      have := add_mem hmem (PolarScaling.aeval_mem_of_mem _ hz' (V j))
      simpa using this

theorem adjoin_gens_le (i0 : Fin N) (u W : Fin N → k[X]) :
    adjoin k (Set.range (gens I i0 u W)) ≤ adjoin k (Set.range (pp I u)) := by
  rw [adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact PolarScaling.aeval_mem_of_mem _ (subset_adjoin k (Set.range (pp I u)) ⟨j, rfl⟩) _

theorem relfinrank_gens (i0 : Fin N) (u W : Fin N → k[X]) (hW : ∀ i, i ≠ i0 → 0 < (W i).natDegree)
    (hind : AlgebraicIndependent k (pp I u)) :
    relfinrank (adjoin k (Set.range (gens I i0 u W))) (adjoin k (Set.range (pp I u))) =
      ∏ i : {i // i ≠ i0}, (W i.1).natDegree := by
  classical
  have h := PolarScaling.relfinrank_adjoin_range_aeval (pp I u) hind
    (fun j => if j = i0 then X else W j) (fun j => by
      by_cases hj : j = i0
      · simp [hj]
      · simpa [hj] using hW j hj)
  have hg : (fun j => aeval (pp I u j) (if j = i0 then X else W j)) = gens I i0 u W := rfl
  rw [hg] at h
  rw [h]
  rw [← Finset.prod_subtype (Finset.univ.filter fun j => j ≠ i0) (by simp)
    (fun j => (W j).natDegree)]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i0 <;> simp [hj]

/-! ### Step 4: assembly -/

/-- **`Δ · deg U = (∏_{i ≠ i₀} deg W_i) · E`.** -/
theorem finrank_mul_natDegree (F : MvPolynomial (Fin N) k) (hIF : I = Ideal.span {F})
    (i0 : Fin N) (u W V : Fin N → k[X]) (hU : 0 < (u i0).natDegree)
    (hW : ∀ i, i ≠ i0 → 0 < (W i).natDegree) (haddu : ∀ i, IsAddPoly (u i))
    (haddW : ∀ i, IsAddPoly (W i)) (haddV : ∀ i, IsAddPoly (V i))
    (hcomp : ∀ i, i ≠ i0 → (W i).comp (u i) = (V i).comp (u i0)) :
    Module.finrank (adjoin k (Set.range (rows I i0 W V))) (FF I) * (u i0).natDegree =
      (∏ i : {i // i ≠ i0}, (W i.1).natDegree) * (shiftPoly F u).natDegree := by
  have h2 := finrank_adjoin_rows_sub I (rows I i0 W V) (xc I i0) (u i0) hU
  rw [adjoin_rows_eq I i0 u W V haddW haddV hcomp] at h2
  rw [natDegree_eq_finrank I F hIF u haddu]
  have hle := adjoin_gens_le I i0 u W
  rw [← relfinrank_mul_finrank_top hle] at h2
  by_cases hind : AlgebraicIndependent k (pp I u)
  · rw [relfinrank_gens I i0 u W hW hind] at h2
    rw [mul_comm, ← h2]
  · -- `L / k(p')` is infinite: `trdeg k(p') < N = trdeg L`
    have h0 : Module.finrank (adjoin k (Set.range (pp I u))) (LL I) = 0 := by
      rw [← natDegree_eq_finrank I F hIF u haddu]
      exact natDegree_eq_zero_of_not_indep I F hIF u haddu hind
    rw [h0, mul_zero] at h2
    rw [h0, mul_zero]
    have := h2.symm
    rcases Nat.mul_eq_zero.mp this with h | h
    · omega
    · rw [h, zero_mul]

end Setting

end

end ZilberPinkLowDim.HahnFibre

