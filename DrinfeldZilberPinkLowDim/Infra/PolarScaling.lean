module

public import DrinfeldZilberPinkLowDim.Infra.GenDegBezout
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Relrank

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Scaling of the normalized degree (`lem:polar`, last claim; `opus-zpl-s5e`)

`normDeg (c m) = ∏_j |c_j|^{r_{λ(j)}} · normDeg m`.

1. *Field theory.* For algebraically independent `t_1, …, t_d` over `k` and nonconstant
   `P_j ∈ k[X]`, `[k(t) : k(P_1(t_1), …, P_d(t_d))] = ∏_j deg P_j`
   (`relfinrank_adjoin_range_aeval`). One variable at a time: over
   `F = k(t_i (i ∈ S), P_j(t_j) (j ∉ S, j ≠ i))` the element `t_i` is transcendental and
   `[F(t_i) : F(P_i(t_i))] = deg P_i` (`RatFunc.finrank_eq_max_natDegree`, transported along
   `RatFunc.algEquivOfTranscendental`).
2. *Tower law.* `genDeg X g' = genDeg X g · ∏ deg P_j` when `g'_j = P_j(g_j)` in `k̄(X)`
   (`genDeg_aeval`); if `k̄(X)/k̄(g)` is infinite both sides vanish.
3. *Drinfeld modules.* `f_{c m} = ψ_c(f_m)` in `k̄(X)` (`toFun_rowPolyB_smul`) and
   `deg ψ_c = q^{r deg c}` (`natDegree_phiAPoly`).
-/

universe u v w

namespace ZilberPinkLowDim

namespace PolarScaling

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 IntermediateField Polynomial

noncomputable section

/-! ## 1. Field theory -/

section FieldTheory

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- One variable: `[F(t) : F(P(t))] = deg P` for `t` transcendental over `F`. -/
theorem relfinrank_adjoin_aeval (F : IntermediateField k K) (t : K) (ht : Transcendental F t)
    (P : k[X]) (hP : 0 < P.natDegree) :
    relfinrank (F⟮aeval t P⟯) (F⟮t⟯) = P.natDegree := by
  set Pf : F[X] := P.map (algebraMap k F) with hPf
  have hPfdeg : Pf.natDegree = P.natDegree := natDegree_map _
  have hev : aeval t Pf = aeval t P := aeval_map_algebraMap F t P
  set e := RatFunc.algEquivOfTranscendental t ht
  set φ : RatFunc F →ₐ[F] K := (F⟮t⟯).val.comp e.toAlgHom with hφ
  set f : RatFunc F := algebraMap F[X] (RatFunc F) Pf with hf
  have hφf : φ f = aeval t P := by
    rw [← hev, hφ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hf,
      RatFunc.algEquivOfTranscendental_algebraMap]
    exact (aeval_algHom_apply (F⟮t⟯).val (AdjoinSimple.gen F t) Pf).symm
  have hmap1 : (F⟮f⟯).map φ = F⟮aeval t P⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, hφf]
  have hmap2 : (⊤ : IntermediateField F (RatFunc F)).map φ = F⟮t⟯ := by
    ext x
    simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      simp [hφ]
  rw [← hmap1, ← hmap2, relfinrank_map_map, relfinrank_top_right,
    RatFunc.finrank_eq_max_natDegree, hf, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_one, hPfdeg]
  omega

theorem transcendental_of_le {A B : IntermediateField k K} (h : A ≤ B) {x : K}
    (hx : Transcendental B x) : Transcendental A x := by
  rintro ⟨p, hp0, hpx⟩
  apply hx
  refine ⟨p.map (IntermediateField.inclusion h : A →+* B), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).toRingHom.injective).2 hp0
  · rw [aeval_def, eval₂_map]
    have : (algebraMap B K).comp (IntermediateField.inclusion h : A →+* B) = algebraMap A K := by
      ext; rfl
    rw [this, ← aeval_def, hpx]

theorem aeval_mem_of_mem (A : IntermediateField k K) {x : K} (hx : x ∈ A) (Q : k[X]) :
    aeval x Q ∈ A := by
  have := aeval_algHom_apply A.val (⟨x, hx⟩ : A) Q
  simp only [IntermediateField.coe_val] at this
  rw [this]
  exact SetLike.coe_mem _

/-- `[k(t) : k(P_1(t_1), …, P_d(t_d))] = ∏_j deg P_j` for algebraically independent `t`. -/
theorem relfinrank_adjoin_range_aeval {d : ℕ} (t : Fin d → K) (ht : AlgebraicIndependent k t)
    (P : Fin d → k[X]) (hP : ∀ j, 0 < (P j).natDegree) :
    relfinrank (adjoin k (Set.range fun j => aeval (t j) (P j))) (adjoin k (Set.range t)) =
      ∏ j, (P j).natDegree := by
  classical
  set s : Fin d → K := fun j => aeval (t j) (P j) with hs
  let u : Finset (Fin d) → Fin d → K := fun S j => if j ∈ S then t j else s j
  let M : Finset (Fin d) → IntermediateField k K := fun S => adjoin k (Set.range (u S))
  have hE : M ∅ = adjoin k (Set.range s) := by
    simp only [M, u, Finset.notMem_empty, if_false]
  have hL : M Finset.univ = adjoin k (Set.range t) := by
    simp only [M, u, Finset.mem_univ, if_true]
  have hsmem : ∀ (A : IntermediateField k K) (j : Fin d), t j ∈ A → s j ∈ A :=
    fun A j h => aeval_mem_of_mem A h (P j)
  have hEle : ∀ S, adjoin k (Set.range s) ≤ M S := by
    intro S
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · exact hsmem _ j (subset_adjoin _ _ ⟨j, by simp [u, hj]⟩)
    · exact subset_adjoin _ _ ⟨j, by simp [u, hj]⟩
  have hstep_le : ∀ S i, M S ≤ M (insert i S) := by
    intro S i
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · exact subset_adjoin _ _ ⟨j, by simp [u, hj]⟩
    · by_cases hji : j = i
      · subst hji
        have : u S j = s j := by simp [u, hj]
        rw [this]
        exact hsmem _ j (subset_adjoin _ _ ⟨j, by simp [u]⟩)
      · exact subset_adjoin _ _ ⟨j, by simp [u, hj, hji]⟩
  have hstep : ∀ S i, i ∉ S → relfinrank (M S) (M (insert i S)) = (P i).natDegree := by
    intro S i hi
    obtain ⟨F, hF⟩ : ∃ F : IntermediateField k K, F = adjoin k (u S '' {i}ᶜ) := ⟨_, rfl⟩
    have hset1 : Set.range (u S) = u S '' {i}ᶜ ∪ {s i} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; right; simp [u, hi]
        · left; exact ⟨j, hji, rfl⟩
      · rintro (⟨j, -, rfl⟩ | rfl)
        · exact ⟨j, rfl⟩
        · exact ⟨i, by simp [u, hi]⟩
    have hset2 : Set.range (u (insert i S)) = u S '' {i}ᶜ ∪ {t i} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; right; simp [u]
        · left; exact ⟨j, hji, by simp [u, hji]⟩
      · rintro (⟨j, hji, rfl⟩ | rfl)
        · exact ⟨j, by simp [u, hji]⟩
        · exact ⟨i, by simp [u]⟩
    have h1 : M S = (F⟮s i⟯).restrictScalars k := by
      rw [hF, adjoin_adjoin_left, ← hset1]
    have h2 : M (insert i S) = (F⟮t i⟯).restrictScalars k := by
      rw [hF, adjoin_adjoin_left, ← hset2]
    have htr : Transcendental F (t i) := by
      have hFle : F ≤ adjoin k (t '' {i}ᶜ) := by
        rw [hF, adjoin_le_iff]
        rintro _ ⟨j, hj, rfl⟩
        have htj : t j ∈ adjoin k (t '' {i}ᶜ) := subset_adjoin _ _ ⟨j, hj, rfl⟩
        by_cases hjS : j ∈ S
        · simpa [u, hjS] using htj
        · simpa [u, hjS] using hsmem _ j htj
      refine transcendental_of_le hFle ?_
      exact (IntermediateField.transcendental_adjoin_iff (S := K)).2
        (ht.transcendental_adjoin (by simp))
    rw [h1, h2]
    exact relfinrank_adjoin_aeval F (t i) htr (P i) (hP i)
  have key : ∀ S, relfinrank (adjoin k (Set.range s)) (M S) = ∏ j ∈ S, (P j).natDegree := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [hE, relfinrank_self]; simp
    | insert i S hi ih =>
      rw [← relfinrank_mul_relfinrank (hEle S) (hstep_le S i), ih, hstep S i hi,
        Finset.prod_insert hi, mul_comm]
  rw [← hL, key]

end FieldTheory

/-! ## 2. The tower law for `genDeg` -/

section Tower

variable {Kb : Type v} [Field Kb]

theorem genDeg_aeval {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (g g' : Fin (vdim X) → MvPolynomial (Fin N) Kb) (P : Fin (vdim X) → Kb[X])
    (hP : ∀ j, 0 < (P j).natDegree)
    (h : ∀ j, toFun X (g' j) = aeval (toFun X (g j)) (P j)) :
    genDeg X g' = genDeg X g * ∏ j, (P j).natDegree := by
  classical
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  unfold genDeg
  rw [dif_pos hX.2, dif_pos hX.2]
  set t : Fin (vdim X) → funField X := fun j => toFun X (g j) with ht
  have hg' : (fun j => toFun X (g' j)) = fun j => aeval (t j) (P j) := funext h
  rw [hg']
  set L := adjoin Kb (Set.range t) with hL
  set E := adjoin Kb (Set.range fun j => aeval (t j) (P j)) with hE
  have hEL : E ≤ L := by
    rw [hE, adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem : t j ∈ L := subset_adjoin _ _ ⟨j, rfl⟩
    have := aeval_algHom_apply L.val (⟨t j, hmem⟩ : L) (P j)
    simp only [IntermediateField.coe_val] at this
    show aeval (t j) (P j) ∈ L
    rw [this]
    exact SetLike.coe_mem _
  rw [← relfinrank_mul_finrank_top hEL, mul_comm]
  by_cases h0 : Module.finrank L (funField X) = 0
  · rw [h0]; simp
  have : FiniteDimensional L (funField X) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h0)
  have hind : AlgebraicIndependent Kb t :=
    GenDegBezout.algIndep_of_finite X (Fintype.card_fin _) g
  rw [relfinrank_adjoin_range_aeval t hind P hP]

end Tower

/-! ## 3. Drinfeld modules -/

section Drinfeld

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem natDegree_phiAPoly (ψ : DrinfeldData Fq Kb) {c : Polynomial Fq} (hc : c ≠ 0) :
    (Invariant.phiAPoly ψ c).natDegree = Fintype.card Fq ^ (ψ.r * c.natDegree) := by
  have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
  set M := c.natDegree * ψ.r with hM
  have htop := Invariant.phiAG_top ψ hc
  unfold Invariant.phiAPoly Invariant.addPoly
  rw [Finset.sum_range_succ, ← hM]
  have h2 : (C (Invariant.phiAG ψ c M) * X ^ (Fintype.card Fq ^ M) : Kb[X]).natDegree =
      Fintype.card Fq ^ M := natDegree_C_mul_X_pow _ _ htop
  rw [natDegree_add_eq_right_of_natDegree_lt, h2, hM, mul_comm]
  rw [h2]
  have hpos : 0 < Fintype.card Fq ^ M := pow_pos (by omega) _
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := Fintype.card Fq ^ M - 1)
    fun m hm => ?_) (by omega)
  refine le_trans (natDegree_C_mul_X_pow_le _ _) ?_
  have := Nat.pow_lt_pow_right hq (Finset.mem_range.1 hm)
  omega

theorem endoOf_spec' (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (endoOf G lam x) ∧ endoOf G lam x 0 = x :=
  Classical.epsilon_spec (p := fun b => IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) b ∧ b 0 = x) hx

/-- `ψ_{c x} = ψ_c ∘ ψ_x` for `x ∈ R_λ`. -/
theorem endoOf_smul (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam))
    (c : Polynomial Fq) :
    endoOf G lam (polyToK c * x) =
      addCompG (Fintype.card Fq) (Invariant.phiAG (G.cd.ψ lam) c) (endoOf G lam x) := by
  obtain ⟨hmx, hx0⟩ := endoOf_spec' G lam hx
  have hs : (G.cd.ψ lam).s = 1 := hmx.1
  have hcomp := isMorphG_comp_any hmx (SubmoduleLinear.isMorphG_phiAG (G.cd.ψ lam) hs c)
  have h0 : addCompG (Fintype.card Fq) (Invariant.phiAG (G.cd.ψ lam) c) (endoOf G lam x) 0 =
      polyToK c * x := by
    rw [addCompG_zero_apply, Invariant.phiAG_zero, hx0]
    rfl
  have hmem : polyToK c * x ∈ endDiffs (G.cd.ψ lam) := ⟨_, hcomp, h0⟩
  obtain ⟨hm', h0'⟩ := endoOf_spec' G lam hmem
  exact PointClosureProof.endo_eq_of_diff hm' hcomp (by rw [h0', h0])

/-- The image in `k̄(X)` of the additive polynomial `∑ᶠ a_e y_j^{q^e}` (finite support). -/
theorem toFun_addPoly {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (j : Fin N) {a : ℕ → Kb} {A : ℕ}
    (ha : ∀ i, A < i → a i = 0) :
    toFun X (∑ᶠ e : ℕ, MvPolynomial.C (a e) * MvPolynomial.X j ^ (Fintype.card Fq ^ e)) =
      evalAdd (Fintype.card Fq) a (toFun X (MvPolynomial.X j)) := by
  rw [DenisAxSchanuel.evalAdd_eq_sum ha]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (A + 1)) _ (fun e he => by
    simp only [Function.mem_support] at he
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact he (by rw [ha e (by omega)]; simp))]
  have hhom : ∀ f : MvPolynomial (Fin N) Kb, toFun X f =
      ((algebraMap (coordRing X) (funField X)).comp (Ideal.Quotient.mk _)) f := fun f => rfl
  rw [hhom, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_pow]
  rfl

theorem toFun_rowPolyB_eq {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ}
    (b : BIdx G β lam → Kb) (hb : ∀ i, ∃ A, ∀ e, A < e → endoOf G lam (b i) e = 0) :
    toFun X (rowPolyB G β b) =
      ∑ i, evalAdd (Fintype.card Fq) (endoOf G lam (b i)) (toFun X (MvPolynomial.X i.1)) := by
  have hhom : ∀ f : MvPolynomial (Fin N) Kb, toFun X f =
      ((algebraMap (coordRing X) (funField X)).comp (Ideal.Quotient.mk _)) f := fun f => rfl
  unfold rowPolyB
  rw [hhom, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨A, hA⟩ := hb i
  rw [← hhom]
  exact toFun_addPoly X i.1 hA

theorem endoOf_finite (lam : Fin G.cd.ℓ) {x : Kb} (hx : x ∈ endDiffs (G.cd.ψ lam)) :
    ∃ A, ∀ e, A < e → endoOf G lam x e = 0 := by
  obtain ⟨-, -, ⟨M, hM⟩, -⟩ := (endoOf_spec' G lam hx).1
  exact ⟨M, hM⟩

theorem toFun_rowPolyB_smul {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (β : Fin N → Fin G.cd.ℓ) {lam : Fin G.cd.ℓ}
    (b : BIdx G β lam → Kb) (hb : ∀ i, b i ∈ endDiffs (G.cd.ψ lam)) (c : Polynomial Fq) :
    toFun X (rowPolyB G β (fun i => polyToK c * b i)) =
      aeval (toFun X (rowPolyB G β b)) (Invariant.phiAPoly (G.cd.ψ lam) c) := by
  have hfin := fun i => endoOf_finite G lam (hb i)
  have hcfin : ∃ A, ∀ e, A < e → Invariant.phiAG (G.cd.ψ lam) c e = 0 :=
    ⟨c.natDegree * (G.cd.ψ lam).r, fun e he => Invariant.phiAG_eq_zero_of_lt _ c he⟩
  rw [toFun_rowPolyB_eq G X β b hfin, toFun_rowPolyB_eq G X β _ (fun i => by
    rw [endoOf_smul G lam (hb i)]
    obtain ⟨A, hA⟩ := hcfin
    obtain ⟨B, hB⟩ := hfin i
    exact ⟨A + B, fun e he => addCompG_support_le Fq hA hB he⟩)]
  rw [← ZilberPink.Infra.evalAdd_phiAG_eq_aeval]
  rw [← ZilberPink.Infra.phiEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ZilberPink.Infra.phiEnd_apply, endoOf_smul G lam (hb i),
    PointClosureProof.evalAdd_addCompG' hcfin (hfin i)]
  rfl

end Drinfeld

end

end PolarScaling

end ZilberPinkLowDim
