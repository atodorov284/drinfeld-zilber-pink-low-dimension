module

public import DrinfeldZilberPinkLowDim.Infra.Sec5Basic
public import DrinfeldZilberPinkLowDim.Unified.Varieties.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Bezout bound for field degrees via Hilbert functions (task ZL-19, `opus-zpl-s5b`)

`genDeg_le_degIrr_mul'`: for irreducible `X ⊆ 𝔸^N` of dimension `d` and `d` polynomials `g_i`,
`[k̄(X) : k̄(g)] ≤ deg X̄ ∏ deg g_i`. Used for `lem:polar` (product bound).

1. `algIndep_of_finite`: if `k̄(X) / k̄(g)` is finite, the `g_i` are algebraically independent
   (`trdeg k̄(X) ≥ trdeg k̄[X] = dim X = #ι`).
2. Counting: with `L`-independent `e_1, …, e_r ∈ k̄[X]` of degree `≤ H₀`, the functions
   `e_i g^α`, `∑ α_i D_i ≤ T`, are `k̄`-independent of degree `≤ T + H₀`.
3. Asymptotics against the definition of `degIrr`.
-/

universe u v

namespace ZilberPinkLowDim

namespace GenDegBezout

open ZilberPinkLowDim.Sec5 Cardinal

noncomputable section

variable {Kb : Type v} [Field Kb]
variable {N : ℕ} (X : Set (Fin N → Kb)) [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime]

/-- `L = k̄(g)` inside `k̄(X)`. -/
abbrev Lg {ι : Type*} (g : ι → MvPolynomial (Fin N) Kb) : IntermediateField Kb (funField X) :=
  IntermediateField.adjoin Kb (Set.range fun i => toFun X (g i))

/-- `trdeg_{k̄} k̄[X] = dim X`, and `dim X ≤ trdeg_{k̄} k̄(X)`. -/
theorem vdim_le_trdeg : ((vdim X : ℕ) : Cardinal) ≤ Algebra.trdeg Kb (funField X) := by
  have hfin : Algebra.trdeg Kb (coordRing X) < Cardinal.aleph0 :=
    trdeg_lt_aleph0_of_finiteType
  set e : ℕ := (Algebra.trdeg Kb (coordRing X)).toNat with he
  have hcard : Algebra.trdeg Kb (coordRing X) = (e : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hdim : ringKrullDim (coordRing X) = e :=
    (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := Kb) (A := coordRing X) e).2 hcard
  have hv : vdim X = e := by
    unfold vdim WeakZilberPink.varDim
    rw [hdim]; rfl
  rw [hv]
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' Kb (coordRing X)
  have hmk : #ι = Algebra.trdeg Kb (coordRing X) := hx.cardinalMk_eq_trdeg
  have hinj : Function.Injective (IsScalarTower.toAlgHom Kb (coordRing X) (funField X)) :=
    IsFractionRing.injective (coordRing X) (funField X)
  have hind := hx.1.map' hinj
  have := hind.cardinalMk_le_trdeg
  rw [hmk, hcard] at this
  exact this

open IntermediateField.algebraAdjoinAdjoin in
/-- If `k̄(X) / k̄(g)` is finite and `#ι = dim X`, the `g_i` are algebraically independent. -/
theorem algIndep_of_finite {ι : Type*} [Fintype ι] (hι : Fintype.card ι = vdim X)
    (g : ι → MvPolynomial (Fin N) Kb) [FiniteDimensional (Lg X g) (funField X)] :
    AlgebraicIndependent Kb (fun i => toFun X (g i)) := by
  set S := Set.range fun i => toFun X (g i)
  have : Algebra.IsAlgebraic (Lg X g) (funField X) := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin Kb S) (funField X) :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin Kb S) (IntermediateField.adjoin Kb S) (funField X)
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite Kb
    (fun i => toFun X (g i)) ?_).1
  rw [Cardinal.mk_fintype, hι, Cardinal.lift_natCast]
  have := vdim_le_trdeg X
  exact (Cardinal.lift_natCast (vdim X)) ▸ Cardinal.lift_le.2 this

/-! ## 2. Counting -/

/-- The affine Hilbert function of `X` over `k̄` (as in `DenisAxSchanuel.Var.degIrr`). -/
abbrev HFX (H : ℕ) : ℕ :=
  Module.finrank Kb ((MvPolynomial.restrictTotalDegree (Fin N) Kb H).map
    (Ideal.Quotient.mkₐ Kb (MvPolynomial.vanishingIdeal Kb X)).toLinearMap)

/-- Exponent vectors of weighted degree `∑ α_i D_i ≤ T`. -/
def expSet {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → ℕ) (T : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (T + 1)).filter fun α => ∑ i, α i * D i ≤ T

/-- **Independent functions of bounded degree.** If `r = [k̄(X) : k̄(g)]` is finite, then for some
`H₀` and every `T`, `r · #{α : ∑ α_i deg g_i ≤ T} ≤ HF_X(T + H₀)`: the functions `e_i g^α`
(`e_i ∈ k̄[X]` an `L`-independent family of degree `≤ H₀`) are `k̄`-independent. -/
theorem card_mul_le_HFX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = vdim X) (g : ι → MvPolynomial (Fin N) Kb)
    [FiniteDimensional (Lg X g) (funField X)] :
    ∃ H₀ : ℕ, ∀ T : ℕ, Module.finrank (Lg X g) (funField X) *
      (expSet (fun i => (g i).totalDegree) T).card ≤ HFX X (T + H₀) := by
  classical
  set g' : ι → (funField X) := fun i => toFun X (g i) with hg'
  set D : ι → ℕ := fun i => (g i).totalDegree with hD
  have hind := algIndep_of_finite X hι g
  -- an `(Lg X g)`-basis of `(funField X)` and a common denominator
  set r := Module.finrank (Lg X g) (funField X)
  have : Module.Free (Lg X g) (funField X) := Module.Free.of_divisionRing (Lg X g) (funField X)
  let b := Module.finBasis (Lg X g) (funField X)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (coordRing X)) Finset.univ
    (fun i : Fin r => (b i : (funField X)))
  have hint : ∀ i : Fin r, ∃ p : MvPolynomial (Fin N) Kb,
      algebraMap (coordRing X) (funField X) (Ideal.Quotient.mk _ p) = (s : (coordRing X)) • (b i : (funField X)) := by
    intro i
    obtain ⟨a, ha⟩ := hs i (Finset.mem_univ _)
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨p, ha⟩
  choose p hp using hint
  set c : (funField X) := algebraMap (coordRing X) (funField X) (s : (coordRing X)) with hc
  have hc0 : c ≠ 0 := IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors (funField X) le_rfl s.2
  have he : ∀ i, (s : (coordRing X)) • (b i : (funField X)) = c * b i := fun i => Algebra.smul_def (s : coordRing X) (b i)
  -- `e_i = c b_i` is `(Lg X g)`-independent
  have hlinE : LinearIndependent (Lg X g) (fun i : Fin r => c * b i) := by
    have hinj : Function.Injective (LinearMap.mulLeft (Lg X g) c) := fun x y h =>
      mul_left_cancel₀ hc0 h
    have h := b.linearIndependent.map' (LinearMap.mulLeft (Lg X g) c)
      (LinearMap.ker_eq_bot.2 hinj)
    exact h
  refine ⟨Finset.univ.sup fun i => (p i).totalDegree, fun T => ?_⟩
  set H₀ := Finset.univ.sup fun i => (p i).totalDegree
  -- monomials in `g'` are `k̄`-independent, as elements of `(Lg X g)`
  have hmemL : ∀ α : ι → ℕ, (∏ j, g' j ^ α j) ∈ (Lg X g) := fun α =>
    prod_mem fun j _ => pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := fun i => toFun X (g i)) j)) _
  let mon : expSet D T → (Lg X g) := fun α => ⟨∏ j, g' j ^ α.1 j, hmemL α.1⟩
  have hmonK : LinearIndependent Kb (fun α : expSet D T => ∏ j, g' j ^ α.1 j) := by
    have h1 : LinearIndependent Kb (fun α : ι → ℕ =>
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (1 : Kb))) :=
      (MvPolynomial.basisMonomials ι Kb).linearIndependent.comp _
        Finsupp.equivFunOnFinite.symm.injective
    have h2 := h1.map' (MvPolynomial.aeval g').toLinearMap
      (LinearMap.ker_eq_bot.2 hind)
    have h3 := h2.comp (fun α : expSet D T => α.1) Subtype.val_injective
    convert h3 using 1
    funext α
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  have hmon : LinearIndependent Kb mon :=
    LinearIndependent.of_comp ((Lg X g).val.toLinearMap.restrictScalars Kb) hmonK
  have hprodInd := linearIndependent_smul hmon hlinE
  -- the family in `M_{T + H₀}`
  set M := (MvPolynomial.restrictTotalDegree (Fin N) Kb (T + H₀)).map
    (Ideal.Quotient.mkₐ Kb (MvPolynomial.vanishingIdeal Kb X)).toLinearMap
  have hmemM : ∀ q : expSet D T × Fin r,
      Ideal.Quotient.mk _ (p q.2 * ∏ j, g j ^ q.1.1 j) ∈ M := by
    intro q
    refine Submodule.mem_map_of_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have h1 : (p q.2).totalDegree ≤ H₀ := Finset.le_sup (f := fun i => (p i).totalDegree)
      (Finset.mem_univ _)
    have h2 : (∏ j, g j ^ q.1.1 j).totalDegree ≤ T := by
      refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
      refine le_trans (Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _) ?_
      have := (Finset.mem_filter.1 q.1.2).2
      refine le_trans (le_of_eq ?_) this
      simp [hD, mul_comm]
    omega
  let v : expSet D T × Fin r → M := fun q => ⟨_, hmemM q⟩
  have hv : LinearIndependent Kb v := by
    have hcomp : (fun q => algebraMap (coordRing X) (funField X) (v q : (coordRing X))) = fun q => mon q.1 • (c * b q.2) := by
      funext q
      simp only [v, map_mul, map_prod, map_pow]
      rw [hp, he, IntermediateField.smul_def]
      simp only [mon, hg']
      rw [mul_comm]
      rfl
    have hK : LinearIndependent Kb (fun q => algebraMap (coordRing X) (funField X) (v q : (coordRing X))) := by
      rw [hcomp]; exact hprodInd
    exact LinearIndependent.of_comp ((IsScalarTower.toAlgHom Kb (coordRing X) (funField X)).toLinearMap.comp
      M.subtype) hK
  have hcard := hv.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  rw [mul_comm]
  exact hcard

section Lattice

open Finset

open Classical in
/-- Unweighted lattice points `β ≤ B` (entrywise) with `∑ β_i ≤ k`. -/
noncomputable def boxSet (ι : Type*) [Fintype ι] (B k : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (B + 1)).filter fun β => ∑ i, β i ≤ k

theorem mem_boxSet {ι : Type*} [Fintype ι] {B k : ℕ} {β : ι → ℕ} :
    β ∈ boxSet ι B k ↔ (∀ i, β i ≤ B) ∧ ∑ i, β i ≤ k := by
  classical
  simp [boxSet]

theorem boxSet_eq {ι : Type*} [Fintype ι] {B k : ℕ} (hk : k ≤ B) : boxSet ι B k = boxSet ι k k := by
  classical
  ext β
  simp only [mem_boxSet]
  refine ⟨fun h => ⟨fun i => le_trans (Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) h.2, h.2⟩, fun h => ⟨fun i => le_trans (h.1 i) hk, h.2⟩⟩

theorem card_boxSet_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (B k : ℕ) :
    (boxSet α B k).card = (boxSet β B k).card := by
  refine Finset.card_nbij' (fun x => x ∘ e.symm) (fun y => y ∘ e) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_boxSet] at hx ⊢
    exact ⟨fun i => hx.1 _, by show ∑ i, x (e.symm i) ≤ k; rw [Equiv.sum_comp]; exact hx.2⟩
  · intro y hy
    rw [Finset.mem_coe, mem_boxSet] at hy ⊢
    exact ⟨fun i => hy.1 _, by show ∑ i, y (e i) ≤ k; rw [Equiv.sum_comp]; exact hy.2⟩
  · intro x _; funext i; simp
  · intro y _; funext i; simp

theorem sum_card_boxSet_le_option (α : Type*) [Fintype α] (S : ℕ) :
    ∑ k ∈ range (S + 1), (boxSet α S k).card ≤ (boxSet (Option α) S S).card := by
  classical
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => fun o => o.elim (S - p.1) p.2) ?_ ?_
  · rintro ⟨k, γ⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, mem_boxSet] at hp
    simp only [Finset.mem_coe, mem_boxSet]
    refine ⟨fun o => ?_, ?_⟩
    · cases o with
      | none => exact Nat.sub_le _ _
      | some i => exact hp.2.1 i
    · rw [Fintype.sum_option]
      simp only [Option.elim]
      omega
  · rintro ⟨k, γ⟩ hp ⟨k', γ'⟩ hp' h
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hp'
    have h0 := congrFun h none
    simp only [Option.elim] at h0
    have hk : k = k' := by omega
    subst hk
    have : γ = γ' := funext fun i => by simpa using congrFun h (some i)
    subst this
    rfl

theorem pow_succ_le_sum_pow (d S : ℕ) :
    (S : ℝ) ^ (d + 1) ≤ (d + 1) * ∑ k ∈ range (S + 1), (k : ℝ) ^ d := by
  induction S with
  | zero => simp; positivity
  | succ S ih =>
    rw [Finset.sum_range_succ, mul_add]
    have key : ((S + 1 : ℕ) : ℝ) ^ (d + 1) - (S : ℝ) ^ (d + 1) ≤ (d + 1) * ((S + 1 : ℕ) : ℝ) ^ d := by
      rw [← geom_sum₂_mul]
      have h1 : ((S + 1 : ℕ) : ℝ) - S = 1 := by push_cast; ring
      rw [h1, mul_one]
      calc ∑ i ∈ range (d + 1), ((S + 1 : ℕ) : ℝ) ^ i * (S : ℝ) ^ (d + 1 - 1 - i)
          ≤ ∑ i ∈ range (d + 1), ((S + 1 : ℕ) : ℝ) ^ d := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hS : (S : ℝ) ≤ ((S + 1 : ℕ) : ℝ) := by push_cast; linarith
            calc ((S + 1 : ℕ) : ℝ) ^ i * (S : ℝ) ^ (d + 1 - 1 - i)
                ≤ ((S + 1 : ℕ) : ℝ) ^ i * ((S + 1 : ℕ) : ℝ) ^ (d + 1 - 1 - i) := by
                  gcongr
              _ = ((S + 1 : ℕ) : ℝ) ^ d := by
                  rw [← pow_add]; congr 1; omega
        _ = (d + 1) * ((S + 1 : ℕ) : ℝ) ^ d := by simp
    have : ((S + 1 : ℕ) : ℝ) ^ (d + 1) ≤ (S : ℝ) ^ (d + 1) + (d + 1) * ((S + 1 : ℕ) : ℝ) ^ d := by
      linarith
    push_cast at this ih ⊢
    linarith

/-- `S^d ≤ d! · #{β : ∑ β_i ≤ S}`. -/
theorem pow_le_factorial_mul_card_boxSet (ι : Type u) [Fintype ι] (S : ℕ) :
    (S : ℝ) ^ Fintype.card ι ≤ (Fintype.card ι).factorial * (boxSet ι S S).card := by
  revert S
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ S : ℕ,
    (S : ℝ) ^ Fintype.card ι ≤ (Fintype.card ι).factorial * (boxSet ι S S).card) ?_ ?_ ?_ ι
  · intro α β _ e h S
    have h1 := h S
    have hc : @Fintype.card α (Fintype.ofEquiv β e.symm) = Fintype.card β :=
      @Fintype.card_congr _ _ (Fintype.ofEquiv β e.symm) _ e
    rw [hc, @card_boxSet_equiv _ _ (Fintype.ofEquiv β e.symm) _ e] at h1
    exact h1
  · intro S
    have : (boxSet PEmpty.{u+1} S S).card = 1 := by
      classical
      rw [Finset.card_eq_one]
      refine ⟨fun x => x.elim, ?_⟩
      ext β
      simp only [mem_boxSet, Finset.mem_singleton]
      exact ⟨fun _ => funext fun x => x.elim, fun _ => ⟨fun x => x.elim, by simp⟩⟩
    simp [this]
  · intro α _ ih S
    rw [Fintype.card_option, Nat.factorial_succ]
    have hsum := sum_card_boxSet_le_option α S
    have h2 : ∀ k ∈ range (S + 1), (k : ℝ) ^ Fintype.card α ≤
        (Fintype.card α).factorial * (boxSet α S k).card := by
      intro k hk
      rw [boxSet_eq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
      exact ih k
    calc (S : ℝ) ^ (Fintype.card α + 1)
        ≤ (Fintype.card α + 1) * ∑ k ∈ range (S + 1), (k : ℝ) ^ Fintype.card α :=
          pow_succ_le_sum_pow _ _
      _ ≤ (Fintype.card α + 1) * ∑ k ∈ range (S + 1),
            ((Fintype.card α).factorial * ((boxSet α S k).card : ℝ)) := by
          gcongr with k hk; exact h2 k hk
      _ = ((Fintype.card α + 1) * (Fintype.card α).factorial) *
            ((∑ k ∈ range (S + 1), (boxSet α S k).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; ring
      _ ≤ ((Fintype.card α + 1) * (Fintype.card α).factorial) *
            ((boxSet (Option α) S S).card : ℝ) := by
          gcongr
      _ = (((Fintype.card α + 1) * (Fintype.card α).factorial : ℕ) : ℝ) *
            ((boxSet (Option α) S S).card : ℝ) := by push_cast; ring

/-- `#{β : ∑ β_i ≤ T} ≤ ∏ D_i · #{α : ∑ α_i D_i ≤ T}` (division with remainder). -/
theorem card_boxSet_le_prod_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → ℕ)
    (hD : ∀ i, 1 ≤ D i) (T : ℕ) :
    (boxSet ι T T).card ≤ (expSet D T).card * ∏ i, D i := by
  have hcard : ((expSet D T) ×ˢ (Fintype.piFinset fun i => range (D i))).card =
      (expSet D T).card * ∏ i, D i := by
    rw [Finset.card_product, Fintype.card_piFinset]; simp
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun β => (fun i => β i / D i, fun i => β i % D i)) ?_ ?_
  · intro β hβ
    rw [Finset.mem_coe, mem_boxSet] at hβ
    simp only [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range, expSet,
      Finset.mem_filter]
    refine ⟨⟨fun i => Nat.lt_succ_iff.2 (le_trans (Nat.div_le_self _ _) (hβ.1 i)), ?_⟩,
      fun i => Nat.mod_lt _ (hD i)⟩
    exact le_trans (Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _) hβ.2
  · intro β _ β' _ h
    simp only [Prod.mk.injEq] at h
    funext i
    rw [← Nat.div_add_mod (β i) (D i), ← Nat.div_add_mod (β' i) (D i), congrFun h.1 i,
      congrFun h.2 i]

end Lattice

/-- **Lattice points in a weighted simplex**: `(T - c)^d ≤ d! ∏ D_i · #{α : ∑ α_i D_i ≤ T}`. -/
theorem card_expSet_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → ℕ) (hD : ∀ i, 1 ≤ D i) :
    ∃ c : ℕ, ∀ T : ℕ, c ≤ T → ((T : ℝ) - c) ^ Fintype.card ι ≤
      (Fintype.card ι).factorial * (∏ i, (D i : ℝ)) * (expSet D T).card := by
  refine ⟨0, fun T _ => ?_⟩
  rw [Nat.cast_zero, sub_zero]
  refine le_trans (pow_le_factorial_mul_card_boxSet ι T) ?_
  have h := card_boxSet_le_prod_mul D hD T
  have h' : ((boxSet ι T T).card : ℝ) ≤ (∏ i, (D i : ℝ)) * (expSet D T).card := by
    have : ((boxSet ι T T).card : ℝ) ≤ (((expSet D T).card * ∏ i, D i : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this; linarith
  rw [mul_assoc]
  gcongr

/-! ## 3. The bound -/

theorem tendsto_ratio_pow (a c d : ℕ) :
    Filter.Tendsto (fun T : ℕ => (((T : ℝ) + a) / ((T : ℝ) - c)) ^ d) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun T : ℕ => ((T : ℝ) - c)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun T : ℕ => ((a : ℝ) + c) / ((T : ℝ) - c)) Filter.atTop (nhds 0) :=
    h1.const_div_atTop _
  have h3 : Filter.Tendsto (fun T : ℕ => 1 + ((a : ℝ) + c) / ((T : ℝ) - c)) Filter.atTop
      (nhds 1) := by simpa using h2.const_add 1
  have h4 := h3.pow d
  rw [one_pow] at h4
  refine h4.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop c] with T hT
  have : (T : ℝ) - c ≠ 0 := by
    have : (c : ℝ) < T := by exact_mod_cast hT
    linarith
  congr 1
  field_simp
  ring

variable [IsAlgClosed Kb] in
/-- **Bezout bound for field degrees** (same statement as `Sec5PolarProof.genDeg_le_degIrr_mul`). -/
theorem genDeg_le_degIrr_mul' (hX : WeakZilberPink.IsIrred X) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = vdim X) (g : ι → MvPolynomial (Fin N) Kb) :
    (genDeg X g : ℕ∞) ≤ DenisAxSchanuel.Var.degIrr X * ∏ i, ((g i).totalDegree : ℕ∞) := by
  classical
  set r := genDeg X g with hr
  have hrdef : r = Module.finrank (Lg X g) (funField X) := by
    rw [hr]; unfold genDeg; rw [dif_pos hX.2]
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · rw [h0]; simp
  have : FiniteDimensional (Lg X g) (funField X) :=
    Module.finite_of_finrank_pos (by rw [← hrdef]; exact hpos)
  have hind := algIndep_of_finite X hι g
  set D : ι → ℕ := fun i => (g i).totalDegree with hD
  have hD1 : ∀ i, 1 ≤ D i := by
    intro i
    by_contra h
    have h0 : (g i).totalDegree = 0 := by simp [hD] at h; omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have ht := hind.transcendental i
    apply ht
    rw [h0]
    exact isAlgebraic_algebraMap _
  set p : ℕ := ∏ i, D i with hp
  have hp1 : 1 ≤ p := Finset.one_le_prod fun i _ => hD1 i
  have hprod : ∏ i, ((g i).totalDegree : ℕ∞) = (p : ℕ∞) := by simp [hp, hD]
  rw [hprod]
  -- the degree as an attained infimum
  by_cases htop : DenisAxSchanuel.Var.degIrr X = ⊤
  · rw [htop, ENat.top_mul (by exact_mod_cast (show p ≠ 0 by omega))]; exact le_top
  set Pδ : ℕ → Prop := fun δ => ∃ e : ℕ, DenisAxSchanuel.Var.dim X = e ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ H in Filter.atTop,
        (Module.finrank Kb ((MvPolynomial.restrictTotalDegree (Fin N) Kb H).map
          (Ideal.Quotient.mkₐ Kb (MvPolynomial.vanishingIdeal Kb X)).toLinearMap) : ℝ) *
            e.factorial ≤ (δ + ε) * (H : ℝ) ^ e with hPδ
  have hdeg : DenisAxSchanuel.Var.degIrr X = ⨅ (δ : ℕ) (_ : Pδ δ), (δ : ℕ∞) := rfl
  have hex : ∃ δ, Pδ δ := by
    by_contra hne
    push Not at hne
    apply htop
    rw [hdeg]
    simp [hne]
  set δ0 := Nat.find hex
  have hδ0 : Pδ δ0 := Nat.find_spec hex
  have hdegeq : DenisAxSchanuel.Var.degIrr X = δ0 := by
    rw [hdeg]
    refine le_antisymm (iInf₂_le δ0 hδ0) (le_iInf₂ fun δ hδ => ?_)
    exact_mod_cast Nat.find_min' hex hδ
  rw [hdegeq]
  obtain ⟨e, he, hasym⟩ := hδ0
  have hed : e = Fintype.card ι := by
    rw [hι]; unfold vdim WeakZilberPink.varDim
    change _ = ENat.toNat (WithBot.unbotD 0 (DenisAxSchanuel.Var.dim X))
    rw [he]; rfl
  subst hed
  set d := Fintype.card ι
  obtain ⟨H₀, hH₀⟩ := card_mul_le_HFX X hι g
  obtain ⟨c, hc⟩ := card_expSet_ge D hD1
  -- `r ≤ p (δ0 + ε)` for every `ε > 0`
  have hkey : ∀ ε : ℝ, 0 < ε → (r : ℝ) ≤ p * (δ0 + ε) := by
    intro ε hε
    have hev := hasym ε hε
    have hev' : ∀ᶠ T : ℕ in Filter.atTop, (r : ℝ) ≤ p * (δ0 + ε) *
        ((((T : ℝ) + H₀) / ((T : ℝ) - c)) ^ d) := by
      have hev2 := (Filter.tendsto_add_atTop_nat H₀).eventually hev
      filter_upwards [hev2, Filter.eventually_gt_atTop c] with T hT hTc
      have hTc' : (0 : ℝ) < (T : ℝ) - c := by
        have : (c : ℝ) < T := by exact_mod_cast hTc
        linarith
      have h1 := hc T hTc.le
      have h2 : ((r * (expSet D T).card : ℕ) : ℝ) ≤ HFX X (T + H₀) := by
        have := hH₀ T
        rw [← hrdef] at this
        exact_mod_cast this
      have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
      have hpR : (∏ i, (D i : ℝ)) = p := by simp [hp]
      rw [hpR] at h1
      push_cast at h2 hT
      have hpow : (0 : ℝ) < ((T : ℝ) - c) ^ d := pow_pos hTc' d
      rw [div_pow, mul_div_assoc', le_div_iff₀ hpow]
      have hr0 : (0 : ℝ) ≤ r := by positivity
      calc (r : ℝ) * ((T : ℝ) - c) ^ d ≤ r * (d.factorial * p * (expSet D T).card) :=
            mul_le_mul_of_nonneg_left h1 hr0
        _ = p * ((r * (expSet D T).card) * d.factorial) := by ring
        _ ≤ p * (HFX X (T + H₀) * d.factorial) := by
            gcongr
        _ ≤ p * ((δ0 + ε) * ((T : ℝ) + H₀) ^ d) := by
            gcongr
        _ = p * (δ0 + ε) * ((T : ℝ) + H₀) ^ d := by ring
    have hlim := (tendsto_ratio_pow H₀ c d).const_mul ((p : ℝ) * (δ0 + ε))
    rw [mul_one] at hlim
    exact ge_of_tendsto hlim hev'
  -- conclude
  have hle : (r : ℝ) ≤ p * δ0 := by
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp1
    have := hkey (η / (2 * p)) (by positivity)
    calc (r : ℝ) ≤ p * (δ0 + η / (2 * p)) := this
      _ = p * δ0 + η / 2 := by field_simp
      _ < p * δ0 + η := by linarith
  have : r ≤ δ0 * p := by
    have : (r : ℝ) ≤ ((δ0 * p : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact_mod_cast this

end

end GenDegBezout

end ZilberPinkLowDim
