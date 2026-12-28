module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.Infra.Hasse
public import DrinfeldZilberPinkLowDim.Infra.TwistedBridge
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Uniformizer
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Polynomial.Identities
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Closure

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:hasse`(b) (`Sec9Draft.hasse_b`)

"The joint constants `κ = {x ∈ K^sep : D^{(ν)}x = 0 for all ν > 0}` form the field `𝔽̄_q`."

* `HasseStr.mem_constField_of_root` (Hensel): a simple root of a polynomial with constant
  coefficients is a constant (`binomExpansion` in the domain `L⟦U⟧`).
* `mem_constField_of_pow_card`: elements of finite order `x^{q^j} = x` are constants (`lem:hasse`(a)).
* Converse: if a constant `x` were transcendental over `𝔽_q`, the matroid exchange lemma for
  algebraic independence over `𝔽_q` (`x` is algebraic over `𝔽_q(t_0)`) makes `t_0` algebraic over
  `𝔽_q(x) ⊆ κ`; then `t_0^{p^n}` is separable over `κ`, hence constant (Hensel), contradicting
  `D^{(p^n)}(t_0^{p^n}) = (D^{(1)} t_0)^{p^n} = 1`.
Author: `opus-zpl-s9a` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Sec9Proofs

open DenisAxSchanuel WeakZilberPink ZilberPink Polynomial

noncomputable section

/-! ### Hensel: simple roots of constant polynomials are constants -/

section Hensel

variable {k₀ L : Type*} [CommRing k₀] [Field L] [Algebra k₀ L]

theorem HasseStr.mem_constField_of_root (D : HasseStr k₀ L) (f : L[X])
    (hf : ∀ i, f.coeff i ∈ D.constField) (y : L) (h0 : f.eval y = 0)
    (h1 : f.derivative.eval y ≠ 0) : y ∈ D.constField := by
  rw [HSStructure.mem_constField]
  set φ : L →+* MvPowerSeries Unit L := MvPowerSeries.C with hφ
  set g := f.map φ with hg
  have hmap : f.map D.toRingHom = g := by
    refine Polynomial.ext fun i => ?_
    rw [coeff_map, coeff_map, HSStructure.coe_toRingHom]
    exact hf i
  have hDy : g.eval (D y) = 0 := by
    rw [← hmap, eval_map, ← HSStructure.coe_toRingHom]
    have := Polynomial.hom_eval₂ f (RingHom.id L) D.toRingHom y
    rw [RingHom.comp_id] at this
    rw [← this, ← Polynomial.eval, h0, map_zero]
  have hCy : g.eval (φ y) = 0 := by rw [hg, eval_map, eval₂_at_apply, h0, map_zero]
  have hdCy : g.derivative.eval (φ y) = φ (f.derivative.eval y) := by
    rw [hg, derivative_map, eval_map, eval₂_at_apply]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g (φ y) (D y - φ y)
  rw [add_sub_cancel, hDy, hCy, hdCy, zero_add] at hk
  have hprod : (D y - φ y) * (φ (f.derivative.eval y) + k * (D y - φ y)) = 0 := by
    rw [hk]; ring
  rcases mul_eq_zero.1 hprod with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hc := congrArg MvPowerSeries.constantCoeff h
    have hδ : MvPowerSeries.constantCoeff (D y - φ y) = 0 := D.constantCoeff_sub_C y
    rw [map_add, map_mul, hδ, mul_zero, add_zero, map_zero, hφ, MvPowerSeries.constantCoeff_C] at hc
    exact h1 hc

end Hensel

/-! ### The setting of `lem:hasse` -/

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]

section Setting

variable (K : IntermediateField (RatFunc Fq) Kb)

omit [Fintype Fq] [IsAlgClosed Kb] in
/-- `K^sep` has the characteristic of `Kb`. -/
theorem charP_ksep (p : ℕ) [CharP Kb p] : CharP (separableClosure K Kb) p :=
  ⟨fun n => by
    rw [← (algebraMap (separableClosure K Kb) Kb).injective.eq_iff, map_natCast, map_zero,
      CharP.cast_eq_zero_iff Kb p]⟩

/-- `x^{q^j} = x` with `j > 0` implies `x` is a joint constant (`lem:hasse`(a)). -/
theorem mem_constField_of_pow_card (D : HasseStr ℤ (separableClosure K Kb))
    (x : separableClosure K Kb) (hx : ∃ j : ℕ, 0 < j ∧ (x : Kb) ^ (Fintype.card Fq ^ j) = x) :
    x ∈ D.constField := by
  obtain ⟨p, w, hp, hchar, hq⟩ := exists_charP_card (Fq := Fq) (Kb := Kb)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (separableClosure K Kb) p := charP_ksep K p
  obtain ⟨j, hj, hxj⟩ := hx
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, pow_zero] at hq; exact absurd hq (Fintype.one_lt_card).ne'
    · exact h
  have hxj' : x ^ (p ^ (w * j)) = x := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, pow_mul, ← hq, hxj]
  have hiter : ∀ m : ℕ, x ^ (p ^ (w * j * m)) = x := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hxj']
  rw [HasseStr.mem_constField_iff]
  intro ν hν
  have hlt : ν < p ^ (w * j * ν) := by
    calc ν < 2 ^ ν := Nat.lt_two_pow_self
      _ ≤ p ^ ν := Nat.pow_le_pow_left hp.two_le ν
      _ ≤ p ^ (w * j * ν) := Nat.pow_le_pow_right hp.pos
          (Nat.le_mul_of_pos_left ν (Nat.mul_pos hw hj))
  rw [← hiter ν, HasseStr.hasse_pow_char_pow D p, if_neg]
  exact fun hd => absurd (Nat.le_of_dvd hν hd) (not_le.2 hlt)

end Setting

/-- `𝔽_q → k̄` (through `𝔽_q(T)`), as a local algebra structure. -/
abbrev algFq : Algebra Fq Kb :=
  ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra

omit [IsAlgClosed Kb] in
/-- An element of `k̄` algebraic over `𝔽_q` satisfies `y^{q^j} = y` for some `j > 0`. -/
theorem pow_card_of_isAlgebraic (y : Kb) (hy : @IsAlgebraic Fq Kb _ _ algFq y) :
    ∃ j : ℕ, 0 < j ∧ y ^ (Fintype.card Fq ^ j) = y := by
  letI := algFq (Fq := Fq) (Kb := Kb)
  obtain ⟨p, w, hp, hchar, hq⟩ := exists_charP_card (Fq := Fq) (Kb := Kb)
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Module.Finite Fq (Algebra.adjoin Fq {y}) :=
    Algebra.finite_adjoin_simple_of_isIntegral hy.isIntegral
  have : Finite (Algebra.adjoin Fq {y}) := Module.finite_of_finite Fq
  let F : ℕ → Algebra.adjoin Fq {y} := fun j =>
    ⟨y ^ (Fintype.card Fq ^ j), pow_mem (Algebra.subset_adjoin rfl) _⟩
  obtain ⟨i, j, hij, hF⟩ := Finite.exists_ne_map_eq_of_infinite F
  have e1 : ∀ n, Fintype.card Fq ^ n = p ^ (w * n) := fun n => by rw [hq, pow_mul]
  have key : ∀ i j : ℕ, i < j → y ^ (Fintype.card Fq ^ i) = y ^ (Fintype.card Fq ^ j) →
      ∃ j : ℕ, 0 < j ∧ y ^ (Fintype.card Fq ^ j) = y := by
    intro i j h hF'
    refine ⟨j - i, by omega, ?_⟩
    apply pow_injective_of_charP p (w * i)
    simp only
    rw [← e1, ← pow_mul, ← pow_add, Nat.sub_add_cancel h.le, ← hF']
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (congrArg Subtype.val hF)
  · exact key j i h (congrArg Subtype.val hF).symm

/-- Algebraicity over a field `S ⊆ A` gives algebraicity over `R[s]` for any `s ⊇ S`. -/
theorem isAlgebraic_adjoin_of_range {R A S : Type*} [CommRing R] [CommRing A] [Nontrivial A]
    [Algebra R A] [Field S] [Algebra S A] (s : Set A) (hs : Set.range (algebraMap S A) ⊆ s)
    (y : A) (h : IsAlgebraic S y) : IsAlgebraic (Algebra.adjoin R s) y := by
  letI : Algebra S (Algebra.adjoin R s) :=
    ((algebraMap S A).codRestrict (Algebra.adjoin R s)
      (fun c => Algebra.subset_adjoin (hs ⟨c, rfl⟩))).toAlgebra
  have : IsScalarTower S (Algebra.adjoin R s) A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars (algebraMap S (Algebra.adjoin R s)).injective

theorem charP_of_injective {R A : Type*} [Ring R] [Ring A] (f : R →+* A)
    (hf : Function.Injective f) (p : ℕ) [CharP A p] : CharP R p :=
  ⟨fun n => by rw [← hf.eq_iff, map_natCast, map_zero, CharP.cast_eq_zero_iff A p]⟩

section Main

variable (K : IntermediateField (RatFunc Fq) Kb)

/-- The hard direction of `lem:hasse`(b): joint constants are in `𝔽̄_q`. -/
theorem hasse_b_mp (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure (Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (x : separableClosure K Kb) (hx : x ∈ D.constField) :
    ∃ j : ℕ, 0 < j ∧ (x : Kb) ^ (Fintype.card Fq ^ j) = x := by
  letI := algFq (Fq := Fq) (Kb := Kb)
  by_cases hxa : IsAlgebraic Fq (x : Kb)
  · exact pow_card_of_isAlgebraic _ hxa
  exfalso
  obtain ⟨p, w, hp, hchar, hq⟩ := exists_charP_card (Fq := Fq) (Kb := Kb)
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (separableClosure K Kb) p := charP_ksep K p
  have hinj : Function.Injective (algebraMap Fq Kb) :=
    (algebraMap (RatFunc Fq) Kb).injective.comp (algebraMap Fq (RatFunc Fq)).injective
  have : FaithfulSMul Fq Kb := (faithfulSMul_iff_algebraMap_injective Fq Kb).2 hinj
  set M := AlgebraicIndependent.matroid Fq Kb
  have hcl : ∀ (s : Set Kb) (y : Kb), y ∈ M.closure s ↔ IsAlgebraic (Algebra.adjoin Fq s) y := by
    intro s y
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact Subalgebra.mem_algebraicClosure _ _
  let t0L : (separableClosure K Kb) := algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩
  have ht0Lc : (t0L : Kb) = t₀ := rfl
  -- the closure of `t₀` is a subfield
  let A0 := Algebra.adjoin Fq (insert t₀ (∅ : Set Kb))
  let T : Subfield Kb :=
    { carrier := {y | IsAlgebraic A0 y}
      mul_mem' := fun ha hb => ha.mul hb
      one_mem' := isAlgebraic_one
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := isAlgebraic_zero
      neg_mem' := fun ha => ha.neg
      inv_mem' := fun y hy => IsAlgebraic.inv_iff.2 hy }
  have hT : ∀ y, y ∈ T ↔ y ∈ M.closure (insert t₀ ∅) := fun y => (hcl _ y).symm
  have hs0 : (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))
      ∪ {t₀} ⊆ T := by
    rintro y (⟨c, rfl⟩ | hy)
    · show IsAlgebraic A0 (algebraMap Fq Kb c)
      rw [IsScalarTower.algebraMap_apply Fq A0 Kb]
      exact isAlgebraic_algebraMap _
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      show IsAlgebraic A0 y
      exact isAlgebraic_algebraMap (⟨y, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : A0)
  have hF0 := Subfield.closure_le.2 hs0
  have hF0cl : (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀}) : Set Kb) ⊆
      M.closure (insert t₀ ∅) := fun y hy => (hT y).1 (hF0 hy)
  have hK : (K : Set Kb) ⊆ M.closure (insert t₀ ∅) := by
    intro y hy
    have h1 := (ht₀.2.2 y hy).isIntegral.isAlgebraic
    have h2 := isAlgebraic_adjoin_of_range (R := Fq) _ (by rintro z ⟨c, rfl⟩; exact c.2) y h1
    exact M.closure_subset_closure_of_subset_closure hF0cl ((hcl _ y).2 h2)
  have hxcl : (x : Kb) ∈ M.closure (insert t₀ ∅) := by
    have h1 : IsAlgebraic K (x : Kb) := (mem_separableClosure_iff.1 x.2).isIntegral.isAlgebraic
    have h2 := isAlgebraic_adjoin_of_range (R := Fq) (K : Set Kb) (by rintro z ⟨c, rfl⟩; exact c.2) _ h1
    exact M.closure_subset_closure_of_subset_closure hK ((hcl _ _).2 h2)
  have hxnot : (x : Kb) ∉ M.closure ∅ := by
    rw [hcl, Algebra.adjoin_empty]
    exact fun h => hxa (Subalgebra.isAlgebraic_of_isAlgebraic_bot (R := Fq) (S := Kb) h)
  have hex := M.closure_exchange ⟨hxcl, hxnot⟩
  obtain ⟨P, hP0, hPt⟩ := (hcl _ _).1 hex.1
  let A := Algebra.adjoin Fq (insert (x : Kb) (∅ : Set Kb))
  -- `A ⊆ κ`
  have hsub : ∀ z ∈ A, ∃ hz : z ∈ (separableClosure K Kb), (⟨z, hz⟩ : (separableClosure K Kb)) ∈ D.constField := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨x.2, hx⟩
      · exact absurd hz (Set.notMem_empty _)
    | algebraMap r =>
      have hrK : algebraMap Fq Kb r ∈ K := K.algebraMap_mem (algebraMap Fq (RatFunc Fq) r)
      have hrL : algebraMap Fq Kb r ∈ (separableClosure K Kb) :=
        IntermediateField.algebraMap_mem (separableClosure K Kb) (⟨_, hrK⟩ : K)
      refine ⟨hrL, mem_constField_of_pow_card K D _ ⟨1, one_pos, ?_⟩⟩
      show (algebraMap Fq Kb r) ^ (Fintype.card Fq ^ 1) = algebraMap Fq Kb r
      rw [pow_one, ← map_pow, FiniteField.pow_card]
    | add z z' _ _ h h' =>
      obtain ⟨hz, hzc⟩ := h
      obtain ⟨hz', hzc'⟩ := h'
      exact ⟨add_mem hz hz', D.constField.add_mem hzc hzc'⟩
    | mul z z' _ _ h h' =>
      obtain ⟨hz, hzc⟩ := h
      obtain ⟨hz', hzc'⟩ := h'
      exact ⟨mul_mem hz hz', D.constField.mul_mem hzc hzc'⟩
  let ψ : A →+* (separableClosure K Kb) :=
    { toFun := fun c => ⟨c.1, (hsub c.1 c.2).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hψinj : Function.Injective ψ := fun a b h => Subtype.ext (show (ψ a).1 = (ψ b).1 from congrArg Subtype.val h)
  set f := P.map ψ with hfdef
  have hf0 : f ≠ 0 := (Polynomial.map_ne_zero_iff hψinj).2 hP0
  have hft : f.eval t0L = 0 := by
    apply (algebraMap (separableClosure K Kb) Kb).injective
    rw [map_zero, ← eval₂_at_apply, ← eval_map, hfdef, Polynomial.map_map]
    have : (algebraMap (separableClosure K Kb) Kb).comp ψ = algebraMap A Kb := RingHom.ext fun _ => rfl
    rw [this, eval_map, ← aeval_def]
    exact hPt
  have hfc : ∀ i, f.coeff i ∈ D.constField := by
    intro i
    rw [hfdef, coeff_map]
    exact (hsub _ (P.coeff i).2).2
  -- `t₀` is algebraic over `κ`
  have hlift : f ∈ Polynomial.lifts (algebraMap D.constField (separableClosure K Kb)) :=
    (Polynomial.lifts_iff_coeff_lifts f).2 fun n => ⟨⟨f.coeff n, hfc n⟩, rfl⟩
  obtain ⟨fC, hfC⟩ := Polynomial.mem_lifts f |>.1 hlift
  have halg : IsAlgebraic D.constField t0L :=
    ⟨fC, fun h => hf0 (by rw [← hfC, h, Polynomial.map_zero]), by rw [aeval_def, ← eval_map, hfC, hft]⟩
  have : CharP D.constField p := charP_of_injective (algebraMap D.constField (separableClosure K Kb)) (algebraMap D.constField (separableClosure K Kb)).injective p
  have hirr := minpoly.irreducible halg.isIntegral
  obtain ⟨n, g, hg, hgm⟩ := Polynomial.exists_separable_of_irreducible p hirr hp.ne_zero
  have hroot : aeval (t0L ^ (p ^ n)) g = 0 := by rw [← expand_aeval, hgm, minpoly.aeval]
  have hder := hg.aeval_derivative_ne_zero hroot
  have hconst : t0L ^ (p ^ n) ∈ D.constField := by
    refine HasseStr.mem_constField_of_root D (g.map (algebraMap D.constField (separableClosure K Kb))) (fun i => ?_) _ ?_ ?_
    · rw [coeff_map]; exact (g.coeff i).2
    · rw [eval_map, ← aeval_def]; exact hroot
    · rw [derivative_map, eval_map, ← aeval_def]; exact hder
  have h1 : D.hasse 1 t0L = 1 := by
    rw [HasseStr.hasse, hD, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
      if_neg (by simp), if_pos rfl, zero_add]
  have hzero := (HasseStr.mem_constField_iff D _).1 hconst (p ^ n) (pow_pos hp.pos n)
  rw [HasseStr.hasse_pow_char_pow D p, if_pos dvd_rfl, Nat.div_self (pow_pos hp.pos n), h1,
    one_pow] at hzero
  exact one_ne_zero hzero

/-- **`lem:hasse`(b)** (exact statement `Sec9Draft.hasse_b`, with `Ksep K` and `IsSeparating`
unfolded), without the frozen `[Algebra.IsAlgebraic (RatFunc Fq) Kb]` binder. -/
theorem hasse_b_proof_gen (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure (Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (x : separableClosure K Kb) :
    x ∈ D.constField ↔ ∃ j : ℕ, 0 < j ∧ (x : Kb) ^ (Fintype.card Fq ^ j) = x :=
  ⟨hasse_b_mp K t₀ ht₀ D hD x, mem_constField_of_pow_card K D x⟩

end Main

end

/-- **`lem:hasse`(b)** with the frozen binders (`Sec9Draft.hasse_b`, second freeze). -/
theorem hasse_b_proof {Fq : Type w} [Field Fq] [Fintype Fq] {Kb : Type v} [Field Kb]
    [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (K : IntermediateField (RatFunc Fq) Kb)
    (t₀ : Kb) (ht₀ : t₀ ∈ K ∧ Transcendental (Subfield.closure
      (Set.range fun c : Fq => algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c))) t₀ ∧
    ∀ x ∈ K, IsSeparable (Subfield.closure ((Set.range fun c : Fq =>
      algebraMap (RatFunc Fq) Kb (algebraMap Fq (RatFunc Fq) c)) ∪ {t₀})) x)
    (D : HasseStr ℤ (separableClosure K Kb))
    (hD : D.IsTaylor (algebraMap K (separableClosure K Kb) ⟨t₀, ht₀.1⟩))
    (x : separableClosure K Kb) :
    x ∈ D.constField ↔ ∃ j : ℕ, 0 < j ∧ (x : Kb) ^ (Fintype.card Fq ^ j) = x :=
  hasse_b_proof_gen K t₀ ht₀ D hD x

end ZilberPinkLowDim.Sec9Proofs
