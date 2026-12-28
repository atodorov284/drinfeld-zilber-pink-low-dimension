module

public import DrinfeldZilberPinkLowDim.WeakZilberPink.Infra.Ultraproduct
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Small solutions of polynomial systems with small coefficients (second ultrapower)

Manuscript: *The Zilber-Pink Conjecture for Drinfeld Modules in Low Dimension*, preprint v1
(commit `0363a53`), `sec:ML`, proof of Lemma `lem:stabilizer`, second paragraph: "In the second
ultrapower `𝒦^*` indexed by `N`, the subfield `F_{00} = {(b_N) : lim_𝒱 𝔥(b_N) = 0}` is
algebraically closed by the root bound, so the Nullstellensatz gives a solution `(v_N) ∈ F_{00}^g`,
and by Łoś's theorem [...] for `𝒱`-most `N`."

Abstract setting: an algebraically closed field `𝒦` with a function `H : 𝒦 → [0, ∞]` that is
subadditive, submultiplicative, invariant under `-` and `⁻¹`, vanishes at `0, 1`, and satisfies the
root bound `H(x) ≤ ∑_{i<D} H(b_i)` for a root `x` of a monic `∑_{i ≤ D} b_i X^i`. For an
ultrafilter `V` on `ℕ`:

* `F00 H V`: the subfield `{[b] : H(b_N) → 0 along V}` of `𝒦^* = 𝒦^ℕ/V`, algebraically closed
  (`isAlgClosed_F00`).
* `small_solution`: a sequence of polynomial systems of fixed shape (finite index type, supports in
  a fixed finite set of monomials) whose coefficients have `H → 0` along `V`, solvable for
  `V`-most `N`, has solutions `v_N` with `H(v_{N,j}) → 0` along `V`.

Author: `opus-zpl-f9b` (2026-12-26).
-/

namespace ZilberPinkLowDim.UltraNull

open Filter WeakZilberPink MvPolynomial
open scoped ENNReal Topology

noncomputable section

variable {𝒦 : Type*} [Field 𝒦] (H : 𝒦 → ℝ≥0∞) (V : Ultrafilter ℕ)

/-- The standing properties of `H`. -/
structure HtProps : Prop where
  zero : H 0 = 0
  one : H 1 = 0
  add : ∀ a b, H (a + b) ≤ H a + H b
  mul : ∀ a b, H (a * b) ≤ H a + H b
  neg : ∀ a, H (-a) = H a
  inv : ∀ a, H a⁻¹ = H a
  root : ∀ (b : ℕ → 𝒦) (D : ℕ), 0 < D → b D = 1 → ∀ x : 𝒦,
    ∑ i ∈ Finset.range (D + 1), b i * x ^ i = 0 → H x ≤ ∑ i ∈ Finset.range D, H (b i)

/-- `𝒦^* = 𝒦^ℕ / V`. -/
abbrev Star : Type _ := Ultraproduct V (fun _ : ℕ => 𝒦)

theorem mk_inv' (a : ℕ → 𝒦) :
    (Ultraproduct.mk V (fun _ : ℕ => 𝒦) a)⁻¹ = Ultraproduct.mk V _ (fun n => (a n)⁻¹) := by
  by_cases h : Ultraproduct.mk V (fun _ : ℕ => 𝒦) a = 0
  · rw [h, inv_zero, eq_comm, Ultraproduct.mk_eq_zero_iff]
    rw [Ultraproduct.mk_eq_zero_iff] at h
    filter_upwards [h] with n hn
    simp [hn]
  · rw [inv_eq_of_mul_eq_one_right]
    rw [← map_mul, ← map_one (Ultraproduct.mk V (fun _ : ℕ => 𝒦)), Ultraproduct.mk_eq_mk_iff]
    have h' : ∀ᶠ n in (V : Filter ℕ), a n ≠ 0 := by
      by_contra hc
      apply h
      rw [Ultraproduct.mk_eq_zero_iff]
      rw [Filter.not_eventually] at hc
      simpa using (Ultrafilter.frequently_iff_eventually.1 hc)
    filter_upwards [h'] with n hn
    simp [hn]

variable {H}

theorem tendsto_zero_of_le {f g : ℕ → ℝ≥0∞} (hg : Tendsto g V (𝓝 0)) (h : ∀ᶠ n in (V : Filter ℕ), f n ≤ g n) :
    Tendsto f V (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ => bot_le) h

variable (H) in
/-- `F_{00} = {[b] : lim_V H(b_N) = 0}`. -/
def F00 (hH : HtProps H) : Subfield (Star (𝒦 := 𝒦) V) where
  carrier := {x | ∃ b : ℕ → 𝒦, x = Ultraproduct.mk V _ b ∧ Tendsto (fun N => H (b N)) V (𝓝 0)}
  zero_mem' := ⟨0, (map_zero _).symm, by simp only [Pi.zero_apply, hH.zero]; exact tendsto_const_nhds⟩
  one_mem' := ⟨1, (map_one _).symm, by simp only [Pi.one_apply, hH.one]; exact tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨b, rfl, hb⟩ ⟨c, rfl, hc⟩
    refine ⟨b + c, (map_add _ _ _).symm, ?_⟩
    have := hb.add hc
    rw [add_zero] at this
    exact tendsto_zero_of_le V this (Eventually.of_forall fun N => hH.add _ _)
  mul_mem' := by
    rintro _ _ ⟨b, rfl, hb⟩ ⟨c, rfl, hc⟩
    refine ⟨b * c, (map_mul _ _ _).symm, ?_⟩
    have := hb.add hc
    rw [add_zero] at this
    exact tendsto_zero_of_le V this (Eventually.of_forall fun N => hH.mul _ _)
  neg_mem' := by
    rintro _ ⟨b, rfl, hb⟩
    refine ⟨-b, (map_neg _ _).symm, ?_⟩
    simpa only [Pi.neg_apply, hH.neg] using hb
  inv_mem' := by
    rintro _ ⟨b, rfl, hb⟩
    refine ⟨fun n => (b n)⁻¹, mk_inv' V b, ?_⟩
    simpa only [hH.inv] using hb

theorem mem_F00 (hH : HtProps H) (x : Star (𝒦 := 𝒦) V) :
    x ∈ F00 H V hH ↔ ∃ b : ℕ → 𝒦, x = Ultraproduct.mk V _ b ∧ Tendsto (fun N => H (b N)) V (𝓝 0) :=
  Iff.rfl

/-- **`F_{00}` is algebraically closed** (root bound and Łoś). -/
theorem isAlgClosed_F00 [IsAlgClosed 𝒦] (hH : HtProps H) : IsAlgClosed (F00 H V hH) := by
  classical
  set S0 := F00 H V hH
  refine IsAlgClosed.of_exists_root _ fun p hmon hirr => ?_
  set P : Polynomial (Star (𝒦 := 𝒦) V) := p.map S0.subtype
  set D := p.natDegree
  have hPD : P.natDegree = D := Polynomial.natDegree_map _
  have hD : 0 < D := Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)
  have : IsAlgClosed (Star (𝒦 := 𝒦) V) := Ultraproduct.isAlgClosed
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P (by
    rw [Polynomial.degree_eq_natDegree (Polynomial.Monic.ne_zero (hmon.map _)), hPD]
    exact_mod_cast hD.ne')
  choose b hb hbt using fun i => (p.coeff i).2
  let b' : ℕ → ℕ → 𝒦 := fun i => if i = D then fun _ => 1 else b i
  have hb' : ∀ i, ((p.coeff i : S0) : Star (𝒦 := 𝒦) V) = Ultraproduct.mk V _ (b' i) := by
    intro i
    by_cases hi : i = D
    · simp only [b', hi]
      rw [show p.coeff D = 1 from hmon.coeff_natDegree, OneMemClass.coe_one, ← map_one
        (Ultraproduct.mk V (fun _ : ℕ => 𝒦))]
      rfl
    · simp only [b', if_neg hi]; exact hb i
  have hbt' : ∀ i ∈ Finset.range D, Tendsto (fun N => H (b' i N)) V (𝓝 0) := by
    intro i hi
    have hi' : i ≠ D := (Finset.mem_range.1 hi).ne
    simp only [b', if_neg hi']
    exact hbt i
  obtain ⟨a, rfl⟩ := Ultraproduct.mk_surjective (U := V) (K := fun _ : ℕ => 𝒦) x
  have hroot : ∀ᶠ n in (V : Filter ℕ), ∑ i ∈ Finset.range (D + 1), b' i n * a n ^ i = 0 := by
    rw [← Ultraproduct.mk_eq_zero_iff]
    rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, hPD] at hx
    rw [← hx, show (fun n => ∑ i ∈ Finset.range (D + 1), b' i n * a n ^ i) =
      ∑ i ∈ Finset.range (D + 1), b' i * a ^ i from by ext n; simp [Finset.sum_apply], map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_map, Subfield.coe_subtype, hb' i]
    rw [map_mul, map_pow]
  have hsum : Tendsto (fun N => ∑ i ∈ Finset.range D, H (b' i N)) V (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range D) hbt'
    simpa using this
  have hxS : Ultraproduct.mk V _ a ∈ S0 :=
    ⟨a, rfl, tendsto_zero_of_le V hsum (hroot.mono fun n hn =>
      hH.root (fun i => b' i n) D hD (by simp [b']) (a n) hn)⟩
  refine ⟨⟨_, hxS⟩, ?_⟩
  apply S0.subtype_injective
  rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]
  exact hx

/-- **Small solutions** (second ultrapower, Nullstellensatz over `F_{00}`, Łoś). -/
theorem small_solution [IsAlgClosed 𝒦] (hH : HtProps H) {g : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Fin g →₀ ℕ)) (Sys : ℕ → ι → MvPolynomial (Fin g) 𝒦)
    (hS : ∀ N i, (Sys N i).support ⊆ S)
    (hcoef : ∀ i m, Tendsto (fun N => H ((Sys N i).coeff m)) V (𝓝 0))
    (hsol : ∀ᶠ N in (V : Filter ℕ), ∃ v : Fin g → 𝒦, ∀ i, eval v (Sys N i) = 0) :
    ∃ v : ℕ → Fin g → 𝒦, (∀ᶠ N in (V : Filter ℕ), ∀ i, eval (v N) (Sys N i) = 0) ∧
      ∀ j, Tendsto (fun N => H (v N j)) V (𝓝 0) := by
  classical
  set S0 := F00 H V hH
  have := isAlgClosed_F00 V hH
  -- the system over `F_{00}`
  let c : ι → (Fin g →₀ ℕ) → S0 := fun i m =>
    ⟨Ultraproduct.mk V _ (fun N => (Sys N i).coeff m), _, rfl, hcoef i m⟩
  let P : ι → MvPolynomial (Fin g) S0 := fun i => ∑ m ∈ S, monomial m (c i m)
  -- evaluation at classes of families
  have hev : ∀ (v : Fin g → ℕ → 𝒦) i,
      eval₂ S0.subtype (fun j => Ultraproduct.mk V _ (v j)) (P i) =
        Ultraproduct.mk V _ (fun N => eval (fun j => v j N) (Sys N i)) := by
    intro v i
    have hsys : ∀ N, eval (fun j => v j N) (Sys N i) =
        ∑ m ∈ S, (Sys N i).coeff m * m.prod fun j e => v j N ^ e := by
      intro N
      rw [eval_eq]
      exact Finset.sum_subset (hS N i) fun m _ hm => by
        rw [notMem_support_iff.1 hm, zero_mul]
    simp only [P, eval₂_sum, eval₂_monomial, hsys]
    rw [show (fun N => ∑ m ∈ S, (Sys N i).coeff m * m.prod fun j e => v j N ^ e) =
      ∑ m ∈ S, (fun N => (Sys N i).coeff m) * m.prod (fun j e => v j ^ e) from by
        ext N; simp [Finset.sum_apply, Finsupp.prod, Finset.prod_apply], map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    simp only [map_pow]
    rfl
  -- a solution in `𝒦^*`
  have hsol' : ∀ N, ∃ v : Fin g → 𝒦, (∃ v' : Fin g → 𝒦, ∀ i, eval v' (Sys N i) = 0) →
      ∀ i, eval v (Sys N i) = 0 := by
    intro N
    by_cases h : ∃ v' : Fin g → 𝒦, ∀ i, eval v' (Sys N i) = 0
    · obtain ⟨v', hv'⟩ := h; exact ⟨v', fun _ => hv'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose δ hδ using hsol'
  have hδev : ∀ i, eval₂ S0.subtype (fun j => Ultraproduct.mk V _ (fun N => δ N j)) (P i) = 0 := by
    intro i
    rw [hev, Ultraproduct.mk_eq_zero_iff]
    filter_upwards [hsol] with N hN
    exact hδ N hN i
  -- the ideal is proper, so it has a zero over `F_{00}`
  set J : Ideal (MvPolynomial (Fin g) S0) := Ideal.span (Set.range P)
  have hne : (zeroLocus S0 J).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1 : (1 : MvPolynomial (Fin g) S0) ∈ J.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := S0), hemp, vanishingIdeal_empty]
      trivial
    obtain ⟨n, hn⟩ := h1
    rw [one_pow] at hn
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hn
    have := congrArg (eval₂Hom S0.subtype (fun j => Ultraproduct.mk V _ (fun N => δ N j))) ha
    rw [map_one, map_sum] at this
    simp only [map_mul, coe_eval₂Hom, hδev, mul_zero, Finset.sum_const_zero] at this
    exact zero_ne_one this
  obtain ⟨w, hw⟩ := hne
  choose v hv hvt using fun j => (w j).2
  refine ⟨fun N j => v j N, ?_, fun j => hvt j⟩
  rw [Filter.eventually_all]
  intro i
  have h0 : aeval w (P i) = 0 := hw _ (Ideal.subset_span ⟨i, rfl⟩)
  have h1 := congrArg S0.subtype h0
  rw [map_zero, aeval_def, Algebra.algebraMap_self, hom_eval₂] at h1
  have hw' : (fun i => S0.subtype (w i)) = fun j => Ultraproduct.mk V _ (v j) := by
    funext j; exact hv j
  rw [show (S0.subtype.comp (RingHom.id S0)) = S0.subtype from rfl, hw', hev,
    Ultraproduct.mk_eq_zero_iff] at h1
  exact h1

end

end ZilberPinkLowDim.UltraNull
