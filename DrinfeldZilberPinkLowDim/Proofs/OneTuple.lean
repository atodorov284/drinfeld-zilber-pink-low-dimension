module

public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.Infra.SiuHyp
public import DrinfeldZilberPinkLowDim.Infra.GraphChart
public import DrinfeldZilberPinkLowDim.Infra.GraphHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:onetuple` (task ZL-19, `opus-zpl-s5b`)

Statement: `ZilberPinkLowDim.Sec5Draft.onetuple` (`StatementSec5Draft.lean`), proved as
`onetuple_of_H_Siu` with the extra hypothesis `SiuHyp.H_Siu` (Siu's inequality on graph models,
Cutkosky, J. Algebra Appl. 2015, Proposition 5.4; definition in `Infra/SiuDef.lean`, carried by the
frozen `bh_a`, `bh_b` and their consequences since 2026-12-26), from

* `SiuHyp.siu_of_H_Siu` (`lem:siu`, D1 form, the exact conclusion of the frozen `siu`),
* `Sec5PolarProof.interPH_le_of_totalDegree` (`lem:polar`, product bound; rests on the sorried
  Bezout bound `genDeg_le_degIrr_mul`),
* `exists_section_of_isBigGraph` (proved): a big divisor has a nonzero section,
* `height_le_of_graph_section`: the Weil height machine step, proved from
  `GraphChart.local_bound_of_graph_section` (local estimate at every nonarchimedean absolute
  value; sorried, rests on the sorried integrality statement
  `GraphChart.isIntegral_chart_of_graph_section` plus an evaluation step) and
  `GraphHeight.height_le_of_local` (product formula and projective heights in finite
  extensions; no sorry).

The earlier route through a sorried `Sec5SiuProof.siu_proof` (file `Proofs/Siu.lean`) and the
hypothesis-free `onetuple_proof` was removed on 2026-12-26: nothing used it once `H_Siu` entered
the frozen statements.

Proof. If `deg X̄` is `0` as a natural number (`degIrr X = ⊤`, which does not happen), the claim
is `-c ≤ ∑ h`, the case `l = 0`, `φ = 1` of `height_le_of_graph_section`. Otherwise put
`ε = Δ(𝐦) / (2 deg X̄ ∑_j ∏_{i ≠ j} w(m_i)) ∈ ℚ_{>0}`. By `lem:polar`,
`ε ∑_j ∏_{i ≠ j} P_{m_i} · H ≤ ε deg X̄ ∑_j ∏_{i ≠ j} w(m_i) = Δ/2 < Δ`, so `lem:siu` makes
`𝒜 - ε H` big, and it has a nonzero section `φ` of `den(ε) (𝒜 - ε H)`. The height machine gives
`num(ε) h_{ℙ^n}(y) - c ≤ den(ε) ∑_j h(f_{m_j}(y))` off a proper closed subset; divide by `den(ε)`.
-/

universe u v w

namespace ZilberPinkLowDim

namespace Sec5OneTupleProof

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

/-! ## 1. Big divisors have sections -/

section Big

variable {Kb : Type v} [Field Kb]

theorem exists_section_of_isBigGraph {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {κ : Type*} (F : κ → funField X) (m₀ : ℕ)
    (hm₀ : 1 ≤ m₀) (Dm : ℕ → AddValuation (funField X) (WithTop ℤ) → ℤ)
    (hbig : IsBigGraph X F m₀ Dm) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ φ : funField X, φ ≠ 0 ∧
      ∀ v, IsGraphDivisor X F v → (((-Dm (k * m₀) v : ℤ)) : WithTop ℤ) ≤ v φ := by
  obtain ⟨c, hc, k₀, h⟩ := hbig
  refine ⟨max k₀ 1, le_max_right _ _, ?_⟩
  have h1 := h (max k₀ 1) (le_max_left _ _)
  have hkm : 1 ≤ max k₀ 1 * m₀ := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (by omega) (by omega))
  have hpos : (0 : ℝ) < graphH0 X F (Dm (max k₀ 1 * m₀)) :=
    lt_of_lt_of_le (mul_pos hc (pow_pos (by exact_mod_cast hkm) _)) h1
  by_contra hne
  have hbot : Submodule.span Kb {f : funField X | ∀ v, IsGraphDivisor X F v →
      (((-Dm (max k₀ 1 * m₀) v : ℤ)) : WithTop ℤ) ≤ v f} = ⊥ := by
    rw [Submodule.span_eq_bot]
    intro x hx
    by_contra hx0
    exact hne ⟨x, hx0, hx⟩
  have : graphH0 X F (Dm (max k₀ 1 * m₀)) = 0 := by
    unfold graphH0
    rw [hbot, finrank_bot]
  rw [this] at hpos
  exact lt_irrefl _ (by exact_mod_cast hpos)

end Big

/-! ## 2. The height machine step -/

section Height

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **Weil height machine on a graph model** (`prop:onetuple`, proof, after the choice of `E'`).
Let `f_1, …, f_d` be polynomials, `Y` the graph model of `(f_j)|_X`, and `φ ≠ 0` a section of
`k ∑_j P_{f_j} - l H` (orders at the prime divisors of `Y`). Then
`l h_{ℙ^n}(y) - c ≤ k ∑_j h(f_j(y))` for `y` off a proper Zariski closed subset of `X`.

Proof plan (elementary, no general height machine): for `|α| ≤ l` (with `y_0 = 1`),
`g_α = φ y^α` is a section of `k ∑_j P_{f_j}`. On the chart `(i, σ)` of `ℙ^n × (ℙ^1)^d`
(`y_i` of largest size, `u_j = f_j` or `f_j^{-1}`), `g_α ∏_{σ_j = ∞} f_j^{-k}` has nonnegative
order at every graph divisor centred on the chart, hence is integral over the chart ring (the
integral closure of a noetherian domain is the intersection of its localizations at height-one
primes, which are graph divisors by Krull-Akizuki). At a place `w` and a point `y` off the closed
set where the finitely many denominators or `φ` vanish, choose the chart with all chart coordinates
of `y` of size `≤ 1`; the monic equation gives
`|φ(y) y^α|_w ≤ C_w ∏_j max(1, |f_j(y)|_w)^k`, `C_w = 1` for almost all `w`. Maximize over `α`,
sum over `w`, and use the product formula for `φ(y) ≠ 0`. -/
theorem height_le_of_graph_section {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X)
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] {d : ℕ}
    (f : Fin d → MvPolynomial (Fin N) Kb) (k l : ℕ) (hk : 1 ≤ k) (φ : funField X) (hφ : φ ≠ 0)
    (hsec : ∀ v, IsGraphDivisor X (fun j => toFun X (f j)) v →
      (((-((k : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) - (l : ℤ) * (ordH X v : ℤ)) : ℤ)) :
        WithTop ℤ) ≤ v φ) :
    ∃ Z : Set (Fin N → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧ ∃ c : ℝ, ∀ y ∈ X \ Z,
      (l : ℝ) * projHeight Fq y - c ≤
        (k : ℝ) * ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (MvPolynomial.eval y (f j)) := by
  obtain ⟨Z, hZ, hXZ, S, Φ, hΦ⟩ :=
    GraphChart.local_bound_of_graph_section X hX f k l φ hφ hsec
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨Z, hZ, hXZ, ∑ s ∈ S, ZilberPink.Infra.FFHeight.stdHeight Fq Kb s, fun y hy => ?_⟩
  obtain ⟨hz, hmem, hloc⟩ := hΦ y hy
  have h := GraphHeight.height_le_of_local (TauCeti.IsFunctionField.ratFunc Fq) (Fintype.card Fq)
    (ZilberPink.Infra.FFHeight.one_lt_card Fq) S y (fun j => MvPolynomial.eval y (f j)) (Φ y)
    hz k l hmem hloc
  exact h

end Height

/-! ## 3. `prop:onetuple` -/

section Main

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

theorem compl_singleton_eq_coe_erase {d : ℕ} (j : Fin d) :
    ({j}ᶜ : Set (Fin d)) = ((Finset.univ.erase j : Finset (Fin d)) : Set (Fin d)) := by
  ext i; simp

/-- `prop:onetuple` from the external hypothesis `SiuHyp.H_Siu` (Siu's inequality on graph models,
Cutkosky 2015 Prop. 5.4). Only `height_le_of_graph_section` remains sorried on this route. -/
theorem onetuple_of_H_Siu (hH : SiuHyp.H_Siu Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) (hd : 1 ≤ vdim X) (blk : Fin (vdim X) → Fin G.cd.ℓ)
    (m : ∀ j, G.Idx (blk j) → Kb) (hm : ∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j)))
    (hΔ : 0 < normDeg G G.cd.cls X blk m) :
    ∃ Z : Set (Fin G.n → Kb), IsZarClosed Z ∧ ¬ X ⊆ Z ∧ ∃ c : ℝ, ∀ y ∈ X \ Z,
      (normDeg G G.cd.cls X blk m : ℝ) /
          (2 * ((DenisAxSchanuel.Var.degIrr X).toNat : ℝ) *
            ∑ j, ∏ i ∈ Finset.univ.erase j, (rowW G G.cd.cls (m i) : ℝ)) *
          projHeight Fq y - c ≤
        ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rowEvalB G G.cd.cls (m j) y) := by
  have : Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime := ⟨hX.2⟩
  set F : Fin (vdim X) → MvPolynomial (Fin G.n) Kb := fun j => rowPolyB G G.cd.cls (m j) with hF
  set Δ : ℕ := normDeg G G.cd.cls X blk m with hΔdef
  set δ : ℕ := (DenisAxSchanuel.Var.degIrr X).toNat with hδ
  set W : ℕ := ∑ j, ∏ i ∈ Finset.univ.erase j, rowW G G.cd.cls (m i) with hW
  have hWcast : (W : ℝ) = ∑ j, ∏ i ∈ Finset.univ.erase j, (rowW G G.cd.cls (m i) : ℝ) := by
    simp [hW]
  rw [← hWcast]
  by_cases hδ0 : δ = 0
  · -- degenerate case: `-c ≤ ∑ h`
    obtain ⟨Z, hZ, hXZ, c, hc⟩ := height_le_of_graph_section (Fq := Fq) X hX F 1 0 le_rfl 1
      one_ne_zero (fun v _ => by
        rw [AddValuation.map_one]
        have : (0 : ℤ) ≤ (1 : ℤ) * ∑ j, (ordP v (toFun X (F j)) : ℤ) - (0 : ℤ) * ordH X v := by
          simp only [one_mul, zero_mul, sub_zero]
          exact Finset.sum_nonneg fun j _ => by positivity
        exact WithTop.coe_le_coe.2 (by omega))
    refine ⟨Z, hZ, hXZ, c, fun y hy => ?_⟩
    have := hc y hy
    simp only [Nat.cast_zero, zero_mul, zero_sub, Nat.cast_one, one_mul] at this
    rw [hδ0]
    simpa [rowEvalB, hF] using this
  · have hW1 : 1 ≤ W := by
      have hj : (⟨0, hd⟩ : Fin (vdim X)) ∈ Finset.univ := Finset.mem_univ _
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
      exact Finset.one_le_prod fun i _ => Nat.one_le_pow _ _ Fintype.card_pos
    have hδfin : DenisAxSchanuel.Var.degIrr X = (δ : ℕ∞) := by
      rw [hδ]
      refine (ENat.natCast_toNat ?_).symm
      intro htop
      exact hδ0 (by rw [hδ, htop]; rfl)
    set ε : ℚ := (Δ : ℚ) / (2 * δ * W) with hε
    have hδpos : (0 : ℚ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hδ0
    have hWpos : (0 : ℚ) < W := by exact_mod_cast hW1
    have hΔpos : (0 : ℚ) < Δ := by exact_mod_cast hΔ
    have hεpos : 0 < ε := by rw [hε]; positivity
    -- the product bound of `lem:polar`
    have hbound : ∀ j, (interPH X F {j}ᶜ).toNat ≤ δ * ∏ i ∈ Finset.univ.erase j,
        rowW G G.cd.cls (m i) := by
      intro j
      have h := Sec5PolarProof.interPH_le_of_totalDegree X hX rfl F
        (fun j => rowW G G.cd.cls (m j)) (fun j => Sec5PolarProof.totalDegree_rowPolyB_le G _ _)
        (Finset.univ.erase j)
      rw [← compl_singleton_eq_coe_erase, hδfin] at h
      have h' : interPH X F {j}ᶜ ≤ ((δ * ∏ i ∈ Finset.univ.erase j,
          rowW G G.cd.cls (m i) : ℕ) : ℕ∞) := by
        push_cast; exact h
      exact (ENat.toNat_le_of_le_natCast h')
    have hsiu : (ε : ℝ) * ∑ j, ((interPH X F {j}ᶜ).toNat : ℝ) < (Δ : ℝ) := by
      have h1 : ∑ j, ((interPH X F {j}ᶜ).toNat : ℝ) ≤ (δ : ℝ) * W := by
        rw [hW]; push_cast; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by exact_mod_cast hbound j
      have h2 : (ε : ℝ) * ((δ : ℝ) * W) = (Δ : ℝ) / 2 := by
        rw [hε]; push_cast
        field_simp
      have hεr : (0 : ℝ) ≤ ε := by exact_mod_cast hεpos.le
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      calc (ε : ℝ) * ∑ j, ((interPH X F {j}ᶜ).toNat : ℝ) ≤ (ε : ℝ) * ((δ : ℝ) * W) :=
            mul_le_mul_of_nonneg_left h1 hεr
        _ = (Δ : ℝ) / 2 := h2
        _ < Δ := by linarith
    have hbig := SiuHyp.siu_of_H_Siu hH G X hX hd blk m hm ε hεpos hsiu
    obtain ⟨t, ht1, φ, hφ, hsec⟩ := exists_section_of_isBigGraph X _ ε.den ε.den_pos _ hbig
    have hm0 : 1 ≤ t * ε.den := Nat.mul_pos (by omega) ε.den_pos
    have hnum : 0 < ε.num := Rat.num_pos.2 hεpos
    obtain ⟨Z, hZ, hXZ, c, hc⟩ := height_le_of_graph_section (Fq := Fq) X hX F (t * ε.den)
      (t * ε.num.toNat) hm0 φ hφ (fun v hv => by
        have := hsec v hv
        rw [Nat.mul_div_cancel _ ε.den_pos] at this
        convert this using 3
        push_cast
        rw [Int.toNat_of_nonneg hnum.le])
    have hden : (0 : ℝ) < ((t * ε.den : ℕ) : ℝ) := by exact_mod_cast hm0
    refine ⟨Z, hZ, hXZ, c / ((t * ε.den : ℕ) : ℝ), fun y hy => ?_⟩
    have h := hc y hy
    have hεreal : (ε : ℝ) = (Δ : ℝ) / (2 * δ * W) := by rw [hε]; push_cast; ring
    have hεnd : (ε : ℝ) = ((t * ε.num.toNat : ℕ) : ℝ) / ((t * ε.den : ℕ) : ℝ) := by
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hz : ((ε.num.toNat : ℕ) : ℤ) = ε.num := Int.toNat_of_nonneg hnum.le
      have hc' : ((ε.num.toNat : ℕ) : ℝ) = (ε.num : ℝ) := by exact_mod_cast hz
      rw [Rat.cast_def]
      push_cast
      rw [hc', mul_div_mul_left _ _ ht0]
    rw [← hεreal, hεnd]
    have : ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rowEvalB G G.cd.cls (m j) y) =
        ∑ j, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (MvPolynomial.eval y (F j)) := rfl
    rw [this]
    rw [div_mul_eq_mul_div, ← sub_div, div_le_iff₀ hden]
    linarith

end Main

end

end Sec5OneTupleProof

end ZilberPinkLowDim
