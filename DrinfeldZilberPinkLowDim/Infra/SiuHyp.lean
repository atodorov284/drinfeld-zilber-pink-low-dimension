module

public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.Infra.SiuDef

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Consequences of `H_Siu` (`opus-zpl-s5e`)

The hypothesis `H_Siu` (Siu's inequality on graph models; published source, specialisation and
trust base) is defined in `ZilberPinkLowDim.Infra.SiuDef`, which the frozen `Statement.lean`
imports. This file derives from it the `lem:siu` instance used by `prop:onetuple`.

With the eventual form of `IsBigGraph` (`∃ c > 0, ∃ k₀, ∀ k ≥ k₀`, AUDIT2), `H_Siu` gives the
frozen `Sec5Draft.siu` exactly (`siu_of_H_Siu`, `m₀ = ε.den`, `k₀ = M`).
-/
universe u v w

namespace ZilberPinkLowDim

namespace SiuHyp

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb]

variable {Kb}

theorem isIrredOver_of_isIrred {N : ℕ} {X : Set (Fin N → Kb)} (hX : IsIrred X) :
    DenisAxSchanuel.Var.IsIrredOver Kb Kb X := by
  refine ⟨hX.1, ?_, hX.2⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have h := hX.2
  rw [hne, MvPolynomial.vanishingIdeal_empty] at h
  exact h.ne_top rfl

/-- `interPH < ⊤` for polynomials (Bezout bound and `deg X̄ < ⊤`). -/
theorem interPH_ne_top {N : ℕ} (X : Set (Fin N → Kb)) (hX : IsIrred X)
    (f : Fin (vdim X) → MvPolynomial (Fin N) Kb) (j : Fin (vdim X)) :
    interPH X f {j}ᶜ ≠ ⊤ := by
  have h := Sec5PolarProof.interPH_le_of_totalDegree X hX rfl f (fun j => (f j).totalDegree)
    (fun j => le_rfl) (Finset.univ.erase j)
  have hS : ((Finset.univ.erase j : Finset (Fin (vdim X))) : Set (Fin (vdim X))) = {j}ᶜ := by
    ext i; simp
  rw [hS] at h
  have hdeg := (DenisAxSchanuel.Var.one_le_degIrr (isIrredOver_of_isIrred hX)).2
  refine ne_top_of_le_ne_top ?_ h
  refine WithTop.mul_ne_top hdeg ?_
  exact WithTop.prod_ne_top fun i _ => ENat.natCast_ne_top _

/-- **`lem:siu` from `H_Siu`**, for any polynomials: if `ε ∑_j ∏_{i ≠ j} P_{f_i} · H < Δ`, then
`𝒜 - ε H` is big: `h^0(k ε.den (𝒜 - ε H)) ≥ c (k ε.den)^d` for all large `k`. -/
theorem isBigGraph_of_H_Siu (hH : H_Siu Kb) {N : ℕ} (X : Set (Fin N → Kb))
    [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (hX : IsIrred X) (hd : 1 ≤ vdim X)
    (f : Fin (vdim X) → MvPolynomial (Fin N) Kb) (ε : ℚ) (hε : 0 < ε)
    (hsiu : (ε : ℝ) * ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) < genDeg X f) :
    IsBigGraph X (fun j => toFun X (f j)) ε.den
      (fun k v => (k : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
        ((k / ε.den : ℕ) : ℤ) * ε.num * (ordH X v : ℤ)) := by
  set a : ℕ := ε.den with ha
  set b : ℕ := ε.num.toNat with hbdef
  set I : ℝ := ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) with hI
  set Δ : ℝ := (genDeg X f : ℝ) with hΔ
  have hnum : 0 < ε.num := Rat.num_pos.2 hε
  have hb : (b : ℤ) = ε.num := Int.toNat_of_nonneg hnum.le
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ε.den_pos
  have hεab : (ε : ℝ) = b / a := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hb.symm
  set V : ℝ := (a : ℝ) ^ vdim X * Δ - (a : ℝ) ^ (vdim X - 1) * b * I with hV
  have hVpos : 0 < V := by
    have hpow : (a : ℝ) ^ vdim X = (a : ℝ) ^ (vdim X - 1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h1 : V = (a : ℝ) ^ (vdim X - 1) * (a * (Δ - (ε : ℝ) * I)) := by
      rw [hV, hpow, hεab]
      field_simp
    rw [h1]
    have : 0 < Δ - (ε : ℝ) * I := by linarith
    positivity
  obtain ⟨M, hM⟩ := hH N X hX hd f (interPH_ne_top X hX f) a b ε.den_pos (V / 2) (by positivity)
  refine ⟨V / 2 / (a : ℝ) ^ vdim X, by positivity, M, fun k hk => ?_⟩
  have hm := hM k hk
  have hc : ((a : ℝ) ^ vdim X * (genDeg X f : ℝ) - (a : ℝ) ^ (vdim X - 1) * b *
      ∑ j, ((interPH X f {j}ᶜ).toNat : ℝ) - V / 2) = V / 2 := by
    rw [hV, hΔ, hI]; ring
  rw [hc] at hm
  have heq : (fun v : AddValuation (funField X) (WithTop ℤ) =>
      ((k * a : ℕ) : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
        (((k * a) / a : ℕ) : ℤ) * ε.num * (ordH X v : ℤ)) =
      fun v => (k : ℤ) * ((a : ℤ) * ∑ j, (ordP v (toFun X (f j)) : ℤ) -
        (b : ℤ) * (ordH X v : ℤ)) := by
    funext v
    have hdiv : (k * a) / a = k := Nat.mul_div_cancel _ ε.den_pos
    rw [hdiv, ← hb]
    push_cast
    ring
  simp only []
  rw [heq]
  refine le_trans (le_of_eq ?_) hm
  have hane : (a : ℝ) ^ vdim X ≠ 0 := pow_ne_zero _ ha0.ne'
  push_cast
  rw [mul_pow]
  field_simp

variable [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`lem:siu` (D1 instance) from `H_Siu`**: exactly the conclusion of the frozen
`Sec5Draft.siu` (eventual form of `IsBigGraph`, `m₀ = ε.den`). The hypothesis `hm` is not
needed. -/
theorem siu_of_H_Siu (hH : H_Siu Kb) (G : ProdModule Fq Kb) (X : Set (Fin G.n → Kb))
    (hX : IsIrred X) [Fact (MvPolynomial.vanishingIdeal Kb X).IsPrime] (hd : 1 ≤ vdim X)
    (blk : Fin (vdim X) → Fin G.cd.ℓ) (m : ∀ j, G.Idx (blk j) → Kb)
    (_hm : ∀ j i, m j i ∈ endDiffs (G.cd.ψ (blk j))) (ε : ℚ) (hε : 0 < ε)
    (hsiu : (ε : ℝ) * ∑ j, ((interPH X (fun j => rowPolyB G G.cd.cls (m j)) {j}ᶜ).toNat : ℝ) <
      normDeg G G.cd.cls X blk m) :
    IsBigGraph X (fun j => toFun X (rowPolyB G G.cd.cls (m j))) ε.den
      (fun k v => (k : ℤ) * ∑ j, (ordP v (toFun X (rowPolyB G G.cd.cls (m j))) : ℤ) -
        ((k / ε.den : ℕ) : ℤ) * ε.num * (ordH X v : ℤ)) :=
  isBigGraph_of_H_Siu hH X hX hd _ ε hε hsiu

end

end SiuHyp

end ZilberPinkLowDim
