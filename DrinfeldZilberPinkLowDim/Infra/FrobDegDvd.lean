module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.LinearAlgebra.Matrix.CharP

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# A divisibility criterion for the degree of the Frobenius field

Pure linear algebra used for `frob_deg_dvd` (`Infra/FrobCharPoly.lean`): `[E(π) : E]` divides
the rank `D` of the reduction (Drinfeld; Gekeler, *Frobenius distributions of Drinfeld modules
over finite fields* (1991)).

Let `F` be a field of characteristic `p`, `q = p^w = #𝔽_q`, `V` a finite-dimensional `F`-vector
space, `A, R` endomorphisms with `R` injective and `A R = R A^q`, and `μ ∈ 𝔽_q[X]` irreducible of
degree `h` with `μ(A) = 0`. Then `h ∣ dim_F V` (`dvd_finrank_of_frob`).

Proof: `A^q = R^{-1} A R` has the characteristic polynomial `χ` of `A`, and in characteristic `p`,
`χ(X^q) = χ_{A^q}(X^q) = χ(X)^q` (`expand_charpoly_pow`). Over an algebraic closure `Ω`, this says
that the root multiplicities `n(β)` of `χ` satisfy `n(β^q) = n(β)`. Every root of `χ` is a root of
`μ`, and the roots of `μ` are the `h` distinct conjugates `β₀^{q^i}`, `i < h` (distinct because
`𝔽_q(β₀)` has `q^h` elements). So `dim V = deg χ = h n(β₀)`.

In the application (`mul_dvd_finrank`, `Infra/FrobModule.lean`), `V = E ⊗_B κ{τ}` is a vector space over `F = E[X]/(m)`
through left multiplication by `π = τ^h`, `A` is right multiplication by a generator `α` of the
residue field `κ = 𝔽_{q^h}` over `𝔽_q` (`μ` its minimal polynomial) and `R` is right
multiplication by `τ` (`τ α = α^q τ`, so `A R = R A^q`).

Author: `opus-zpl-f9i` (2026-12-26).
-/

namespace ZilberPinkLowDim.Infra.FrobDegDvd

open Polynomial

noncomputable section

section Expand

variable {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- In characteristic `p`: `χ_{M^{p^w}}(X^{p^w}) = χ_M(X)^{p^w}` (the proof of Mathlib's
`FiniteField.Matrix.charpoly_pow_card`, without the finiteness of the field). -/
theorem expand_charpoly_pow {n : Type*} [DecidableEq n] [Fintype n] (w : ℕ) (M : Matrix n n F) :
    expand F (p ^ w) (M ^ (p ^ w)).charpoly = M.charpoly ^ (p ^ w) := by
  cases isEmpty_or_nonempty n
  · simp [Matrix.charpoly, Matrix.det_isEmpty]
  unfold Matrix.charpoly
  rw [AlgHom.map_det, ← Matrix.coe_detMonoidHom,
    ← (Matrix.detMonoidHom : Matrix n n F[X] →* F[X]).map_pow]
  apply congr_arg Matrix.det
  refine matPolyEquiv.injective ?_
  rw [map_pow, Matrix.matPolyEquiv_charmatrix, sub_pow_char_pow_of_commute, ← C_pow]
  · exact (id (matPolyEquiv_eq_X_pow_sub_C (p ^ w) M) :)
  · exact (C M).commute_X

variable {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem expand_charpoly_pow_end (w : ℕ) (A : V →ₗ[F] V) :
    expand F (p ^ w) (A ^ (p ^ w)).charpoly = A.charpoly ^ (p ^ w) := by
  classical
  let b := Module.Free.chooseBasis F V
  rw [← LinearMap.charpoly_toMatrix A b, ← LinearMap.charpoly_toMatrix (A ^ (p ^ w)) b,
    ← LinearMap.toMatrix_pow]
  exact expand_charpoly_pow p w _

end Expand

section Orbit

variable {Fq : Type*} [Field Fq] [Fintype Fq] {Ω : Type*} [Field Ω]

/-- The conjugates `β^{q^i}`, `i < deg μ`, of a root `β` of an irreducible `μ ∈ 𝔽_q[X]` are
pairwise distinct. -/
theorem conj_injOn (ι : Fq →+* Ω) (p : ℕ) [Fact p.Prime] [CharP Ω p] (w : ℕ)
    (hq : Fintype.card Fq = p ^ w) (μ : Fq[X]) (hμ : Irreducible μ) (β : Ω)
    (hβ : (μ.map ι).IsRoot β) :
    Set.InjOn (fun i : ℕ => β ^ (Fintype.card Fq ^ i)) (Finset.range μ.natDegree : Set ℕ) := by
  classical
  let _ : Algebra Fq Ω := ι.toAlgebra
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  -- `β ^ (q ^ d) = β` with `0 < d < h` is impossible
  have key : ∀ d : ℕ, 0 < d → d < μ.natDegree → β ^ (q ^ d) ≠ β := by
    intro d hd0 hdh hfix
    have hint : IsIntegral Fq β := by
      refine ⟨μ * C μ.leadingCoeff⁻¹, ?_, ?_⟩
      · exact monic_mul_leadingCoeff_inv hμ.ne_zero
      · rw [eval₂_mul, eval₂_C]
        have : eval₂ (algebraMap Fq Ω) β μ = 0 := by
          rw [← eval_map]; exact hβ
        rw [this, zero_mul]
    have hmin : (minpoly Fq β).natDegree = μ.natDegree := by
      rw [← minpoly.eq_of_irreducible hμ (by
        rw [aeval_def, ← eval_map]; exact hβ)]
      rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hμ.ne_zero))]
    set K := IntermediateField.adjoin Fq ({β} : Set Ω)
    have hfin : FiniteDimensional Fq K := IntermediateField.adjoin.finiteDimensional hint
    have hrank : Module.finrank Fq K = μ.natDegree := by
      rw [IntermediateField.adjoin.finrank hint, hmin]
    have hcardK : Nat.card K = q ^ μ.natDegree := by
      rw [Module.natCard_eq_pow_finrank (K := Fq), hrank, Nat.card_eq_fintype_card]
    -- every element of `K` is fixed by `x ↦ x^{q^d}`
    have hqd : q ^ d = p ^ (w * d) := by rw [hq, pow_mul]
    have hfixK : ∀ x ∈ K, x ^ (q ^ d) = x := by
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx]; exact hfix
      | algebraMap c =>
        rw [← map_pow, FiniteField.pow_card_pow]
      | add x y _ _ hx hy =>
        rw [hqd, add_pow_char_pow, ← hqd, hx, hy]
      | inv x _ hx => rw [inv_pow, hx]
      | mul x y _ _ hx hy => rw [mul_pow, hx, hy]
    -- so `K` lies in the roots of `X^{q^d} - X`
    set P : Ω[X] := X ^ (q ^ d) - X
    have hdeg : P.natDegree = q ^ d := by
      rw [natDegree_sub_eq_left_of_natDegree_lt] <;>
        simp [Nat.one_lt_pow hd0.ne' hq1]
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg
      exact pow_ne_zero _ (by omega) hdeg.symm
    have hle : Nat.card K ≤ q ^ d := by
      have hsub : ∀ x : K, (x : Ω) ∈ P.roots.toFinset := fun x => by
        rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X,
          hfixK x x.2, sub_self]
      calc Nat.card K ≤ Nat.card P.roots.toFinset :=
          Nat.card_le_card_of_injective (fun x : K => (⟨x, hsub x⟩ : P.roots.toFinset))
            (fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :))
        _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
        _ = q ^ d := hdeg
    rw [hcardK] at hle
    exact absurd (Nat.pow_le_pow_iff_right hq1 |>.1 hle) (by omega)
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only at hij
  have hinj : ∀ n : ℕ, Function.Injective (fun x : Ω => x ^ (q ^ n)) := fun n => by
    have : q ^ n = p ^ (w * n) := by rw [hq, pow_mul]
    simp only [this]
    exact (iterateFrobenius_inj Ω p (w * n))
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · apply key (j - i) (by omega) (by omega)
    apply hinj i
    show (β ^ q ^ (j - i)) ^ q ^ i = β ^ q ^ i
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact hij.symm
  · apply key (i - j) (by omega) (by omega)
    apply hinj j
    show (β ^ q ^ (i - j)) ^ q ^ j = β ^ q ^ j
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
    exact hij

end Orbit

section Main

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **The degree of an irreducible annihilator of `A` divides `dim V`** when `A` is conjugate to
`A^q` (`A R = R A^q`, `R` injective) and the annihilator `μ` has coefficients in `𝔽_q`. -/
theorem dvd_finrank_of_frob (ι : Fq →+* F) (p : ℕ) [Fact p.Prime] [CharP F p] (w : ℕ)
    (hq : Fintype.card Fq = p ^ w) (A R : V →ₗ[F] V) (hR : Function.Injective R)
    (hAR : A ∘ₗ R = R ∘ₗ A ^ Fintype.card Fq) (μ : Fq[X]) (hμ : Irreducible μ)
    (hAμ : aeval A (μ.map ι) = 0) : μ.natDegree ∣ Module.finrank F V := by
  classical
  set q := Fintype.card Fq with hqdef
  set Ω := AlgebraicClosure F
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  have : ExpChar Ω p := ExpChar.prime Fact.out
  set χ := A.charpoly with hχ
  -- `A^q` is conjugate to `A`
  set e := LinearEquiv.ofInjectiveEndo R hR
  have hconj : e.symm.conj A = A ^ q := by
    ext v
    apply e.injective
    rw [LinearEquiv.conj_apply]
    simp only [LinearEquiv.symm_symm, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.apply_symm_apply]
    show A (R v) = R ((A ^ q) v)
    exact LinearMap.congr_fun hAR v
  have hcq : (A ^ q).charpoly = χ := by rw [← hconj, LinearEquiv.charpoly_conj]
  have hexp : expand F q χ = χ ^ q := by
    have := expand_charpoly_pow_end p w A
    rwa [← hq, hcq] at this
  -- root multiplicities over `Ω`
  set χΩ := χ.map (algebraMap F Ω)
  have hexpΩ : expand Ω q χΩ = χΩ ^ q := by
    rw [← map_expand, hexp, Polynomial.map_pow]
  have hχΩ0 : χΩ ≠ 0 := (Polynomial.map_monic_ne_zero (LinearMap.charpoly_monic A))
  have hmult : ∀ β : Ω, χΩ.rootMultiplicity (β ^ q) = χΩ.rootMultiplicity β := by
    intro β
    have h1 := rootMultiplicity_expand_pow (p := p) (n := w) (f := χΩ) (r := β)
    rw [← hq, hexpΩ] at h1
    have h2 : (χΩ ^ q).rootMultiplicity β = q * χΩ.rootMultiplicity β := by
      rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
    rw [h2] at h1
    exact (Nat.eq_of_mul_eq_mul_left Fintype.card_pos h1).symm
  -- every root of `χ` is a root of `μ`
  set ιΩ : Fq →+* Ω := (algebraMap F Ω).comp ι
  have hroot : ∀ β : Ω, χΩ.IsRoot β → (μ.map ιΩ).IsRoot β := by
    intro β hβ
    have hcb : (A.baseChange Ω).charpoly = χΩ := LinearMap.charpoly_baseChange A Ω
    rw [← hcb, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hβ
    obtain ⟨v, hv⟩ := hβ.exists_hasEigenvector
    have h0 : aeval (A.baseChange Ω) ((μ.map ι).map (algebraMap F Ω)) = 0 := by
      rw [aeval_map_algebraMap]
      have := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom F Ω V) A (μ.map ι)
      erw [this, hAμ, map_zero]
    have h1 := Module.End.aeval_apply_of_hasEigenvector hv (p := (μ.map ι).map (algebraMap F Ω))
    rw [h0, LinearMap.zero_apply, eq_comm, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · rw [Polynomial.map_map] at h1; exact h1
    · exact absurd h1 hv.2
  -- the conjugates of a root of `μ`
  set μΩ := μ.map ιΩ with hμΩ
  have hμpos : 0 < μ.natDegree := Irreducible.natDegree_pos hμ
  have hμΩdeg : μΩ.natDegree = μ.natDegree := natDegree_map _
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_root μΩ (by
    rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hμΩdeg; omega), hμΩdeg]
    exact_mod_cast hμpos.ne')
  have hinj := conj_injOn ιΩ p w hq μ hμ β₀ hβ₀
  set h := μ.natDegree
  set S := (Finset.range h).image (fun i : ℕ => β₀ ^ (q ^ i)) with hS
  have hScard : S.card = h := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hfrob : ∀ β : Ω, μΩ.IsRoot β → μΩ.IsRoot (β ^ q) := by
    intro β hβ
    have h1 : (expand Ω q μΩ).eval β = (μΩ.eval β) ^ q := by
      rw [hμΩ, ← map_expand, FiniteField.Polynomial.expand_card, Polynomial.map_pow, eval_pow]
    rw [expand_eval] at h1
    rw [IsRoot, h1, hβ.eq_zero, zero_pow Fintype.card_ne_zero]
  have hconjroot : ∀ i : ℕ, μΩ.IsRoot (β₀ ^ (q ^ i)) := by
    intro i
    induction i with
    | zero => simpa using hβ₀
    | succ i ih => rw [pow_succ, pow_mul]; exact hfrob _ ih
  have hμΩ0 : μΩ ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hμΩdeg; omega
  have hSeq : S = μΩ.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Multiset.mem_toFinset, mem_roots hμΩ0]
      exact hconjroot i
    · rw [hScard]
      calc μΩ.roots.toFinset.card ≤ Multiset.card μΩ.roots := Multiset.toFinset_card_le _
        _ ≤ μΩ.natDegree := card_roots' _
        _ = h := hμΩdeg
  have hsub : ∀ γ ∈ χΩ.roots, γ ∈ S := by
    intro γ hγ
    rw [mem_roots hχΩ0] at hγ
    rw [hSeq, Multiset.mem_toFinset, mem_roots hμΩ0]
    exact hroot γ hγ
  have hconst : ∀ i : ℕ, χΩ.rootMultiplicity (β₀ ^ (q ^ i)) = χΩ.rootMultiplicity β₀ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, hmult, ih]
  refine ⟨χΩ.rootMultiplicity β₀, ?_⟩
  rw [← LinearMap.charpoly_natDegree A, ← hχ, ← natDegree_map (algebraMap F Ω),
    (IsAlgClosed.splits χΩ).natDegree_eq_card_roots, ← Multiset.sum_count_eq_card hsub, hS,
    Finset.sum_image hinj]
  simp only [count_roots]
  rw [Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_range, smul_eq_mul]

end Main

section Field

variable {E : Type*} [Field E] {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- **`h · deg m ∣ dim_E V`**: `V` is a vector space over `F = E[X]/(m)` through `φ` (`m(φ) = 0`,
`m` irreducible), `A` and `R` commute with `φ`, hence are `F`-linear, and `dvd_finrank_of_frob`
over `F` gives `h ∣ dim_F V`, while `dim_E V = deg m · dim_F V`. -/
theorem mul_dvd_finrank (ι : Fq →+* E) (p : ℕ) [Fact p.Prime] [CharP E p] (w : ℕ)
    (hq : Fintype.card Fq = p ^ w) (φ A R : V →ₗ[E] V) (m : E[X]) (hm : m.Monic)
    (hirr : Irreducible m) (hφ : aeval φ m = 0) (hAφ : Commute A φ) (hRφ : Commute R φ)
    (hR : Function.Injective R) (hAR : A ∘ₗ R = R ∘ₗ A ^ Fintype.card Fq) (μ : Fq[X])
    (hμ : Irreducible μ) (hAμ : aeval A (μ.map ι) = 0) :
    μ.natDegree * m.natDegree ∣ Module.finrank E V := by
  classical
  haveI : Fact (Irreducible m) := ⟨hirr⟩
  have hm0 : m ≠ 0 := hm.ne_zero
  let Ψ : AdjoinRoot m →ₐ[E] Module.End E V :=
    Ideal.Quotient.liftₐ (Ideal.span {m}) (Polynomial.aeval φ) (fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, hφ, mul_zero])
  let _ : Module (AdjoinRoot m) V := Module.compHom V Ψ.toRingHom
  have hsmul : ∀ (l : AdjoinRoot m) (v : V), l • v = Ψ l v := fun _ _ => rfl
  haveI : IsScalarTower E (AdjoinRoot m) V := ⟨fun c l v => by
    rw [hsmul, hsmul, map_smul, LinearMap.smul_apply]⟩
  haveI : FiniteDimensional (AdjoinRoot m) V := Module.Finite.of_restrictScalars_finite E _ V
  have : CharP (AdjoinRoot m) p :=
    charP_of_injective_algebraMap (algebraMap E (AdjoinRoot m)).injective p
  -- `F`-linear versions of `A` and `R`
  have hcomm : ∀ (B : V →ₗ[E] V), Commute B φ → ∀ (l : AdjoinRoot m) (v : V),
      B (l • v) = l • B v := by
    intro B hB l v
    induction l using AdjoinRoot.induction_on with
    | ih g =>
      rw [hsmul, hsmul]
      show B (aeval φ g v) = aeval φ g (B v)
      have hc : Commute B (aeval φ g) := by
        induction g using Polynomial.induction_on with
        | C a => rw [aeval_C]; exact Algebra.commutes a B |>.symm
        | add f g hf hg => rw [map_add]; exact hf.add_right hg
        | monomial n a ih =>
          rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
          exact ih.mul_right hB
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, hc.eq]
  let AF : V →ₗ[AdjoinRoot m] V := { A.toAddMonoidHom with map_smul' := hcomm A hAφ }
  let RF : V →ₗ[AdjoinRoot m] V := { R.toAddMonoidHom with map_smul' := hcomm R hRφ }
  have hAF : ∀ v, AF v = A v := fun _ => rfl
  have hpowF : ∀ (n : ℕ) (v : V), (AF ^ n) v = (A ^ n) v := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih =>
      intro v
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  have hevalF : ∀ (g : E[X]) (v : V),
      aeval AF (g.map (algebraMap E (AdjoinRoot m))) v = aeval A g v := by
    intro g v
    induction g using Polynomial.induction_on' with
    | add f g hf hg => rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, hf, hg]
    | monomial n c =>
      rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial, Module.End.mul_apply,
        Module.End.mul_apply, hpowF, Module.algebraMap_end_apply, Module.algebraMap_end_apply,
        algebraMap_smul]
  have hF := dvd_finrank_of_frob ((algebraMap E (AdjoinRoot m)).comp ι) p w hq AF RF hR
    (LinearMap.ext fun v => by
      show A (R v) = R ((AF ^ Fintype.card Fq) v)
      rw [hpowF]; exact LinearMap.congr_fun hAR v)
    μ hμ (LinearMap.ext fun v => by
      rw [← Polynomial.map_map, hevalF, hAμ]; rfl)
  rw [← Module.finrank_mul_finrank E (AdjoinRoot m) V, (AdjoinRoot.powerBasis hm0).finrank,
    AdjoinRoot.powerBasis_dim, mul_comm μ.natDegree]
  exact mul_dvd_mul_left _ hF

end Field

end

end ZilberPinkLowDim.Infra.FrobDegDvd
