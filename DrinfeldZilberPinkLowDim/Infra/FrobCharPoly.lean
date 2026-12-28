module

public import DrinfeldZilberPinkLowDim.Infra.EndoDegree
public import DrinfeldZilberPinkLowDim.Infra.FrobIntegral
public import DrinfeldZilberPinkLowDim.Infra.FrobModule

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The characteristic polynomial of the reduced Frobenius

Infrastructure for `frob_charpoly` (`Proofs/Sec9Intertwiner.lean`, section `SimDivisor`).
Let `ψ` be a Drinfeld module over `k̄` with `ψ.s = 1`, `O` a valuation subring of `k̄` at which `ψ`
has good reduction with integral endomorphisms, `κ = κ(O)` its residue field.

* `redEval`: the ring homomorphism `R = ∂ End ψ → End(κ, +)`, `∂b ↦ (y ↦ b̄(y))` (reduction of
  the coefficients; multiplicative because the residue map commutes with evaluation).
* `frobEnd`: `y ↦ y^{q^h}` on `κ`; it commutes with every `b̄` when the coefficients of the
  endomorphisms lie in a field `K''` whose place under `O` has `q^h` residue elements.
* `evalFrob`: `R[X] → End(κ, +)`, `X ↦ τ^h`.
* `polyMaps_mul_ne_zero`: `κ(O)` is infinite (`infinite_residue`), so nonzero polynomial maps of
  `κ(O)` have nonzero composite; hence `Φ(R[X])` is a domain (`evalFrob_mul_ne_zero`).
* `frob_minpoly` (`Infra/FrobCharPolyCore.lean`): a monic `m ∈ R[X]`, irreducible over `E`, of degree
  dividing `D`, with `Φ(m) = 0` (a factor of minimal degree of an integral equation of `τ^h`, lifted
  to `R = B` by `lift_of_dvd`).
* `frob_charpoly_core`: `P = m^{D / deg m}` has all the properties required in `H_ZywinaNorm`, and
  `P(0) ≠ 0`; this is `frob_charpoly` of `Proofs/Sec9Intertwiner.lean`.

`frob_integral` (`τ^h` is integral over `A`) is proved (`opus-zpl-f9h`, `Infra/FrobIntegral`).
The assembly (`frob_reduction`, `frob_deg_dvd`, `frob_minpoly`, `frob_charpoly_core`) lives in
`Infra/FrobCharPolyCore.lean`, which imports `Infra/ReducedChi` and `Infra/EndDiffAlg`.

Author: `opus-zpl-f9f` (2026-12-26).
-/

universe v w

namespace ZilberPinkLowDim.Infra.FrobCharPoly

open DenisAxSchanuel WeakZilberPink Polynomial ZilberPinkLowDim.Infra.EndoDegree

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-! ## 1. Residues -/

section Residue

variable (O : ValuationSubring Kb)

theorem resO_of_mem {y : Kb} (hy : y ∈ O) : resO O y = IsLocalRing.residue O ⟨y, hy⟩ := by
  unfold resO
  rw [dite_eq_left_of_eq_true (eq_true hy)]

theorem resO_surjective (y : IsLocalRing.ResidueField O) : ∃ z ∈ O, resO O z = y := by
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨z, z.2, resO_of_mem O z.2⟩

variable (Fq) in
/-- The residue field has characteristic `p = ringChar 𝔽_q`. -/
theorem charP_residue : CharP (IsLocalRing.ResidueField O) (ringChar Fq) := by
  have hK : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n, hp, -⟩ := FiniteField.card Fq (ringChar Fq)
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h0 : ((ringChar Fq : ℕ) : O) = 0 := by
    apply Subtype.ext
    simp [CharP.cast_eq_zero]
  rw [← map_natCast (IsLocalRing.residue O), h0, map_zero]

/-- The finite sum form of `evalAdd` over the residue field. -/
theorem evalAdd_res_sum {c : ℕ → IsLocalRing.ResidueField O} {N : ℕ} (hc : ∀ i, N < i → c i = 0)
    (y : IsLocalRing.ResidueField O) :
    evalAdd (Fintype.card Fq) c y = ∑ i ∈ Finset.range (N + 1), c i * y ^ (Fintype.card Fq ^ i) := by
  unfold evalAdd
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by rw [hc i (by omega)]; simp)

theorem evalAdd_res_add {c : ℕ → IsLocalRing.ResidueField O} {N : ℕ} (hc : ∀ i, N < i → c i = 0)
    (y z : IsLocalRing.ResidueField O) :
    evalAdd (Fintype.card Fq) c (y + z) =
      evalAdd (Fintype.card Fq) c y + evalAdd (Fintype.card Fq) c z := by
  have := charP_residue Fq O
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  rw [evalAdd_res_sum O hc, evalAdd_res_sum O hc, evalAdd_res_sum O hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hq, ← pow_mul, add_pow_char_pow, mul_add]

/-- Evaluation commutes with the residue map. -/
theorem resO_evalAdd {e : ℕ → Kb} {N : ℕ} (hN : ∀ i, N < i → e i = 0) (he : ∀ i, e i ∈ O)
    {z : Kb} (hz : z ∈ O) :
    evalAdd (Fintype.card Fq) e z ∈ O ∧
      resO O (evalAdd (Fintype.card Fq) e z) =
        evalAdd (Fintype.card Fq) (fun j => resO O (e j)) (resO O z) := by
  rw [endo_eval_sum (Ω := Kb) hN z, evalAdd_res_sum O (N := N)
    (fun i hi => by rw [hN i hi, resO_of_mem O O.zero_mem]; exact map_zero _)]
  have hmem : ∑ i ∈ Finset.range (N + 1), algebraMap Kb Kb (e i) * z ^ (Fintype.card Fq ^ i) =
      ((∑ i ∈ Finset.range (N + 1), (⟨e i, he i⟩ : O) * ⟨z, hz⟩ ^ (Fintype.card Fq ^ i) : O) :
        Kb) := by
    simp
  refine ⟨by rw [hmem]; exact Subtype.coe_prop _, ?_⟩
  rw [resO_of_mem O (by rw [hmem]; exact Subtype.coe_prop _)]
  simp only [hmem, Subtype.coe_eta, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [resO_of_mem O (he i), resO_of_mem O hz]

/-- An element of a field `K''` lying in `O`, at a place of `K''` with `N` residue elements, has
`c^N ≡ c` modulo `𝔪_O`. -/
theorem resO_pow_card (K'' : IntermediateField (RatFunc Fq) Kb) {N : ℕ}
    (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) = N) (hN : N ≠ 0)
    {c : Kb} (hcK : c ∈ K'') (hcO : c ∈ O) : resO O c ^ N = resO O c := by
  set O'' := O.comap (algebraMap K'' Kb)
  have hfin : Finite (IsLocalRing.ResidueField O'') := Nat.finite_of_card_ne_zero (hcard ▸ hN)
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O'')
  have hc'' : (⟨c, hcK⟩ : K'') ∈ O'' := ValuationSubring.mem_comap.2 hcO
  set x : O'' := ⟨⟨c, hcK⟩, hc''⟩
  have hx : IsLocalRing.residue O'' (x ^ N - x) = 0 := by
    rw [RingHom.map_sub, RingHom.map_pow, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card,
      sub_self]
  rw [IsLocalRing.residue_eq_zero_iff] at hx
  have hnu : (((x ^ N - x : O'') : K'')) ∈ O''.nonunits :=
    ValuationSubring.coe_mem_nonunits_iff.2 hx
  have hcN : c ^ N - c ∈ O.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or] at hnu ⊢
    rcases hnu with h | h
    · left
      have := congrArg (fun t : K'' => (t : Kb)) h
      simpa using this
    · right
      intro hinv
      apply h
      rw [ValuationSubring.mem_comap]
      simpa using hinv
  have hpow : c ^ N ∈ O := O.pow_mem hcO N
  rw [resO_of_mem O hcO, ← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  rw [← ValuationSubring.coe_mem_nonunits_iff]
  simpa using hcN

end Residue

/-! ## 2. The reduction of endomorphisms -/

section Reduction

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) (O : ValuationSubring Kb)

theorem endOf_spec {d : Kb} (hd : d ∈ endDiffs ψ) :
    IsMorphG ψ ψ (endOf ψ d) ∧ endOf ψ d 0 = d := by
  obtain ⟨e, he, h0⟩ := hd
  exact Classical.epsilon_spec (p := fun e : ℕ → Kb => IsMorphG ψ ψ e ∧ e 0 = d) ⟨e, he, h0⟩

theorem endOf_eq {e : ℕ → Kb} (he : IsMorphG ψ ψ e) : endOf ψ (e 0) = e :=
  morph_eq_of_diff ψ (endOf_spec ψ ⟨e, he, rfl⟩).1 he (endOf_spec ψ ⟨e, he, rfl⟩).2

/-- The coefficients of the reduction `b̄` of the endomorphism with differential `d`. -/
def redCoeff (d : Kb) : ℕ → IsLocalRing.ResidueField O := fun j => resO O (endOf ψ d j)

theorem redCoeff_supp (d : endDiffSubring ψ hs) :
    ∃ N, ∀ i, N < i → redCoeff ψ O d i = 0 := by
  obtain ⟨N, hN⟩ := (endOf_spec ψ d.2).1.2.2.1
  exact ⟨N, fun i hi => by
    simp only [redCoeff, hN i hi]
    rw [resO_of_mem O O.zero_mem]; exact map_zero _⟩

/-- `y ↦ b̄(y)` on `κ(O)`. -/
def redFun (d : endDiffSubring ψ hs) : AddMonoid.End (IsLocalRing.ResidueField O) where
  toFun y := evalAdd (Fintype.card Fq) (redCoeff ψ O d) y
  map_zero' := by
    obtain ⟨N, hN⟩ := redCoeff_supp ψ hs O d
    rw [evalAdd_res_sum O hN]
    simp [zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
  map_add' y z := by
    obtain ⟨N, hN⟩ := redCoeff_supp ψ hs O d
    exact evalAdd_res_add O hN y z

theorem redFun_apply (d : endDiffSubring ψ hs) (y : IsLocalRing.ResidueField O) :
    redFun ψ hs O d y = evalAdd (Fintype.card Fq) (fun j => resO O (endOf ψ d j)) y := rfl

variable {ψ O}

theorem redFun_res (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (d : endDiffSubring ψ hs) {z : Kb} (hz : z ∈ O) :
    evalAdd (Fintype.card Fq) (endOf ψ d) z ∈ O ∧
      redFun ψ hs O d (resO O z) = resO O (evalAdd (Fintype.card Fq) (endOf ψ d) z) := by
  obtain ⟨he, -⟩ := endOf_spec ψ d.2
  obtain ⟨N, hN⟩ := he.2.2.1
  obtain ⟨h1, h2⟩ := resO_evalAdd (Fq := Fq) O hN (hint _ he) hz
  exact ⟨h1, h2.symm⟩

theorem evalAdd_add_coeff {a b : ℕ → Kb} {N : ℕ} (ha : ∀ i, N < i → a i = 0)
    (hb : ∀ i, N < i → b i = 0) (z : Kb) :
    evalAdd (Fintype.card Fq) (a + b) z =
      evalAdd (Fintype.card Fq) a z + evalAdd (Fintype.card Fq) b z := by
  rw [endo_eval_sum (Ω := Kb) ha, endo_eval_sum (Ω := Kb) hb,
    endo_eval_sum (Ω := Kb) (e := a + b) (fun i hi => by simp [ha i hi, hb i hi]),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

/-- Under good reduction, `∂b ↦ b̄` is a ring homomorphism `R → End(κ(O), +)`. -/
def redEval (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O) :
    endDiffSubring ψ hs →+* AddMonoid.End (IsLocalRing.ResidueField O) where
  toFun := redFun ψ hs O
  map_one' := by
    refine DFunLike.ext _ _ fun y => ?_
    obtain ⟨z, hz, rfl⟩ := resO_surjective O y
    rw [(redFun_res hs hint 1 hz).2]
    have h := endOf_eq ψ (isMorphG_addIdG_self ψ hs)
    rw [show (addIdG : ℕ → Kb) 0 = 1 by simp [addIdG]] at h
    show resO O (evalAdd (Fintype.card Fq) (endOf ψ 1) z) = resO O z
    rw [h, endo_eval_sum (Ω := Kb) (N := 0) (fun i hi => by simp [addIdG]; omega)]
    simp [addIdG]
  map_mul' d d' := by
    refine DFunLike.ext _ _ fun y => ?_
    obtain ⟨z, hz, rfl⟩ := resO_surjective O y
    obtain ⟨he, h0⟩ := endOf_spec ψ d.2
    obtain ⟨he', h0'⟩ := endOf_spec ψ d'.2
    have hc := endOf_eq ψ (isMorphG_addCompG_self ψ he he')
    rw [show addCompG (Fintype.card Fq) (endOf ψ d) (endOf ψ d') 0 = d * d' by
      simp [addCompG, h0, h0']] at hc
    obtain ⟨hz', h1⟩ := redFun_res hs hint d' hz
    show redFun ψ hs O (d * d') (resO O z) = redFun ψ hs O d (redFun ψ hs O d' (resO O z))
    rw [(redFun_res hs hint (d * d') hz).2, h1, (redFun_res hs hint d hz').2]
    congr 1
    show evalAdd (Fintype.card Fq) (endOf ψ ((d : Kb) * d')) z = _
    obtain ⟨N, hN⟩ := he.2.2.1
    obtain ⟨N', hN'⟩ := he'.2.2.1
    rw [hc, evalAdd_addCompG_K (Ω := Kb) hN hN' z]
  map_zero' := by
    refine DFunLike.ext _ _ fun y => ?_
    obtain ⟨z, hz, rfl⟩ := resO_surjective O y
    rw [(redFun_res hs hint 0 hz).2]
    have h := endOf_eq ψ (isMorphG_zero_self ψ hs)
    rw [Pi.zero_apply] at h
    show resO O (evalAdd (Fintype.card Fq) (endOf ψ 0) z) = 0
    rw [h]
    have h0 : evalAdd (Fintype.card Fq) (0 : ℕ → Kb) z = 0 := by simp [evalAdd]
    rw [h0, resO_of_mem O O.zero_mem]
    exact map_zero _
  map_add' d d' := by
    refine DFunLike.ext _ _ fun y => ?_
    obtain ⟨z, hz, rfl⟩ := resO_surjective O y
    obtain ⟨he, h0⟩ := endOf_spec ψ d.2
    obtain ⟨he', h0'⟩ := endOf_spec ψ d'.2
    have hc := endOf_eq ψ (isMorphG_add he he')
    rw [show (endOf ψ d + endOf ψ d') 0 = d + d' by simp [h0, h0']] at hc
    show redFun ψ hs O (d + d') (resO O z) =
      redFun ψ hs O d (resO O z) + redFun ψ hs O d' (resO O z)
    rw [(redFun_res hs hint (d + d') hz).2, (redFun_res hs hint d hz).2,
      (redFun_res hs hint d' hz).2, resO_of_mem O (redFun_res hs hint d hz).1,
      resO_of_mem O (redFun_res hs hint d' hz).1, ← map_add]
    rw [resO_of_mem O (redFun_res hs hint (d + d') hz).1]
    congr 1
    apply Subtype.ext
    show evalAdd (Fintype.card Fq) (endOf ψ ((d : Kb) + d')) z = _
    obtain ⟨N, hN⟩ := he.2.2.1
    obtain ⟨N', hN'⟩ := he'.2.2.1
    rw [hc, evalAdd_add_coeff (N := max N N') (fun i hi => hN i (by omega))
      (fun i hi => hN' i (by omega))]
    rfl

theorem redEval_apply (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (d : endDiffSubring ψ hs) (y : IsLocalRing.ResidueField O) :
    redEval hs hint d y = evalAdd (Fintype.card Fq) (fun j => resO O (endOf ψ d j)) y := rfl

end Reduction

/-! ## 3. The Frobenius `τ^h` and evaluation of polynomials -/

section Frob

variable (O : ValuationSubring Kb)

variable (Fq) in
/-- `y ↦ y^{q^h}` on `κ(O)`. -/
def frobEnd (h : ℕ) : AddMonoid.End (IsLocalRing.ResidueField O) where
  toFun y := y ^ (Fintype.card Fq ^ h)
  map_zero' := zero_pow (pow_ne_zero _ Fintype.card_ne_zero)
  map_add' y z := by
    have := charP_residue Fq O
    have : CharP Fq (ringChar Fq) := ringChar.charP Fq
    obtain ⟨n, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
    have : Fact (ringChar Fq).Prime := ⟨hp⟩
    rw [hq, ← pow_mul, add_pow_char_pow]

theorem frobEnd_apply (h : ℕ) (y : IsLocalRing.ResidueField O) :
    frobEnd Fq O h y = y ^ (Fintype.card Fq ^ h) := rfl

theorem frobEnd_pow_apply (h i : ℕ) (y : IsLocalRing.ResidueField O) :
    (frobEnd Fq O h ^ i) y = y ^ (Fintype.card Fq ^ (h * i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    show frobEnd Fq O h ((frobEnd Fq O h ^ i) y) = _
    rw [ih, frobEnd_apply, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]

variable {ψ : DrinfeldData Fq Kb} (hs : ψ.s = 1) {O}

/-- `τ^h` commutes with the reduced endomorphisms when their coefficients lie in `K''` and the
place of `K''` under `O` has `q^h` residue elements. -/
theorem frobEnd_comm (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (h : ℕ) (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h) (d : endDiffSubring ψ hs) :
    Commute (redEval hs hint d) (frobEnd Fq O h) := by
  have := charP_residue Fq O
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  obtain ⟨he, -⟩ := endOf_spec ψ d.2
  obtain ⟨N, hN⟩ := redCoeff_supp ψ hs O d
  simp only [redCoeff] at hN
  have hc : ∀ j, resO O (endOf ψ d j) ^ (Fintype.card Fq ^ h) = resO O (endOf ψ d j) := fun j =>
    resO_pow_card O K'' hcard (pow_ne_zero _ Fintype.card_ne_zero) (hend _ he j) (hint _ he j)
  refine DFunLike.ext _ _ fun y => ?_
  show redEval hs hint d (frobEnd Fq O h y) = frobEnd Fq O h (redEval hs hint d y)
  rw [redEval_apply, redEval_apply, frobEnd_apply, frobEnd_apply]
  rw [evalAdd_res_sum O hN, evalAdd_res_sum O hN]
  rw [show Fintype.card Fq ^ h = ringChar Fq ^ ((n : ℕ) * h) by rw [hq, pow_mul],
    sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hci := hc i
  rw [show Fintype.card Fq ^ h = ringChar Fq ^ ((n : ℕ) * h) by rw [hq, pow_mul]] at hci
  rw [mul_pow, hci, ← pow_mul, ← pow_mul, mul_comm (ringChar Fq ^ ((n : ℕ) * h))]

/-- `R[X] → End(κ(O), +)`, `X ↦ τ^h`. -/
def evalFrob (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (h : ℕ) (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h) :
    Polynomial (endDiffSubring ψ hs) →+* AddMonoid.End (IsLocalRing.ResidueField O) :=
  Polynomial.eval₂RingHom' (redEval hs hint) (frobEnd Fq O h)
    (frobEnd_comm hs hint K'' hend h hcard)

theorem evalFrob_apply (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (h : ℕ) (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h) (Q : Polynomial (endDiffSubring ψ hs)) {D : ℕ}
    (hQ : Q.natDegree ≤ D) (y : IsLocalRing.ResidueField O) :
    evalFrob hs hint K'' hend h hcard Q y = ∑ i ∈ Finset.range (D + 1),
      evalAdd (Fintype.card Fq) (fun j => resO O (endOf ψ (Q.coeff i) j))
        (y ^ (Fintype.card Fq ^ (h * i))) := by
  show Polynomial.eval₂ (redEval hs hint) (frobEnd Fq O h) Q y = _
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hQ)]
  induction (Finset.range (D + 1)) using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    show redEval hs hint (Q.coeff a) ((frobEnd Fq O h ^ a) y) + _ = _
    rw [frobEnd_pow_apply, redEval_apply]
    rfl

end Frob

/-! ## 4. The ring of polynomial maps of `κ(O)` is a domain -/

section Domain

variable (O : ValuationSubring Kb)

/-- An element with `x^Q = x`, `Q > 1`, lies in every valuation subring. -/
theorem mem_of_pow_eq_self {x : Kb} {Q : ℕ} (hQ : 1 < Q) (hx : x ^ Q = x) : x ∈ O := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact O.zero_mem
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  have h1 : x ^ (Q - 1) = 1 := by
    have : x ^ (Q - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel hQ.le, one_mul, hx]
    exact mul_right_cancel₀ hx0 this
  have : x = x⁻¹ ^ (Q - 2) := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ', show Q - 2 + 1 = Q - 1 by omega, h1])
  rw [this]
  exact O.pow_mem h _

variable (Fq) in
include Fq in
/-- The residue field of a valuation subring of an algebraically closed field of characteristic
`p` is infinite: the `p^M` roots of `X^{p^M} - X` have distinct residues. -/
theorem infinite_residue [IsAlgClosed Kb] : Infinite (IsLocalRing.ResidueField O) := by
  classical
  have hK : CharP Kb (ringChar Fq) := ZilberPink.Infra.charP_of_algebra (Fq := Fq) Kb Kb
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n, hp, -⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let _ := Fintype.ofFinite (IsLocalRing.ResidueField O)
  set c := Fintype.card (IsLocalRing.ResidueField O)
  set Q := ringChar Fq ^ (c + 1) with hQdef
  have hQc : c < Q := by
    have := Nat.lt_pow_self (n := c + 1) hp.one_lt
    calc c < c + 1 := Nat.lt_succ_self c
      _ < Q := this
  have hQ1 : 1 < Q := Nat.one_lt_pow (by omega) hp.one_lt
  set f : Polynomial Kb := X ^ Q - X
  have hsep : f.Separable := galois_poly_separable (ringChar Fq) Q (dvd_pow_self _ (by omega))
  have hdeg : f.natDegree = Q := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hQ1]
  have hcard : f.roots.toFinset.card = Q := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ←
      (IsAlgClosed.splits f).natDegree_eq_card_roots, hdeg]
  have hroot : ∀ x ∈ f.roots.toFinset, x ^ Q = x := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hsep.ne_zero, IsRoot, eval_sub, eval_pow, eval_X,
      sub_eq_zero] at hx
    exact hx
  have hinj : Set.InjOn (resO O) (f.roots.toFinset : Set Kb) := by
    intro x hx x' hx' hxx'
    by_contra hne
    have hd : (x - x') ^ Q = x - x' := by
      rw [hQdef, sub_pow_char_pow, ← hQdef, hroot x hx, hroot x' hx']
    have hd0 : x - x' ≠ 0 := sub_ne_zero.2 hne
    have hdO := mem_of_pow_eq_self O hQ1 hd
    have hdi : (x - x')⁻¹ ∈ O := mem_of_pow_eq_self O hQ1 (by rw [inv_pow, hd])
    have hxO := mem_of_pow_eq_self O hQ1 (hroot x hx)
    have hxO' := mem_of_pow_eq_self O hQ1 (hroot x' hx')
    rw [resO_of_mem O hxO, resO_of_mem O hxO', ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff] at hxx'
    apply hxx'
    exact (Units.mkOfMulEqOne _ (⟨(x - x')⁻¹, hdi⟩ : O) (Subtype.ext (by
      show (x - x') * (x - x')⁻¹ = 1
      exact mul_inv_cancel₀ hd0))).isUnit
  have := Finset.card_le_card_of_injOn (resO O) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
  rw [hcard, Finset.card_univ] at this
  omega

/-- The subring of polynomial maps `y ↦ P(y)` in `End(κ(O), +)`. -/
def polyMaps : Subring (AddMonoid.End (IsLocalRing.ResidueField O)) where
  carrier := {F | ∃ P : Polynomial (IsLocalRing.ResidueField O), ∀ y, F y = P.eval y}
  zero_mem' := ⟨0, fun y => by simp⟩
  one_mem' := ⟨X, fun y => by simp⟩
  add_mem' := by
    rintro F G ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, fun y => by rw [eval_add, ← hP, ← hQ]; rfl⟩
  mul_mem' := by
    rintro F G ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P.comp Q, fun y => by rw [eval_comp, ← hQ, ← hP]; rfl⟩
  neg_mem' := by
    rintro F ⟨P, hP⟩
    exact ⟨-P, fun y => by rw [eval_neg, ← hP]; rfl⟩

variable (Fq) in
include Fq in
/-- Nonzero polynomial maps have nonzero composite (`κ(O)` is infinite). -/
theorem polyMaps_mul_ne_zero [IsAlgClosed Kb] {F G : AddMonoid.End (IsLocalRing.ResidueField O)}
    (hF : F ∈ polyMaps O) (hG : G ∈ polyMaps O) (hF0 : F ≠ 0) (hG0 : G ≠ 0) : F * G ≠ 0 := by
  classical
  obtain ⟨P, hP⟩ := hF
  obtain ⟨Q, hQ⟩ := hG
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hF0 (DFunLike.ext _ _ fun y => by rw [hP]; simp)
  intro hFG
  have hinf := infinite_residue Fq O
  apply (Set.infinite_univ (α := IsLocalRing.ResidueField O))
  refine Set.Finite.subset (Finset.finite_toSet
    (P.roots.toFinset.biUnion fun c => (Q - C c).roots.toFinset)) fun y _ => ?_
  have hc : G y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, ← hP]
    exact congrArg (fun t : AddMonoid.End (IsLocalRing.ResidueField O) => t y) hFG
  rw [Finset.coe_biUnion]
  refine Set.mem_biUnion hc ?_
  have hQc : Q - C (G y) ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    apply hG0
    refine DFunLike.ext _ _ fun z => ?_
    have h1 : G z = G y := by rw [hQ, h0, eval_C]
    have h2 : G 0 = G y := by rw [hQ, h0, eval_C]
    rw [h1, ← h2, map_zero]
    rfl
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQc, IsRoot, eval_sub, eval_C, ← hQ,
    sub_self]

end Domain

/-! ## 5. From the minimal polynomial to `P = m^{D / deg m}` -/

section Assembly

variable (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)

/-- `R ⊆ E`. -/
def toEndField : endDiffSubring ψ hs →+* endField ψ where
  toFun d := ⟨d, IntermediateField.subset_adjoin _ _ d.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toEndField_injective : Function.Injective (toEndField ψ hs) := fun d d' h =>
  Subtype.ext (congrArg (fun t : endField ψ => (t : Kb)) h)

theorem val_comp_toEndField :
    (endField ψ).val.toRingHom.comp (toEndField ψ hs) = (endDiffSubring ψ hs).subtype := rfl

variable [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **The reduced endomorphism algebra is a domain** (sorried): `Φ(R[X]) ⊆ End(κ(O), +)` consists
of additive polynomial maps with coefficients in the residue field, and the composite of two
nonzero additive polynomial maps of the infinite field `κ(O)` is nonzero (a nonzero additive
polynomial has finitely many roots). -/
theorem evalFrob_mul_ne_zero (O : ValuationSubring Kb)
    (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (h : ℕ) (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h) (Q₁ Q₂ : Polynomial (endDiffSubring ψ hs))
    (h₁ : evalFrob hs hint K'' hend h hcard Q₁ ≠ 0) (h₂ : evalFrob hs hint K'' hend h hcard Q₂ ≠ 0) :
    evalFrob hs hint K'' hend h hcard (Q₁ * Q₂) ≠ 0 := by
  have hmem : ∀ Q, evalFrob hs hint K'' hend h hcard Q ∈ polyMaps O := by
    intro Q
    show Polynomial.eval₂ (redEval hs hint) (frobEnd Fq O h) Q ∈ polyMaps O
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun i _ => Subring.mul_mem _ ?_ (Subring.pow_mem _ ?_ _)
    · obtain ⟨N, hN⟩ := redCoeff_supp ψ hs O (Q.coeff i)
      refine ⟨∑ j ∈ Finset.range (N + 1), C (redCoeff ψ O (Q.coeff i) j) *
        X ^ (Fintype.card Fq ^ j), fun y => ?_⟩
      show evalAdd (Fintype.card Fq) (redCoeff ψ O (Q.coeff i)) y = _
      rw [evalAdd_res_sum O hN, ← Polynomial.coe_evalRingHom, map_sum]
      simp
    · exact ⟨X ^ (Fintype.card Fq ^ h), fun y => by rw [frobEnd_apply]; simp⟩
  rw [map_mul]
  exact polyMaps_mul_ne_zero Fq O (hmem Q₁) (hmem Q₂) h₁ h₂

/-- **The reduced Frobenius is integral over `A`** (proved by `opus-zpl-f9h` via
`FrobIntegral.frob_integral_of_mono`; Goss, *Basic Structures* 4.12: `κ{τ}`
is a finitely generated `A`-module through `ψ̄`, `A[τ^h] ⊆ κ{τ}`). -/
theorem frob_integral (O : ValuationSubring Kb) (hX : algebraMap (RatFunc Fq) Kb RatFunc.X ∈ O)
    (hκO : ∀ j, ψ.κ j ∈ O)
    (hr : (ψ.κ ψ.r)⁻¹ ∈ O) (hint : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ O)
    (K'' : IntermediateField (RatFunc Fq) Kb) (hend : ∀ e : ℕ → Kb, IsMorphG ψ ψ e → ∀ j, e j ∈ K'')
    (h : ℕ) (hcard : Nat.card (IsLocalRing.ResidueField (O.comap (algebraMap K'' Kb))) =
      Fintype.card Fq ^ h) :
    ∃ f : Polynomial (Polynomial Fq), f.Monic ∧
      evalFrob hs hint K'' hend h hcard (f.map (polyD ψ hs)) = 0 := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨n, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have := charP_residue Fq O
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, pow_zero, Nat.card_eq_one_iff_unique] at hcard
      exact absurd (hcard.1.elim 0 1) zero_ne_one
    · exact h0
  have hfrob : frobEnd Fq O h = FrobIntegral.mono (ringChar Fq) n 1 h := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [frobEnd_apply, FrobIntegral.mono_apply, one_mul, hq]
  have hφ := isMorphG_phi_self ψ hs
  have hE : endOf ψ ((polyD ψ hs Polynomial.X : endDiffSubring ψ hs) : Kb) = ψ.phiCoeffsG := by
    have h0 : ((polyD ψ hs Polynomial.X : endDiffSubring ψ hs) : Kb) = ψ.phiCoeffsG 0 := by
      show algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) Polynomial.X) = _
      rw [RatFunc.algebraMap_X]
      rfl
    rw [h0]
    exact endOf_eq ψ hφ
  set a : ℕ → IsLocalRing.ResidueField O := fun j => resO O (ψ.phiCoeffsG j) with ha_def
  have hsupp : ∀ i, ψ.r < i → a i = 0 := by
    intro i hi
    simp only [ha_def, DrinfeldData.phiCoeffsG, if_neg (show i ≠ 0 by omega),
      ψ.κ_supp i (Or.inr hi)]
    rw [resO_of_mem O O.zero_mem]
    exact map_zero _
  have ht : (redEval hs hint).comp (polyD ψ hs) Polynomial.X =
      ∑ j ∈ Finset.range (ψ.r + 1), FrobIntegral.mono (ringChar Fq) n (a j) j := by
    refine DFunLike.ext _ _ fun y => ?_
    rw [RingHom.comp_apply, redEval_apply, hE, FrobIntegral.endSum_apply]
    rw [evalAdd_res_sum O hsupp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FrobIntegral.mono_apply, hq]
  have har : a ψ.r ≠ 0 := by
    simp only [ha_def, DrinfeldData.phiCoeffsG, if_neg ψ.r_pos.ne']
    rw [resO_of_mem O (hκO _), Ne, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact (Units.mkOfMulEqOne _ (⟨(ψ.κ ψ.r)⁻¹, hr⟩ : O) (Subtype.ext (by
      show ψ.κ ψ.r * (ψ.κ ψ.r)⁻¹ = 1
      exact mul_inv_cancel₀ ψ.κ_top))).isUnit
  have ha : ∀ j, FrobIntegral.IsF (ringChar Fq) n h (a j) := by
    intro j
    unfold FrobIntegral.IsF
    rw [← hq]
    exact resO_pow_card O K'' hcard (pow_ne_zero _ Fintype.card_ne_zero) (hend _ hφ j)
      (hint _ hφ j)
  have hcomm : ∀ b, Commute ((redEval hs hint).comp (polyD ψ hs) b)
      (FrobIntegral.mono (ringChar Fq) n 1 h) := by
    intro b
    rw [← hfrob]
    exact frobEnd_comm hs hint K'' hend h hcard (polyD ψ hs b)
  obtain ⟨f, hf, hf0⟩ := FrobIntegral.frob_integral_of_mono (ringChar Fq) n
    ((redEval hs hint).comp (polyD ψ hs)) n.pos hh ψ.r_pos Polynomial.X a ha har ht hcomm
  refine ⟨f, hf, ?_⟩
  show Polynomial.eval₂ (redEval hs hint) (frobEnd Fq O h) (f.map (polyD ψ hs)) = 0
  rw [Polynomial.eval₂_map, hfrob]
  exact hf0

end Assembly

end

end ZilberPinkLowDim.Infra.FrobCharPoly
