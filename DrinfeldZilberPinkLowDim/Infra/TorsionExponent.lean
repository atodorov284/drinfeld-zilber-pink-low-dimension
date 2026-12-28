module

public import DrinfeldZilberPinkLowDim.Defs
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Torsion
public import DrinfeldZilberPinkLowDim.WeakZilberPink.Proofs.SubmoduleLinear
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseCKummer
public import DrinfeldZilberPinkLowDim.Unified.Drinfeld.PhaseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# The exponent of the torsion of `ψ` in `K(y)` (task ZL-14, `galois_torsion_exponent`)

Infrastructure for `galois_torsion_exponent` (`ZilberPinkLowDim.Proofs.Galois`), the torsion step
of the proof of `prop:galoisblock`. Let `ψ` be a Drinfeld module with maximal endomorphism ring,
defined over `K` together with its endomorphisms, and `L = K(y)` with `D = [L : K]`.

* `pow_natDegree_le_card_units`: `q^{deg m} ≤ 2^q φ(m)^2` for `m ≠ 0`, where
  `φ(m) = |(A/m)^×|` (multiplicativity by the Chinese remainder theorem, and
  `φ(p^i) ≥ q^{i deg p} - q^{(i-1) deg p}` for a prime `p`).
* `card_units_le_orbit`: if `w ∈ ψ[m]` has annihilator exactly `(m)`, then
  `φ(m) ≤ c |Aut(k̄/K) · w|`, where `c` is the index bound of `H_PinkRutsche`. The units of
  `A/m` act on `ψ[m]` by `B`-linear automorphisms `ψ_u`, and `(ū, h) ↦ (h w, ψ_u ∘ h)` injects
  `(A/m)^× × H` into `(H · w) × Aut_B(ψ[m])`, with `H` the image of `Aut(k̄/K)`.
* `natCard_orbit_le_fullDeg`: `|Aut(k̄/K) · w| ≤ [K(w) : K] ≤ [K(y) : K]` for `w ∈ K(y)`.
* `torsion_exponent`: the conclusion of `galois_torsion_exponent`. Every torsion point of `ψ` in
  `L` has annihilator `(m)` with `q^{deg m} ≤ 2^q c^2 D^2`, so the torsion of `ψ` in `L` is
  finite, and the annihilator of a suitable element (`Module.exists_ker_toSpanSingleton_eq_annihilator`)
  kills all of it.
-/

universe v w

namespace ZilberPinkLowDim.Infra.TorsionExponent

open DenisAxSchanuel WeakZilberPink Polynomial ZilberPink.Infra

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]

/-! ### Units of `A/m` -/

section Units

theorem finite_units {m : Polynomial Fq} (hm : m ≠ 0) :
    Finite (Polynomial Fq ⧸ Ideal.span {m})ˣ := by
  have := finite_quotient_span (Fq := Fq) hm
  exact Finite.of_injective _ Units.val_injective

theorem one_le_card_units {m : Polynomial Fq} (hm : m ≠ 0) :
    1 ≤ Nat.card (Polynomial Fq ⧸ Ideal.span {m})ˣ := by
  have := finite_units hm
  exact Nat.card_pos

theorem card_units_mul {x y : Polynomial Fq} (h : IsRelPrime x y) :
    Nat.card (Polynomial Fq ⧸ Ideal.span {x * y})ˣ =
      Nat.card (Polynomial Fq ⧸ Ideal.span {x})ˣ * Nat.card (Polynomial Fq ⧸ Ideal.span {y})ˣ := by
  have hc : IsCoprime (Ideal.span {x}) (Ideal.span {y}) :=
    (Ideal.isCoprime_span_singleton_iff x y).2 h.isCoprime
  have hxy : Ideal.span {x * y} = Ideal.span {x} * Ideal.span {y} :=
    (Ideal.span_singleton_mul_span_singleton x y).symm
  rw [hxy, ← Nat.card_prod]
  exact Nat.card_congr ((Units.mapEquiv (Ideal.quotientMulEquivQuotientProd _ _ hc).toMulEquiv).toEquiv.trans
    MulEquiv.prodUnits.toEquiv)

/-- `|A/p^{j+1}| ≤ φ(p^{j+1}) + |A/p^j|`: the non-units of `A/p^{j+1}` are multiples of `p`. -/
theorem card_le_units_add {p : Polynomial Fq} (hp : Prime p) (j : ℕ) :
    Nat.card (Polynomial Fq ⧸ Ideal.span {p ^ (j + 1)}) ≤
      Nat.card (Polynomial Fq ⧸ Ideal.span {p ^ (j + 1)})ˣ +
        Nat.card (Polynomial Fq ⧸ Ideal.span {p ^ j}) := by
  classical
  set R := Polynomial Fq ⧸ Ideal.span {p ^ (j + 1)}
  have hp0 : p ≠ 0 := hp.ne_zero
  have := finite_quotient_span (Fq := Fq) (pow_ne_zero (j + 1) hp0)
  have := finite_quotient_span (Fq := Fq) (pow_ne_zero j hp0)
  have := finite_units (Fq := Fq) (pow_ne_zero (j + 1) hp0)
  have hex : ∀ r : R, ¬ IsUnit r → ∃ x : Polynomial Fq, Ideal.Quotient.mk _ (p * x) = r := by
    intro r hr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    by_cases hdvd : p ∣ x
    · obtain ⟨x', rfl⟩ := hdvd
      exact ⟨x', rfl⟩
    · exfalso
      have hcop : IsCoprime p x := (Irreducible.coprime_iff_not_dvd hp.irreducible).2 hdvd
      obtain ⟨a, b, hab⟩ := hcop.pow_left (m := j + 1)
      apply hr
      refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk _ b, ?_⟩
      rw [← map_mul, mul_comm, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-a, by linear_combination hab⟩
  let f : {r : R // ¬ IsUnit r} → Polynomial Fq ⧸ Ideal.span {p ^ j} :=
    fun r => Ideal.Quotient.mk _ (hex r.1 r.2).choose
  have hf : Function.Injective f := by
    intro r s hrs
    apply Subtype.ext
    rw [← (hex r.1 r.2).choose_spec, ← (hex s.1 s.2).choose_spec]
    simp only [f, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hrs ⊢
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← mul_sub]
    exact (dvd_of_eq (pow_succ' p j)).trans (mul_dvd_mul_left p hrs)
  let g : {r : R // IsUnit r} → Rˣ := fun r => r.2.unit
  have hg : Function.Injective g := by
    intro r s hrs
    apply Subtype.ext
    have := congrArg Units.val hrs
    simpa [g] using this
  calc Nat.card R = Nat.card ({r : R // IsUnit r} ⊕ {r : R // ¬ IsUnit r}) :=
        Nat.card_congr (Equiv.sumCompl _).symm
    _ = Nat.card {r : R // IsUnit r} + Nat.card {r : R // ¬ IsUnit r} := Nat.card_sum
    _ ≤ _ := add_le_add (Nat.card_le_card_of_injective g hg) (Nat.card_le_card_of_injective f hf)

/-- The number of `c ∈ 𝔽_q` with `T - c ∣ m`. -/
def rootCount (m : Polynomial Fq) : ℕ := by
  classical exact (Finset.univ.filter fun c : Fq => (X - C c) ∣ m).card

theorem rootCount_le (m : Polynomial Fq) : rootCount m ≤ Fintype.card Fq := by
  classical
  unfold rootCount
  rw [← Finset.card_univ]
  exact Finset.card_filter_le _ _

theorem rootCount_mul {x y : Polynomial Fq} (h : IsRelPrime x y) :
    rootCount x + rootCount y ≤ rootCount (x * y) := by
  classical
  unfold rootCount
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro c hc
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with hc | hc
    · exact hc.mul_right y
    · exact hc.mul_left x
  · rw [Finset.disjoint_left]
    intro c hcx hcy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcx hcy
    exact Polynomial.not_isUnit_X_sub_C c (h hcx hcy)

theorem pow_natDegree_le_aux (m : Polynomial Fq) : m ≠ 0 →
    Fintype.card Fq ^ m.natDegree ≤
      2 ^ rootCount m * Nat.card (Polynomial Fq ⧸ Ideal.span {m})ˣ ^ 2 := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hunit : ∀ x : Polynomial Fq, IsUnit x → Fintype.card Fq ^ x.natDegree ≤
      2 ^ rootCount x * Nat.card (Polynomial Fq ⧸ Ideal.span {x})ˣ ^ 2 := by
    intro x hx
    rw [Polynomial.natDegree_eq_zero_of_isUnit hx, pow_zero]
    have := one_le_card_units (Fq := Fq) hx.ne_zero
    have h2 : 1 ≤ 2 ^ rootCount x := Nat.one_le_two_pow
    nlinarith
  induction m using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact fun h => absurd rfl h
  | h1 hx => exact fun _ => hunit _ hx
  | @hpr p i hp =>
    intro _
    rcases i with _ | j
    · exact hunit _ (by simp)
    · have hp0 := hp.ne_zero
      have hd : 1 ≤ _ := Polynomial.natDegree_pos_iff_degree_pos.2
        (Polynomial.degree_pos_of_irreducible hp.irreducible)
      have hcard := card_le_units_add hp j
      rw [natCard_quotient_span (pow_ne_zero _ hp0), natCard_quotient_span (pow_ne_zero _ hp0),
        Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hcard
      rw [Polynomial.natDegree_pow]
      set d := p.natDegree
      set U := Nat.card (Polynomial Fq ⧸ Ideal.span {p ^ (j + 1)})ˣ
      set Q := Fintype.card Fq ^ d with hQ
      have hQ2 : 2 ≤ Q := le_trans hq2 (Nat.le_self_pow (by omega) _)
      have e1 : Fintype.card Fq ^ ((j + 1) * d) = Q ^ (j + 1) := by rw [hQ, ← pow_mul, mul_comm]
      have e2 : Fintype.card Fq ^ (j * d) = Q ^ j := by rw [hQ, ← pow_mul, mul_comm]
      rw [e1] at hcard ⊢
      rw [e2] at hcard
      have hU : Q ^ j * (Q - 1) ≤ U := by
        have : Q ^ (j + 1) = Q ^ j * (Q - 1) + Q ^ j := by
          rw [pow_succ]; have : 1 ≤ Q := by omega
          zify [this]; ring
        omega
      have h2 : 1 ≤ 2 ^ rootCount (p ^ (j + 1)) := Nat.one_le_two_pow
      by_cases hgood : 1 ≤ j ∨ 3 ≤ Q
      · have hsq : Q ^ (j + 1) ≤ U ^ 2 := by
          rcases hgood with hj | hQ3
          · have h1 : Q ^ j ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hU
            calc Q ^ (j + 1) ≤ Q ^ (j + j) := Nat.pow_le_pow_right (by omega) (by omega)
              _ = Q ^ j * Q ^ j := pow_add _ _ _
              _ ≤ U * U := Nat.mul_le_mul h1 h1
              _ = U ^ 2 := (sq U).symm
          · rcases Nat.eq_zero_or_pos j with hj | hj
            · subst hj
              simp only [pow_zero, one_mul, zero_add, pow_one] at hU ⊢
              have : Q ≤ (Q - 1) * (Q - 1) := by
                zify [show 1 ≤ Q by omega]
                nlinarith
              nlinarith
            · have h1 : Q ^ j ≤ U := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hU
              calc Q ^ (j + 1) ≤ Q ^ (j + j) := Nat.pow_le_pow_right (by omega) (by omega)
                _ = Q ^ j * Q ^ j := pow_add _ _ _
                _ ≤ U * U := Nat.mul_le_mul h1 h1
                _ = U ^ 2 := (sq U).symm
        calc Q ^ (j + 1) ≤ U ^ 2 := hsq
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      · push Not at hgood
        obtain ⟨hj, hQ3⟩ := hgood
        have hj0 : j = 0 := by omega
        have hQ2' : Q = 2 := by omega
        subst hj0
        -- `q^d = 2` forces `d = 1`, so `p` has a root `c` and `T - c ∣ p`
        have hd1 : d = 1 := by
          by_contra hne
          have : Fintype.card Fq ^ 2 ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith
        obtain ⟨c, hc⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree hp0]; exact_mod_cast hd1)
        have hroot : 1 ≤ rootCount (p ^ (0 + 1)) := by
          classical
          unfold rootCount
          refine Finset.card_pos.2 ⟨c, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_add, pow_one]
          exact Polynomial.dvd_iff_isRoot.2 hc
        have hU1 : 1 ≤ U := one_le_card_units (pow_ne_zero _ hp0)
        have h22 : 2 ≤ 2 ^ rootCount (p ^ (0 + 1)) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right (by omega) hroot
        calc Q ^ (0 + 1) = 2 * 1 := by rw [hQ2']; rfl
          _ ≤ 2 ^ rootCount (p ^ (0 + 1)) * U ^ 2 := Nat.mul_le_mul h22 (Nat.one_le_pow _ _ hU1)
  | hcp hrel hx hy =>
    rename_i x y
    intro hxy
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
    rw [Polynomial.natDegree_mul hx0 hy0, pow_add, card_units_mul hrel]
    have h1 := hx hx0
    have h2 := hy hy0
    have h3 : 2 ^ rootCount x * 2 ^ rootCount y ≤ 2 ^ rootCount (x * y) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (rootCount_mul hrel)
    calc Fintype.card Fq ^ x.natDegree * Fintype.card Fq ^ y.natDegree
        ≤ (2 ^ rootCount x * Nat.card (Polynomial Fq ⧸ Ideal.span {x})ˣ ^ 2) *
          (2 ^ rootCount y * Nat.card (Polynomial Fq ⧸ Ideal.span {y})ˣ ^ 2) :=
          Nat.mul_le_mul h1 h2
      _ = (2 ^ rootCount x * 2 ^ rootCount y) * (Nat.card (Polynomial Fq ⧸ Ideal.span {x})ˣ *
          Nat.card (Polynomial Fq ⧸ Ideal.span {y})ˣ) ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h3

/-- **`q^{deg m} ≤ 2^q φ(m)^2`** for `m ≠ 0`, `φ(m) = |(A/m)^×|`. -/
theorem pow_natDegree_le_card_units {m : Polynomial Fq} (hm : m ≠ 0) :
    Fintype.card Fq ^ m.natDegree ≤
      2 ^ Fintype.card Fq * Nat.card (Polynomial Fq ⧸ Ideal.span {m})ˣ ^ 2 :=
  (pow_natDegree_le_aux m hm).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (rootCount_le m)))

end Units

/-! ### The action of `ψ` and of automorphisms on `ψ[m]` -/

section Action

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
variable (ψ : DrinfeldData Fq Kb)

theorem psiAct_mul (a b : Polynomial Fq) (z : Kb) :
    psiAct ψ (a * b) z = psiAct ψ a (psiAct ψ b z) :=
  evalAdd_phiAG_mul ψ Kb a b z

theorem psiAct_add (a : Polynomial Fq) (y z : Kb) :
    psiAct ψ a (y + z) = psiAct ψ a y + psiAct ψ a z :=
  evalAdd_phiAG_add ψ Kb a y z

theorem psiAct_zero (a : Polynomial Fq) : psiAct ψ a (0 : Kb) = 0 :=
  evalAdd_phiAG_zero ψ Kb a

theorem psiAct_one (z : Kb) : psiAct ψ 1 z = z := evalAdd_phiAG_one ψ Kb z

theorem psiAct_add_left (a b : Polynomial Fq) (z : Kb) :
    psiAct ψ (a + b) z = psiAct ψ a z + psiAct ψ b z :=
  evalAdd_phiAG_add_left ψ Kb a b z

theorem psiAct_zero_left (z : Kb) : psiAct ψ 0 z = 0 := evalAdd_phiAG_zero_left ψ Kb z

theorem psiAct_of_dvd {m u : Polynomial Fq} {z : Kb} (hz : psiAct ψ m z = 0) (h : m ∣ u) :
    psiAct ψ u z = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, psiAct_mul, hz, psiAct_zero]

theorem psiAct_eq_of_dvd {m u v : Polynomial Fq} {z : Kb} (hz : psiAct ψ m z = 0)
    (h : m ∣ u - v) : psiAct ψ u z = psiAct ψ v z := by
  have h1 := psiAct_add_left ψ (u - v) v z
  rw [sub_add_cancel, psiAct_of_dvd ψ hz h, zero_add] at h1
  exact h1

theorem evalAdd_zero_right (b : ℕ → Kb) : evalAdd (Fintype.card Fq) b (0 : Kb) = 0 := by
  simp [evalAdd, zero_pow (pow_ne_zero _ (Fintype.card_ne_zero (α := Fq)))]

/-- Endomorphisms commute with every `ψ_a`. -/
theorem evalAdd_comm_psiAct (hs : ψ.s = 1) {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    (a : Polynomial Fq) (z : Kb) :
    evalAdd (Fintype.card Fq) b (psiAct ψ a z) = psiAct ψ a (evalAdd (Fintype.card Fq) b z) := by
  have ha := SubmoduleLinear.isMorphG_phiAG ψ hs a
  obtain ⟨A, hA⟩ := hb.2.2.1
  obtain ⟨B, hB⟩ := ha.2.2.1
  show evalAdd _ b (evalAdd _ (phiAG ψ a) z) = evalAdd _ (phiAG ψ a) (evalAdd _ b z)
  rw [← evalAdd_addCompG_K hA hB z, ← evalAdd_addCompG_K hB hA z, isMorphG_endo_comm hb ha]

theorem restrictOn_of_mem {T : Set Kb} {g : Kb → Kb} {x : Kb} (hx : x ∈ T) :
    restrictOn Kb T g x = g x := by
  classical
  simp [restrictOn, hx]

theorem restrictOn_of_not_mem {T : Set Kb} {g : Kb → Kb} {x : Kb} (hx : x ∉ T) :
    restrictOn Kb T g x = x := by
  classical
  simp [restrictOn, hx]

theorem restrictOn_idem (T : Set Kb) (g : Kb → Kb) :
    restrictOn Kb T (restrictOn Kb T g) = restrictOn Kb T g := by
  funext x
  by_cases hx : x ∈ T
  · rw [restrictOn_of_mem hx, restrictOn_of_mem hx]
  · rw [restrictOn_of_not_mem hx, restrictOn_of_not_mem hx]

/-- The predicate defining the `B`-linear automorphisms of `ψ[a]` in `H_PinkRutsche`. -/
def IsAutB (a : Polynomial Fq) (g : Kb → Kb) : Prop :=
  restrictOn Kb (torsSub Fq Kb ψ a) g = g ∧
    Set.BijOn g (torsSub Fq Kb ψ a) (torsSub Fq Kb ψ a) ∧
    (∀ x ∈ torsSub Fq Kb ψ a, ∀ y ∈ torsSub Fq Kb ψ a, g (x + y) = g x + g y) ∧
    ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ x ∈ torsSub Fq Kb ψ a,
      g (evalAdd (Fintype.card Fq) b x) = evalAdd (Fintype.card Fq) b (g x)

theorem mem_torsSub {a : Polynomial Fq} {z : Kb} : z ∈ torsSub Fq Kb ψ a ↔ psiAct ψ a z = 0 :=
  Iff.rfl

theorem endo_mapsTo (hs : ψ.s = 1) {a : Polynomial Fq} {b : ℕ → Kb} (hb : IsMorphG ψ ψ b)
    {x : Kb} (hx : x ∈ torsSub Fq Kb ψ a) :
    evalAdd (Fintype.card Fq) b x ∈ torsSub Fq Kb ψ a := by
  rw [mem_torsSub] at hx ⊢
  rw [← evalAdd_comm_psiAct ψ hs hb, hx, evalAdd_zero_right]

theorem psiAct_mapsTo {a : Polynomial Fq} (u : Polynomial Fq) {x : Kb}
    (hx : x ∈ torsSub Fq Kb ψ a) : psiAct ψ u x ∈ torsSub Fq Kb ψ a := by
  rw [mem_torsSub] at hx ⊢
  rw [← psiAct_mul, mul_comm, psiAct_mul, hx, psiAct_zero]

theorem finite_torsSub {a : Polynomial Fq} (ha : a ≠ 0) : (torsSub Fq Kb ψ a).Finite := by
  have := finite_phiTors ψ Kb ha
  exact Set.toFinite (phiTors ψ Kb a : Set Kb)

/-- `ψ_u` permutes `ψ[m]` when `u` is a unit modulo `m`. -/
theorem psiAct_bijOn {m u : Polynomial Fq}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {m}) u)) :
    Set.BijOn (psiAct ψ u) (torsSub Fq Kb ψ m) (torsSub Fq Kb ψ m) := by
  obtain ⟨v', hv'⟩ := isUnit_iff_exists_inv.1 hu
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  have hvu : m ∣ v * u - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one,
      mul_comm, hv', sub_self]
  have hinv : ∀ x ∈ torsSub Fq Kb ψ m, psiAct ψ v (psiAct ψ u x) = x := by
    intro x hx
    rw [← psiAct_mul, psiAct_eq_of_dvd ψ hx hvu, psiAct_one]
  have hinv' : ∀ x ∈ torsSub Fq Kb ψ m, psiAct ψ u (psiAct ψ v x) = x := by
    intro x hx
    rw [← psiAct_mul, mul_comm, psiAct_eq_of_dvd ψ hx hvu, psiAct_one]
  refine ⟨fun x hx => psiAct_mapsTo ψ u hx, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · rw [← hinv x hx, ← hinv y hy]
    exact congrArg _ hxy
  · exact ⟨psiAct ψ v x, psiAct_mapsTo ψ v hx, hinv' x hx⟩

variable (K : IntermediateField (RatFunc Fq) Kb)

/-- A `K`-automorphism commutes with every endomorphism defined over `K`. -/
theorem algEquiv_evalAdd (σ : Kb ≃ₐ[K] Kb) {b : ℕ → Kb} (hbK : ∀ j, b j ∈ K)
    (hb : ∃ N, ∀ i, N < i → b i = 0) (x : Kb) :
    σ (evalAdd (Fintype.card Fq) b x) = evalAdd (Fintype.card Fq) b (σ x) := by
  obtain ⟨N, hN⟩ := hb
  rw [Periodic.evalAdd_eq_range' _ hN, Periodic.evalAdd_eq_range' _ hN, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  have := σ.commutes ⟨b i, hbK i⟩
  simpa using this

theorem algEquiv_psiAct (hs : ψ.s = 1) (hKend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K)
    (σ : Kb ≃ₐ[K] Kb) (a : Polynomial Fq) (x : Kb) : σ (psiAct ψ a x) = psiAct ψ a (σ x) := by
  have ha := SubmoduleLinear.isMorphG_phiAG ψ hs a
  exact algEquiv_evalAdd K σ (hKend _ ha) ha.2.2.1 x

theorem algEquiv_mapsTo (hs : ψ.s = 1) (hKend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K)
    (σ : Kb ≃ₐ[K] Kb) {a : Polynomial Fq} {x : Kb} (hx : x ∈ torsSub Fq Kb ψ a) :
    σ x ∈ torsSub Fq Kb ψ a := by
  rw [mem_torsSub] at hx ⊢
  rw [← algEquiv_psiAct ψ K hs hKend, hx, map_zero]

/-- The image `restrictOn σ` of a `K`-automorphism is a `B`-linear automorphism of `ψ[a]`. -/
theorem isAutB_restrictOn (hs : ψ.s = 1) (hKend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K)
    (σ : Kb ≃ₐ[K] Kb) (a : Polynomial Fq) :
    IsAutB ψ a (restrictOn Kb (torsSub Fq Kb ψ a) (σ : Kb → Kb)) := by
  set T := torsSub Fq Kb ψ a
  have hbij : Set.BijOn (σ : Kb → Kb) T T := by
    refine ⟨fun x hx => algEquiv_mapsTo ψ K hs hKend σ hx, fun x _ y _ h => σ.injective h,
      fun x hx => ⟨σ.symm x, algEquiv_mapsTo ψ K hs hKend σ.symm hx, σ.apply_symm_apply x⟩⟩
  refine ⟨restrictOn_idem T _, hbij.congr fun x hx => (restrictOn_of_mem hx).symm,
    fun x hx y hy => ?_, fun b hb x hx => ?_⟩
  · rw [restrictOn_of_mem hx, restrictOn_of_mem hy,
      restrictOn_of_mem (show x + y ∈ T from (mem_torsSub ψ).2 (by
        rw [psiAct_add, (mem_torsSub ψ).1 hx, (mem_torsSub ψ).1 hy, add_zero])), map_add]
  · rw [restrictOn_of_mem hx, restrictOn_of_mem (endo_mapsTo ψ hs hb hx)]
    exact algEquiv_evalAdd K σ (hKend b hb) hb.2.2.1 x

/-- Composing a `B`-linear automorphism of `ψ[m]` with `ψ_u`, `u` a unit modulo `m`. -/
theorem isAutB_comp (hs : ψ.s = 1) {m u : Polynomial Fq}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {m}) u)) {h : Kb → Kb} (hh : IsAutB ψ m h) :
    IsAutB ψ m (restrictOn Kb (torsSub Fq Kb ψ m) fun x => psiAct ψ u (h x)) := by
  set T := torsSub Fq Kb ψ m
  have hbij : Set.BijOn (fun x => psiAct ψ u (h x)) T T := (psiAct_bijOn ψ hu).comp hh.2.1
  refine ⟨restrictOn_idem T _,
    hbij.congr fun x hx => (restrictOn_of_mem (g := fun x => psiAct ψ u (h x)) hx).symm,
    fun x hx y hy => ?_, fun b hb x hx => ?_⟩
  · rw [restrictOn_of_mem hx, restrictOn_of_mem hy,
      restrictOn_of_mem (show x + y ∈ T from (mem_torsSub ψ).2 (by
        rw [psiAct_add, (mem_torsSub ψ).1 hx, (mem_torsSub ψ).1 hy, add_zero])),
      hh.2.2.1 x hx y hy, psiAct_add]
  · rw [restrictOn_of_mem hx, restrictOn_of_mem (endo_mapsTo ψ hs hb hx), hh.2.2.2 b hb x hx,
      evalAdd_comm_psiAct ψ hs hb]

theorem finite_isAutB {a : Polynomial Fq} (ha : a ≠ 0) : Finite {g : Kb → Kb // IsAutB ψ a g} := by
  set T := torsSub Fq Kb ψ a
  have : Finite T := (finite_torsSub ψ ha).to_subtype
  let F : {g : Kb → Kb // IsAutB ψ a g} → (T → T) := fun g t => ⟨g.1 t, g.2.2.1.mapsTo t.2⟩
  refine Finite.of_injective F fun g g' hgg' => Subtype.ext ?_
  rw [← g.2.1, ← g'.2.1]
  funext x
  by_cases hx : x ∈ T
  · rw [restrictOn_of_mem hx, restrictOn_of_mem hx]
    exact congrArg Subtype.val (congrFun hgg' ⟨x, hx⟩)
  · rw [restrictOn_of_not_mem hx, restrictOn_of_not_mem hx]

/-- **Orbit counting.** If `w ∈ ψ[m]` has annihilator exactly `(m)` and the image of `Aut(k̄/K)`
has index at most `c` in the `B`-linear automorphisms of `ψ[m]`, then
`φ(m) ≤ c |Aut(k̄/K) · w|`. -/
theorem card_units_le_orbit (hs : ψ.s = 1)
    (hKend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) {m : Polynomial Fq} (hm : m ≠ 0)
    {c : ℕ} (hc : Nat.card {g : Kb → Kb // IsAutB ψ m g} ≤
      c * Nat.card (Set.range fun σ : Kb ≃ₐ[K] Kb =>
        restrictOn Kb (torsSub Fq Kb ψ m) (σ : Kb → Kb)))
    {w : Kb} (hw : psiAct ψ m w = 0) (hann : ∀ u, psiAct ψ u w = 0 → m ∣ u)
    (hO : (Set.range fun σ : Kb ≃ₐ[K] Kb => σ w).Finite) :
    Nat.card (Polynomial Fq ⧸ Ideal.span {m})ˣ ≤
      c * Nat.card (Set.range fun σ : Kb ≃ₐ[K] Kb => σ w) := by
  set T := torsSub Fq Kb ψ m
  set H := Set.range fun σ : Kb ≃ₐ[K] Kb => restrictOn Kb T (σ : Kb → Kb)
  set O := Set.range fun σ : Kb ≃ₐ[K] Kb => σ w
  have hwT : w ∈ T := hw
  have := finite_isAutB ψ hm
  have := finite_units (Fq := Fq) hm
  have : Finite O := hO.to_subtype
  have hHG : ∀ h : H, IsAutB ψ m h.1 := by
    rintro ⟨_, σ, rfl⟩
    exact isAutB_restrictOn ψ K hs hKend σ m
  have : Finite H := Finite.of_injective (fun h : H => (⟨h.1, hHG h⟩ : {g // IsAutB ψ m g}))
    fun h h' e => Subtype.ext (by simpa using congrArg Subtype.val e)
  have hHpos : 0 < Nat.card H := by
    have : Nonempty H := ⟨⟨_, 1, rfl⟩⟩
    exact Nat.card_pos
  let rep : (Polynomial Fq ⧸ Ideal.span {m})ˣ → Polynomial Fq := fun x =>
    (Ideal.Quotient.mk_surjective (x : Polynomial Fq ⧸ Ideal.span {m})).choose
  have hrep : ∀ x, Ideal.Quotient.mk (Ideal.span {m}) (rep x) = x := fun x =>
    (Ideal.Quotient.mk_surjective (x : Polynomial Fq ⧸ Ideal.span {m})).choose_spec
  have hrepu : ∀ x, IsUnit (Ideal.Quotient.mk (Ideal.span {m}) (rep x)) := fun x => by
    rw [hrep]; exact x.isUnit
  have hσ : ∀ h : H, ∃ σ : Kb ≃ₐ[K] Kb, h.1 = restrictOn Kb T (σ : Kb → Kb) := by
    rintro ⟨_, σ, rfl⟩
    exact ⟨σ, rfl⟩
  have hhw : ∀ h : H, h.1 w ∈ O := by
    intro h
    obtain ⟨σ, hσ⟩ := hσ h
    rw [hσ, restrictOn_of_mem hwT]
    exact ⟨σ, rfl⟩
  have hann' : ∀ h : H, ∀ u, psiAct ψ u (h.1 w) = 0 → m ∣ u := by
    intro h u hu
    obtain ⟨σ, hσ⟩ := hσ h
    rw [hσ, restrictOn_of_mem hwT, ← algEquiv_psiAct ψ K hs hKend, map_eq_zero_iff _ σ.injective]
      at hu
    exact hann u hu
  let F : (Polynomial Fq ⧸ Ideal.span {m})ˣ × H → O × {g : Kb → Kb // IsAutB ψ m g} :=
    fun p => (⟨p.2.1 w, hhw p.2⟩,
      ⟨restrictOn Kb T fun x => psiAct ψ (rep p.1) (p.2.1 x), isAutB_comp ψ hs (hrepu p.1) (hHG p.2)⟩)
  have hF : Function.Injective F := by
    rintro ⟨x, h⟩ ⟨x', h'⟩ e
    have e1 : h.1 w = h'.1 w := congrArg (fun q => (q.1 : Kb)) e
    have e2 : (restrictOn Kb T fun y => psiAct ψ (rep x) (h.1 y)) =
        restrictOn Kb T fun y => psiAct ψ (rep x') (h'.1 y) := congrArg (fun q => q.2.1) e
    -- the units agree
    have hev := congrFun e2 w
    rw [restrictOn_of_mem (g := fun y => psiAct ψ (rep x) (h.1 y)) hwT,
      restrictOn_of_mem (g := fun y => psiAct ψ (rep x') (h'.1 y)) hwT] at hev
    rw [← e1] at hev
    have hxx : x = x' := by
      apply Units.ext
      rw [← hrep x, ← hrep x', Ideal.Quotient.eq, Ideal.mem_span_singleton]
      apply hann' h
      have := psiAct_add_left ψ (rep x - rep x') (rep x') (h.1 w)
      rw [sub_add_cancel] at this
      linear_combination -this + hev
    subst hxx
    refine Prod.ext rfl (Subtype.ext ?_)
    have hh := (hHG h).1
    have hh' := (hHG h').1
    rw [← hh, ← hh']
    funext y
    by_cases hy : y ∈ T
    · rw [restrictOn_of_mem hy, restrictOn_of_mem hy]
      have hey := congrFun e2 y
      rw [restrictOn_of_mem (g := fun y => psiAct ψ (rep x) (h.1 y)) hy,
        restrictOn_of_mem (g := fun y => psiAct ψ (rep x) (h'.1 y)) hy] at hey
      exact (psiAct_bijOn ψ (hrepu x)).injOn ((hHG h).2.1.mapsTo hy) ((hHG h').2.1.mapsTo hy) hey
    · rw [restrictOn_of_not_mem hy, restrictOn_of_not_mem hy]
  have hcard := Nat.card_le_card_of_injective F hF
  rw [Nat.card_prod, Nat.card_prod] at hcard
  have h2 : Nat.card (Polynomial Fq ⧸ Ideal.span {m})ˣ * Nat.card H ≤
      (c * Nat.card O) * Nat.card H := by
    calc _ ≤ Nat.card O * Nat.card {g : Kb → Kb // IsAutB ψ m g} := hcard
      _ ≤ Nat.card O * (c * Nat.card H) := Nat.mul_le_mul_left _ hc
      _ = (c * Nat.card O) * Nat.card H := by ring
  exact Nat.le_of_mul_le_mul_right h2 hHpos

end Action

/-! ### Orbits and degrees -/

section Degree

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

set_option synthInstance.maxHeartbeats 200000 in
theorem orbit_finite_card_le (K : IntermediateField (RatFunc Fq) Kb)
    (L : IntermediateField K Kb) [FiniteDimensional K L] {w : Kb} (hw : w ∈ L) :
    (Set.range fun σ : Kb ≃ₐ[K] Kb => σ w).Finite ∧
      Nat.card (Set.range fun σ : Kb ≃ₐ[K] Kb => σ w) ≤ Module.finrank K L := by
  have : Module.Free K L := Module.Free.of_divisionRing K L
  have hint : IsIntegral K (⟨w, hw⟩ : L) := Algebra.IsIntegral.isIntegral _
  have hmin : minpoly K w = minpoly K (⟨w, hw⟩ : L) := by
    have := minpoly.algHom_eq (IsScalarTower.toAlgHom K L Kb) (algebraMap L Kb).injective
      (⟨w, hw⟩ : L)
    exact this
  have hint' : IsIntegral K w := hint.map (IsScalarTower.toAlgHom K L Kb)
  have hsub : (Set.range fun σ : Kb ≃ₐ[K] Kb => σ w) ⊆ (minpoly K w).rootSet Kb := by
    rintro _ ⟨σ, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hint', ?_⟩
    have := Polynomial.aeval_algHom_apply (σ : Kb →ₐ[K] Kb) w (minpoly K w)
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hfin : ((minpoly K w).rootSet Kb).Finite := Polynomial.rootSet_finite _ _
  refine ⟨hfin.subset hsub, ?_⟩
  calc Nat.card (Set.range fun σ : Kb ≃ₐ[K] Kb => σ w)
      ≤ Nat.card ((minpoly K w).rootSet Kb) := Nat.card_mono hfin hsub
    _ = ((minpoly K w).rootSet Kb).ncard := (Nat.card_coe_set_eq _)
    _ ≤ (minpoly K w).natDegree := Polynomial.ncard_rootSet_le _ _
    _ ≤ Module.finrank K L := by rw [hmin]; exact minpoly.natDegree_le _

end Degree

/-! ### The exponent of the torsion in `K(y)` -/

section Main

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- The annihilator `{u : ψ_u(z) = 0}` of `z`. -/
def annIdeal (ψ : DrinfeldData Fq Kb) (z : Kb) : Ideal (Polynomial Fq) where
  carrier := {u | psiAct ψ u z = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [psiAct_add_left, ha, hb, add_zero]
  zero_mem' := psiAct_zero_left ψ z
  smul_mem' c u hu := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at hu ⊢
    rw [psiAct_mul, hu, psiAct_zero]

/-- A torsion point has an annihilator `(m)`, `m ≠ 0`. -/
theorem exists_ann_gen (ψ : DrinfeldData Fq Kb) {z : Kb} (hz : IsTorsionPt (C := Kb) ψ z) :
    ∃ m : Polynomial Fq, m ≠ 0 ∧ psiAct ψ m z = 0 ∧ ∀ u, psiAct ψ u z = 0 → m ∣ u := by
  obtain ⟨a, ha, haz⟩ := hz
  set I := annIdeal ψ z
  refine ⟨Submodule.IsPrincipal.generator I, ?_, Submodule.IsPrincipal.generator_mem I,
    fun u hu => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 hu⟩
  intro h0
  rw [← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero] at h0
  have : a ∈ I := haz
  rw [h0] at this
  exact ha ((Submodule.mem_bot _).1 this)

/-- **Torsion exponent in `K(y)`** (`galois_torsion_exponent`). -/
theorem torsion_exponent [Algebra.IsAlgebraic (RatFunc Fq) Kb] (hPR : H_PinkRutsche Fq Kb)
    (ψ : DrinfeldData Fq Kb) (K : IntermediateField (RatFunc Fq) Kb) (hs : ψ.s = 1)
    (hmax : IsMaxOrder ψ) (hfd : FiniteDimensional (RatFunc Fq) K) (hκ : ∀ j, ψ.κ j ∈ K)
    (hKend : ∀ b : ℕ → Kb, IsMorphG ψ ψ b → ∀ j, b j ∈ K) (n : ℕ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (y : Fin n → Kb), ∃ a : Polynomial Fq, a ≠ 0 ∧
      (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c * (fullDeg K y : ℝ) ^ κ ∧
      ∀ z ∈ IntermediateField.adjoin K (Set.range y), IsTorsionPt (C := Kb) ψ z →
        evalAdd (Fintype.card Fq) (phiAG ψ a) z = 0 := by
  obtain ⟨c, hc0, hc⟩ := hPR ψ K hs hmax hfd hκ hKend
  refine ⟨((2 ^ Fintype.card Fq * c ^ 2 : ℕ) : ℝ), 2,
    Nat.cast_pos.2 (Nat.mul_pos (by positivity) (pow_pos hc0 2)), two_pos, fun y => ?_⟩
  set L := IntermediateField.adjoin K (Set.range y)
  have hLfd : FiniteDimensional K L := by
    refine IntermediateField.finiteDimensional_adjoin fun x _ => ?_
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := RatFunc Fq) x).tower_top K).isIntegral
  set D := fullDeg K y
  have hD : D = Module.finrank K L := rfl
  set B := 2 ^ Fintype.card Fq * (c * D) ^ 2
  have key : ∀ z ∈ L, ∀ m : Polynomial Fq, m ≠ 0 → psiAct ψ m z = 0 →
      (∀ u, psiAct ψ u z = 0 → m ∣ u) → Fintype.card Fq ^ m.natDegree ≤ B := by
    intro z hz m hm hmz hann
    obtain ⟨hO, hOD⟩ := orbit_finite_card_le K L hz
    have h1 := card_units_le_orbit ψ K hs hKend hm (hc m hm) hmz hann hO
    have h2 : Nat.card (Polynomial Fq ⧸ Ideal.span {m})ˣ ≤ c * D :=
      h1.trans (Nat.mul_le_mul_left _ (hD ▸ hOD))
    exact (pow_natDegree_le_card_units hm).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2))
  -- the torsion of `ψ` in `L` is killed by `a_0 = ∏_{q^{deg p} ≤ B} p`
  have hSfin : {p : Polynomial Fq | p ≠ 0 ∧ Fintype.card Fq ^ p.natDegree ≤ B}.Finite := by
    have : Finite (Polynomial.degreeLT Fq (B + 1)) :=
      Finite.of_equiv _ (Polynomial.degreeLTEquiv Fq (B + 1)).toEquiv.symm
    refine (Set.toFinite ((Polynomial.degreeLT Fq (B + 1) : Submodule Fq (Polynomial Fq)) :
      Set (Polynomial Fq))).subset ?_
    rintro p ⟨hp0, hpB⟩
    rw [SetLike.mem_coe, Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp0]
    have : p.natDegree < Fintype.card Fq ^ p.natDegree := Nat.lt_pow_self Fintype.one_lt_card
    exact_mod_cast (show p.natDegree < B + 1 by omega)
  set S := hSfin.toFinset
  set a0 := ∏ p ∈ S, p
  have ha0 : a0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => ((Set.Finite.mem_toFinset _).1 hp).1
  have hkill0 : ∀ z ∈ L, IsTorsionPt (C := Kb) ψ z → psiAct ψ a0 z = 0 := by
    intro z hz ht
    obtain ⟨m, hm, hmz, hann⟩ := exists_ann_gen ψ ht
    have hmS : m ∈ S := (Set.Finite.mem_toFinset _).2 ⟨hm, key z hz m hm hmz hann⟩
    exact psiAct_of_dvd ψ hmz (Finset.dvd_prod_of_mem _ hmS)
  -- `L` is stable under `ψ`
  have hLpsi : ∀ (u : Polynomial Fq) (x : Kb), x ∈ L → psiAct ψ u x ∈ L := by
    intro u x hx
    have hu := SubmoduleLinear.isMorphG_phiAG ψ hs u
    obtain ⟨N, hN⟩ := hu.2.2.1
    show evalAdd _ (phiAG ψ u) x ∈ L
    rw [Periodic.evalAdd_eq_range' _ hN]
    refine sum_mem fun i _ => mul_mem ?_ (pow_mem hx _)
    have : (phiAG ψ u i) ∈ K := hKend _ hu i
    simpa using L.algebraMap_mem (⟨_, this⟩ : K)
  -- the torsion of `ψ` in `L` as a finite `A`-module
  let Tm : Submodule (Polynomial Fq) (phiTors ψ Kb a0) :=
    { carrier := {x | (x : Kb) ∈ L}
      add_mem' := fun hx hy => L.add_mem hx hy
      zero_mem' := L.zero_mem
      smul_mem' := fun u x hx => by
        show ((u • x : phiTors ψ Kb a0) : Kb) ∈ L
        rw [coe_smul_phiTors]
        exact hLpsi u _ hx }
  have : Finite (phiTors ψ Kb a0) := finite_phiTors ψ Kb ha0
  have : Module.Finite (Polynomial Fq) Tm := Module.Finite.of_finite
  obtain ⟨x, hx⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator (Polynomial Fq) Tm
  set z0 : Kb := ((x : phiTors ψ Kb a0) : Kb)
  have hz0L : z0 ∈ L := x.2
  have hz0t : IsTorsionPt (C := Kb) ψ z0 := ⟨a0, ha0, (x : phiTors ψ Kb a0).2⟩
  obtain ⟨m, hm, hmz, hann⟩ := exists_ann_gen ψ hz0t
  refine ⟨m, hm, ?_, ?_⟩
  · have h := key z0 hz0L m hm hmz hann
    have h' : Fintype.card Fq ^ m.natDegree ≤ (2 ^ Fintype.card Fq * c ^ 2) * D ^ 2 := by
      calc _ ≤ B := h
        _ = _ := by ring
    rw [Real.rpow_two]
    exact_mod_cast h'
  · intro z hz ht
    have hzT : z ∈ phiTors ψ Kb a0 := hkill0 z hz ht
    have hmem : m ∈ Module.annihilator (Polynomial Fq) Tm := by
      rw [← hx, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      apply Subtype.ext
      apply Subtype.ext
      show psiAct ψ m z0 = 0
      exact hmz
    have h1 := Module.mem_annihilator.1 hmem ⟨⟨z, hzT⟩, hz⟩
    have h2 := congrArg (fun t : Tm => ((t : phiTors ψ Kb a0) : Kb)) h1
    exact h2

end Main

end

end ZilberPinkLowDim.Infra.TorsionExponent
