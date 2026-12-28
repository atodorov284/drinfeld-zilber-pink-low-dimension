module

public import DrinfeldZilberPinkLowDim.Proofs.GaloisBase
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Short relations (`galois_short_relations`, manuscript proof of `prop:galoisblock`, first step)

`galois_short_relations_proof` has the exact type of `galois_short_relations`
(`ZilberPinkLowDim.Proofs.Galois`).

The manuscript compares Haar measures on `E_∞^{n} / (R_y ⊗ E_∞)`. Here the same counting is done
with `𝔽_q`-dimensions and `T`-adic filtrations, which needs no completion and no measure.

* `finrank_le_of_tadic` (the counting lemma): let `X` be a `k`-subspace of dimension `d` of a
  `k`-vector space, `L` an `A`-submodule, and `Y ⊆ X ∩ L` a finite-dimensional `𝔽_q`-subspace
  with `Y ∩ T^K L = 0`. Then `dim_{𝔽_q} Y ≤ K d`. (Filter `Y` by `Y_j = Y ∩ T^j L`. A complement
  `F` of `Y_{j+1}` in `Y_j` has `F ∩ T^{j+1} L = 0`, so an `𝔽_q`-basis of `F` stays independent
  over `A`: reduce a relation modulo `T` and divide by `T`. Hence `dim F ≤ d`.)
* The proof of `galois_short_relations` applies it twice. Fix a `k`-basis `β_i` of `E` inside
  `B`, the lattice `Λ = ⊕ A β_i e_j` and the box `Y_ξ = {∑ a_{ji} β_i e_j : deg a_{ji} ≤ ξ}` of
  dimension `n ε (ξ+1)` (`ε = [E : k]`). With `Z = span_E R_y` (of `k`-dimension `ε s`):
  - in `V / Z`, Lehmer's bound (`galois_lehmer_rowMap`) and `ĥ(f_{T^K b}) = q^{rK} ĥ(f_b)` give
    `π(Y_ξ) ∩ T^K π(Λ) = 0` once `q^{K-ξ}` exceeds `C (1+h_0) D^κ`; so
    `dim (Y_ξ ∩ Z) ≥ n ε (ξ+1) - K ε (n - s)`;
  - inside `span_E (Y_ξ ∩ Z)` (of `k`-dimension `ε d'`), `Y_ξ ∩ T^{ξ+1} Λ = 0`; so
    `dim (Y_ξ ∩ Z) ≤ (ξ + 1) ε d'`.
  For `ξ = n (K - ξ)` this forces `d' ≥ s`, and an `E`-basis of `span_E (Y_ξ ∩ Z) = span_E R_y`
  taken inside `Y_ξ ∩ Z ⊆ R_y` (saturation, `mem_torsRel_of_mem_span`) has entries of absolute
  value `≤ c q^ξ`.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink

noncomputable section

/-! ### The counting lemma -/

section Tadic

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {V : Type*} [AddCommGroup V] [Module (RatFunc Fq) V] [Module Fq V]
  [IsScalarTower Fq (RatFunc Fq) V]

/-- `a • v` for `a ∈ A = 𝔽_q[T]`, through `A → k`. -/
abbrev asmul (a : Polynomial Fq) (v : V) : V := algebraMap (Polynomial Fq) (RatFunc Fq) a • v

/-- An `A`-submodule of a `k`-vector space, as a set. -/
structure IsAMod (L : Set V) : Prop where
  zero : (0 : V) ∈ L
  add : ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L
  smul : ∀ (a : Polynomial Fq) (x : V), x ∈ L → asmul a x ∈ L

omit [Fintype Fq] in
theorem asmul_C (c : Fq) (v : V) : asmul (Polynomial.C c) v = c • v := by
  rw [asmul, ← IsScalarTower.algebraMap_smul (RatFunc Fq) c v]
  congr 1

omit [Fintype Fq] in
theorem asmul_mul (a b : Polynomial Fq) (v : V) : asmul (a * b) v = asmul a (asmul b v) := by
  rw [asmul, asmul, asmul, map_mul, mul_smul]

omit [Fintype Fq] in
theorem asmul_add (a b : Polynomial Fq) (v : V) : asmul (a + b) v = asmul a v + asmul b v := by
  rw [asmul, asmul, asmul, map_add, add_smul]

omit [Fintype Fq] in
theorem asmul_sum {ι : Type*} (s : Finset ι) (a : ι → Polynomial Fq) (v : ι → V) (p : Polynomial Fq) :
    asmul p (∑ i ∈ s, asmul (a i) (v i)) = ∑ i ∈ s, asmul (p * a i) (v i) := by
  rw [asmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [asmul_mul]

omit [Fintype Fq] in
theorem IsAMod.sum {L : Set V} (hL : IsAMod (Fq := Fq) L) {ι : Type*} (s : Finset ι)
    (a : ι → Polynomial Fq) (v : ι → V) (hv : ∀ i ∈ s, v i ∈ L) :
    ∑ i ∈ s, asmul (a i) (v i) ∈ L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact hL.add _ (hL.smul _ _ (hv i (Finset.mem_insert_self _ _)))
      _ (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- `Y_j = Y ∩ T^j L`. -/
def tadicSub (L : Set V) (hL : IsAMod (Fq := Fq) L) (Y : Submodule Fq V) (j : ℕ) :
    Submodule Fq V where
  carrier := {y | y ∈ Y ∧ ∃ l ∈ L, y = asmul (Fq := Fq) (Polynomial.X ^ j) l}
  add_mem' := by
    rintro x y ⟨hx, l, hl, hxl⟩ ⟨hy, l', hl', hyl⟩
    exact ⟨Y.add_mem hx hy, l + l', hL.add _ hl _ hl', by rw [hxl, hyl, asmul, asmul, asmul, smul_add]⟩
  zero_mem' := ⟨Y.zero_mem, 0, hL.zero, by rw [asmul, smul_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx, l, hl, hxl⟩
    refine ⟨Y.smul_mem c hx, asmul (Polynomial.C c) l, hL.smul _ _ hl, ?_⟩
    rw [hxl, ← asmul_C, ← asmul_mul, ← asmul_mul, mul_comm]

omit [Fintype Fq] in
/-- **Key step**: a subspace `F ⊆ T^j L` with `F ∩ T^{j+1} L = 0` has `dim F ≤ dim X`. -/
theorem finrank_le_of_disjoint (X : Submodule (RatFunc Fq) V) [FiniteDimensional (RatFunc Fq) X]
    (L : Set V) (hL : IsAMod (Fq := Fq) L) (F : Submodule Fq V) [FiniteDimensional Fq F]
    (j : ℕ) (hFX : ∀ y ∈ F, y ∈ X) (hFL : ∀ y ∈ F, ∃ l ∈ L, y = asmul (Fq := Fq) (Polynomial.X ^ j) l)
    (hdisj : ∀ y ∈ F, ∀ l ∈ L, y = asmul (Fq := Fq) (Polynomial.X ^ (j + 1)) l → y = 0) :
    Module.finrank Fq F ≤ Module.finrank (RatFunc Fq) X := by
  classical
  set b := Module.finBasis Fq F
  set m := Module.finrank Fq F
  have hb : ∀ i, ((b i : F) : V) ∈ F := fun i => (b i).2
  choose l hl hbl using fun i => hFL _ (hb i)
  -- independence over `A`
  have hA : ∀ (M : ℕ) (p : Fin m → Polynomial Fq), (∀ i, (p i).natDegree ≤ M) →
      ∑ i, asmul (p i) ((b i : F) : V) = 0 → ∀ i, p i = 0 := by
    intro M
    induction M with
    | zero => ?_
    | succ M ih => ?_
    all_goals
      intro p hpM hrel
      -- constant terms vanish
      have hsplit : ∀ i, p i = Polynomial.C ((p i).coeff 0) + Polynomial.X * (p i).divX :=
        fun i => by rw [add_comm, Polynomial.X_mul_divX_add]
      have hconst : ∑ i, ((p i).coeff 0) • ((b i : F) : V) =
          asmul (Fq := Fq) (Polynomial.X ^ (j + 1)) (-∑ i, asmul ((p i).divX) (l i)) := by
        have h1 : ∑ i, asmul (p i) ((b i : F) : V) = ∑ i, ((p i).coeff 0) • ((b i : F) : V) +
            asmul (Fq := Fq) (Polynomial.X ^ (j + 1)) (∑ i, asmul ((p i).divX) (l i)) := by
          rw [asmul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hsplit i, asmul_add, asmul_C]
          rw [hbl i, ← asmul_mul, show (Polynomial.X * (p i).divX *
            Polynomial.X ^ j : Polynomial Fq) = Polynomial.X ^ (j + 1) * (p i).divX by ring]
        rw [hrel] at h1
        rw [asmul, smul_neg, ← asmul]
        exact eq_neg_of_add_eq_zero_left h1.symm
      have hmemF : ∑ i, ((p i).coeff 0) • ((b i : F) : V) ∈ F :=
        F.sum_mem fun i _ => F.smul_mem _ (hb i)
      have hmemL : -∑ i, asmul ((p i).divX) (l i) ∈ L := by
        have h2 := hL.smul (-1) _ (IsAMod.sum hL Finset.univ (fun i => (p i).divX) l
          (fun i _ => hl i))
        rwa [asmul, map_neg, map_one, neg_one_smul] at h2
      have hzero := hdisj _ hmemF _ hmemL hconst
      have hc0 : ∀ i, (p i).coeff 0 = 0 := by
        have hli := b.linearIndependent
        have h3 : ∑ i, ((p i).coeff 0) • b i = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, Submodule.coe_zero]
          simpa using hzero
        exact fun i => (Fintype.linearIndependent_iff.1 hli) _ h3 i
      have hdiv : ∑ i, asmul ((p i).divX) ((b i : F) : V) = 0 := by
        have h4 : asmul (Fq := Fq) Polynomial.X (∑ i, asmul ((p i).divX) ((b i : F) : V)) = 0 := by
          rw [asmul_sum, ← hrel]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [hsplit i, hc0 i, map_zero, zero_add]
        rw [asmul] at h4
        refine (smul_eq_zero.1 h4).resolve_left ?_
        exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2
          Polynomial.X_ne_zero
    · intro i
      have hd : (p i).divX = 0 := by
        rw [Polynomial.divX_eq_zero_iff]
        exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (hpM i)))
      rw [hsplit i, hc0 i, hd]; simp
    · have hd := ih (fun i => (p i).divX) (fun i => by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; have := hpM i; omega) hdiv
      intro i
      rw [hsplit i, hc0 i, hd i]; simp
  -- independence over `k`
  have hk : LinearIndependent (RatFunc Fq) (fun i => (⟨((b i : F) : V), hFX _ (hb i)⟩ : X)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset
      (nonZeroDivisors (Polynomial Fq)) (Finset.univ.image g)
    have hd' : ∀ i, ∃ p : Polynomial Fq, algebraMap _ (RatFunc Fq) p = (d : Polynomial Fq) • g i :=
      fun i => hd _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    choose p hp using hd'
    have hrel : ∑ i, asmul (p i) ((b i : F) : V) = 0 := by
      have := congrArg (fun x : X => asmul (Fq := Fq) (d : Polynomial Fq) (x : V)) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, asmul, smul_zero,
        Finset.smul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [asmul, hp i, Algebra.smul_def, mul_smul]
    have hp0 := hA (Finset.univ.sup fun i => (p i).natDegree) p
      (fun i => Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)) hrel
    intro i
    have h5 := hp i
    rw [hp0 i, map_zero] at h5
    have hd0 : (d : Polynomial Fq) ≠ 0 := nonZeroDivisors.coe_ne_zero d
    rw [Algebra.smul_def] at h5
    exact (mul_eq_zero.1 h5.symm).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).2 hd0)
  have := hk.fintype_card_le_finrank
  simpa [m] using this

/-- **The counting lemma.** `Y ⊆ X ∩ L` with `Y ∩ T^K L = 0` has `dim_{𝔽_q} Y ≤ K dim_k X`. -/
theorem finrank_le_of_tadic (X : Submodule (RatFunc Fq) V) [FiniteDimensional (RatFunc Fq) X]
    (L : Set V) (hL : IsAMod (Fq := Fq) L) (Y : Submodule Fq V) [FiniteDimensional Fq Y]
    (hYX : ∀ y ∈ Y, y ∈ X) (hYL : ∀ y ∈ Y, y ∈ L) (K : ℕ)
    (hK : ∀ y ∈ Y, ∀ l ∈ L, y = asmul (Fq := Fq) (Polynomial.X ^ K) l → y = 0) :
    Module.finrank Fq Y ≤ K * Module.finrank (RatFunc Fq) X := by
  classical
  set S := tadicSub L hL Y
  have hSle : ∀ j, S j ≤ Y := fun j y hy => hy.1
  have hfin : ∀ j, FiniteDimensional Fq (S j) := fun j =>
    Submodule.finiteDimensional_of_le (hSle j)
  have hstep : ∀ j, Module.finrank Fq (S j) ≤
      Module.finrank Fq (S (j + 1)) + Module.finrank (RatFunc Fq) X := by
    intro j
    have hle : S (j + 1) ≤ S j := by
      rintro y ⟨hy, l, hl, rfl⟩
      refine ⟨hy, asmul Polynomial.X l, hL.smul _ _ hl, ?_⟩
      rw [← asmul_mul, pow_succ]
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (S (j + 1))
    set F := C ⊓ S j
    have hFfin : FiniteDimensional Fq F := Submodule.finiteDimensional_of_le inf_le_right
    have hsup : F ⊔ S (j + 1) = S j := by
      rw [sup_comm, ← sup_inf_assoc_of_le C hle, hC.sup_eq_top, top_inf_eq]
    have hinf : F ⊓ S (j + 1) = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨hyC, -⟩, hyS⟩
      have := hC.inf_eq_bot
      rw [eq_bot_iff] at this
      exact this ⟨hyS, hyC⟩
    have hF : Module.finrank Fq F ≤ Module.finrank (RatFunc Fq) X := by
      refine finrank_le_of_disjoint X L hL F j (fun y hy => hYX y (hSle j hy.2))
        (fun y hy => hy.2.2) ?_
      intro y hy l hl hyl
      have hmem : y ∈ F ⊓ S (j + 1) := ⟨hy, ⟨(hSle j hy.2), l, hl, hyl⟩⟩
      rw [hinf] at hmem
      exact hmem
    have h := Submodule.finrank_sup_add_finrank_inf_eq F (S (j + 1))
    rw [hsup, hinf, finrank_bot] at h
    omega
  have h0 : S 0 = Y := by
    refine le_antisymm (hSle 0) fun y hy => ⟨hy, y, hYL y hy, ?_⟩
    rw [pow_zero, asmul, map_one, one_smul]
  have hK' : S K = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hy, l, hl, rfl⟩
    exact hK _ hy l hl rfl
  have hind : ∀ m, m ≤ K → Module.finrank Fq (S (K - m)) ≤ m * Module.finrank (RatFunc Fq) X := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.sub_zero, hK', finrank_bot]; omega
    | succ m ih =>
      intro hm
      have h1 := hstep (K - (m + 1))
      rw [show K - (m + 1) + 1 = K - m by omega] at h1
      have h2 := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have := hind K le_rfl
  rwa [Nat.sub_self, h0] at this

end Tadic

/-! ### Heights: endomorphisms and torsion translates -/

section Heights

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]

open ZilberPink.Infra ZilberPink.Infra.FFHeight

/-- An additive polynomial of `τ`-degree `D` is a polynomial of degree `q^D`. -/
theorem exists_evalAdd_eq_sum' {b : ℕ → Kb} {D : ℕ} (hD : ∀ i, D < i → b i = 0) (hbD : b D ≠ 0) :
    ∃ c : ℕ → Kb, c (Fintype.card Fq ^ D) ≠ 0 ∧ ∀ z : Kb,
      evalAdd (Fintype.card Fq) b z =
        ∑ j ∈ Finset.range (Fintype.card Fq ^ D + 1), c j * z ^ j := by
  classical
  set q := Fintype.card Fq
  have hq : 2 ≤ q := by
    have := Fintype.one_lt_card (α := Fq); omega
  have hinj : Function.Injective (fun m : ℕ => q ^ m) := Nat.pow_right_injective hq
  refine ⟨fun j => ∑ m ∈ Finset.range (D + 1), if q ^ m = j then b m else 0, ?_, ?_⟩
  · dsimp only
    rw [Finset.sum_eq_single D]
    · rw [if_pos rfl]; exact hbD
    · intro m _ hm; rw [if_neg fun h => hm (hinj h)]
    · intro h; exact absurd (Finset.self_mem_range_succ D) h
  · intro z
    rw [evalAdd_self_eq_range q hD z]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.pow_le_pow_right (by omega)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))))]

/-- `h(b(z)) = q^D h(z) + O(1)` for an additive polynomial `b` of `τ`-degree `D`. -/
theorem exists_abs_stdHeight_evalAdd_sub_le {b : ℕ → Kb} {D : ℕ} (hD : ∀ i, D < i → b i = 0)
    (hbD : b D ≠ 0) : ∃ C, ∀ z, |stdHeight Fq Kb (evalAdd (Fintype.card Fq) b z) -
      (Fintype.card Fq : ℝ) ^ D * stdHeight Fq Kb z| ≤ C := by
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨c, hc0, hsum⟩ := exists_evalAdd_eq_sum' (Fq := Fq) hD hbD
  obtain ⟨C, hC⟩ := exists_abs_absLogHeight_sum_sub_le (TauCeti.IsFunctionField.ratFunc Fq)
    (Fintype.card Fq) (one_lt_card Fq) c _ hc0
  refine ⟨C, fun z => ?_⟩
  have h := hC z
  rw [← hsum z] at h
  push_cast at h
  exact h

/-- **Height under an endomorphism**: `ĥ(b(z)) ≤ C ĥ(z)` (in fact `= q^{deg_τ b} ĥ(z)`). -/
theorem canHeight_endo (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1) {b : ℕ → Kb}
    (hb : IsMorphG ψ ψ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, canHeight ψ (evalAdd (Fintype.card Fq) b z) ≤ C * canHeight ψ z := by
  classical
  obtain ⟨N, hN⟩ := hb.2.2.1
  by_cases h0 : ∀ i ≤ N, b i = 0
  · refine ⟨0, le_rfl, fun z => ?_⟩
    have hb0 : b = 0 := funext fun i => if hi : i ≤ N then h0 i hi else hN i (by omega)
    have : evalAdd (Fintype.card Fq) b z = 0 := by
      rw [hb0]; simp [evalAdd]
    rw [this, canHeight_zero, zero_mul]
  push Not at h0
  set S := (Finset.range (N + 1)).filter (fun i => b i ≠ 0) with hSdef
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hbi⟩ := h0
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hbi⟩⟩
  set D := S.max' hS
  have hbD : b D ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hD : ∀ i, D < i → b i = 0 := by
    intro i hi
    by_contra hne
    by_cases hiN : i ≤ N
    · have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hne⟩
      have := S.le_max' i hmem
      omega
    · exact hne (hN i (by omega))
  obtain ⟨C, hC⟩ := exists_abs_stdHeight_evalAdd_sub_le (Fq := Fq) hD hbD
  obtain ⟨C0, hC0⟩ := exists_abs_stdHeight_phiEval_X_sub_le ψ
  refine ⟨(Fintype.card Fq : ℝ) ^ D, by positivity, fun z => le_of_eq ?_⟩
  unfold canHeight
  exact TateLimit.tateLimit_semiconj (one_lt_card_pow_r ψ) hC0
    (u := evalAdd (Fintype.card Fq) b) (fun x => evalAdd_comm_phiAG_self ψ hs hb Polynomial.X x)
    (by positivity) hC z

/-- Torsion points have canonical height `0`. -/
theorem canHeight_torsion (ψ : DrinfeldData Fq Kb) {t : Kb} (ht : IsTorsionPt (C := Kb) ψ t) :
    canHeight ψ t = 0 := by
  obtain ⟨a, ha, hat⟩ := ht
  have h := canHeight_phi ψ ha t
  have h0 : phiEval ψ a t = 0 := hat
  rw [h0, canHeight_zero] at h
  have hpos : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) := by
    have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
    positivity
  exact (mul_eq_zero.1 h.symm).resolve_left hpos.ne'

/-- `ĥ(x + t) = ĥ(x)` for torsion `t`. -/
theorem canHeight_add_torsion (ψ : DrinfeldData Fq Kb) (x : Kb) {t : Kb}
    (ht : IsTorsionPt (C := Kb) ψ t) : canHeight ψ (x + t) = canHeight ψ x := by
  apply le_antisymm
  · have := canHeight_add_le ψ x t
    rw [canHeight_torsion ψ ht] at this
    linarith
  · have h := canHeight_sub_le ψ (x + t) t
    rw [add_sub_cancel_right, canHeight_torsion ψ ht] at h
    linarith

end Heights

/-! ### Rows with coordinates in a `k`-basis of `E` -/

section Block

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- `(∑_i a_{ji}(θ) β_i)_j`. -/
def vecOf (lam : Fin G.cd.ℓ) {m : ℕ} (β : Fin m → Kb) (a : G.Idx lam → Fin m → Polynomial Fq) :
    G.Idx lam → Kb :=
  fun j => ∑ i, polyToK (Fq := Fq) (Kb := Kb) (a j i) * β i

variable {G}

theorem vecOf_add {lam : Fin G.cd.ℓ} {m : ℕ} (β : Fin m → Kb)
    (a a' : G.Idx lam → Fin m → Polynomial Fq) :
    vecOf G lam β (a + a') = vecOf G lam β a + vecOf G lam β a' := by
  funext j
  simp only [vecOf, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(polyToK (Fq := Fq) (Kb := Kb)).map_add, add_mul]

theorem vecOf_sub {lam : Fin G.cd.ℓ} {m : ℕ} (β : Fin m → Kb)
    (a a' : G.Idx lam → Fin m → Polynomial Fq) :
    vecOf G lam β (a - a') = vecOf G lam β a - vecOf G lam β a' := by
  funext j
  simp only [vecOf, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [(polyToK (Fq := Fq) (Kb := Kb)).map_sub, sub_mul]

theorem vecOf_zero {lam : Fin G.cd.ℓ} {m : ℕ} (β : Fin m → Kb) :
    vecOf G lam β 0 = 0 := by
  funext j
  simp only [vecOf, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]

theorem asmul_vecOf {lam : Fin G.cd.ℓ} {m : ℕ} (β : Fin m → Kb) (p : Polynomial Fq)
    (a : G.Idx lam → Fin m → Polynomial Fq) :
    asmul (Fq := Fq) p (vecOf G lam β a) = vecOf G lam β (fun j i => p * a j i) := by
  funext j
  simp only [asmul, Pi.smul_apply, vecOf, Algebra.smul_def, Finset.mul_sum, map_mul, mul_assoc]
  rfl

theorem vecOf_inj {lam : Fin G.cd.ℓ} {m : ℕ} {β : Fin m → Kb}
    (hβ : LinearIndependent (RatFunc Fq) β) {a a' : G.Idx lam → Fin m → Polynomial Fq}
    (h : vecOf G lam β a = vecOf G lam β a') : a = a' := by
  funext j i
  have h1 : vecOf G lam β (a - a') j = 0 := by rw [vecOf_sub, h, sub_self]; rfl
  have h2 : ∑ i, algebraMap (Polynomial Fq) (RatFunc Fq) ((a - a') j i) • β i = 0 := by
    rw [← h1]
    unfold vecOf
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    rfl
  have := (Fintype.linearIndependent_iff.1 hβ) _ h2 i
  rw [map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))] at this
  exact sub_eq_zero.1 this

theorem vecOf_mem {lam : Fin G.cd.ℓ} {m : ℕ} {β : Fin m → Kb}
    (hβ : ∀ i, β i ∈ endDiffs (G.cd.ψ lam)) (a : G.Idx lam → Fin m → Polynomial Fq) (j : G.Idx lam) :
    vecOf G lam β a j ∈ endDiffs (G.cd.ψ lam) := by
  have hs := G.cd.ψ_s lam
  show _ ∈ endDiffSubring (G.cd.ψ lam) hs
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (polyDiff_mem _ hs _) (hβ i)

/-- The row with differentials `vecOf a`, from endomorphisms `e_i` with `de_i = β_i`. -/
def rowOf (lam : Fin G.cd.ℓ) {m : ℕ} (e : Fin m → ℕ → Kb)
    (a : G.Idx lam → Fin m → Polynomial Fq) : G.Idx lam → ℕ → Kb :=
  fun j => ∑ i, addCompG (Fintype.card Fq) (phiAG (G.cd.ψ lam) (a j i)) (e i)

theorem rowOf_isRow {lam : Fin G.cd.ℓ} {m : ℕ} {e : Fin m → ℕ → Kb}
    (he : ∀ i, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e i)) (a : G.Idx lam → Fin m → Polynomial Fq) :
    IsRow G lam (rowOf lam e a) := fun j =>
  PointClosureProof.isMorphG_finset_sum (G.cd.ψ_s lam) _ _ fun i =>
    isMorphG_comp_any (he i) (SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s lam) _)

theorem rowDiff_rowOf {lam : Fin G.cd.ℓ} {m : ℕ} {e : Fin m → ℕ → Kb} {β : Fin m → Kb}
    (he0 : ∀ i, e i 0 = β i) (a : G.Idx lam → Fin m → Polynomial Fq) :
    rowDiff G (rowOf lam e a) = vecOf G lam β a := by
  funext j
  simp only [rowDiff, rowOf, vecOf, Finset.sum_apply, addCompG_zero_apply, he0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show phiAG (G.cd.ψ lam) (a j i) 0 = polyToK (a j i) from Invariant.phiAG_zero _ _]

/-- `f_{rowOf a}(y) = ∑_{j,i} ψ_{a_{ji}}(e_i(y_j))`. -/
def phiA (lam : Fin G.cd.ℓ) {m : ℕ} (e : Fin m → ℕ → Kb) (y : Fin G.n → Kb)
    (a : G.Idx lam → Fin m → Polynomial Fq) : Kb :=
  ∑ j, ∑ i, ZilberPink.Infra.phiEnd (G.cd.ψ lam) Kb (a j i) (evalAdd (Fintype.card Fq) (e i) (y j.1))

theorem rowMap_rowOf {lam : Fin G.cd.ℓ} {m : ℕ} {e : Fin m → ℕ → Kb}
    (he : ∀ i, IsMorphG (G.cd.ψ lam) (G.cd.ψ lam) (e i)) (a : G.Idx lam → Fin m → Polynomial Fq)
    (y : Fin G.n → Kb) : rowMap G (rowOf lam e a) y = phiA lam e y a := by
  unfold rowMap rowOf phiA
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PointClosureProof.evalAdd_finset_sum (G.cd.ψ_s lam) _ _ fun i =>
    isMorphG_comp_any (he i) (SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s lam) _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PointClosureProof.evalAdd_addCompG'
    (SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s lam) _).2.2.1 (he i).2.2.1,
    ZilberPink.Infra.phiEnd_apply]

theorem phiA_add {lam : Fin G.cd.ℓ} {m : ℕ} (e : Fin m → ℕ → Kb) (y : Fin G.n → Kb)
    (a a' : G.Idx lam → Fin m → Polynomial Fq) :
    phiA lam e y (a + a') = phiA lam e y a + phiA lam e y a' := by
  unfold phiA
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (a + a') j i = a j i + a' j i from rfl, (ZilberPink.Infra.phiEnd _ Kb).map_add]
  rfl

theorem phiA_mul {lam : Fin G.cd.ℓ} {m : ℕ} (e : Fin m → ℕ → Kb) (y : Fin G.n → Kb)
    (p : Polynomial Fq) (a : G.Idx lam → Fin m → Polynomial Fq) :
    phiA lam e y (fun j i => p * a j i) =
      ZilberPink.Infra.phiEnd (G.cd.ψ lam) Kb p (phiA lam e y a) := by
  unfold phiA
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ZilberPink.Infra.phiEnd _ Kb).map_mul]
  rfl

theorem arith_contra (m n' s t d2 X1 L0 : ℕ) (hm : 0 < m) (hn : n' = s + t) (hd : d2 + 1 ≤ s)
    (hX : X1 ≤ m * t)
    (h : m * (n' * (n' * L0 + 1)) ≤ (n' * L0 + L0) * X1 + (n' * L0 + 1) * (m * d2)) : False := by
  obtain ⟨u, rfl⟩ : ∃ u, s = d2 + 1 + u := ⟨s - (d2 + 1), by omega⟩
  subst hn
  have h1 : (_ + L0) * X1 ≤ ((d2 + 1 + u + t) * L0 + L0) * (m * t) := Nat.mul_le_mul_left _ hX
  have h2 := le_trans h (Nat.add_le_add_right h1 _)
  nlinarith [Nat.zero_le (m * L0 * (d2 + 1 + u)), Nat.zero_le (m * u * ((d2 + 1 + u + t) * L0 + 1)),
    Nat.zero_le (m * t)]

/-- The `E`-subspace `E^{I_λ} ⊆ k̄^{I_λ}`. -/
def boxE (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) : Submodule (G.E lam) (G.Idx lam → Kb) where
  carrier := {v | ∀ j, v j ∈ G.E lam}
  add_mem' hv hw j := add_mem (hv j) (hw j)
  zero_mem' j := zero_mem _
  smul_mem' c v hv j := by
    show (c : Kb) * v j ∈ G.E lam
    exact mul_mem c.2 (hv j)

set_option maxHeartbeats 1000000 in
/-- **Core of the short relations step** (for one point `y`, after the height comparison `hsep`):
if `vecOf (a - T^K c) ∈ R_y` with `deg a ≤ ξ` forces `vecOf c ∈ R_y`, and `ξ = n (K - ξ)`, then
`R_y ⊗ E` has an `E`-basis of vectors `vecOf a` with `deg a ≤ ξ` lying in `R_y`. -/
theorem short_core (lam : Fin G.cd.ℓ) {m : ℕ} (β : Fin m → Kb)
    (hβ : LinearIndependent (RatFunc Fq) β) (hβB : ∀ i, β i ∈ endDiffs (G.cd.ψ lam))
    (hm : m = Module.finrank (RatFunc Fq) (G.E lam)) (y : Fin G.n → Kb) (ξ L0 : ℕ)
    (hξ : ξ = Fintype.card (G.Idx lam) * L0)
    (hsep : ∀ a c : G.Idx lam → Fin m → Polynomial Fq, (∀ j i, (a j i).natDegree ≤ ξ) →
      vecOf G lam β (a - fun j i => Polynomial.X ^ (ξ + L0) * c j i) ∈ torsRel G Kb lam y →
      vecOf G lam β c ∉ torsRel G Kb lam y → False) :
    ∃ (k : ℕ) (a : Fin k → G.Idx lam → Fin m → Polynomial Fq), (∀ l j i, (a l j i).natDegree ≤ ξ) ∧
      (∀ l, vecOf G lam β (a l) ∈ torsRel G Kb lam y) ∧
      LinearIndependent (G.E lam) (fun l => vecOf G lam β (a l)) ∧
      Submodule.span (G.E lam) (Set.range fun l => vecOf G lam β (a l)) =
        Submodule.span (G.E lam) (torsRel G Kb lam y) := by
  classical
  letI : Module Fq (G.Idx lam → Kb) := Module.compHom _ (algebraMap Fq (RatFunc Fq))
  haveI : IsScalarTower Fq (RatFunc Fq) (G.Idx lam → Kb) :=
    ⟨fun c x v => by
      change (c • x) • v = algebraMap Fq (RatFunc Fq) c • x • v
      rw [← mul_smul, ← Algebra.smul_def]⟩
  set n' := Fintype.card (G.Idx lam)
  set R := torsRel G Kb lam y
  have hEfin : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hmpos : 0 < m := by rw [hm]; exact Module.finrank_pos
  -- the box `Y_ξ`
  let vecL : (G.Idx lam → Fin m → Polynomial.degreeLT Fq (ξ + 1)) →ₗ[Fq] (G.Idx lam → Kb) :=
    { toFun := fun a => vecOf G lam β (fun j i => (a j i : Polynomial Fq))
      map_add' := fun a a' => by rw [← vecOf_add]; rfl
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← asmul_C (Fq := Fq) (V := G.Idx lam → Kb) c, asmul_vecOf]
        congr 1
        funext j i
        show c • (a j i : Polynomial Fq) = _
        exact Polynomial.smul_eq_C_mul _ }
  have hvecL_inj : Function.Injective vecL := fun a a' h => by
    have := vecOf_inj (G := G) hβ h
    funext j i
    exact Subtype.ext (congrFun (congrFun this j) i)
  set Y : Submodule Fq (G.Idx lam → Kb) := LinearMap.range vecL
  have hYrank : Module.finrank Fq Y = n' * (m * (ξ + 1)) := by
    rw [LinearMap.finrank_range_of_inj hvecL_inj, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype,
      (Polynomial.degreeLTEquiv Fq (ξ + 1)).finrank_eq, Module.finrank_fin_fun,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, n', Module.finrank_self,
      mul_one]
  have hmemY : ∀ v ∈ Y, ∃ a : G.Idx lam → Fin m → Polynomial Fq,
      (∀ j i, (a j i).natDegree ≤ ξ) ∧ v = vecOf G lam β a := by
    rintro v ⟨a, rfl⟩
    refine ⟨fun j i => (a j i : Polynomial Fq), fun j i => ?_, rfl⟩
    show (a j i : Polynomial Fq).natDegree ≤ ξ
    have h := (a j i).2
    rw [Polynomial.mem_degreeLT] at h
    by_cases h0 : (a j i : Polynomial Fq) = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0] at h
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast h)
  -- the lattice `Λ`
  set Λ : Set (G.Idx lam → Kb) := Set.range (vecOf G lam β)
  have hΛ : IsAMod (Fq := Fq) Λ :=
    ⟨⟨0, vecOf_zero β⟩, by rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩; exact ⟨a + a', vecOf_add β a a'⟩,
      by rintro p _ ⟨a, rfl⟩; exact ⟨_, (asmul_vecOf β p a).symm⟩⟩
  have hYΛ : ∀ v ∈ Y, v ∈ Λ := fun v hv => by
    obtain ⟨a, -, rfl⟩ := hmemY v hv
    exact ⟨a, rfl⟩
  -- `Z = span_E R_y` and `(G.E lam)^n`
  set W := Submodule.span (G.E lam) R
  set Z : Submodule (RatFunc Fq) (G.Idx lam → Kb) := W.restrictScalars (RatFunc Fq)
  have hRbox : R ⊆ boxE G lam := by
    rintro c ⟨b, hb, rfl, -⟩ j
    exact IntermediateField.subset_adjoin _ _ ⟨b j, hb j, rfl⟩
  have hWbox : W ≤ boxE G lam := Submodule.span_le.2 hRbox
  let eqv : (boxE G lam).restrictScalars (RatFunc Fq) ≃ₗ[RatFunc Fq] (G.Idx lam → (G.E lam)) :=
    { toFun := fun v j => ⟨v.1 j, v.2 j⟩
      invFun := fun w => ⟨fun j => w j, fun j => (w j).2⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have hboxrank : Module.finrank (RatFunc Fq) ((boxE G lam).restrictScalars (RatFunc Fq)) =
      n' * m := by
    rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    simp [← hm, n']
  let eqvE : boxE G lam ≃ₗ[G.E lam] (G.Idx lam → G.E lam) :=
    { toFun := fun v j => ⟨v.1 j, v.2 j⟩
      invFun := fun w => ⟨fun j => w j, fun j => (w j).2⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  haveI : Module.Finite (G.E lam) (boxE G lam) := Module.Finite.equiv eqvE.symm
  haveI : IsNoetherian (G.E lam) (boxE G lam) := IsNoetherian.iff_fg.2 inferInstance
  haveI : Module.Finite (RatFunc Fq) ((boxE G lam).restrictScalars (RatFunc Fq)) :=
    Module.Finite.equiv eqv.symm
  have hboxE : Module.finrank (G.E lam) (boxE G lam) = n' := by
    rw [eqvE.finrank_eq, Module.finrank_fintype_fun_eq_card]
  haveI hWfin : FiniteDimensional (G.E lam) W :=
    Module.Finite.of_injective (Submodule.inclusion hWbox) (Submodule.inclusion_injective hWbox)
  set s := Module.finrank (G.E lam) W
  have hsn : s ≤ n' := hboxE ▸ LinearMap.finrank_le_finrank_of_injective
    (Submodule.inclusion_injective hWbox)
  have hZrank : Module.finrank (RatFunc Fq) Z = m * s := by
    rw [hm, Module.finrank_mul_finrank (RatFunc Fq) (G.E lam) W]
    rfl
  have hsat : ∀ v ∈ Λ, v ∈ Z → v ∈ R := by
    rintro v ⟨a, rfl⟩ hv
    exact PointClosureProof.mem_torsRel_of_mem_span lam y hv (vecOf_mem hβB a)
  have hZbox : Z ≤ (boxE G lam).restrictScalars (RatFunc Fq) := fun v hv => hWbox hv
  have hYbox : ∀ v ∈ Y, v ∈ (boxE G lam).restrictScalars (RatFunc Fq) := fun v hv => by
    obtain ⟨a, -, rfl⟩ := hmemY v hv
    intro j
    exact IntermediateField.subset_adjoin _ _ (vecOf_mem hβB a j)
  -- step 1: modulo `Z`
  set V' := (boxE G lam).restrictScalars (RatFunc Fq)
  set π := Z.mkQ
  set X1 := V'.map π
  have hX1 : Module.finrank (RatFunc Fq) X1 + m * s ≤ n' * m := by
    have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict V')
    rw [LinearMap.range_domRestrict] at h
    have hker : Module.finrank (RatFunc Fq) (LinearMap.ker (π.domRestrict V')) = m * s := by
      rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ, ← hZrank]
      exact (Submodule.comapSubtypeEquivOfLe hZbox).finrank_eq
    rw [hker, hboxrank] at h
    have hX1eq : Module.finrank (RatFunc Fq) X1 = Module.finrank (RatFunc Fq) (V'.map π) := rfl
    omega
  haveI : FiniteDimensional Fq (Polynomial.degreeLT Fq (ξ + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv Fq (ξ + 1)).symm
  let f : Y →ₗ[Fq] (G.Idx lam → Kb) ⧸ Z := (π.restrictScalars Fq).domRestrict Y
  have hfapp : ∀ v : Y, f v = π v := fun v => rfl
  have hL1 : IsAMod (Fq := Fq) (π '' Λ) :=
    ⟨⟨0, hΛ.zero, map_zero π⟩,
      by rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩; exact ⟨x + x', hΛ.add _ hx _ hx', map_add π x x'⟩,
      by rintro p _ ⟨x, hx, rfl⟩; exact ⟨_, hΛ.smul p x hx, map_smul π _ x⟩⟩
  have hcount1 := finrank_le_of_tadic X1 (π '' Λ) hL1 (LinearMap.range f)
    (by rintro _ ⟨v, rfl⟩; exact ⟨v.1, hYbox v.1 v.2, rfl⟩)
    (by rintro _ ⟨v, rfl⟩; exact ⟨v.1, hYΛ v.1 v.2, rfl⟩) (ξ + L0) (by
      rintro _ ⟨⟨v, hv⟩, rfl⟩ _ ⟨_, ⟨c, rfl⟩, rfl⟩ heq
      obtain ⟨a, ha, rfl⟩ := hmemY v hv
      rw [hfapp, asmul, ← map_smul, ← asmul, asmul_vecOf] at heq
      have hZ : vecOf G lam β (a - fun j i => Polynomial.X ^ (ξ + L0) * c j i) ∈ Z := by
        rw [vecOf_sub]
        exact (Submodule.Quotient.eq Z).1 heq
      have hmemR := hsat _ ⟨_, rfl⟩ hZ
      rw [hfapp]
      show Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      by_cases hc : vecOf G lam β c ∈ R
      · have h1 : vecOf G lam β (fun j i => Polynomial.X ^ (ξ + L0) * c j i) ∈ Z := by
          rw [← asmul_vecOf]
          exact Z.smul_mem _ (Submodule.subset_span hc)
        have h2 := Z.add_mem hZ h1
        rwa [vecOf_sub, sub_add_cancel] at h2
      · exact (hsep a c ha hmemR hc).elim)
  have hY := LinearMap.finrank_range_add_finrank_ker f
  set S := (LinearMap.ker f).map Y.subtype
  have hS_eq : Module.finrank Fq S = Module.finrank Fq (LinearMap.ker f) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ Y.injective_subtype _)).symm
  have hS_mem : ∀ v ∈ S, v ∈ Y ∧ v ∈ Z := by
    rintro _ ⟨⟨v, hv⟩, hker, rfl⟩
    refine ⟨hv, ?_⟩
    have hker' : f ⟨v, hv⟩ = 0 := hker
    rw [hfapp] at hker'
    exact (Submodule.Quotient.mk_eq_zero Z).1 hker'
  have hSR : ∀ v ∈ S, v ∈ R := fun v hv => hsat v (hYΛ v (hS_mem v hv).1) (hS_mem v hv).2
  -- step 2: inside `span_E S`
  set W2 := Submodule.span (G.E lam) (S : Set (G.Idx lam → Kb))
  have hW2W : W2 ≤ W := Submodule.span_le.2 fun v hv => Submodule.subset_span (hSR v hv)
  haveI : IsNoetherian (G.E lam) W := IsNoetherian.iff_fg.2 inferInstance
  haveI : FiniteDimensional (G.E lam) W2 :=
    Module.Finite.of_injective (Submodule.inclusion hW2W) (Submodule.inclusion_injective hW2W)
  set d2 := Module.finrank (G.E lam) W2
  have hX2rank : Module.finrank (RatFunc Fq) (W2.restrictScalars (RatFunc Fq)) = m * d2 := by
    rw [hm, Module.finrank_mul_finrank (RatFunc Fq) (G.E lam) W2]
    rfl
  haveI : IsNoetherian (RatFunc Fq) V' := IsNoetherian.iff_fg.2 inferInstance
  have hW2V' : W2.restrictScalars (RatFunc Fq) ≤ V' := fun v hv => hWbox (hW2W hv)
  haveI : FiniteDimensional (RatFunc Fq) (W2.restrictScalars (RatFunc Fq)) :=
    Module.Finite.of_injective (Submodule.inclusion hW2V') (Submodule.inclusion_injective hW2V')
  have hcount2 := finrank_le_of_tadic (W2.restrictScalars (RatFunc Fq)) Λ hΛ S
    (fun v hv => Submodule.subset_span hv) (fun v hv => hYΛ v (hS_mem v hv).1) (ξ + 1) (by
      rintro v hv _ ⟨c, rfl⟩ heq
      obtain ⟨a, ha, rfl⟩ := hmemY v (hS_mem v hv).1
      rw [asmul_vecOf] at heq
      have hac := vecOf_inj (G := G) hβ heq
      have ha0 : a = 0 := by
        funext j i
        have hji := congrFun (congrFun hac j) i
        by_cases hc : c j i = 0
        · rw [hji, hc, mul_zero]; rfl
        · exfalso
          have := ha j i
          rw [hji, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hc,
            Polynomial.natDegree_X_pow] at this
          omega
      rw [ha0, vecOf_zero])
  have hd2 : s ≤ d2 := by
    by_contra hlt
    push Not at hlt
    refine arith_contra m n' s (n' - s) d2 (Module.finrank (RatFunc Fq) X1) L0 hmpos (by omega)
      (by omega) (by rw [Nat.mul_sub, Nat.mul_comm m n']; omega) ?_
    rw [hX2rank, hξ] at hcount2
    rw [hξ] at hcount1
    calc m * (n' * (n' * L0 + 1)) = Module.finrank Fq Y := by rw [hYrank, hξ]; ring
      _ = _ := hY.symm
      _ ≤ _ := by rw [← hS_eq]; exact Nat.add_le_add hcount1 hcount2
  have hW2eq : W2 = W := Submodule.eq_of_le_of_finrank_eq hW2W
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hW2W))
      hd2)
  -- an `E`-basis inside `S`
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent (G.E lam) (S : Set (G.Idx lam → Kb))
  have hbW2 : LinearIndependent (G.E lam)
      (fun x : b => (⟨x.1, Submodule.subset_span (hbS x.2)⟩ : W2)) :=
    LinearIndependent.of_comp W2.subtype hbli
  haveI : Finite b := hbW2.finite
  let e := Finite.equivFin b
  have hchoose : ∀ x : b, ∃ a : G.Idx lam → Fin m → Polynomial Fq,
      (∀ j i, (a j i).natDegree ≤ ξ) ∧ x.1 = vecOf G lam β a :=
    fun x => hmemY x.1 (hS_mem x.1 (hbS x.2)).1
  choose A hA hAeq using hchoose
  have hfun : (fun l => vecOf G lam β (A (e.symm l))) = Subtype.val ∘ e.symm :=
    funext fun l => (hAeq _).symm
  refine ⟨Nat.card b, fun l => A (e.symm l), fun l => hA _, fun l => ?_, ?_, ?_⟩
  · rw [← hAeq]
    exact hSR _ (hbS (e.symm l).2)
  · rw [hfun]
    exact hbli.comp _ e.symm.injective
  · rw [hfun, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ, Subtype.range_coe,
      hbspan]
    exact hW2eq

/-! ### Absolute values of the rows -/

theorem absE_sum_le' (lam : Fin G.cd.ℓ) {ι : Type*} (s : Finset ι) (f : ι → Kb)
    (hf : ∀ i, f i ∈ G.E lam) :
    absE (G.E lam) (∑ i ∈ s, f i) ≤ ∑ i ∈ s, absE (G.E lam) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absE]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hsum : ∑ j ∈ s, f j ∈ G.E lam := sum_mem fun j _ => hf j
    refine (Sec5.absE_add_le G lam ⟨f i, hf i⟩ ⟨_, hsum⟩).trans ?_
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => Sec5.absE_nonneg _ _))
      (ih.trans (le_add_of_nonneg_left (Sec5.absE_nonneg _ _)))

theorem absE_polyToK_le (E : IntermediateField (RatFunc Fq) Kb) [FiniteDimensional (RatFunc Fq) E]
    (p : Polynomial Fq) :
    absE E (polyToK (Fq := Fq) (Kb := Kb) p) ≤ (Fintype.card Fq : ℝ) ^ p.natDegree := by
  by_cases hp : p = 0
  · subst hp
    rw [map_zero]
    simp only [absE, ne_eq, not_true_eq_false, and_false, dite_false]
    positivity
  · have hK : algebraMap (Polynomial Fq) (RatFunc Fq) p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr hp
    change absE E (algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) p)) ≤ _
    rw [Sec5.absE_algebraMap E _ hK, RatFunc.intDegree_polynomial, zpow_natCast]

theorem absE_vecOf_le (lam : Fin G.cd.ℓ) {m : ℕ} {β : Fin m → Kb} (hβE : ∀ i, β i ∈ G.E lam)
    (ξ : ℕ) (a : G.Idx lam → Fin m → Polynomial Fq) (ha : ∀ j i, (a j i).natDegree ≤ ξ)
    (j : G.Idx lam) :
    absE (G.E lam) (vecOf G lam β a j) ≤
      (Fintype.card Fq : ℝ) ^ ξ * ∑ i, absE (G.E lam) (β i) := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hq : (1 : ℝ) ≤ Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  have hpE : ∀ i, polyToK (Fq := Fq) (Kb := Kb) (a j i) ∈ G.E lam := fun i =>
    (G.E lam).algebraMap_mem _
  unfold vecOf
  refine (absE_sum_le' lam _ _ fun i => mul_mem (hpE i) (hβE i)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmul := Sec5.absE_mul (G.E lam) ⟨_, hpE i⟩ ⟨_, hβE i⟩
  change absE (G.E lam) (polyToK (a j i) * β i) = _ at hmul
  rw [hmul]
  exact mul_le_mul_of_nonneg_right ((absE_polyToK_le _ _).trans
    (pow_le_pow_right₀ hq (ha j i))) (Sec5.absE_nonneg _ _)

/-! ### Short relations in one block -/

open ZilberPink.Infra ZilberPink.Infra.FFHeight in
set_option maxHeartbeats 1000000 in
/-- **Short relations in block `λ`** (manuscript, proof of `prop:galoisblock`, first step). -/
theorem short_block (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (lam : Fin G.cd.ℓ) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (y : Fin G.n → Kb), 0 ≤ h₀ → hhat G y ≤ h₀ →
      ∃ (k : ℕ) (N : Fin k → G.Idx lam → ℕ → Kb), (∀ i, IsRow G lam (N i)) ∧
        (∀ i, IsTorsionPt (G.cd.ψ lam) (rowMap G (N i) y)) ∧
        LinearIndependent (G.E lam) (fun i => rowDiff G (N i)) ∧
        Submodule.span (G.E lam) (Set.range fun i => rowDiff G (N i)) =
          Submodule.span (G.E lam) (torsRel G Kb lam y) ∧
        ∀ i j, absE (G.E lam) (N i j 0) ≤ c * (1 + h₀) ^ κ * (fullDeg K y : ℝ) ^ κ := by
  classical
  set ψ := G.cd.ψ lam with hψ
  have hs : ψ.s = 1 := G.cd.ψ_s lam
  haveI hEfin : FiniteDimensional (RatFunc Fq) (G.E lam) := endField_finiteDimensional_rel ψ hs
  set m := Module.finrank (RatFunc Fq) (G.E lam) with hm
  set bE := Module.finBasis (RatFunc Fq) (G.E lam)
  obtain ⟨D0, hD0, hD00, hD0b⟩ := FormalCriterion.exists_common_denom hs (fun i => bE i)
  set β : Fin m → Kb := fun i => D0 * (bE i : Kb) with hβdef
  have hβB : ∀ i, β i ∈ endDiffs ψ := hD0b
  have hβE : ∀ i, β i ∈ G.E lam := fun i => IntermediateField.subset_adjoin _ _ (hβB i)
  have hβ : LinearIndependent (RatFunc Fq) β := by
    have h1 : LinearIndependent (RatFunc Fq) (fun i => (bE i : Kb)) :=
      bE.linearIndependent.map' (G.E lam).val.toLinearMap
        (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact h1.map' (LinearMap.mulLeft (RatFunc Fq) D0)
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ hD00))
  have hβB' := hβB
  choose e he he0 using hβB'
  choose Ce hCe0 hCe using fun i => canHeight_endo ψ hs (he i)
  obtain ⟨cL, κL, hcL, hκL, hLeh⟩ := galois_lehmer_rowMap G hBG K hK lam
  set n' := Fintype.card (G.Idx lam)
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : (1 : ℝ) < q := by
    show (1 : ℝ) < (Fintype.card Fq : ℝ)
    exact_mod_cast Fintype.one_lt_card (α := Fq)
  have hq0 : (0 : ℝ) < q := lt_trans zero_lt_one hq1
  set Cmax : ℝ := ∑ i, Ce i
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun i _ => hCe0 i
  have hCeC : ∀ i, Ce i ≤ Cmax := fun i =>
    Finset.single_le_sum (f := Ce) (fun i _ => hCe0 i) (Finset.mem_univ i)
  set Mβ : ℝ := ∑ i, absE (G.E lam) (β i)
  have hMβ0 : 0 ≤ Mβ := Finset.sum_nonneg fun i _ => Sec5.absE_nonneg _ _
  set A1 : ℝ := ((n' : ℝ) * m * Cmax + 1) / cL
  have hA10 : 0 < A1 := by positivity
  set κ : ℝ := n' * (1 + κL) + 1
  refine ⟨(Mβ + 1) * (q * (A1 + 1)) ^ n', κ, by positivity, by positivity, ?_⟩
  intro h₀ y hh₀ hy
  set D : ℝ := (fullDeg K y : ℝ)
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (one_le_fullDeg K y)
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  set u : ℝ := D ^ κL with hudef
  have hu1 : 1 ≤ u := Real.one_le_rpow hD1 hκL.le
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  set A0 : ℝ := A1 * (1 + h₀) * u + 1
  have hA01 : 1 ≤ A0 := by
    have : 0 ≤ A1 * (1 + h₀) * u := by positivity
    linarith
  have hex : ∃ L : ℕ, A0 ≤ q ^ L := (pow_unbounded_of_one_lt A0 hq1).imp fun _ h => h.le
  set L0 := Nat.find hex
  have hL0 : A0 ≤ q ^ L0 := Nat.find_spec hex
  have hL0' : q ^ L0 ≤ q * A0 := by
    rcases Nat.eq_zero_or_pos L0 with h | h
    · rw [h, pow_zero]; nlinarith
    · have h2 := Nat.find_min hex (Nat.sub_lt h one_pos)
      push Not at h2
      calc q ^ L0 = q * q ^ (L0 - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ q * A0 := by gcongr
  set ξ := n' * L0 with hξdef
  -- heights of the coordinates
  have hhy : ∀ j : G.Idx lam, canHeight ψ (y j.1) ≤ h₀ := by
    intro j
    have h1 : canHeight (G.φ j.1) (y j.1) ≤ hhat G y :=
      Finset.single_le_sum (f := fun i => canHeight (G.φ i) (y i))
        (fun i _ => canHeight_nonneg _ _) (Finset.mem_univ j.1)
    rw [hG.2 j.1, j.2] at h1
    exact h1.trans hy
  -- upper bound on the box
  have hup : ∀ a : G.Idx lam → Fin m → Polynomial Fq, (∀ j i, (a j i).natDegree ≤ ξ) →
      canHeight ψ (phiA lam e y a) ≤ n' * (m * (q ^ (ψ.r * ξ) * Cmax * h₀)) := by
    intro a ha
    unfold phiA
    refine (canHeight_sum_le ψ _ _).trans ?_
    have hj : ∀ j : G.Idx lam, canHeight ψ (∑ i, phiEnd ψ Kb (a j i)
        (evalAdd (Fintype.card Fq) (e i) (y j.1))) ≤ m * (q ^ (ψ.r * ξ) * Cmax * h₀) := by
      intro j
      refine (canHeight_sum_le ψ _ _).trans ?_
      have hi : ∀ i, canHeight ψ (phiEnd ψ Kb (a j i) (evalAdd (Fintype.card Fq) (e i) (y j.1)))
          ≤ q ^ (ψ.r * ξ) * Cmax * h₀ := by
        intro i
        by_cases ha0 : a j i = 0
        · rw [ha0, map_zero]
          show canHeight ψ 0 ≤ _
          rw [canHeight_zero]
          positivity
        · rw [phiEnd_apply]
          have h1 := canHeight_phi ψ ha0 (evalAdd (Fintype.card Fq) (e i) (y j.1))
          refine h1.le.trans ?_
          have h2 : q ^ (ψ.r * (a j i).natDegree) ≤ q ^ (ψ.r * ξ) :=
            pow_le_pow_right₀ hq1.le (Nat.mul_le_mul_left _ (ha j i))
          have h3 : canHeight ψ (evalAdd (Fintype.card Fq) (e i) (y j.1)) ≤ Cmax * h₀ :=
            (hCe i _).trans (mul_le_mul (hCeC i) (hhy j) (canHeight_nonneg _ _) hCmax0)
          rw [mul_assoc]
          exact mul_le_mul h2 h3 (canHeight_nonneg _ _) (by positivity)
      refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the height comparison
  have hsep : ∀ a c : G.Idx lam → Fin m → Polynomial Fq, (∀ j i, (a j i).natDegree ≤ ξ) →
      vecOf G lam β (a - fun j i => Polynomial.X ^ (ξ + L0) * c j i) ∈ torsRel G Kb lam y →
      vecOf G lam β c ∉ torsRel G Kb lam y → False := by
    intro a c ha hac hc
    set a' := a - fun j i => Polynomial.X ^ (ξ + L0) * c j i with ha'
    have ht : IsTorsionPt (C := Kb) ψ (phiA lam e y a') := by
      rw [← rowMap_rowOf he]
      exact PointClosureProof.isTorsionPt_of_mem_torsRel G (rowOf_isRow he a')
        (by rw [rowDiff_rowOf he0]; exact hac)
    have hnt : ¬ IsTorsionPt (C := Kb) ψ (rowMap G (rowOf lam e c) y) := fun ht' =>
      hc ⟨_, rowOf_isRow he c, rowDiff_rowOf he0 c, ht'⟩
    have hdecomp : phiA lam e y a =
        phiA lam e y a' + phiEnd ψ Kb (Polynomial.X ^ (ξ + L0)) (phiA lam e y c) := by
      rw [← phiA_mul, ← phiA_add, ha', sub_add_cancel]
    have hlow := hLeh y (rowOf lam e c) (rowOf_isRow he c) hnt
    rw [rowMap_rowOf he] at hlow
    have heqh : canHeight ψ (phiA lam e y a) =
        q ^ (ψ.r * (ξ + L0)) * canHeight ψ (phiA lam e y c) := by
      rw [hdecomp, add_comm, canHeight_add_torsion ψ _ ht, phiEnd_apply]
      have h1 := canHeight_phi ψ (pow_ne_zero (ξ + L0) (Polynomial.X_ne_zero (R := Fq)))
        (phiA lam e y c)
      rw [Polynomial.natDegree_X_pow] at h1
      exact h1
    have hupa := hup a ha
    rw [heqh] at hupa
    set P : ℝ := q ^ (ψ.r * ξ)
    set Q : ℝ := q ^ (ψ.r * L0)
    have hP0 : 0 < P := by positivity
    have hPQ : q ^ (ψ.r * (ξ + L0)) = P * Q := by rw [Nat.mul_add, pow_add]
    have hQ : A0 ≤ Q := hL0.trans (pow_le_pow_right₀ hq1.le
      (Nat.le_mul_of_pos_left _ ψ.r_pos))
    rw [hPQ] at hupa
    have hneg : D ^ (-κL) = u⁻¹ := by rw [Real.rpow_neg hD0.le]
    rw [hneg] at hlow
    -- `P Q cL u⁻¹ ≤ P Q ĥ(f_c) ≤ n' m P Cmax h₀`
    have h1 : P * Q * (cL * u⁻¹) ≤ n' * (m * (P * Cmax * h₀)) :=
      (mul_le_mul_of_nonneg_left hlow (by positivity)).trans hupa
    have h2 : Q * cL ≤ n' * m * Cmax * h₀ * u := by
      have h3 : P * (Q * cL) ≤ P * (n' * m * Cmax * h₀ * u) := by
        have := mul_le_mul_of_nonneg_right h1 hu0.le
        calc P * (Q * cL) = P * Q * (cL * u⁻¹) * u := by field_simp
          _ ≤ n' * (m * (P * Cmax * h₀)) * u := this
          _ = P * (n' * m * Cmax * h₀ * u) := by ring
      exact le_of_mul_le_mul_left h3 hP0
    have h4 : A1 * cL = n' * m * Cmax + 1 := by
      simp only [A1]; field_simp
    have h5 : A0 * cL ≤ Q * cL := mul_le_mul_of_nonneg_right hQ hcL.le
    have h6 : A0 * cL = (n' * m * Cmax + 1) * (1 + h₀) * u + cL := by
      simp only [A0]; rw [← h4]; ring
    have h7 : 0 ≤ (n' : ℝ) * m * Cmax * u := by positivity
    nlinarith
  obtain ⟨k, a, hdeg, hR, hli, hspan⟩ :=
    short_core lam β hβ hβB hm y ξ L0 hξdef hsep
  have hdiff : ∀ l, rowDiff G (rowOf lam e (a l)) = vecOf G lam β (a l) := fun l =>
    rowDiff_rowOf he0 _
  refine ⟨k, fun l => rowOf lam e (a l), fun l => rowOf_isRow he _, fun l => ?_, ?_, ?_, ?_⟩
  · exact PointClosureProof.isTorsionPt_of_mem_torsRel G (rowOf_isRow he _)
      (by rw [hdiff]; exact hR l)
  · simp only [hdiff]; exact hli
  · simp only [hdiff]; exact hspan
  · intro l j
    have hb : rowOf lam e (a l) j 0 = vecOf G lam β (a l) j := congrFun (hdiff l) j
    show absE (G.E lam) (rowOf lam e (a l) j 0) ≤ _
    rw [hb]
    refine (absE_vecOf_le lam hβE ξ (a l) (hdeg l) j).trans ?_
    -- `q^ξ Mβ ≤ (Mβ + 1) (q (A1 + 1))^n' (1 + h₀)^κ D^κ`
    have hh1 : 1 ≤ 1 + h₀ := by linarith
    have hA0le : A0 ≤ (A1 + 1) * ((1 + h₀) * u) := by
      have : 1 ≤ (1 + h₀) * u := one_le_mul_of_one_le_of_one_le hh1 hu1
      simp only [A0]; nlinarith
    have hqξ : q ^ ξ ≤ (q * (A1 + 1)) ^ n' * ((1 + h₀) ^ (n' : ℝ) * D ^ (κL * n')) := by
      rw [hξdef, mul_comm n' L0, pow_mul]
      calc (q ^ L0) ^ n' ≤ (q * ((A1 + 1) * ((1 + h₀) * u))) ^ n' := by
            gcongr
            exact hL0'.trans (mul_le_mul_of_nonneg_left hA0le hq0.le)
        _ = (q * (A1 + 1)) ^ n' * ((1 + h₀) ^ (n' : ℝ) * D ^ (κL * n')) := by
            rw [Real.rpow_natCast, Real.rpow_mul hD0.le, Real.rpow_natCast, ← hudef,
              mul_pow, mul_pow, mul_pow, mul_pow]
            ring
    have hκ1 : (n' : ℝ) ≤ κ := by
      have : 0 ≤ (n' : ℝ) * κL := by positivity
      simp only [κ]; nlinarith
    have hκ2 : κL * n' ≤ κ := by
      have : 0 ≤ (n' : ℝ) := by positivity
      simp only [κ]; nlinarith
    have hp1 : (1 + h₀) ^ (n' : ℝ) ≤ (1 + h₀) ^ κ := Real.rpow_le_rpow_of_exponent_le hh1 hκ1
    have hp2 : D ^ (κL * n') ≤ D ^ κ := Real.rpow_le_rpow_of_exponent_le hD1 hκ2
    calc q ^ ξ * Mβ ≤ ((q * (A1 + 1)) ^ n' * ((1 + h₀) ^ (n' : ℝ) * D ^ (κL * n'))) * (Mβ + 1) :=
          mul_le_mul hqξ (by linarith) hMβ0 (by positivity)
      _ ≤ ((q * (A1 + 1)) ^ n' * ((1 + h₀) ^ κ * D ^ κ)) * (Mβ + 1) := by gcongr
      _ = (Mβ + 1) * (q * (A1 + 1)) ^ n' * (1 + h₀) ^ κ * D ^ κ := by ring

end Block

/-! ### Assembly -/

section Assembly

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- **Short relations** (`galois_short_relations` of `ZilberPinkLowDim.Proofs.Galois`, same type):
every `y` with `ĥ(y) ≤ h_0` has a blockwise matrix `N` whose rows lie in the `R_{y,λ}` and form
`E_λ`-bases of `R_{y,λ} ⊗ E_λ`, with `|N| ≤ c (1 + h_0)^κ [K(y) : K]^κ`. -/
theorem galois_short_relations_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq)
    (hBG : H_BosserGalateau Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) :
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ (h₀ : ℝ) (y : Fin G.n → Kb), 0 ≤ h₀ → hhat G y ≤ h₀ →
      ∃ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb),
        IsTorsRelBasis G Kb y k N ∧ rowsNorm G N ≤ c * (1 + h₀) ^ κ * (fullDeg K y : ℝ) ^ κ := by
  classical
  choose c κ hc hκ hB using fun lam => short_block (G := G) hBG hG K hK lam
  have hcs : 0 ≤ ∑ lam, c lam := Finset.sum_nonneg fun l _ => (hc l).le
  have hκs : 0 ≤ ∑ lam, κ lam := Finset.sum_nonneg fun l _ => (hκ l).le
  refine ⟨1 + ∑ lam, c lam, 1 + ∑ lam, κ lam, by linarith, by linarith, ?_⟩
  intro h₀ y hh₀ hy
  choose k N hrow htor hli hspan hnorm using fun lam => hB lam h₀ y hh₀ hy
  refine ⟨k, N, fun lam => ⟨hrow lam, htor lam, hli lam, hspan lam⟩, ?_⟩
  have hh1 : 1 ≤ 1 + h₀ := by linarith
  have hD1 : (1 : ℝ) ≤ (fullDeg K y : ℝ) := Nat.one_le_cast.2 (one_le_fullDeg K y)
  have hbound : ∀ lam, c lam * (1 + h₀) ^ κ lam * (fullDeg K y : ℝ) ^ κ lam ≤
      (1 + ∑ lam, c lam) * (1 + h₀) ^ (1 + ∑ lam, κ lam) *
        (fullDeg K y : ℝ) ^ (1 + ∑ lam, κ lam) := by
    intro lam
    have hcl : c lam ≤ 1 + ∑ l, c l := by
      have := Finset.single_le_sum (f := c) (fun l _ => (hc l).le) (Finset.mem_univ lam)
      linarith
    have hkl : κ lam ≤ 1 + ∑ l, κ l := by
      have := Finset.single_le_sum (f := κ) (fun l _ => (hκ l).le) (Finset.mem_univ lam)
      linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hh1 hkl
    have h2 := Real.rpow_le_rpow_of_exponent_le hD1 hkl
    have h3 : 0 ≤ (1 + h₀) ^ κ lam := Real.rpow_nonneg (by linarith) _
    have h4 : 0 ≤ (fullDeg K y : ℝ) ^ κ lam := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul hcl h1 h3 (by linarith)) h2 h4
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
  have hnn : 0 ≤ (1 + ∑ lam, c lam) * (1 + h₀) ^ (1 + ∑ lam, κ lam) *
      (fullDeg K y : ℝ) ^ (1 + ∑ lam, κ lam) := by
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (by linarith) _)
  unfold rowsNorm
  refine Real.iSup_le (fun lam => Real.iSup_le (fun i => Real.iSup_le (fun j =>
    (hnorm lam i j).trans (hbound lam)) hnn) hnn) hnn

end Assembly

end

end ZilberPinkLowDim
